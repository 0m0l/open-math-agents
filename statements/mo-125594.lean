import Mathlib.Logic.Basic

/-!
# Extracting internal sites of definition from a fibration of sites

Source: https://mathoverflow.net/questions/125594 (CC BY-SA 3.0).

Given a base site `(D, K)`, an internal category `C` in presheaves on `D`
(representing a split Grothendieck fibration `totalCat C → D`), and a Grothendieck
topology `J` on `totalCat C` such that the projection satisfies the covering lifting
property, we extract the internal site structure on `C` over `(D, K)`:
1. Every `K`-covering sieve on `d` pulls back along the projection to a `J`-covering
   sieve on `(d, c)`.
2. External presheaves on `totalCat C` are in bijection with internal presheaves on `C`.
3. Under this bijection, external `J`-sheaves correspond precisely to internal presheaves
   satisfying both Cartesian base `K`-gluing and internal `J`-gluing.
4. The extracted internal covering sieves are stable under both base Cartesian lifts
   and vertical pullbacks.
-/

namespace OMA.S_mo_125594

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- A sieve on an object `c` of a small category `C`. -/
structure Sieve (C : SmallCat) (c : C.Obj) where
  mem : ∀ {x}, C.Hom x c → Prop
  downward : ∀ {x y} (g : C.Hom x y) (f : C.Hom y c), mem f → mem (C.comp g f)

/-- The maximal sieve on an object `c`. -/
def Sieve.top (C : SmallCat) (c : C.Obj) : Sieve C c where
  mem := fun _ => True
  downward := fun _ _ _ => trivial

/-- Pullback of a sieve `S` on `c` along a morphism `h : d → c`. -/
def Sieve.pullback {C : SmallCat} {c d : C.Obj} (S : Sieve C c) (h : C.Hom d c) :
    Sieve C d where
  mem := fun g => S.mem (C.comp g h)
  downward := fun {x y} g f hf => by
    rw [C.comp_assoc]
    exact S.downward g (C.comp f h) hf

/-- A Grothendieck topology on a small category `C`. -/
structure GrothendieckTopology (C : SmallCat) where
  covers : ∀ c, Sieve C c → Prop
  top_mem : ∀ c, covers c (Sieve.top C c)
  pullback_stable : ∀ {c d} (S : Sieve C c) (h : C.Hom d c),
    covers c S → covers d (S.pullback h)
  transitive : ∀ {c} (S R : Sieve C c), covers c S →
    (∀ {d} (h : C.Hom d c), S.mem h → covers d (R.pullback h)) → covers c R

/-- An internal category in presheaves on `D` (strict indexed category / split fibration). -/
structure InternalCat (D : SmallCat) where
  Obj0 : D.Obj → Type
  Mor1 : D.Obj → Type
  actObj : ∀ {d' d}, D.Hom d' d → Obj0 d → Obj0 d'
  actObj_id : ∀ {d} (c : Obj0 d), actObj (D.id d) c = c
  actObj_comp : ∀ {d'' d' d} (u : D.Hom d'' d') (v : D.Hom d' d) (c : Obj0 d),
    actObj (D.comp u v) c = actObj u (actObj v c)
  actMor : ∀ {d' d}, D.Hom d' d → Mor1 d → Mor1 d'
  actMor_id : ∀ {d} (f : Mor1 d), actMor (D.id d) f = f
  actMor_comp : ∀ {d'' d' d} (u : D.Hom d'' d') (v : D.Hom d' d) (f : Mor1 d),
    actMor (D.comp u v) f = actMor u (actMor v f)
  dom : ∀ {d}, Mor1 d → Obj0 d
  cod : ∀ {d}, Mor1 d → Obj0 d
  dom_actMor : ∀ {d' d} (u : D.Hom d' d) (f : Mor1 d), dom (actMor u f) = actObj u (dom f)
  cod_actMor : ∀ {d' d} (u : D.Hom d' d) (f : Mor1 d), cod (actMor u f) = actObj u (cod f)
  idMor : ∀ {d}, Obj0 d → Mor1 d
  dom_idMor : ∀ {d} (c : Obj0 d), dom (idMor c) = c
  cod_idMor : ∀ {d} (c : Obj0 d), cod (idMor c) = c
  actMor_idMor : ∀ {d' d} (u : D.Hom d' d) (c : Obj0 d), actMor u (idMor c) = idMor (actObj u c)
  compMor : ∀ {d} (f g : Mor1 d), cod f = dom g → Mor1 d
  dom_compMor : ∀ {d} (f g : Mor1 d) (h : cod f = dom g), dom (compMor f g h) = dom f
  cod_compMor : ∀ {d} (f g : Mor1 d) (h : cod f = dom g), cod (compMor f g h) = cod g
  idMor_compMor : ∀ {d} (f : Mor1 d), compMor (idMor (dom f)) f (cod_idMor (dom f)) = f
  compMor_idMor : ∀ {d} (f : Mor1 d), compMor f (idMor (cod f)) (dom_idMor (cod f)).symm = f
  compMor_assoc : ∀ {d} (f g k : Mor1 d) (h1 : cod f = dom g) (h2 : cod g = dom k),
    compMor (compMor f g h1) k (by rw [cod_compMor]; exact h2) =
    compMor f (compMor g k h2) (by rw [dom_compMor]; exact h1)
  actMor_compMor : ∀ {d' d} (u : D.Hom d' d) (f g : Mor1 d) (h : cod f = dom g),
    actMor u (compMor f g h) =
    compMor (actMor u f) (actMor u g) (by rw [cod_actMor, dom_actMor, h])

/-- Morphisms in the Grothendieck total category of an internal category `C`. -/
structure TotalHom {D : SmallCat} (C : InternalCat D) (x y : Σ d : D.Obj, C.Obj0 d) where
  base : D.Hom x.1 y.1
  fib : C.Mor1 x.1
  dom_eq : C.dom fib = x.2
  cod_eq : C.cod fib = C.actObj base y.2

/-- The Grothendieck total category `∫_D C`. -/
def totalCat {D : SmallCat} (C : InternalCat D) : SmallCat where
  Obj := Σ d : D.Obj, C.Obj0 d
  Hom := TotalHom C
  id := fun x =>
    { base := D.id x.1
      fib := C.idMor x.2
      dom_eq := C.dom_idMor x.2
      cod_eq := by rw [C.cod_idMor, C.actObj_id] }
  comp := fun {x y z} f g =>
    { base := D.comp f.base g.base
      fib := C.compMor f.fib (C.actMor f.base g.fib) (by rw [f.cod_eq, C.dom_actMor, g.dom_eq])
      dom_eq := by rw [C.dom_compMor, f.dom_eq]
      cod_eq := by rw [C.cod_compMor, C.cod_actMor, g.cod_eq, C.actObj_comp] }
  id_comp := fun {x y} f => by
    have hex : ∀ {u v : TotalHom C x y}, u.base = v.base → u.fib = v.fib → u = v := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    apply hex
    · exact D.id_comp f.base
    · cases f with
      | mk b m hd hc =>
        dsimp only
        have h1 : C.actMor (D.id x.1) m = m := C.actMor_id m
        have h2 : C.compMor (C.idMor x.2) (C.actMor (D.id x.1) m)
            (by rw [C.cod_idMor, C.dom_actMor, hd, C.actObj_id]) =
            C.compMor (C.idMor (C.dom m)) m (C.cod_idMor (C.dom m)) := by
          simp [h1, hd]
        rw [h2, C.idMor_compMor]
  comp_id := fun {x y} f => by
    have hex : ∀ {u v : TotalHom C x y}, u.base = v.base → u.fib = v.fib → u = v := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    apply hex
    · exact D.comp_id f.base
    · cases f with
      | mk b m hd hc =>
        dsimp only
        have h1 : C.actMor b (C.idMor y.2) = C.idMor (C.actObj b y.2) := C.actMor_idMor b y.2
        have h2 : C.compMor m (C.actMor b (C.idMor y.2))
            (by rw [hc, C.dom_actMor, C.dom_idMor]) =
            C.compMor m (C.idMor (C.cod m)) (C.dom_idMor (C.cod m)).symm := by
          simp [h1, hc]
        rw [h2, C.compMor_idMor]
  comp_assoc := fun {w x y z} f g h => by
    have hex : ∀ {u v : TotalHom C w z}, u.base = v.base → u.fib = v.fib → u = v := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    apply hex
    · exact D.comp_assoc f.base g.base h.base
    · cases f with
      | mk bf mf hdf hcf =>
        cases g with
        | mk bg mg hdg hcg =>
          cases h with
          | mk bh mh hdh hch =>
            dsimp only
            have hact1 : C.actMor (D.comp bf bg) mh = C.actMor bf (C.actMor bg mh) :=
              C.actMor_comp bf bg mh
            have hact2 :
                C.actMor bf (C.compMor mg (C.actMor bg mh) (by rw [hcg, C.dom_actMor, hdh])) =
                C.compMor (C.actMor bf mg) (C.actMor bf (C.actMor bg mh))
                  (by rw [C.cod_actMor, C.dom_actMor, hcg, C.dom_actMor, hdh]) :=
              C.actMor_compMor bf mg (C.actMor bg mh) (by rw [hcg, C.dom_actMor, hdh])
            have hassoc := C.compMor_assoc mf (C.actMor bf mg) (C.actMor bf (C.actMor bg mh))
              (by rw [hcf, C.dom_actMor, hdg])
              (by rw [C.cod_actMor, C.dom_actMor, hcg, C.dom_actMor, hdh])
            simp only [hact2]
            simpa [hact1] using hassoc

/-- Pullback of a base sieve `S` on `d` along the projection `totalCat C → D`. -/
def projPullbackSieve {D : SmallCat} (C : InternalCat D) {d : D.Obj}
    (c : C.Obj0 d) (S : Sieve D d) : Sieve (totalCat C) ⟨d, c⟩ where
  mem := fun f => S.mem f.base
  downward := fun g f hf => S.downward g.base f.base hf

/-- The Cartesian lift of a base morphism `u : d' → d` at `c : C.Obj0 d`. -/
def cartesianLift {D : SmallCat} (C : InternalCat D) {d' d : D.Obj}
    (u : D.Hom d' d) (c : C.Obj0 d) :
    (totalCat C).Hom ⟨d', C.actObj u c⟩ ⟨d, c⟩ where
  base := u
  fib := C.idMor (C.actObj u c)
  dom_eq := C.dom_idMor (C.actObj u c)
  cod_eq := C.cod_idMor (C.actObj u c)

/-- The vertical morphism in `totalCat C` over `D.id d` induced by `α : C.Mor1 d`. -/
def verticalMor {D : SmallCat} (C : InternalCat D) {d : D.Obj}
    (α : C.Mor1 d) :
    (totalCat C).Hom ⟨d, C.dom α⟩ ⟨d, C.cod α⟩ where
  base := D.id d
  fib := α
  dom_eq := rfl
  cod_eq := (C.actObj_id (C.cod α)).symm

/-- The covering lifting property (cocontinuity) for the projection `totalCat C → D`. -/
def HasCoveringLifting {D : SmallCat} (C : InternalCat D)
    (K : GrothendieckTopology D) (J : GrothendieckTopology (totalCat C)) : Prop :=
  ∀ (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d), K.covers d S →
    ∃ R : Sieve (totalCat C) ⟨d, c⟩, J.covers ⟨d, c⟩ R ∧
      ∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩), R.mem h → S.mem h.base

/-- A presheaf (contravariant functor to `Type`) on a small category. -/
structure Presheaf (E : SmallCat) where
  val : E.Obj → Type
  map : ∀ {x y}, E.Hom x y → val y → val x
  map_id : ∀ {x} (a : val x), map (E.id x) a = a
  map_comp : ∀ {x y z} (f : E.Hom x y) (g : E.Hom y z) (a : val z),
    map (E.comp f g) a = map f (map g a)

/-- An internal presheaf on an internal category `C` in `PSh(D)`. -/
structure InternalPresheaf {D : SmallCat} (C : InternalCat D) where
  val : ∀ d : D.Obj, C.Obj0 d → Type
  resBase : ∀ {d' d} (u : D.Hom d' d) {c : C.Obj0 d}, val d c → val d' (C.actObj u c)
  resVert : ∀ {d} (α : C.Mor1 d), val d (C.cod α) → val d (C.dom α)
  resBase_id : ∀ {d} {c : C.Obj0 d} (x : val d c),
    C.actObj_id c ▸ resBase (D.id d) x = x
  resBase_comp : ∀ {d'' d' d} (u : D.Hom d'' d') (v : D.Hom d' d) {c : C.Obj0 d} (x : val d c),
    C.actObj_comp u v c ▸ resBase (D.comp u v) x = resBase u (resBase v x)
  resVert_id : ∀ {d} (c : C.Obj0 d) (x : val d c),
    C.dom_idMor c ▸ resVert (C.idMor c) ((C.cod_idMor c).symm ▸ x) = x
  resVert_comp : ∀ {d} (α β : C.Mor1 d) (h : C.cod α = C.dom β) (x : val d (C.cod β)),
    C.dom_compMor α β h ▸ resVert (C.compMor α β h) ((C.cod_compMor α β h).symm ▸ x) =
      resVert α (h.symm ▸ resVert β x)
  resBase_resVert : ∀ {d' d} (u : D.Hom d' d) (α : C.Mor1 d) (x : val d (C.cod α)),
    C.dom_actMor u α ▸ resVert (C.actMor u α) ((C.cod_actMor u α).symm ▸ resBase u x) =
      resBase u (resVert α x)

/-- Sheaf condition for a presheaf `P` on a site `(E, J)`. -/
def IsSheaf {E : SmallCat} (J : GrothendieckTopology E) (P : Presheaf E) : Prop :=
  ∀ (c : E.Obj) (R : Sieve E c), J.covers c R →
    ∀ (fam : ∀ {x} (h : E.Hom x c), R.mem h → P.val x),
      (∀ {x y} (g : E.Hom x y) (h : E.Hom y c) (hh : R.mem h),
        P.map g (fam h hh) = fam (E.comp g h) (R.downward g h hh)) →
      ∃ a : P.val c,
        (∀ {x} (h : E.Hom x c) (hh : R.mem h), P.map h a = fam h hh) ∧
        (∀ b : P.val c, (∀ {x} (h : E.Hom x c) (hh : R.mem h), P.map h b = fam h hh) → b = a)

/-- Cartesian base `K`-sheaf condition for an internal presheaf `Q` on `C`. -/
def IsBaseCartesianSheaf {D : SmallCat} {C : InternalCat D}
    (K : GrothendieckTopology D) (Q : InternalPresheaf C) : Prop :=
  ∀ (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d), K.covers d S →
    ∀ (fam : ∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩),
        S.mem h.base → Q.val x.1 x.2),
      (∀ {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y) (h : (totalCat C).Hom y ⟨d, c⟩)
          (hh : S.mem h.base),
        g.dom_eq ▸ Q.resVert g.fib (g.cod_eq.symm ▸ Q.resBase g.base (fam h hh)) =
          fam ((totalCat C).comp g h) (S.downward g.base h.base hh)) →
      ∃ a : Q.val d c,
        (∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩) (hh : S.mem h.base),
          h.dom_eq ▸ Q.resVert h.fib (h.cod_eq.symm ▸ Q.resBase h.base a) = fam h hh) ∧
        (∀ b : Q.val d c,
          (∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩) (hh : S.mem h.base),
            h.dom_eq ▸ Q.resVert h.fib (h.cod_eq.symm ▸ Q.resBase h.base b) = fam h hh) → b = a)

/-- Internal `J`-sheaf condition for an internal presheaf `Q` on `C`. -/
def IsInternalSheaf {D : SmallCat} {C : InternalCat D}
    (J : GrothendieckTopology (totalCat C)) (Q : InternalPresheaf C) : Prop :=
  ∀ (d : D.Obj) (c : C.Obj0 d) (R : Sieve (totalCat C) ⟨d, c⟩), J.covers ⟨d, c⟩ R →
    ∀ (fam : ∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩),
        R.mem h → Q.val x.1 x.2),
      (∀ {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y) (h : (totalCat C).Hom y ⟨d, c⟩)
          (hh : R.mem h),
        g.dom_eq ▸ Q.resVert g.fib (g.cod_eq.symm ▸ Q.resBase g.base (fam h hh)) =
          fam ((totalCat C).comp g h) (R.downward g h hh)) →
      ∃ a : Q.val d c,
        (∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩) (hh : R.mem h),
          h.dom_eq ▸ Q.resVert h.fib (h.cod_eq.symm ▸ Q.resBase h.base a) = fam h hh) ∧
        (∀ b : Q.val d c,
          (∀ {x : (totalCat C).Obj} (h : (totalCat C).Hom x ⟨d, c⟩) (hh : R.mem h),
            h.dom_eq ▸ Q.resVert h.fib (h.cod_eq.symm ▸ Q.resBase h.base b) = fam h hh) → b = a)

/-- Extracting an internal site of definition on an internal category `C` in `PSh(D)` from a
fibration of sites `totalCat C → D` satisfying the covering lifting property. -/
theorem main :
    ∀ (D : SmallCat) (K : GrothendieckTopology D) (C : InternalCat D)
      (J : GrothendieckTopology (totalCat C)),
      HasCoveringLifting C K J →
      (∀ (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d),
        K.covers d S → J.covers ⟨d, c⟩ (projPullbackSieve C c S)) ∧
      (∀ (d' d : D.Obj) (u : D.Hom d' d) (c : C.Obj0 d) (R : Sieve (totalCat C) ⟨d, c⟩),
        J.covers ⟨d, c⟩ R → J.covers ⟨d', C.actObj u c⟩ (R.pullback (cartesianLift C u c))) ∧
      (∀ (d : D.Obj) (α : C.Mor1 d) (R : Sieve (totalCat C) ⟨d, C.cod α⟩),
        J.covers ⟨d, C.cod α⟩ R → J.covers ⟨d, C.dom α⟩ (R.pullback (verticalMor C α))) ∧
      (∃ (toInt : Presheaf (totalCat C) → InternalPresheaf C)
         (fromInt : InternalPresheaf C → Presheaf (totalCat C)),
        (∀ P, fromInt (toInt P) = P) ∧
        (∀ Q, toInt (fromInt Q) = Q) ∧
        (∀ P, IsSheaf J P ↔ (IsBaseCartesianSheaf K (toInt P) ∧ IsInternalSheaf J (toInt P)))) := by
  sorry

end OMA.S_mo_125594
