import Mathlib.Tactic.Set

/-!
# The linear Grothendieck construction for groupoid local systems

Source: https://mathoverflow.net/questions/387233

This addresses the fundamental-groupoid case in the question. Take the
groupoid to be the fundamental groupoid of X and the coefficient ring to be
a field. The Grothendieck construction forms the dependent sum of the vector
spaces with transport along paths. Its inverse takes the fibers with their
linear transports. The theorem checks action on maps, functoriality,
naturality and inverse identities. On a smooth manifold this construction
can be composed with the usual monodromy correspondence from the question.

The further algebraic calculations with differential graded modules and
superconnections do not establish a higher Riemann-Hilbert correspondence
or a construction for spectra.
-/

namespace OMA.S_mo_387233

structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def intCRing : CRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

structure RMod {R : Type} (rR : CRing R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (rR.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (rR.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul rR.one x = x

structure RModHom {R M N : Type} {rR : CRing R} (mM : RMod rR M) (mN : RMod rR N) where
  toFun : M → N
  map_add : ∀ x y, toFun (mM.add x y) = mN.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (mM.smul r x) = mN.smul r (toFun x)

def rModHomId {R M : Type} {rR : CRing R} (mM : RMod rR M) : RModHom mM mM where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def rModHomComp {R L M N : Type} {rR : CRing R} {mL : RMod rR L} {mM : RMod rR M} {mN : RMod rR N}
    (g : RModHom mM mN) (f : RModHom mL mM) : RModHom mL mN where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id y

structure LinLocalSys {R : Type} (rR : CRing R) (Γ : Grpd) where
  fiber : Γ.Obj → Type
  mod : ∀ x, RMod rR (fiber x)
  pt : ∀ {x y}, Γ.Hom x y → RModHom (mod x) (mod y)
  pt_id : ∀ x v, (pt (Γ.id x)).toFun v = v
  pt_comp : ∀ {x y z} (g : Γ.Hom y z) (f : Γ.Hom x y) v,
    (pt (Γ.comp g f)).toFun v = (pt g).toFun ((pt f).toFun v)

structure LocalSysHom {R : Type} {rR : CRing R} {Γ : Grpd}
    (F G : LinLocalSys rR Γ) where
  comp : ∀ x, RModHom (F.mod x) (G.mod x)
  natural : ∀ {x y} (γ : Γ.Hom x y) v,
    (comp y).toFun ((F.pt γ).toFun v) = (G.pt γ).toFun ((comp x).toFun v)

def localSysHomId {R : Type} {rR : CRing R} {Γ : Grpd} (F : LinLocalSys rR Γ) :
    LocalSysHom F F where
  comp := fun x => rModHomId (F.mod x)
  natural := fun _ _ => rfl

def localSysHomComp {R : Type} {rR : CRing R} {Γ : Grpd} {F G H : LinLocalSys rR Γ}
    (β : LocalSysHom G H) (α : LocalSysHom F G) : LocalSysHom F H where
  comp := fun x => rModHomComp (β.comp x) (α.comp x)
  natural := fun γ v => by
    change (β.comp _).toFun ((α.comp _).toFun ((F.pt γ).toFun v)) = _
    rw [α.natural, β.natural]; rfl

structure LinOpFib {R : Type} (rR : CRing R) (Γ : Grpd) where
  Total : Type
  proj : Total → Γ.Obj
  lift : ∀ {x y}, Γ.Hom x y → (e : Total) → proj e = x → Total
  proj_lift : ∀ {x y} (γ : Γ.Hom x y) (e : Total) (h : proj e = x), proj (lift γ e h) = y
  lift_id : ∀ x (e : Total) (h : proj e = x), lift (Γ.id x) e h = e
  lift_comp : ∀ {x y z} (g : Γ.Hom y z) (f : Γ.Hom x y) (e : Total) (h : proj e = x),
    lift (Γ.comp g f) e h = lift g (lift f e h) (proj_lift f e h)
  fiberMod : ∀ x, RMod rR {e : Total // proj e = x}
  lift_add : ∀ {x y} (γ : Γ.Hom x y) (u v : {e : Total // proj e = x}),
    lift γ ((fiberMod x).add u v).1 ((fiberMod x).add u v).2 =
      ((fiberMod y).add ⟨lift γ u.1 u.2, proj_lift γ u.1 u.2⟩
                        ⟨lift γ v.1 v.2, proj_lift γ v.1 v.2⟩).1
  lift_smul : ∀ {x y} (γ : Γ.Hom x y) (r : R) (u : {e : Total // proj e = x}),
    lift γ ((fiberMod x).smul r u).1 ((fiberMod x).smul r u).2 =
      ((fiberMod y).smul r ⟨lift γ u.1 u.2, proj_lift γ u.1 u.2⟩).1

structure OpFibHom {R : Type} {rR : CRing R} {Γ : Grpd}
    (E1 E2 : LinOpFib rR Γ) where
  toFun : E1.Total → E2.Total
  proj_eq : ∀ e, E2.proj (toFun e) = E1.proj e
  map_lift : ∀ {x y} (γ : Γ.Hom x y) (e : E1.Total) (h : E1.proj e = x),
    toFun (E1.lift γ e h) = E2.lift γ (toFun e) ((proj_eq e).trans h)
  map_fiber_add : ∀ x (u v : {e : E1.Total // E1.proj e = x}),
    toFun ((E1.fiberMod x).add u v).1 =
      ((E2.fiberMod x).add ⟨toFun u.1, (proj_eq u.1).trans u.2⟩
                           ⟨toFun v.1, (proj_eq v.1).trans v.2⟩).1
  map_fiber_smul : ∀ x (r : R) (u : {e : E1.Total // E1.proj e = x}),
    toFun ((E1.fiberMod x).smul r u).1 =
      ((E2.fiberMod x).smul r ⟨toFun u.1, (proj_eq u.1).trans u.2⟩).1

def opFibHomId {R : Type} {rR : CRing R} {Γ : Grpd} (E : LinOpFib rR Γ) : OpFibHom E E where
  toFun := fun e => e
  proj_eq := fun _ => rfl
  map_lift := fun _ _ _ => rfl
  map_fiber_add := fun _ _ _ => rfl
  map_fiber_smul := fun _ _ _ => rfl

def opFibHomComp {R : Type} {rR : CRing R} {Γ : Grpd} {E1 E2 E3 : LinOpFib rR Γ}
    (g : OpFibHom E2 E3) (f : OpFibHom E1 E2) : OpFibHom E1 E3 where
  toFun := fun e => g.toFun (f.toFun e)
  proj_eq := fun e => (g.proj_eq (f.toFun e)).trans (f.proj_eq e)
  map_lift := fun γ e h => by rw [f.map_lift, g.map_lift]
  map_fiber_add := fun x u v => by
    rw [f.map_fiber_add]
    exact g.map_fiber_add x ⟨f.toFun u.1, (f.proj_eq u.1).trans u.2⟩ ⟨f.toFun v.1, (f.proj_eq v.1).trans v.2⟩
  map_fiber_smul := fun x r u => by
    rw [f.map_fiber_smul]
    exact g.map_fiber_smul x r ⟨f.toFun u.1, (f.proj_eq u.1).trans u.2⟩

def fibCast {α : Type} {P : α → Type} {x y : α} (h : x = y) (v : P x) : P y :=
  h ▸ v

def grothendieck1 {R : Type} {rR : CRing R} {Γ : Grpd} (F : LinLocalSys rR Γ) :
    LinOpFib rR Γ where
  Total := Sigma F.fiber
  proj := Sigma.fst
  lift := fun {x y} γ e h => ⟨y, (F.pt γ).toFun (fibCast h e.2)⟩
  proj_lift := fun _ _ _ => rfl
  lift_id := fun x e h => by
    cases e with
    | mk x' v =>
      dsimp only at h
      subst h
      simp only [fibCast, F.pt_id]
  lift_comp := fun g f e h => by
    cases e with
    | mk x' v =>
      dsimp only at h
      subst h
      simp only [fibCast, F.pt_comp]
  fiberMod := fun x =>
    { zero := ⟨⟨x, (F.mod x).zero⟩, rfl⟩
      add := fun u v => ⟨⟨x, (F.mod x).add (fibCast u.2 u.1.2) (fibCast v.2 v.1.2)⟩, rfl⟩
      neg := fun u => ⟨⟨x, (F.mod x).neg (fibCast u.2 u.1.2)⟩, rfl⟩
      smul := fun r u => ⟨⟨x, (F.mod x).smul r (fibCast u.2 u.1.2)⟩, rfl⟩
      add_assoc := fun u v w => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).add_assoc _ _ _)))
      zero_add := fun u => by
        rcases u with ⟨⟨x', v⟩, h⟩
        dsimp only at h; subst h
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x').zero_add v)))
      add_zero := fun u => by
        rcases u with ⟨⟨x', v⟩, h⟩
        dsimp only at h; subst h
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x').add_zero v)))
      add_left_neg := fun u => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).add_left_neg _)))
      add_comm := fun u v => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).add_comm _ _)))
      smul_add := fun r u v => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).smul_add _ _ _)))
      add_smul := fun r s u => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).add_smul _ _ _)))
      mul_smul := fun r s u => Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x).mul_smul _ _ _)))
      one_smul := fun u => by
        rcases u with ⟨⟨x', v⟩, h⟩
        dsimp only at h; subst h
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((F.mod x').one_smul v))) }
  lift_add := fun γ u v => by
    simp only [fibCast, (F.pt γ).map_add]
  lift_smul := fun γ r u => by
    simp only [fibCast, (F.pt γ).map_smul]

def grothendieck1Hom {R : Type} {rR : CRing R} {Γ : Grpd} {F G : LinLocalSys rR Γ}
    (α : LocalSysHom F G) : OpFibHom (grothendieck1 F) (grothendieck1 G) where
  toFun := fun e => ⟨e.1, (α.comp e.1).toFun e.2⟩
  proj_eq := fun _ => rfl
  map_lift := fun γ e h => by
    cases e with
    | mk x' v =>
      dsimp only [grothendieck1] at h ⊢
      subst h
      exact Sigma.ext rfl (heq_of_eq (α.natural γ v))
  map_fiber_add := fun x u v => by
    rcases u with ⟨⟨x1, u1⟩, h1⟩
    rcases v with ⟨⟨x2, v1⟩, h2⟩
    dsimp only [grothendieck1] at h1 h2 ⊢
    subst h1; subst h2
    exact Sigma.ext rfl (heq_of_eq ((α.comp _).map_add u1 v1))
  map_fiber_smul := fun x r u => by
    rcases u with ⟨⟨x1, u1⟩, h1⟩
    dsimp only [grothendieck1] at h1 ⊢
    subst h1
    exact Sigma.ext rfl (heq_of_eq ((α.comp _).map_smul r u1))

def straighten1 {R : Type} {rR : CRing R} {Γ : Grpd} (E : LinOpFib rR Γ) :
    LinLocalSys rR Γ where
  fiber := fun x => {e : E.Total // E.proj e = x}
  mod := E.fiberMod
  pt := fun γ =>
    { toFun := fun u => ⟨E.lift γ u.1 u.2, E.proj_lift γ u.1 u.2⟩
      map_add := fun u v => Subtype.ext (E.lift_add γ u v)
      map_smul := fun r u => Subtype.ext (E.lift_smul γ r u) }
  pt_id := fun x u => Subtype.ext (E.lift_id x u.1 u.2)
  pt_comp := fun g f u => Subtype.ext (E.lift_comp g f u.1 u.2)

def straighten1Hom {R : Type} {rR : CRing R} {Γ : Grpd} {E1 E2 : LinOpFib rR Γ}
    (φ : OpFibHom E1 E2) : LocalSysHom (straighten1 E1) (straighten1 E2) where
  comp := fun x =>
    { toFun := fun u => ⟨φ.toFun u.1, (φ.proj_eq u.1).trans u.2⟩
      map_add := fun u v => Subtype.ext (φ.map_fiber_add x u v)
      map_smul := fun r u => Subtype.ext (φ.map_fiber_smul x r u) }
  natural := fun γ u => Subtype.ext (φ.map_lift γ u.1 u.2)

def unit1 {R : Type} {rR : CRing R} {Γ : Grpd} (F : LinLocalSys rR Γ) :
    LocalSysHom F (straighten1 (grothendieck1 F)) where
  comp := fun x =>
    { toFun := fun v => ⟨⟨x, v⟩, rfl⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  natural := fun _ _ => rfl

def unit1Inv {R : Type} {rR : CRing R} {Γ : Grpd} (F : LinLocalSys rR Γ) :
    LocalSysHom (straighten1 (grothendieck1 F)) F where
  comp := fun x =>
    { toFun := fun u => fibCast u.2 u.1.2
      map_add := fun u v => by
        rcases u with ⟨⟨x1, u1⟩, h1⟩
        rcases v with ⟨⟨x2, v1⟩, h2⟩
        dsimp only [straighten1, grothendieck1] at h1 h2 ⊢
        subst h1; subst h2; rfl
      map_smul := fun r u => by
        rcases u with ⟨⟨x1, u1⟩, h1⟩
        dsimp only [straighten1, grothendieck1] at h1 ⊢
        subst h1; rfl }
  natural := fun γ u => by
    rcases u with ⟨⟨x1, u1⟩, h1⟩
    dsimp only [straighten1, grothendieck1] at h1 ⊢
    subst h1; rfl

def counit1 {R : Type} {rR : CRing R} {Γ : Grpd} (E : LinOpFib rR Γ) :
    OpFibHom (grothendieck1 (straighten1 E)) E where
  toFun := fun u => u.2.1
  proj_eq := fun u => u.2.2
  map_lift := fun γ u h => by
    rcases u with ⟨x1, ⟨e, he⟩⟩
    dsimp only [grothendieck1, straighten1] at h ⊢
    subst h
    rfl
  map_fiber_add := fun x u v => by
    rcases u with ⟨⟨x1, u1⟩, h1⟩
    rcases v with ⟨⟨x2, v1⟩, h2⟩
    dsimp only [grothendieck1, straighten1] at h1 h2 ⊢
    subst h1; subst h2; rfl
  map_fiber_smul := fun x r u => by
    rcases u with ⟨⟨x1, u1⟩, h1⟩
    dsimp only [grothendieck1, straighten1] at h1 ⊢
    subst h1; rfl

def counit1Inv {R : Type} {rR : CRing R} {Γ : Grpd} (E : LinOpFib rR Γ) :
    OpFibHom E (grothendieck1 (straighten1 E)) where
  toFun := fun e => ⟨E.proj e, ⟨e, rfl⟩⟩
  proj_eq := fun _ => rfl
  map_lift := fun {x y} γ e h => by
    have hkey : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        (⟨E.proj a, ⟨a, rfl⟩⟩ : Sigma (fun w => {t : E.Total // E.proj t = w})) = ⟨z, ⟨a, ha⟩⟩ :=
      fun _ _ ha => by cases ha; rfl
    have hcast : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        fibCast (P := fun w => {t : E.Total // E.proj t = w}) ha ⟨a, rfl⟩ = ⟨a, ha⟩ :=
      fun _ _ ha => by cases ha; rfl
    dsimp only [grothendieck1, straighten1]
    rw [hcast e x h]
    exact hkey (E.lift γ e h) y (E.proj_lift γ e h)
  map_fiber_add := fun x u v => by
    have hkey : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        (⟨E.proj a, ⟨a, rfl⟩⟩ : Sigma (fun w => {t : E.Total // E.proj t = w})) = ⟨z, ⟨a, ha⟩⟩ :=
      fun _ _ ha => by cases ha; rfl
    have hcast : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        fibCast (P := fun w => {t : E.Total // E.proj t = w}) ha ⟨a, rfl⟩ = ⟨a, ha⟩ :=
      fun _ _ ha => by cases ha; rfl
    rcases u with ⟨e1, h1⟩
    rcases v with ⟨e2, h2⟩
    dsimp only [grothendieck1, straighten1]
    rw [hcast e1 x h1, hcast e2 x h2]
    exact hkey ((E.fiberMod x).add ⟨e1, h1⟩ ⟨e2, h2⟩).1 x ((E.fiberMod x).add ⟨e1, h1⟩ ⟨e2, h2⟩).2
  map_fiber_smul := fun x r u => by
    have hkey : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        (⟨E.proj a, ⟨a, rfl⟩⟩ : Sigma (fun w => {t : E.Total // E.proj t = w})) = ⟨z, ⟨a, ha⟩⟩ :=
      fun _ _ ha => by cases ha; rfl
    have hcast : ∀ (a : E.Total) (z : Γ.Obj) (ha : E.proj a = z),
        fibCast (P := fun w => {t : E.Total // E.proj t = w}) ha ⟨a, rfl⟩ = ⟨a, ha⟩ :=
      fun _ _ ha => by cases ha; rfl
    rcases u with ⟨e1, h1⟩
    dsimp only [grothendieck1, straighten1]
    rw [hcast e1 x h1]
    exact hkey ((E.fiberMod x).smul r ⟨e1, h1⟩).1 x ((E.fiberMod x).smul r ⟨e1, h1⟩).2

structure DGAlg {R : Type} (rR : CRing R) (A : Type) where
  mod : RMod rR A
  one : A
  mul : A → A → A
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (mod.add b c) = mod.add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (mod.add a b) c = mod.add (mul a c) (mul b c)
  smul_mul : ∀ r a b, mul (mod.smul r a) b = mod.smul r (mul a b)
  mul_smul : ∀ r a b, mul a (mod.smul r b) = mod.smul r (mul a b)
  parity : A → A
  parity_add : ∀ a b, parity (mod.add a b) = mod.add (parity a) (parity b)
  parity_smul : ∀ r a, parity (mod.smul r a) = mod.smul r (parity a)
  parity_one : parity one = one
  parity_mul : ∀ a b, parity (mul a b) = mul (parity a) (parity b)
  parity_invol : ∀ a, parity (parity a) = a
  d : A → A
  d_add : ∀ a b, d (mod.add a b) = mod.add (d a) (d b)
  d_smul : ∀ r a, d (mod.smul r a) = mod.smul r (d a)
  d_sq : ∀ a, d (d a) = mod.zero
  d_parity : ∀ a, parity (d a) = mod.neg (d (parity a))
  d_mul : ∀ a b, d (mul a b) = mod.add (mul (d a) b) (mul (parity a) (d b))

structure DGMod {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (M : Type) where
  mod : RMod rR M
  act : A → M → M
  act_one : ∀ m, act dA.one m = m
  act_mul : ∀ a b m, act (dA.mul a b) m = act a (act b m)
  act_add_left : ∀ a b m, act (dA.mod.add a b) m = mod.add (act a m) (act b m)
  act_add_right : ∀ a m n, act a (mod.add m n) = mod.add (act a m) (act a n)
  act_smul_left : ∀ r a m, act (dA.mod.smul r a) m = mod.smul r (act a m)
  act_smul_right : ∀ r a m, act a (mod.smul r m) = mod.smul r (act a m)
  parity : M → M
  parity_add : ∀ m n, parity (mod.add m n) = mod.add (parity m) (parity n)
  parity_smul : ∀ r m, parity (mod.smul r m) = mod.smul r (parity m)
  parity_invol : ∀ m, parity (parity m) = m
  parity_act : ∀ a m, parity (act a m) = act (dA.parity a) (parity m)
  diff : M → M
  diff_add : ∀ m n, diff (mod.add m n) = mod.add (diff m) (diff n)
  diff_smul : ∀ r m, diff (mod.smul r m) = mod.smul r (diff m)
  diff_parity : ∀ m, parity (diff m) = mod.neg (diff (parity m))
  diff_act : ∀ a m, diff (act a m) = mod.add (act (dA.d a) m) (act (dA.parity a) (diff m))
  diff_sq : ∀ m, diff (diff m) = mod.zero

structure DGModHom {R A M N : Type} {rR : CRing R} {dA : DGAlg rR A}
    (dM : DGMod dA M) (dN : DGMod dA N) where
  toFun : M → N
  map_add : ∀ m1 m2, toFun (dM.mod.add m1 m2) = dN.mod.add (toFun m1) (toFun m2)
  map_smul : ∀ r m, toFun (dM.mod.smul r m) = dN.mod.smul r (toFun m)
  map_act : ∀ a m, toFun (dM.act a m) = dN.act a (toFun m)
  map_parity : ∀ m, toFun (dM.parity m) = dN.parity (toFun m)
  map_diff : ∀ m, toFun (dM.diff m) = dN.diff (toFun m)

def finSum {R M : Type} {rR : CRing R} (mM : RMod rR M) : ∀ {n : Nat}, (Fin n → M) → M
  | 0, _ => mM.zero
  | _ + 1, f => mM.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum mM (fun i => f i.succ))

def signBool {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool) (x : M) : M :=
  if b then mM.neg x else x

def freeVecMod {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (n : Nat) : RMod rR (Fin n → A) where
  zero := fun _ => dA.mod.zero
  add := fun u v i => dA.mod.add (u i) (v i)
  neg := fun u i => dA.mod.neg (u i)
  smul := fun r u i => dA.mod.smul r (u i)
  add_assoc := fun u v w => funext fun i => dA.mod.add_assoc (u i) (v i) (w i)
  zero_add := fun u => funext fun i => dA.mod.zero_add (u i)
  add_zero := fun u => funext fun i => dA.mod.add_zero (u i)
  add_left_neg := fun u => funext fun i => dA.mod.add_left_neg (u i)
  add_comm := fun u v => funext fun i => dA.mod.add_comm (u i) (v i)
  smul_add := fun r u v => funext fun i => dA.mod.smul_add r (u i) (v i)
  add_smul := fun r s u => funext fun i => dA.mod.add_smul r s (u i)
  mul_smul := fun r s u => funext fun i => dA.mod.mul_smul r s (u i)
  one_smul := fun u => funext fun i => dA.mod.one_smul (u i)

def freeParity {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (σ : Fin n → Bool) (v : Fin n → A) : Fin n → A :=
  fun i => signBool dA.mod (σ i) (dA.parity (v i))

structure SuperConn {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (n : Nat) (σ : Fin n → Bool) where
  entry : Fin n → Fin n → A
  odd_entry : ∀ i j, dA.parity (entry i j) = signBool dA.mod (!(xor (σ i) (σ j))) (entry i j)

def nabla {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (v : Fin n → A) : Fin n → A :=
  fun i => dA.mod.add (dA.d (v i)) (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j)))

def mcCurv {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (i j : Fin n) : A :=
  dA.mod.add (dA.d (Ω.entry i j)) (finSum dA.mod (fun k => dA.mul (dA.parity (Ω.entry k j)) (Ω.entry i k)))

def IsFlat {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) : Prop :=
  ∀ i j, mcCurv dA Ω i j = dA.mod.zero

structure DGAlgHom {R A B : Type} {rR : CRing R} (dA : DGAlg rR A) (dB : DGAlg rR B) where
  toFun : A → B
  map_add : ∀ a b, toFun (dA.mod.add a b) = dB.mod.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (dA.mod.smul r a) = dB.mod.smul r (toFun a)
  map_one : toFun dA.one = dB.one
  map_mul : ∀ a b, toFun (dA.mul a b) = dB.mul (toFun a) (toFun b)
  map_parity : ∀ a, toFun (dA.parity a) = dB.parity (toFun a)
  map_d : ∀ a, toFun (dA.d a) = dB.d (toFun a)

def pushConn {R A B : Type} {rR : CRing R} {dA : DGAlg rR A} {dB : DGAlg rR B}
    (φ : DGAlgHom dA dB) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) : SuperConn dB n σ where
  entry := fun i j => φ.toFun (Ω.entry i j)
  odd_entry := fun i j => by
    rw [← φ.map_parity, Ω.odd_entry]
    cases (!(xor (σ i) (σ j))) with
    | false => rfl
    | true =>
      dsimp only [signBool]
      have h0 : φ.toFun dA.mod.zero = dB.mod.zero := by
        have h := φ.map_add dA.mod.zero dA.mod.zero
        rw [dA.mod.zero_add] at h
        calc φ.toFun dA.mod.zero
            = dB.mod.add dB.mod.zero (φ.toFun dA.mod.zero) := (dB.mod.zero_add _).symm
          _ = dB.mod.add (dB.mod.add (dB.mod.neg (φ.toFun dA.mod.zero)) (φ.toFun dA.mod.zero))
                (φ.toFun dA.mod.zero) := by rw [dB.mod.add_left_neg]
          _ = dB.mod.add (dB.mod.neg (φ.toFun dA.mod.zero))
                (dB.mod.add (φ.toFun dA.mod.zero) (φ.toFun dA.mod.zero)) := dB.mod.add_assoc _ _ _
          _ = dB.mod.add (dB.mod.neg (φ.toFun dA.mod.zero)) (φ.toFun dA.mod.zero) := by rw [← h]
          _ = dB.mod.zero := dB.mod.add_left_neg _
      have h1 := φ.map_add (dA.mod.neg (Ω.entry i j)) (Ω.entry i j)
      rw [dA.mod.add_left_neg, h0] at h1
      calc φ.toFun (dA.mod.neg (Ω.entry i j))
          = dB.mod.add (φ.toFun (dA.mod.neg (Ω.entry i j))) dB.mod.zero := (dB.mod.add_zero _).symm
        _ = dB.mod.add (φ.toFun (dA.mod.neg (Ω.entry i j)))
              (dB.mod.add (φ.toFun (Ω.entry i j)) (dB.mod.neg (φ.toFun (Ω.entry i j)))) := by
              rw [dB.mod.add_comm (φ.toFun (Ω.entry i j)), dB.mod.add_left_neg]
        _ = dB.mod.add (dB.mod.add (φ.toFun (dA.mod.neg (Ω.entry i j))) (φ.toFun (Ω.entry i j)))
              (dB.mod.neg (φ.toFun (Ω.entry i j))) := (dB.mod.add_assoc _ _ _).symm
        _ = dB.mod.add dB.mod.zero (dB.mod.neg (φ.toFun (Ω.entry i j))) := by rw [← h1]
        _ = dB.mod.neg (φ.toFun (Ω.entry i j)) := dB.mod.zero_add _

def vecMatMul {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (v : Fin n → A) (g : Fin n → Fin n → A) : Fin n → A :=
  fun i => finSum dA.mod (fun j => dA.mul (v j) (g j i))

def kronDelta {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} (i j : Fin n) : A :=
  if i.val = j.val then dA.one else dA.mod.zero

structure GaugeMat {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (n : Nat) (σ : Fin n → Bool) where
  mat : Fin n → Fin n → A
  invMat : Fin n → Fin n → A
  even_mat : ∀ i j, dA.parity (mat i j) = signBool dA.mod (xor (σ i) (σ j)) (mat i j)
  even_inv : ∀ i j, dA.parity (invMat i j) = signBool dA.mod (xor (σ i) (σ j)) (invMat i j)
  mul_inv : ∀ i j, finSum dA.mod (fun k => dA.mul (mat i k) (invMat k j)) = kronDelta dA i j
  inv_mul : ∀ i j, finSum dA.mod (fun k => dA.mul (invMat i k) (mat k j)) = kronDelta dA i j

def IsGaugeEquiv {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (g : GaugeMat dA n σ) (Ω1 Ω2 : SuperConn dA n σ) : Prop :=
  ∀ j i,
    dA.mod.add (dA.d (g.mat j i))
      (finSum dA.mod (fun k => dA.mul (dA.parity (g.mat j k)) (Ω2.entry i k))) =
    finSum dA.mod (fun k => dA.mul (Ω1.entry k j) (g.mat k i))

def bzGrpd : Grpd where
  Obj := Unit
  Hom := fun _ _ => Int
  id := fun _ => 0
  comp := fun g f => g + f
  inv := fun f => -f
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  comp_assoc := fun h g f => (Int.add_assoc h g f).symm
  inv_comp := Int.add_left_neg
  comp_inv := Int.add_right_neg

def int2Mod : RMod intCRing (Int × Int) where
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun r u => (r * u.1, r * u.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_left_neg := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  smul_add := fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  add_smul := fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)
  mul_smul := fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  one_smul := fun _ => Prod.ext (Int.one_mul _) (Int.one_mul _)

def unipotentLocalSys : LinLocalSys intCRing bzGrpd where
  fiber := fun _ => Int × Int
  mod := fun _ => int2Mod
  pt := fun (k : Int) =>
    { toFun := fun u => (u.1 + k * u.2, u.2)
      map_add := fun u v => Prod.ext (by
        dsimp only [int2Mod]
        rw [Int.mul_add, Int.add_assoc, ← Int.add_assoc v.1, Int.add_comm v.1 (k * u.2),
            Int.add_assoc, ← Int.add_assoc]) rfl
      map_smul := fun r u => Prod.ext (by
        dsimp only [int2Mod]
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm k r, Int.mul_assoc]) rfl }
  pt_id := fun _ u => Prod.ext (by
    change u.1 + (0 : Int) * u.2 = u.1
    rw [Int.zero_mul, Int.add_zero]) rfl
  pt_comp := fun (g f : Int) u => Prod.ext (by
    change u.1 + (g + f) * u.2 = (u.1 + f * u.2) + g * u.2
    rw [Int.add_mul, Int.add_assoc, Int.add_comm (g * u.2) (f * u.2)]) rfl

def s2DGAlg : DGAlg intCRing (Int × Int) where
  mod := int2Mod
  one := (1, 0)
  mul := fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)
  mul_assoc := fun u v w => Prod.ext (Int.mul_assoc _ _ _) (by
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc])
  one_mul := fun u => Prod.ext (Int.one_mul _) (by simp)
  mul_one := fun u => Prod.ext (Int.mul_one _) (by simp)
  left_distrib := fun u v w => Prod.ext (Int.mul_add _ _ _) (by
    dsimp only [int2Mod]
    rw [Int.mul_add, Int.mul_add, Int.add_assoc, ← Int.add_assoc (u.1 * w.2),
        Int.add_comm (u.1 * w.2) (u.2 * v.1), Int.add_assoc, ← Int.add_assoc])
  right_distrib := fun u v w => Prod.ext (Int.add_mul _ _ _) (by
    dsimp only [int2Mod]
    rw [Int.add_mul, Int.add_mul, Int.add_assoc, ← Int.add_assoc (v.1 * w.2),
        Int.add_comm (v.1 * w.2) (u.2 * w.1), Int.add_assoc, ← Int.add_assoc])
  smul_mul := fun r u v => Prod.ext (Int.mul_assoc _ _ _) (by
    dsimp only [int2Mod]
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc])
  mul_smul := fun r u v => Prod.ext (by
    dsimp only [int2Mod]
    rw [← Int.mul_assoc, Int.mul_comm u.1 r, Int.mul_assoc]) (by
    dsimp only [int2Mod]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u.1 r, Int.mul_assoc,
        ← Int.mul_assoc u.2 r, Int.mul_comm u.2 r, Int.mul_assoc])
  parity := fun u => u
  parity_add := fun _ _ => rfl
  parity_smul := fun _ _ => rfl
  parity_one := rfl
  parity_mul := fun _ _ => rfl
  parity_invol := fun _ => rfl
  d := fun _ => (0, 0)
  d_add := fun _ _ => rfl
  d_smul := fun _ _ => Prod.ext (Int.mul_zero _).symm (Int.mul_zero _).symm
  d_sq := fun _ => rfl
  d_parity := fun _ => rfl
  d_mul := fun _ _ => Prod.ext (by simp [int2Mod]) (by simp [int2Mod])

def s2Sigma : Fin 2 → Bool := fun i => i.val == 1

def s2HigherConn : SuperConn s2DGAlg 2 s2Sigma where
  entry := fun i j => if i.val = 0 ∧ j.val = 1 then (0, 1) else (0, 0)
  odd_entry := fun i j => by
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ jv' =>
        cases jv' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
    | succ iv' =>
      cases iv' with
      | zero =>
        cases jv with
        | zero => rfl
        | succ jv' =>
          cases jv' with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))

def s2ZeroConn : SuperConn s2DGAlg 2 s2Sigma where
  entry := fun _ _ => (0, 0)
  odd_entry := fun i j => by
    cases (!(xor (s2Sigma i) (s2Sigma j))) <;> rfl

theorem main :

    (∀ {R : Type} (rR : CRing R) (Γ : Grpd),
      (∀ (F : LinLocalSys rR Γ) (x : Γ.Obj) (v : F.fiber x),
        ((localSysHomComp (unit1Inv F) (unit1 F)).comp x).toFun v = v) ∧
      (∀ (F : LinLocalSys rR Γ) (x : Γ.Obj) (u : (straighten1 (grothendieck1 F)).fiber x),
        ((localSysHomComp (unit1 F) (unit1Inv F)).comp x).toFun u = u) ∧
      (∀ (E : LinOpFib rR Γ) (e : E.Total),
        (opFibHomComp (counit1 E) (counit1Inv E)).toFun e = e) ∧
      (∀ (E : LinOpFib rR Γ) (u : (grothendieck1 (straighten1 E)).Total),
        (opFibHomComp (counit1Inv E) (counit1 E)).toFun u = u) ∧
      (∀ (F G : LinLocalSys rR Γ) (α : LocalSysHom F G) (x : Γ.Obj) (v : F.fiber x),
        ((localSysHomComp (straighten1Hom (grothendieck1Hom α)) (unit1 F)).comp x).toFun v =
          ((localSysHomComp (unit1 G) α).comp x).toFun v) ∧
      (∀ (E1 E2 : LinOpFib rR Γ) (φ : OpFibHom E1 E2) (u : (grothendieck1 (straighten1 E1)).Total),
        (opFibHomComp φ (counit1 E1)).toFun u =
          (opFibHomComp (counit1 E2) (grothendieck1Hom (straighten1Hom φ))).toFun u) ∧
      (∀ (F : LinLocalSys rR Γ) (e : (grothendieck1 F).Total),
        (grothendieck1Hom (localSysHomId F)).toFun e = (opFibHomId (grothendieck1 F)).toFun e) ∧
      (∀ (F G H : LinLocalSys rR Γ) (β : LocalSysHom G H) (α : LocalSysHom F G)
        (e : (grothendieck1 F).Total),
        (grothendieck1Hom (localSysHomComp β α)).toFun e =
          (opFibHomComp (grothendieck1Hom β) (grothendieck1Hom α)).toFun e)) ∧

    (∀ {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (n : Nat) (σ : Fin n → Bool)
      (Ω : SuperConn dA n σ),
      (∀ a v, nabla dA Ω (fun i => dA.mul a (v i)) =
        (freeVecMod dA n).add (fun i => dA.mul (dA.d a) (v i))
          (fun i => dA.mul (dA.parity a) (nabla dA Ω v i))) ∧
      (∀ v, freeParity dA σ (nabla dA Ω v) = (freeVecMod dA n).neg (nabla dA Ω (freeParity dA σ v))) ∧
      ((∀ v, nabla dA Ω (nabla dA Ω v) = (freeVecMod dA n).zero) ↔ IsFlat dA Ω) ∧
      (IsFlat dA Ω →
        ∃ dM : DGMod dA (Fin n → A),
          dM.mod = freeVecMod dA n ∧
          (∀ a v i, dM.act a v i = dA.mul a (v i)) ∧
          dM.parity = freeParity dA σ ∧
          dM.diff = nabla dA Ω)) ∧

    (∀ {R A B : Type} {rR : CRing R} {dA : DGAlg rR A} {dB : DGAlg rR B}
      (φ : DGAlgHom dA dB) (n : Nat) (σ : Fin n → Bool) (Ω : SuperConn dA n σ),
      (∀ i j, mcCurv dB (pushConn φ Ω) i j = φ.toFun (mcCurv dA Ω i j)) ∧
      (IsFlat dA Ω → IsFlat dB (pushConn φ Ω)) ∧
      (∀ v i, nabla dB (pushConn φ Ω) (fun j => φ.toFun (v j)) i = φ.toFun (nabla dA Ω v i))) ∧
    (∀ {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (n : Nat) (σ : Fin n → Bool)
      (g : GaugeMat dA n σ) (Ω1 Ω2 : SuperConn dA n σ)
      (dM1 dM2 : DGMod dA (Fin n → A)),
      dM1.mod = freeVecMod dA n → (∀ a v i, dM1.act a v i = dA.mul a (v i)) →
      dM1.parity = freeParity dA σ → dM1.diff = nabla dA Ω1 →
      dM2.mod = freeVecMod dA n → (∀ a v i, dM2.act a v i = dA.mul a (v i)) →
      dM2.parity = freeParity dA σ → dM2.diff = nabla dA Ω2 →
      IsGaugeEquiv dA g Ω1 Ω2 →
      ∃ (Φ : DGModHom dM1 dM2) (Ψ : DGModHom dM2 dM1),
        (∀ v, Φ.toFun v = vecMatMul dA v g.mat) ∧
        (∀ v, Ψ.toFun (Φ.toFun v) = v) ∧
        (∀ w, Φ.toFun (Ψ.toFun w) = w)) ∧

    ((grothendieck1 unipotentLocalSys).lift (y := ()) ((1 : Int) : bzGrpd.Hom () ()) ⟨(), (0, 1)⟩ rfl = ⟨(), (1, 1)⟩ ∧
      (⟨(), (1, 1)⟩ : (grothendieck1 unipotentLocalSys).Total) ≠ ⟨(), (0, 1)⟩ ∧
      (∀ (n : Nat) (Ω : SuperConn s2DGAlg n (fun _ => false)) (i j : Fin n),
        Ω.entry i j = (0, 0)) ∧
      IsFlat s2DGAlg s2ZeroConn ∧
      IsFlat s2DGAlg s2HigherConn ∧
      (∀ (dM0 dM1 : DGMod s2DGAlg (Fin 2 → Int × Int)),
        dM0.mod = freeVecMod s2DGAlg 2 → dM0.diff = nabla s2DGAlg s2ZeroConn →
        dM1.mod = freeVecMod s2DGAlg 2 → dM1.diff = nabla s2DGAlg s2HigherConn →
        ∀ (f : DGModHom dM0 dM1),
          ¬ ∃ v : Fin 2 → Int × Int, f.toFun v = (fun i => if i.val = 1 then (1, 0) else (0, 0)))) := by
  sorry

end OMA.S_mo_387233
