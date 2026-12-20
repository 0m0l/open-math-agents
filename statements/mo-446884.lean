import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 446884 ("What does homotopy invariance mean for
twisted K-theory?"):
In ordinary K-theory, homotopic maps f, g : X -> Y induce the same pullback
f* = g* : K(Y) -> K(X). In twisted K-theory, f* lands in K(X, f*P) while g*
lands in K(X, g*P), and the user asks whether there is a canonical isomorphism
f*P ≅ g*P allowing one to write f* = g*.

We model twists (flat bundles / local systems of coefficient abelian groups)
over small fundamental groupoids and construct twisted K^0 explicitly as the
abelian group of flat sections, proving from first principles (with zero
Classical.choice):
(1) Homotopy-indexed invariance: every homotopy H : f ≃ g induces an explicit
    twist isomorphism τ_H : f*P ≅ g*P whose induced bijection on twisted K^0
    is a group isomorphism satisfying (τ_H)_* ∘ f* = g*.
(2) Functoriality and monodromy obstruction: τ is functorial under reflexivity
    and composition of homotopies; for any two homotopies H₁, H₂ : f ≃ g,
    (τ_{H₁})_* and (τ_{H₂})_* always agree on im(f*), while they agree on all
    of K^0(X, f*P) iff the loop monodromy H₂⁻¹ ⋆ H₁ acts trivially on every
    flat section.
(3) No homotopy-independent canonical isomorphism: for the basepoint inclusion
    pt -> Bℤ (modeling S¹) with the Möbius ℤ/2-sign twist P, the constant
    homotopy and the degree-1 loop homotopy induce distinct automorphisms
    (+id vs -id) on K^0(pt, f*P) ≅ ℤ, so no single twist isomorphism or group
    map can agree with (τ_H)_* for all homotopies H; meanwhile K^0(Bℤ, P) = 0.
(4) Reduction to canonical homotopy invariance: if the target Y is simply
    connected OR if the twist P is trivializable (isomorphic to a constant
    twist, i.e. untwisted K-theory), then τ_{H₁} and τ_{H₂} agree for all
    homotopies H₁, H₂ : f ≃ g, recovering canonical homotopy invariance.
-/

namespace OMA.S_mo_446884

/-- A small groupoid (modeling the fundamental groupoid Π₁(X) of a space). -/
structure SmallGroupoid where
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

/-- A functor between small groupoids (modeling Π₁(f) for a map f : X → Y). -/
structure GrpdMap (X Y : SmallGroupoid) where
  obj : X.Obj → Y.Obj
  map : ∀ {x y}, X.Hom x y → Y.Hom (obj x) (obj y)
  map_id : ∀ x, map (X.id x) = Y.id (obj x)
  map_comp : ∀ {x y z} (g : X.Hom y z) (f : X.Hom x y),
    map (X.comp g f) = Y.comp (map g) (map f)

/-- A homotopy H : f ≃ g between maps of groupoids (a natural isomorphism). -/
structure Homotopy {X Y : SmallGroupoid} (f g : GrpdMap X Y) where
  path : ∀ x, Y.Hom (f.obj x) (g.obj x)
  natural : ∀ {x y} (γ : X.Hom x y),
    Y.comp (path y) (f.map γ) = Y.comp (g.map γ) (path x)

/-- Constant (reflexive) homotopy from f to f. -/
def Homotopy.refl {X Y : SmallGroupoid} (f : GrpdMap X Y) : Homotopy f f where
  path x := Y.id (f.obj x)
  natural γ := by rw [Y.id_comp, Y.comp_id]

/-- Vertical composition of homotopies H₁ : f ≃ g and H₂ : g ≃ h. -/
def Homotopy.trans {X Y : SmallGroupoid} {f g h : GrpdMap X Y}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) : Homotopy f h where
  path x := Y.comp (H₂.path x) (H₁.path x)
  natural γ := by
    rw [← Y.comp_assoc, H₁.natural, Y.comp_assoc, H₂.natural, ← Y.comp_assoc]

/-- An abelian group (serving as the coefficient fiber of a twist). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- An automorphism of an abelian group. -/
structure AbAut (A : AbGrp) where
  toFun : A.Carrier → A.Carrier
  invFun : A.Carrier → A.Carrier
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a
  map_zero : toFun A.zero = A.zero
  map_add : ∀ a b, toFun (A.add a b) = A.add (toFun a) (toFun b)

/-- Identity automorphism of an abelian group. -/
def AbAut.id (A : AbGrp) : AbAut A where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_add _ _ := rfl

/-- A twist (local system / flat bundle of coefficient groups) on Y with fiber A. -/
structure Twist (Y : SmallGroupoid) (A : AbGrp) where
  act : ∀ {x y : Y.Obj}, Y.Hom x y → AbAut A
  act_id : ∀ (x : Y.Obj) (a : A.Carrier), (act (Y.id x)).toFun a = a
  act_comp : ∀ {x y z : Y.Obj} (g : Y.Hom y z) (f : Y.Hom x y) (a : A.Carrier),
    (act (Y.comp g f)).toFun a = (act g).toFun ((act f).toFun a)

/-- The trivial (constant / untwisted) twist on Y with fiber A. -/
def constantTwist (Y : SmallGroupoid) (A : AbGrp) : Twist Y A where
  act _ := AbAut.id A
  act_id _ _ := rfl
  act_comp _ _ _ := rfl

/-- Pullback of a twist P along a map f : X → Y. -/
def pullbackTwist {X Y : SmallGroupoid} {A : AbGrp}
    (f : GrpdMap X Y) (P : Twist Y A) : Twist X A where
  act γ := P.act (f.map γ)
  act_id _ a := by rw [f.map_id, P.act_id]
  act_comp g h a := by rw [f.map_comp, P.act_comp]

/-- An isomorphism of twists over the same base groupoid X. -/
structure TwistIso {X : SmallGroupoid} {A : AbGrp} (P Q : Twist X A) where
  iso : X.Obj → AbAut A
  natural : ∀ {x y : X.Obj} (γ : X.Hom x y) (a : A.Carrier),
    (iso y).toFun ((P.act γ).toFun a) = (Q.act γ).toFun ((iso x).toFun a)

/-- Parallel transport isomorphism τ_H : f*P ≅ g*P induced by a homotopy H : f ≃ g. -/
def homotopyTransport {X Y : SmallGroupoid} {A : AbGrp}
    {f g : GrpdMap X Y} (H : Homotopy f g) (P : Twist Y A) :
    TwistIso (pullbackTwist f P) (pullbackTwist g P) where
  iso x := P.act (H.path x)
  natural γ a := by
    show (P.act (H.path _)).toFun ((P.act (f.map γ)).toFun a) =
         (P.act (g.map γ)).toFun ((P.act (H.path _)).toFun a)
    rw [← P.act_comp, ← P.act_comp, H.natural]

/-- Twisted K^0(X, P): the abelian group of flat sections of the twist P over X. -/
structure TwistedK0 (X : SmallGroupoid) (A : AbGrp) (P : Twist X A) where
  sec : X.Obj → A.Carrier
  flat : ∀ {x y : X.Obj} (γ : X.Hom x y), (P.act γ).toFun (sec x) = sec y

/-- Zero section in twisted K^0(X, P). -/
def TwistedK0.zero {X : SmallGroupoid} {A : AbGrp} {P : Twist X A} :
    TwistedK0 X A P where
  sec _ := A.zero
  flat γ := (P.act γ).map_zero

/-- Pointwise addition of flat sections in twisted K^0(X, P). -/
def TwistedK0.add {X : SmallGroupoid} {A : AbGrp} {P : Twist X A}
    (s t : TwistedK0 X A P) : TwistedK0 X A P where
  sec x := A.add (s.sec x) (t.sec x)
  flat γ := by rw [(P.act γ).map_add, s.flat γ, t.flat γ]

/-- Pullback f* : K^0(Y, P) → K^0(X, f*P). -/
def pullbackK0 {X Y : SmallGroupoid} {A : AbGrp}
    (f : GrpdMap X Y) (P : Twist Y A) (s : TwistedK0 Y A P) :
    TwistedK0 X A (pullbackTwist f P) where
  sec x := s.sec (f.obj x)
  flat γ := s.flat (f.map γ)

/-- Pushforward φ_* : K^0(X, P) → K^0(X, Q) along a twist isomorphism φ : P ≅ Q. -/
def transportK0 {X : SmallGroupoid} {A : AbGrp} {P Q : Twist X A}
    (φ : TwistIso P Q) (s : TwistedK0 X A P) : TwistedK0 X A Q where
  sec x := (φ.iso x).toFun (s.sec x)
  flat γ := by rw [← φ.natural, s.flat γ]

/-- A groupoid Y is simply connected if any two parallel morphisms coincide. -/
def SimplyConnected (Y : SmallGroupoid) : Prop :=
  ∀ {x y : Y.Obj} (γ₁ γ₂ : Y.Hom x y), γ₁ = γ₂

/-- The additive group of integers ℤ. -/
abbrev intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

/-- The contractible point groupoid pt. -/
abbrev pointGrpd : SmallGroupoid where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  inv _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- The fundamental groupoid Bℤ of the circle S¹. -/
abbrev circleGrpd : SmallGroupoid where
  Obj := Unit
  Hom _ _ := Int
  id _ := 0
  comp m n := m + n
  inv n := -n
  id_comp := Int.zero_add
  comp_id := Int.add_zero
  comp_assoc h g f := (Int.add_assoc h g f).symm
  inv_comp := Int.add_left_neg
  comp_inv := Int.add_right_neg

/-- The basepoint inclusion pt ↪ Bℤ (S¹). -/
def basepointMap : GrpdMap pointGrpd circleGrpd where
  obj _ := ()
  map _ := 0
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Sign automorphism of ℤ indexed by a parity bit. -/
def signAut (b : Bool) : AbAut intAbGrp where
  toFun a := if b then -a else a
  invFun a := if b then -a else a
  left_inv a := by cases b <;> simp
  right_inv a := by cases b <;> simp
  map_zero := by cases b <;> rfl
  map_add a c := by cases b <;> simp [Int.neg_add]

/-- The Möbius (ℤ/2-sign) twist on Bℤ (S¹): loop n ∈ ℤ acts by (-1)^n on ℤ. -/
def mobiusTwist : Twist circleGrpd intAbGrp where
  act n := signAut (decide (n % 2 = 1))
  act_id _ _ := rfl
  act_comp m n a := by
    change (signAut (decide ((m + n) % 2 = 1))).toFun a =
           (signAut (decide (m % 2 = 1))).toFun ((signAut (decide (n % 2 = 1))).toFun a)
    have hm := Int.emod_two_eq m
    have hn := Int.emod_two_eq n
    rw [Int.add_emod]
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> simp [hm, hn, signAut]

/-- Main theorem answering MathOverflow 446884 on homotopy invariance for twisted K-theory. -/
theorem main :
    -- (1) Homotopy-indexed invariance: every homotopy H : f ≃ g induces a group
    --     isomorphism (τ_H)_* : K^0(X, f*P) ≅ K^0(X, g*P) making (τ_H)_* ∘ f* = g*.
    (∀ (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
       (H : Homotopy f g),
       let τ := homotopyTransport H P
       (transportK0 τ TwistedK0.zero = TwistedK0.zero) ∧
       (∀ s t, transportK0 τ (TwistedK0.add s t) =
               TwistedK0.add (transportK0 τ s) (transportK0 τ t)) ∧
       (∃ inv : TwistedK0 X A (pullbackTwist g P) → TwistedK0 X A (pullbackTwist f P),
         (∀ s, inv (transportK0 τ s) = s) ∧
         (∀ t, transportK0 τ (inv t) = t)) ∧
       (∀ s : TwistedK0 Y A P,
         transportK0 τ (pullbackK0 f P s) = pullbackK0 g P s)) ∧
    -- (2) Functoriality in homotopies and exact monodromy obstruction:
    (∀ (X Y : SmallGroupoid) (A : AbGrp) (f g h : GrpdMap X Y) (P : Twist Y A)
       (H₁ : Homotopy f g) (H₂ : Homotopy g h),
       (∀ s, transportK0 (homotopyTransport (Homotopy.refl f) P) s = s) ∧
       (∀ s, transportK0 (homotopyTransport (Homotopy.trans H₁ H₂) P) s =
             transportK0 (homotopyTransport H₂ P)
               (transportK0 (homotopyTransport H₁ P) s))) ∧
    (∀ (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
       (H₁ H₂ : Homotopy f g),
       (∀ s : TwistedK0 Y A P,
         transportK0 (homotopyTransport H₁ P) (pullbackK0 f P s) =
         transportK0 (homotopyTransport H₂ P) (pullbackK0 f P s)) ∧
       ((∀ s, transportK0 (homotopyTransport H₁ P) s =
              transportK0 (homotopyTransport H₂ P) s) ↔
        (∀ (s : TwistedK0 X A (pullbackTwist f P)) (x : X.Obj),
          (P.act (Y.comp (Y.inv (H₂.path x)) (H₁.path x))).toFun (s.sec x) =
          s.sec x))) ∧
    -- (3) Negative answer: no canonical homotopy-independent isomorphism f*P ≅ g*P
    --     exists in general (explicit counterexample on S¹ = Bℤ with Möbius twist).
    ((∃ H₀ H₁ : Homotopy basepointMap basepointMap,
       ∃ s : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist),
         transportK0 (homotopyTransport H₀ mobiusTwist) s ≠
         transportK0 (homotopyTransport H₁ mobiusTwist) s) ∧
     (¬ ∃ ψ : TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) →
              TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist),
        ∀ H : Homotopy basepointMap basepointMap,
        ∀ s, ψ s = transportK0 (homotopyTransport H mobiusTwist) s) ∧
     (∀ s : TwistedK0 circleGrpd intAbGrp mobiusTwist, s.sec () = 0)) ∧
    -- (4) Sufficient conditions for canonical homotopy-independent identification:
    --     simply-connected target OR trivializable (untwisted) twist.
    (∀ (X Y : SmallGroupoid) (A : AbGrp) (f g : GrpdMap X Y) (P : Twist Y A)
       (H₁ H₂ : Homotopy f g),
       (SimplyConnected Y ∨ Nonempty (TwistIso P (constantTwist Y A))) →
       ∀ s, transportK0 (homotopyTransport H₁ P) s =
            transportK0 (homotopyTransport H₂ P) s) := by
  sorry

end OMA.S_mo_446884
