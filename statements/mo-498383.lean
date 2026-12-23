import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_498383

/-- A commutative unital ring. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A left module over a commutative unital ring `R`. -/
structure RMod (R : CRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_zero : ∀ r, smul r zero = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-module homomorphism from `M` to `N`. -/
structure ModHom {R : CRing} (M N : RMod R) where
  toFun : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Identity module homomorphism. -/
def ModHom.id {R : CRing} (M : RMod R) : ModHom M M where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Composition of module homomorphisms. -/
def ModHom.comp {R : CRing} {L M N : RMod R}
    (g : ModHom M N) (f : ModHom L M) : ModHom L N where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

/-- Zero module homomorphism. -/
def ModHom.zero {R : CRing} (M N : RMod R) : ModHom M N where
  toFun _ := N.zero
  map_zero := rfl
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (N.smul_zero r).symm

/-- Pointwise sum of module homomorphisms. -/
def ModHom.add {R : CRing} {M N : RMod R}
    (f g : ModHom M N) : ModHom M N where
  toFun x := N.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, N.zero_add]
  map_add x y := by
    rw [f.map_add, g.map_add]
    rw [N.add_assoc, ← N.add_assoc (f.toFun y), N.add_comm (f.toFun y) (g.toFun x),
      N.add_assoc (g.toFun x), ← N.add_assoc]
  map_smul r x := by rw [f.map_smul, g.map_smul, N.smul_add]

/-- Surjectivity of a module homomorphism. -/
def IsSurj {R : CRing} {M N : RMod R} (f : ModHom M N) : Prop :=
  ∀ y : N.carrier, ∃ x : M.carrier, f.toFun x = y

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def IsExactAt {R : CRing} {A B C : RMod R}
    (f : ModHom A B) (g : ModHom B C) : Prop :=
  (∀ a : A.carrier, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b : B.carrier, g.toFun b = C.zero → ∃ a : A.carrier, f.toFun a = b)

/-- Projectivity of an `R`-module via the lifting property against surjections. -/
def IsProjective {R : CRing} (P : RMod R) : Prop :=
  ∀ (M N : RMod R) (e : ModHom M N), IsSurj e →
    ∀ (f : ModHom P N), ∃ (g : ModHom P M), ∀ x, e.toFun (g.toFun x) = f.toFun x

/-- A projective resolution `... -> P_2 -> P_1 -> P_0 -> M -> 0` of an `R`-module `M`. -/
structure ProjRes {R : CRing} (M : RMod R) where
  obj : Nat → RMod R
  proj : ∀ n, IsProjective (obj n)
  aug : ModHom (obj 0) M
  aug_surj : IsSurj aug
  d : ∀ n, ModHom (obj (n + 1)) (obj n)
  exact_zero : IsExactAt (d 0) aug
  exact_succ : ∀ n, IsExactAt (d (n + 1)) (d n)

/-- An `n`-cocycle in `Hom_R(P_*, N)`, i.e., `f : P_n -> N` with `f ∘ d_n = 0`. -/
def Cocycle {R : CRing} {M : RMod R} (P : ProjRes M) (N : RMod R) (n : Nat) : Type :=
  { f : ModHom (P.obj n) N // ∀ x, f.toFun ((P.d n).toFun x) = N.zero }

/-- Two `n`-cocycles are cohomologous if their difference is a coboundary `h ∘ d_{n-1}`. -/
def Cohomologous {R : CRing} {M : RMod R} (P : ProjRes M) (N : RMod R) :
    (n : Nat) → Cocycle P N n → Cocycle P N n → Prop
  | 0, f, g => ∀ x, f.val.toFun x = g.val.toFun x
  | k + 1, f, g =>
      ∃ h : ModHom (P.obj k) N,
        ∀ x, f.val.toFun x = N.add (g.val.toFun x) (h.toFun ((P.d k).toFun x))

/-- The `n`-th Ext group `Ext^n_R(M, N)` computed from a projective resolution `P` of `M`. -/
def Ext {R : CRing} {M : RMod R} (P : ProjRes M) (N : RMod R) (n : Nat) : Type :=
  Quot (Cohomologous P N n)

/-- Post-composition on cocycles along a morphism `v : N -> N'`. -/
def Cocycle.mapRight {R : CRing} {M N N' : RMod R} (P : ProjRes M)
    (v : ModHom N N') (n : Nat) (f : Cocycle P N n) : Cocycle P N' n :=
  ⟨ModHom.comp v f.val, fun x => by
    change v.toFun (f.val.toFun ((P.d n).toFun x)) = N'.zero
    rw [f.property x, v.map_zero]⟩

/-- Covariant functoriality of `Ext^n_R(P, -)` in the second variable. -/
def Ext.mapRight {R : CRing} {M N N' : RMod R} (P : ProjRes M)
    (v : ModHom N N') : (n : Nat) → Ext P N n → Ext P N' n
  | 0 => Quot.lift (fun f => Quot.mk _ (Cocycle.mapRight P v 0 f)) fun f g h =>
      Quot.sound fun x => by
        change v.toFun (f.val.toFun x) = v.toFun (g.val.toFun x)
        rw [h x]
  | k + 1 => Quot.lift (fun f => Quot.mk _ (Cocycle.mapRight P v (k + 1) f)) fun f g ⟨s, hs⟩ =>
      Quot.sound ⟨ModHom.comp v s, fun x => by
        change v.toFun (f.val.toFun x) =
          N'.add (v.toFun (g.val.toFun x)) (v.toFun (s.toFun ((P.d k).toFun x)))
        rw [hs x, v.map_add]⟩

/-- An additive functor between module categories `Mod_R -> Mod_S`. -/
structure AddFunctor (R S : CRing) where
  obj : RMod R → RMod S
  map : ∀ {M N : RMod R}, ModHom M N → ModHom (obj M) (obj N)
  map_id : ∀ {M : RMod R} (x : (obj M).carrier),
    (map (ModHom.id M)).toFun x = x
  map_comp : ∀ {L M N : RMod R} (f : ModHom L M) (g : ModHom M N)
    (x : (obj L).carrier),
    (map (ModHom.comp g f)).toFun x = (map g).toFun ((map f).toFun x)
  map_zero : ∀ {M N : RMod R} (x : (obj M).carrier),
    (map (ModHom.zero M N)).toFun x = (obj N).zero
  map_add : ∀ {M N : RMod R} (f g : ModHom M N) (x : (obj M).carrier),
    (map (ModHom.add f g)).toFun x =
      (obj N).add ((map f).toFun x) ((map g).toFun x)

/-- An additive adjunction `F ⊣ G` between module categories `Mod_R` and `Mod_S`. -/
structure AddAdjunction {R S : CRing}
    (F : AddFunctor R S) (G : AddFunctor S R) where
  homEquiv : ∀ (d : RMod R) (c : RMod S),
    ModHom (F.obj d) c ≃ ModHom d (G.obj c)
  homEquiv_zero : ∀ (d : RMod R) (c : RMod S) (x : d.carrier),
    (homEquiv d c (ModHom.zero (F.obj d) c)).toFun x = (G.obj c).zero
  homEquiv_add : ∀ (d : RMod R) (c : RMod S)
    (f g : ModHom (F.obj d) c) (x : d.carrier),
    (homEquiv d c (ModHom.add f g)).toFun x =
      (G.obj c).add ((homEquiv d c f).toFun x) ((homEquiv d c g).toFun x)
  natural_left : ∀ {d' d : RMod R} (c : RMod S)
    (u : ModHom d' d) (f : ModHom (F.obj d) c) (x : d'.carrier),
    (homEquiv d' c (ModHom.comp f (F.map u))).toFun x =
      (homEquiv d c f).toFun (u.toFun x)
  natural_right : ∀ (d : RMod R) {c c' : RMod S}
    (v : ModHom c c') (f : ModHom (F.obj d) c) (x : d.carrier),
    (homEquiv d c' (ModHom.comp v f)).toFun x =
      (G.map v).toFun ((homEquiv d c f).toFun x)

/-- A functor preserves exactness of composable pairs. -/
def PreservesExact {R S : CRing} (F : AddFunctor R S) : Prop :=
  ∀ {A B C : RMod R} (f : ModHom A B) (g : ModHom B C),
    IsExactAt f g → IsExactAt (F.map f) (F.map g)

/-- A functor preserves surjective module homomorphisms. -/
def PreservesSurj {R S : CRing} (F : AddFunctor R S) : Prop :=
  ∀ {M N : RMod R} (e : ModHom M N), IsSurj e → IsSurj (F.map e)

/--
Main theorem for `mo-498383` (Relationship between Ext functors and adjunctions):
1. Sufficient condition: If `F ⊣ G` is an additive adjunction between module categories
   such that `F` is exact (preserves exactness and surjections) and `G` is exact
   (preserves surjections, equivalently `F` preserves projectives), then for every
   `d` with projective resolution `P`, `F(P)` is a projective resolution of `F(d)` and
   `Ext^i_S(F(P), c) ≃ Ext^i_R(P, G(c))` naturally in `c` for every `i : Nat`.
2. General failure: There exists an additive adjunction `F ⊣ G` between module categories
   (base change `- ⊗_Z Z/2Z` left adjoint to restriction of scalars `Mod_{Z/2Z} -> Mod_Z`)
   and modules `d, c` admitting projective resolutions such that for EVERY projective
   resolution `P_Fd` of `F(d)` and EVERY projective resolution `P_d` of `d`, there is NO
   bijection `Ext^1_S(P_Fd, c) ≃ Ext^1_R(P_d, G(c))`.
3. Non-trivial positive witness: There exists an additive adjunction `F ⊣ G` satisfying
   all hypotheses of (1) together with `d, c, P` where `Ext^1_R(P, G(c))` has two distinct
   elements.
-/
theorem main :
    (∀ {R S : CRing} (F : AddFunctor R S) (G : AddFunctor S R),
        AddAdjunction F G →
        PreservesExact F → PreservesSurj F → PreservesSurj G →
        ∀ (d : RMod R) (P : ProjRes d),
          ∃ (FP : ProjRes (F.obj d)),
            (∀ n, FP.obj n = F.obj (P.obj n)) ∧
            (∀ (i : Nat),
              ∃ (e : ∀ c : RMod S, Ext FP c i ≃ Ext P (G.obj c) i),
                ∀ {c c' : RMod S} (v : ModHom c c') (x : Ext FP c i),
                  e c' (Ext.mapRight FP v i x) =
                    Ext.mapRight P (G.map v) i (e c x))) ∧
    (∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
        Nonempty (AddAdjunction F G) ∧
        ∃ (d : RMod R) (c : RMod S),
          Nonempty (ProjRes (F.obj d)) ∧ Nonempty (ProjRes d) ∧
          ∀ (P_Fd : ProjRes (F.obj d)) (P_d : ProjRes d),
            (Ext P_Fd c 1 ≃ Ext P_d (G.obj c) 1) → False) ∧
    (∃ (R S : CRing) (F : AddFunctor R S) (G : AddFunctor S R),
        Nonempty (AddAdjunction F G) ∧
        PreservesExact F ∧ PreservesSurj F ∧ PreservesSurj G ∧
        ∃ (d : RMod R) (c : RMod S) (P : ProjRes d)
          (x y : Ext P (G.obj c) 1), x ≠ y) := by
  sorry

end OMA.S_mo_498383
