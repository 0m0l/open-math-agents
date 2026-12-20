import Mathlib.Init

/-!
# Gerbes in Cobordism Theory (mo-314295)

A first-principles formalization of abelian bundle gerbes, lifting gerbes for
central group extensions, gerbe holonomy cobordism invariants, and a concrete
non-trivial lifting gerbe on the 6-vertex triangulation of the real projective
plane RP^2.

The formalization is organized into four pillars:
1. Cech cochain complex, principal bundles, abelian bundle gerbes, Dixmier-Douady
   cohomology equivalence, and the trivialization torsor theorem.
2. Lifting gerbes of central extensions 0 -> A -> Ghat -> G -> 1, the non-abelian
   2-cocycle identity, the lifting obstruction equivalence, the torsor of lifts,
   and section independence.
3. Bordism complexes with discrete Stokes pairing, gauge invariance and cobordism
   invariance of flat gerbe holonomy, cobordism obstruction, anomaly inflow for
   non-flat B-fields, and bihomomorphism under disjoint union and tensor product.
4. Concrete non-trivial model: the Z/2 -> Z/4 -> Z/2 lifting gerbe of the
   tautological Z/2-bundle on the 6-vertex hemi-icosahedron triangulation of RP^2,
   proving non-triviality in H^2(RP^2; Z/2), non-liftability to Z/4, and
   non-vanishing gerbe holonomy detecting [RP^2] != 0 in bordism.
-/

namespace OMA.S_mo_314295

/-! ### Algebraic Foundations: Abelian Groups and Groups -/

structure AbGrp where
  Carrier : Type
  add : Carrier -> Carrier -> Carrier
  zero : Carrier
  neg : Carrier -> Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

def AbGrp.sub (A : AbGrp) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

structure Grp where
  Carrier : Type
  mul : Carrier -> Carrier -> Carrier
  one : Carrier
  inv : Carrier -> Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-! ### Pillar 1: Cech Cochain Complex, Bundles, and Abelian Gerbes -/

structure CechCover where
  Idx : Type
  ov2 : Idx -> Idx -> Prop
  ov3 : Idx -> Idx -> Idx -> Prop
  ov4 : Idx -> Idx -> Idx -> Idx -> Prop
  ov4_d0 : ∀ i j k l, ov4 i j k l -> ov3 j k l
  ov4_d1 : ∀ i j k l, ov4 i j k l -> ov3 i k l
  ov4_d2 : ∀ i j k l, ov4 i j k l -> ov3 i j l
  ov4_d3 : ∀ i j k l, ov4 i j k l -> ov3 i j k
  ov3_d0 : ∀ i j k, ov3 i j k -> ov2 j k
  ov3_d1 : ∀ i j k, ov3 i j k -> ov2 i k
  ov3_d2 : ∀ i j k, ov3 i j k -> ov2 i j

def cechDelta0 (A : AbGrp) {I : Type} (f : I -> A.Carrier) (i j : I) : A.Carrier :=
  A.sub (f j) (f i)

def cechDelta1 (A : AbGrp) {I : Type} (g : I -> I -> A.Carrier) (i j k : I) : A.Carrier :=
  A.add (A.sub (g j k) (g i k)) (g i j)

def cechDelta2 (A : AbGrp) {I : Type} (h : I -> I -> I -> A.Carrier) (i j k l : I) : A.Carrier :=
  A.sub (A.add (A.sub (h j k l) (h i k l)) (h i j l)) (h i j k)

structure CechBundle (A : AbGrp) (C : CechCover) where
  val : C.Idx -> C.Idx -> A.Carrier
  cocycle : ∀ i j k, C.ov3 i j k -> cechDelta1 A val i j k = A.zero

def BundleTrivial (A : AbGrp) (C : CechCover) (L : CechBundle A C) : Prop :=
  ∃ f : C.Idx -> A.Carrier, ∀ i j, C.ov2 i j -> cechDelta0 A f i j = L.val i j

structure CechGerbe (A : AbGrp) (C : CechCover) where
  val : C.Idx -> C.Idx -> C.Idx -> A.Carrier
  cocycle : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A val i j k l = A.zero

def GerbeTrivial (A : AbGrp) (C : CechCover) (G : CechGerbe A C) : Prop :=
  ∃ alpha : C.Idx -> C.Idx -> A.Carrier,
    ∀ i j k, C.ov3 i j k -> cechDelta1 A alpha i j k = G.val i j k

def GerbeEquiv (A : AbGrp) (C : CechCover) (G1 G2 : CechGerbe A C) : Prop :=
  ∃ alpha : C.Idx -> C.Idx -> A.Carrier,
    ∀ i j k, C.ov3 i j k -> cechDelta1 A alpha i j k = A.sub (G1.val i j k) (G2.val i j k)

def trivialGerbe (A : AbGrp) (C : CechCover) : CechGerbe A C where
  val := fun _ _ _ => A.zero
  cocycle := fun _ _ _ _ _ => by
    unfold cechDelta2 AbGrp.sub
    have hneg : A.neg A.zero = A.zero := by
      have h1 := A.add_left_neg A.zero
      rw [A.add_zero] at h1
      exact h1
    rw [hneg, A.add_zero, A.add_zero, A.add_zero]

def gerbeTensor (A : AbGrp) (C : CechCover) (G1 G2 : CechGerbe A C) : CechGerbe A C where
  val := fun i j k => A.add (G1.val i j k) (G2.val i j k)
  cocycle := fun i j k l hov => by
    have h1 := G1.cocycle i j k l hov
    have h2 := G2.cocycle i j k l hov
    unfold cechDelta2 AbGrp.sub at h1 h2 ⊢
    have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
      intro x y
      have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
            A.add_assoc x (A.neg y) y, A.add_left_neg, A.add_zero, A.add_left_neg]
      have hl : A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) =
                A.add A.zero (A.neg (A.add x y)) := by
        rw [← A.add_assoc, hsum]
      rw [A.add_comm (A.add x y) (A.neg (A.add x y)), A.add_left_neg, A.add_zero, A.zero_add] at hl
      exact hl.symm
    have hrearr :
        A.add (A.add (A.add (A.add (G1.val j k l) (G2.val j k l))
          (A.neg (A.add (G1.val i k l) (G2.val i k l))))
          (A.add (G1.val i j l) (G2.val i j l)))
          (A.neg (A.add (G1.val i j k) (G2.val i j k))) =
        A.add
          (A.add (A.add (A.add (G1.val j k l) (A.neg (G1.val i k l))) (G1.val i j l))
            (A.neg (G1.val i j k)))
          (A.add (A.add (A.add (G2.val j k l) (A.neg (G2.val i k l))) (G2.val i j l))
            (A.neg (G2.val i j k))) := by
      rw [hneg_add, hneg_add]
      have swap4 : ∀ a b c d : A.Carrier,
          A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
        intro a b c d
        rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
      rw [swap4 (G1.val j k l) (G2.val j k l) (A.neg (G1.val i k l)) (A.neg (G2.val i k l))]
      rw [swap4 _ _ (G1.val i j l) (G2.val i j l)]
      rw [swap4 _ _ (A.neg (G1.val i j k)) (A.neg (G2.val i j k))]
    rw [hrearr, h1, h2, A.add_zero]

def gerbeDual (A : AbGrp) (C : CechCover) (G : CechGerbe A C) : CechGerbe A C where
  val := fun i j k => A.neg (G.val i j k)
  cocycle := fun i j k l hov => by
    have h := G.cocycle i j k l hov
    unfold cechDelta2 AbGrp.sub at h ⊢
    have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
      intro x y
      have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
            A.add_assoc x (A.neg y) y, A.add_left_neg, A.add_zero, A.add_left_neg]
      have hl : A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) =
                A.add A.zero (A.neg (A.add x y)) := by
        rw [← A.add_assoc, hsum]
      rw [A.add_comm (A.add x y) (A.neg (A.add x y)), A.add_left_neg, A.add_zero, A.zero_add] at hl
      exact hl.symm
    have hneg0 : A.neg A.zero = A.zero := by
      have h1 := A.add_left_neg A.zero
      rw [A.add_zero] at h1
      exact h1
    have hpull :
        A.add (A.add (A.add (A.neg (G.val j k l)) (A.neg (A.neg (G.val i k l))))
          (A.neg (G.val i j l))) (A.neg (A.neg (G.val i j k))) =
        A.neg (A.add (A.add (A.add (G.val j k l) (A.neg (G.val i k l)))
          (G.val i j l)) (A.neg (G.val i j k))) := by
      rw [hneg_add, hneg_add, hneg_add]
    rw [hpull, h, hneg0]

def Pillar1CechGerbes : Prop :=
  (∀ (A : AbGrp) (I : Type) (f : I -> A.Carrier) (i j k : I),
    cechDelta1 A (cechDelta0 A f) i j k = A.zero) ∧
  (∀ (A : AbGrp) (I : Type) (g : I -> I -> A.Carrier) (i j k l : I),
    cechDelta2 A (cechDelta1 A g) i j k l = A.zero) ∧
  (∀ (A : AbGrp) (C : CechCover) (G : CechGerbe A C), GerbeEquiv A C G G) ∧
  (∀ (A : AbGrp) (C : CechCover) (G1 G2 : CechGerbe A C),
    GerbeEquiv A C G1 G2 -> GerbeEquiv A C G2 G1) ∧
  (∀ (A : AbGrp) (C : CechCover) (G1 G2 G3 : CechGerbe A C),
    GerbeEquiv A C G1 G2 -> GerbeEquiv A C G2 G3 -> GerbeEquiv A C G1 G3) ∧
  (∀ (A : AbGrp) (C : CechCover) (G1 G1' G2 G2' : CechGerbe A C),
    GerbeEquiv A C G1 G1' -> GerbeEquiv A C G2 G2' ->
    GerbeEquiv A C (gerbeTensor A C G1 G2) (gerbeTensor A C G1' G2')) ∧
  (∀ (A : AbGrp) (C : CechCover) (G : CechGerbe A C),
    GerbeEquiv A C (gerbeTensor A C G (gerbeDual A C G)) (trivialGerbe A C)) ∧
  (∀ (A : AbGrp) (C : CechCover) (G : CechGerbe A C)
    (alpha1 alpha2 : C.Idx -> C.Idx -> A.Carrier),
    (∀ i j k, C.ov3 i j k -> cechDelta1 A alpha1 i j k = G.val i j k) ->
    (∀ i j k, C.ov3 i j k -> cechDelta1 A alpha2 i j k = G.val i j k) ->
    ∃ L : CechBundle A C,
      (∀ i j, L.val i j = A.sub (alpha1 i j) (alpha2 i j)) ∧
      (BundleTrivial A C L ↔
        ∃ f : C.Idx -> A.Carrier, ∀ i j, C.ov2 i j ->
          A.sub (alpha1 i j) (alpha2 i j) = cechDelta0 A f i j))

/-! ### Pillar 2: Lifting Gerbes and Tangential Structure Obstructions -/

structure CentralExt (A : AbGrp) (Ghat G : Grp) where
  iota : A.Carrier -> Ghat.Carrier
  pi : Ghat.Carrier -> G.Carrier
  sec : G.Carrier -> Ghat.Carrier
  iota_add : ∀ a b, iota (A.add a b) = Ghat.mul (iota a) (iota b)
  iota_zero : iota A.zero = Ghat.one
  iota_inj : ∀ a b, iota a = iota b -> a = b
  iota_central : ∀ a x, Ghat.mul (iota a) x = Ghat.mul x (iota a)
  pi_mul : ∀ x y, pi (Ghat.mul x y) = G.mul (pi x) (pi y)
  pi_one : pi Ghat.one = G.one
  pi_iota : ∀ a, pi (iota a) = G.one
  pi_sec : ∀ g, pi (sec g) = g
  kerExtract : (x : Ghat.Carrier) -> pi x = G.one -> A.Carrier
  iota_kerExtract : ∀ x h, iota (kerExtract x h) = x

def extCocycle {A : AbGrp} {Ghat G : Grp} (E : CentralExt A Ghat G)
    (g1 g2 : G.Carrier) : A.Carrier :=
  E.kerExtract
    (Ghat.mul (Ghat.mul (E.sec g1) (E.sec g2)) (Ghat.inv (E.sec (G.mul g1 g2))))
    (by
      have hpi_inv : ∀ x : Ghat.Carrier, E.pi (Ghat.inv x) = G.inv (E.pi x) := by
        intro x
        have h1 : G.mul (E.pi (Ghat.inv x)) (E.pi x) = G.one := by
          rw [← E.pi_mul, Ghat.mul_left_inv, E.pi_one]
        have h2 : G.mul (G.mul (E.pi (Ghat.inv x)) (E.pi x)) (G.inv (E.pi x)) =
                  G.mul G.one (G.inv (E.pi x)) := by rw [h1]
        rw [G.mul_assoc, G.mul_right_inv, G.mul_one, G.one_mul] at h2
        exact h2
      rw [E.pi_mul, E.pi_mul, hpi_inv, E.pi_sec, E.pi_sec, E.pi_sec, G.mul_right_inv])

structure PrincipalGBundle (C : CechCover) (G : Grp) where
  trans : C.Idx -> C.Idx -> G.Carrier
  cocycle : ∀ i j k, C.ov3 i j k -> G.mul (trans i j) (trans j k) = trans i k

def liftingGerbeRaw {A : AbGrp} {Ghat G : Grp} {C : CechCover}
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G) :
    C.Idx -> C.Idx -> C.Idx -> A.Carrier :=
  fun i j k => extCocycle E (P.trans i j) (P.trans j k)

structure BundleLift {A : AbGrp} {Ghat G : Grp} {C : CechCover}
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G) where
  liftTrans : C.Idx -> C.Idx -> Ghat.Carrier
  proj : ∀ i j, E.pi (liftTrans i j) = P.trans i j
  cocycle : ∀ i j k, C.ov3 i j k ->
    Ghat.mul (liftTrans i j) (liftTrans j k) = liftTrans i k

def HasBundleLift {A : AbGrp} {Ghat G : Grp} {C : CechCover}
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G) : Prop :=
  Nonempty (BundleLift E P)

def Pillar2LiftingGerbes : Prop :=
  (∀ (A : AbGrp) (Ghat G : Grp) (E : CentralExt A Ghat G) (g1 g2 g3 : G.Carrier),
    A.add (extCocycle E g1 g2) (extCocycle E (G.mul g1 g2) g3) =
    A.add (extCocycle E g2 g3) (extCocycle E g1 (G.mul g2 g3))) ∧
  (∀ (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G),
    ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero) ∧
  (∀ (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (hG : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero),
    HasBundleLift E P ↔ GerbeTrivial A C ⟨liftingGerbeRaw E P, hG⟩) ∧
  (∀ (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (L1 L2 : BundleLift E P),
    ∃ B : CechBundle A C, ∀ i j,
      L1.liftTrans i j = Ghat.mul (E.iota (B.val i j)) (L2.liftTrans i j)) ∧
  (∀ (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E1 E2 : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (h1 : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E1 P) i j k l = A.zero)
    (h2 : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E2 P) i j k l = A.zero),
    E1.iota = E2.iota -> E1.pi = E2.pi ->
    GerbeEquiv A C ⟨liftingGerbeRaw E1 P, h1⟩ ⟨liftingGerbeRaw E2 P, h2⟩)

/-! ### Pillar 3: Bordism Complexes, Gerbe Holonomy, and Anomaly Inflow -/

structure BordismComplex (A : AbGrp) (C : CechCover) where
  ch1 : AbGrp
  ch2 : AbGrp
  ch3 : AbGrp
  bdry2 : ch2.Carrier -> ch1.Carrier
  bdry3 : ch3.Carrier -> ch2.Carrier
  bdry2_add : ∀ x y, bdry2 (ch2.add x y) = ch1.add (bdry2 x) (bdry2 y)
  bdry3_add : ∀ x y, bdry3 (ch3.add x y) = ch2.add (bdry3 x) (bdry3 y)
  bdry3_neg : ∀ x, bdry3 (ch3.neg x) = ch2.neg (bdry3 x)
  bdry2_bdry3 : ∀ w, bdry2 (bdry3 w) = ch1.zero
  eval1 : ch1.Carrier -> (C.Idx -> C.Idx -> A.Carrier) -> A.Carrier
  eval2 : ch2.Carrier -> (C.Idx -> C.Idx -> C.Idx -> A.Carrier) -> A.Carrier
  eval3 : ch3.Carrier -> (C.Idx -> C.Idx -> C.Idx -> C.Idx -> A.Carrier) -> A.Carrier
  eval1_zero_left : ∀ alpha, eval1 ch1.zero alpha = A.zero
  eval2_add_left : ∀ s1 s2 f, eval2 (ch2.add s1 s2) f = A.add (eval2 s1 f) (eval2 s2 f)
  eval2_neg_left : ∀ s f, eval2 (ch2.neg s) f = A.neg (eval2 s f)
  eval2_add_right : ∀ s f g,
    eval2 s (fun i j k => A.add (f i j k) (g i j k)) = A.add (eval2 s f) (eval2 s g)
  eval2_neg_right : ∀ s f,
    eval2 s (fun i j k => A.neg (f i j k)) = A.neg (eval2 s f)
  eval2_congr : ∀ s f g,
    (∀ i j k, C.ov3 i j k -> f i j k = g i j k) -> eval2 s f = eval2 s g
  eval3_add_left : ∀ w1 w2 f, eval3 (ch3.add w1 w2) f = A.add (eval3 w1 f) (eval3 w2 f)
  eval3_neg_left : ∀ w f, eval3 (ch3.neg w) f = A.neg (eval3 w f)
  eval3_zero_right : ∀ w, eval3 w (fun _ _ _ _ => A.zero) = A.zero
  eval3_congr : ∀ w f g,
    (∀ i j k l, C.ov4 i j k l -> f i j k l = g i j k l) -> eval3 w f = eval3 w g
  stokes2 : ∀ s alpha, eval1 (bdry2 s) alpha = eval2 s (cechDelta1 A alpha)
  stokes3 : ∀ w h, eval2 (bdry3 w) h = eval3 w (cechDelta2 A h)

def Pillar3CobordismHolonomy : Prop :=
  (∀ (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s : B.ch2.Carrier) (G1 G2 : CechGerbe A C),
    B.bdry2 s = B.ch1.zero -> GerbeEquiv A C G1 G2 ->
    B.eval2 s G1.val = B.eval2 s G2.val) ∧
  (∀ (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s1 s2 : B.ch2.Carrier) (w : B.ch3.Carrier) (G : CechGerbe A C),
    B.ch2.sub s1 s2 = B.bdry3 w ->
    B.eval2 s1 G.val = B.eval2 s2 G.val) ∧
  (∀ (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s : B.ch2.Carrier) (G : CechGerbe A C),
    B.eval2 s G.val ≠ A.zero -> ¬ ∃ w : B.ch3.Carrier, B.bdry3 w = s) ∧
  (∀ (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (w1 w2 : B.ch3.Carrier) (s : B.ch2.Carrier)
    (bfield : C.Idx -> C.Idx -> C.Idx -> A.Carrier),
    B.bdry3 w1 = s -> B.bdry3 w2 = s ->
    B.eval2 s bfield = B.eval3 w1 (cechDelta2 A bfield) ∧
    B.eval3 (B.ch3.sub w1 w2) (cechDelta2 A bfield) = A.zero) ∧
  (∀ (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s1 s2 : B.ch2.Carrier) (G1 G2 : CechGerbe A C),
    B.eval2 (B.ch2.add s1 s2) G1.val = A.add (B.eval2 s1 G1.val) (B.eval2 s2 G1.val) ∧
    B.eval2 s1 (gerbeTensor A C G1 G2).val = A.add (B.eval2 s1 G1.val) (B.eval2 s1 G2.val))

/-! ### Pillar 4: Concrete Non-Trivial Lifting Gerbe on RP^2 -/

def z2AbGrp : AbGrp where
  Carrier := Bool
  add := xor
  zero := false
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

def z2Grp : Grp where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl

def z4Grp : Grp where
  Carrier := Fin 4
  mul := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

def z4CentralExt : CentralExt z2AbGrp z4Grp z2Grp where
  iota := fun b => match b with | true => ⟨2, by decide⟩ | false => ⟨0, by decide⟩
  pi := fun x => x.val % 2 == 1
  sec := fun b => match b with | true => ⟨1, by decide⟩ | false => ⟨0, by decide⟩
  iota_add := by
    show ∀ a b : Bool, _
    dsimp only [z2AbGrp, z4Grp]
    decide
  iota_zero := rfl
  iota_inj := fun a b h => by
    cases a <;> cases b <;> first | rfl | (have hv : (0 : Nat) = 2 := congrArg Fin.val h; exact absurd hv (by decide)) | (have hv : (2 : Nat) = 0 := congrArg Fin.val h; exact absurd hv (by decide))
  iota_central := by
    show ∀ (a : Bool) (x : Fin 4), _
    dsimp only [z4Grp]
    decide
  pi_mul := by
    show ∀ x y : Fin 4, _
    dsimp only [z4Grp, z2Grp]
    decide
  pi_one := rfl
  pi_iota := by
    show ∀ a : Bool, _
    dsimp only [z2Grp]
    decide
  pi_sec := fun g => by cases g <;> rfl
  kerExtract := fun x _ => x.val == 2
  iota_kerExtract := fun x h => by
    rcases x with ⟨n, hn⟩
    cases n with
    | zero => rfl
    | succ n1 =>
      cases n1 with
      | zero => exact absurd h (by dsimp only [z2Grp]; decide)
      | succ n2 =>
        cases n2 with
        | zero => rfl
        | succ n3 =>
          cases n3 with
          | zero => exact absurd h (by dsimp only [z2Grp]; decide)
          | succ n4 => exact False.elim (Nat.not_lt_zero n4 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)))))

def rp2Tris : List (Fin 6 × Fin 6 × Fin 6) :=
  [ (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩),
    (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩),
    (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩),
    (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩) ]

def isRP2Tri (i j k : Fin 6) : Bool :=
  (i.val == 0 && j.val == 1 && k.val == 2) ||
  (i.val == 0 && j.val == 2 && k.val == 3) ||
  (i.val == 0 && j.val == 3 && k.val == 4) ||
  (i.val == 0 && j.val == 4 && k.val == 5) ||
  (i.val == 0 && j.val == 1 && k.val == 5) ||
  (i.val == 1 && j.val == 2 && k.val == 4) ||
  (i.val == 2 && j.val == 3 && k.val == 5) ||
  (i.val == 1 && j.val == 3 && k.val == 4) ||
  (i.val == 2 && j.val == 4 && k.val == 5) ||
  (i.val == 1 && j.val == 3 && k.val == 5)

def rp2Cover : CechCover where
  Idx := Fin 6
  ov2 := fun i j => i.val < j.val
  ov3 := fun i j k => isRP2Tri i j k = true
  ov4 := fun _ _ _ _ => False
  ov4_d0 := fun _ _ _ _ h => False.elim h
  ov4_d1 := fun _ _ _ _ h => False.elim h
  ov4_d2 := fun _ _ _ _ h => False.elim h
  ov4_d3 := fun _ _ _ _ h => False.elim h
  ov3_d0 := by decide
  ov3_d1 := by decide
  ov3_d2 := by decide

def rp2TautTrans (i j : Fin 6) : Bool :=
  (i.val == 0 && j.val == 2) ||
  (i.val == 0 && j.val == 3) ||
  (i.val == 1 && j.val == 2) ||
  (i.val == 1 && j.val == 4) ||
  (i.val == 3 && j.val == 4)

def rp2TautBundle : PrincipalGBundle rp2Cover z2Grp where
  trans := rp2TautTrans
  cocycle := by
    show ∀ i j k : Fin 6, isRP2Tri i j k = true ->
      xor (rp2TautTrans i j) (rp2TautTrans j k) = rp2TautTrans i k
    decide

def rp2LiftingGerbe : CechGerbe z2AbGrp rp2Cover where
  val := liftingGerbeRaw z4CentralExt rp2TautBundle
  cocycle := fun _ _ _ _ h => False.elim h

def rp2TriSum (f : Fin 6 -> Fin 6 -> Fin 6 -> Bool) : Bool :=
  rp2Tris.foldl (fun acc t => xor acc (f t.1 t.2.1 t.2.2)) false

def Pillar4RP2Model : Prop :=
  (¬ GerbeTrivial z2AbGrp rp2Cover rp2LiftingGerbe) ∧
  (¬ HasBundleLift z4CentralExt rp2TautBundle) ∧
  (rp2TriSum rp2LiftingGerbe.val = true) ∧
  (∀ alpha : Fin 6 -> Fin 6 -> Bool,
    rp2TriSum (cechDelta1 z2AbGrp alpha) = false) ∧
  (∀ (B : BordismComplex z2AbGrp rp2Cover) (s : B.ch2.Carrier),
    B.eval2 s rp2LiftingGerbe.val = rp2TriSum rp2LiftingGerbe.val ->
    ¬ ∃ w : B.ch3.Carrier, B.bdry3 w = s)

/-- Main theorem establishing all four pillars of gerbes in cobordism theory:
Cech bundle gerbes and trivialization torsors, lifting gerbes for central group
extensions, gerbe holonomy cobordism invariants and anomaly inflow, and the
concrete non-trivial Z/2 lifting gerbe on RP^2 blocking a Z/4 lift and detecting
non-null-cobordance. -/
theorem main :
    Pillar1CechGerbes ∧
    Pillar2LiftingGerbes ∧
    Pillar3CobordismHolonomy ∧
    Pillar4RP2Model := by
  sorry

end OMA.S_mo_314295
