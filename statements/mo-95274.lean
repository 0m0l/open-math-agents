import Mathlib.Logic.Basic

/-!
# Existence and Universal Properties of Homogeneous Fiber Bundles $G \times^H S$ (`mo-95274`)

This file formalizes from first principles the construction, universal properties,
local triviality / gluing criterion, affine invariant-ring characterization, and
explicit parabolic instantiation of the associated homogeneous bundle
$$G \times^H S := (G \times S) / \mathrm{rel}, \qquad (g, s) \sim (g h^{-1}, h \cdot s)$$
for a group $G$, a subgroup $H \le G$, and a left $H$-space $S$:

1. **Quotient Construction, Universal Property, and Induction-Restriction Adjunction**:
   - The twisting relation $\mathrm{rel}$ on $G \times S$ and the left-coset relation on $G$
     are equivalence relations.
   - `AssocBundle G H S act` satisfies the categorical quotient universal property: every
     $H$-balanced map $f : G \times S \to Y$ factors uniquely through $G \times S \to G \times^H S$.
   - Left multiplication endows $G \times^H S$ with a left $G$-action and a $G$-equivariant
     projection $\pi : G \times^H S \to G/H$ whose fiber $\pi^{-1}(eH)$ is canonically
     $H$-equivariantly isomorphic to $S$.
   - Frobenius reciprocity (induction-restriction adjunction): $G$-equivariant maps
     $G \times^H S \to_G Y$ correspond bijectively to $H$-equivariant maps $S \to_H Y$.

2. **Zariski-Local Triviality and Cocycle Gluing Criterion**:
   Whenever the principal $H$-bundle $G \to G/H$ admits a local section atlas
   $\{(U_i, \sigma_i)\}_{i \in I}$, the transition functions
   $h_{ji}(x) = \sigma_j(x)^{-1}\sigma_i(x) \in H$ satisfy the 1-cocycle identities
   ($h_{ii} = 1$, $h_{ij} h_{ji} = 1$, $h_{kj} h_{ji} = h_{ki}$), each restriction
   $\pi^{-1}(U_i)$ is canonically trivialized as $U_i \times S$, and the overlap gluing
   law is $\psi_j^{-1}(\psi_i(x, s)) = (x, h_{ji}(x) \cdot s)$.

3. **Affine Quotient / Invariant Subring Characterization**:
   For any commutative ring $A$ with an $H$-action by ring automorphisms, there exists an
   invariant subring $A^H \hookrightarrow A$ whose image is $\{a \in A \mid \forall h \in H,\; h \cdot a = a\}$
   and which satisfies the categorical universal property
   $\mathrm{Hom}_{\mathrm{Ring}}(R, A^H) \cong \mathrm{Hom}_{\mathrm{Ring}}^H(R, A)$.
   For functions $G \times S \to R$ under $(h \cdot F)(g, s) = F(g h^{-1}, h \cdot s)$,
   the $H$-invariant functions are in canonical ring-preserving bijection with functions
   $G \times^H S \to R$.

4. **Parabolic Instantiation ($SL_2(F)$ and Borel Subgroup $B \le SL_2(F)$)**:
   Over any discrete field $F$, $SL_2(F)$ is a group, the upper-triangular Borel subgroup
   $B = \{c = 0\}$ is a subgroup, and the two Bruhat cells $U_0 = \{a \neq 0\}$ and
   $U_1 = \{c \neq 0\}$ form a 2-chart local section atlas covering $SL_2(F)/B$ with explicit
   sections $\sigma_0, \sigma_1$ and overlap transition matrix
   $\sigma_1^{-1}\sigma_0 = \begin{pmatrix} c/a & 1 \\ 0 & a/c \end{pmatrix} \in B$,
   establishing local triviality of $SL_2(F) \times^B S$ for every $B$-space $S$.
-/

namespace OMA.S_mo_95274

/-- First-principles group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- A subgroup of a group `G` given by a predicate closed under `1`, `*`, and `⁻¹`. -/
structure SubGrp (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ a b, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ a, mem a → mem (G.inv a)

/-- A left action of a whole group `G` on a type `X`. -/
structure GroupAction (G : Grp) (X : Type) where
  act : G.Carrier → X → X
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g₁ g₂ x, act (G.mul g₁ g₂) x = act g₁ (act g₂ x)

/-- A left action of a subgroup `H ≤ G` on a type `S`. -/
structure LeftAction (G : Grp) (H : SubGrp G) (S : Type) where
  act : (h : G.Carrier) → H.mem h → S → S
  act_one : ∀ s, act G.one H.one_mem s = s
  act_mul : ∀ h₁ h₂ (hh₁ : H.mem h₁) (hh₂ : H.mem h₂) s,
    act (G.mul h₁ h₂) (H.mul_mem h₁ h₂ hh₁ hh₂) s = act h₁ hh₁ (act h₂ hh₂ s)

/-- The twisting relation `(g, s) ~ (g h⁻¹, h · s)` on `G × S`. -/
def Rel (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) :
    (G.Carrier × S) → (G.Carrier × S) → Prop :=
  fun p q => ∃ (h : G.Carrier) (hh : H.mem h),
    q.1 = G.mul p.1 (G.inv h) ∧ q.2 = act.act h hh p.2

/-- The associated homogeneous bundle `G ×^H S := (G × S) / Rel`. -/
def AssocBundle (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) : Type :=
  Quot (Rel G H S act)

/-- The quotient projection `G × S → G ×^H S`. -/
def mkBundle (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (g : G.Carrier) (s : S) : AssocBundle G H S act :=
  Quot.mk (Rel G H S act) (g, s)

/-- The left-coset relation `g₂⁻¹ g₁ ∈ H` on `G`. -/
def CosetRel (G : Grp) (H : SubGrp G) : G.Carrier → G.Carrier → Prop :=
  fun g₁ g₂ => H.mem (G.mul (G.inv g₂) g₁)

/-- The homogeneous coset space `G / H`. -/
def CosetSpace (G : Grp) (H : SubGrp G) : Type :=
  Quot (CosetRel G H)

/-- The quotient projection `G → G / H`. -/
def mkCoset (G : Grp) (H : SubGrp G) (g : G.Carrier) : CosetSpace G H :=
  Quot.mk (CosetRel G H) g

/-- A covering of `G / H` by subsets equipped with local sections of `G → G / H`. -/
structure LocalSectionAtlas (G : Grp) (H : SubGrp G) where
  Idx : Type
  openSet : Idx → CosetSpace G H → Prop
  cover : ∀ x : CosetSpace G H, ∃ i : Idx, openSet i x
  sectionMap : (i : Idx) → { x : CosetSpace G H // openSet i x } → G.Carrier
  section_proj : ∀ (i : Idx) (x : { x : CosetSpace G H // openSet i x }),
    mkCoset G H (sectionMap i x) = x.1

/-- First-principles commutative ring structure. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring homomorphism between commutative rings. -/
structure RingHom (R A : CRing) where
  toFun : R.Carrier → A.Carrier
  map_zero : toFun R.zero = A.zero
  map_one : toFun R.one = A.one
  map_add : ∀ x y, toFun (R.add x y) = A.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (R.neg x) = A.neg (toFun x)
  map_mul : ∀ x y, toFun (R.mul x y) = A.mul (toFun x) (toFun y)

/-- A left action of a subgroup `H ≤ G` on a commutative ring `A` by ring automorphisms. -/
structure RingAction (G : Grp) (H : SubGrp G) (A : CRing) where
  act : (h : G.Carrier) → H.mem h → A.Carrier → A.Carrier
  act_one : ∀ a, act G.one H.one_mem a = a
  act_mul : ∀ h₁ h₂ (hh₁ : H.mem h₁) (hh₂ : H.mem h₂) a,
    act (G.mul h₁ h₂) (H.mul_mem h₁ h₂ hh₁ hh₂) a = act h₁ hh₁ (act h₂ hh₂ a)
  act_zero : ∀ h hh, act h hh A.zero = A.zero
  act_one_ring : ∀ h hh, act h hh A.one = A.one
  act_add : ∀ h hh a b, act h hh (A.add a b) = A.add (act h hh a) (act h hh b)
  act_neg : ∀ h hh a, act h hh (A.neg a) = A.neg (act h hh a)
  act_mul_ring : ∀ h hh a b, act h hh (A.mul a b) = A.mul (act h hh a) (act h hh b)

/-- First-principles discrete field (commutative ring with inverses and decidable zero test). -/
structure DiscreteField extends CRing where
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  decZero : ∀ a, Decidable (a = zero)

/-- `2 × 2` matrix over a discrete field `F`. -/
structure Mat2 (F : DiscreteField) where
  a : F.Carrier
  b : F.Carrier
  c : F.Carrier
  d : F.Carrier

/-- Determinant `a d - b c` of a `2 × 2` matrix. -/
def det2 (F : DiscreteField) (m : Mat2 F) : F.Carrier :=
  F.add (F.mul m.a m.d) (F.neg (F.mul m.b m.c))

/-- Multiplication of `2 × 2` matrices over `F`. -/
def mul2 (F : DiscreteField) (m n : Mat2 F) : Mat2 F where
  a := F.add (F.mul m.a n.a) (F.mul m.b n.c)
  b := F.add (F.mul m.a n.b) (F.mul m.b n.d)
  c := F.add (F.mul m.c n.a) (F.mul m.d n.c)
  d := F.add (F.mul m.c n.b) (F.mul m.d n.d)

/-- Identity `2 × 2` matrix over `F`. -/
def id2 (F : DiscreteField) : Mat2 F where
  a := F.one
  b := F.zero
  c := F.zero
  d := F.one

/-- Carrier of `SL₂(F)`: `2 × 2` matrices of determinant `1`. -/
def SL2Carrier (F : DiscreteField) : Type :=
  { m : Mat2 F // det2 F m = F.one }

/-- Upper-triangular Borel predicate `c = 0` on `SL₂(F)`. -/
def BorelPred (F : DiscreteField) (m : SL2Carrier F) : Prop :=
  m.1.c = F.zero

theorem main :
    (∀ (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S),
      Equivalence (Rel G H S act) ∧
      Equivalence (CosetRel G H) ∧
      (∀ (Y : Type) (f : G.Carrier × S → Y),
        (∀ g s h hh, f (G.mul g (G.inv h), act.act h hh s) = f (g, s)) →
        ∃ (fbar : AssocBundle G H S act → Y),
          (∀ g s, fbar (mkBundle G H S act g s) = f (g, s)) ∧
          (∀ (fbar' : AssocBundle G H S act → Y),
            (∀ g s, fbar' (mkBundle G H S act g s) = f (g, s)) → fbar' = fbar)) ∧
      (∃ (gAct : GroupAction G (AssocBundle G H S act))
         (cosetAct : GroupAction G (CosetSpace G H))
         (proj : AssocBundle G H S act → CosetSpace G H),
        (∀ g' g s, gAct.act g' (mkBundle G H S act g s) = mkBundle G H S act (G.mul g' g) s) ∧
        (∀ g' g, cosetAct.act g' (mkCoset G H g) = mkCoset G H (G.mul g' g)) ∧
        (∀ g s, proj (mkBundle G H S act g s) = mkCoset G H g) ∧
        (∀ g' p, proj (gAct.act g' p) = cosetAct.act g' (proj p)) ∧
        (∃ (fromFiber : { p : AssocBundle G H S act // proj p = mkCoset G H G.one } → S),
          (∀ s (hs : proj (mkBundle G H S act G.one s) = mkCoset G H G.one),
            fromFiber ⟨mkBundle G H S act G.one s, hs⟩ = s) ∧
          (∀ p, mkBundle G H S act G.one (fromFiber p) = p.1) ∧
          (∀ h hh p (hp : proj (gAct.act h p.1) = mkCoset G H G.one),
            fromFiber ⟨gAct.act h p.1, hp⟩ = act.act h hh (fromFiber p))) ∧
        (∀ (Y : Type) (yAct : GroupAction G Y) (φ : S → Y),
          (∀ h hh s, φ (act.act h hh s) = yAct.act h (φ s)) →
          ∃ (Φ : AssocBundle G H S act → Y),
            (∀ g p, Φ (gAct.act g p) = yAct.act g (Φ p)) ∧
            (∀ s, Φ (mkBundle G H S act G.one s) = φ s) ∧
            (∀ (Φ' : AssocBundle G H S act → Y),
              (∀ g p, Φ' (gAct.act g p) = yAct.act g (Φ' p)) →
              (∀ s, Φ' (mkBundle G H S act G.one s) = φ s) →
              Φ' = Φ)) ∧
        (∀ (atlas : LocalSectionAtlas G H),
          ∃ (h : (i j : atlas.Idx) → (x : CosetSpace G H) →
                atlas.openSet i x → atlas.openSet j x → { g : G.Carrier // H.mem g })
            (triv : (i : atlas.Idx) →
                { x : CosetSpace G H // atlas.openSet i x } × S →
                { p : AssocBundle G H S act // atlas.openSet i (proj p) })
            (invTriv : (i : atlas.Idx) →
                { p : AssocBundle G H S act // atlas.openSet i (proj p) } →
                { x : CosetSpace G H // atlas.openSet i x } × S),
            (∀ i j x hi hj,
              (h j i x hj hi).1 =
                G.mul (G.inv (atlas.sectionMap j ⟨x, hj⟩)) (atlas.sectionMap i ⟨x, hi⟩)) ∧
            (∀ i x hi, (h i i x hi hi).1 = G.one) ∧
            (∀ i j x hi hj, G.mul (h i j x hi hj).1 (h j i x hj hi).1 = G.one) ∧
            (∀ i j k x hi hj hk,
              G.mul (h k j x hk hj).1 (h j i x hj hi).1 = (h k i x hk hi).1) ∧
            (∀ i x s, (triv i (x, s)).1 = mkBundle G H S act (atlas.sectionMap i x) s) ∧
            (∀ i u, invTriv i (triv i u) = u) ∧
            (∀ i q, triv i (invTriv i q) = q) ∧
            (∀ i j x hi hj s (hq : atlas.openSet j (proj (triv i (⟨x, hi⟩, s)).1)),
              invTriv j ⟨(triv i (⟨x, hi⟩, s)).1, hq⟩ =
                (⟨x, hj⟩, act.act (h j i x hj hi).1 (h j i x hj hi).2 s))))) ∧
    (∀ (G : Grp) (H : SubGrp G) (A : CRing) (ract : RingAction G H A),
      ∃ (AH : CRing) (incl : RingHom AH A),
        (∀ x y, incl.toFun x = incl.toFun y → x = y) ∧
        (∀ a, (∃ x, incl.toFun x = a) ↔ ∀ h hh, ract.act h hh a = a) ∧
        (∀ (R : CRing) (f : RingHom R A),
          (∀ h hh r, ract.act h hh (f.toFun r) = f.toFun r) →
          ∃ (g : RingHom R AH),
            (∀ r, incl.toFun (g.toFun r) = f.toFun r) ∧
            (∀ (g' : RingHom R AH),
              (∀ r, incl.toFun (g'.toFun r) = f.toFun r) → g' = g))) ∧
    (∀ (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) (R : CRing),
      ∃ (toInv : (AssocBundle G H S act → R.Carrier) →
            { F : G.Carrier × S → R.Carrier //
              ∀ h hh g s, F (G.mul g (G.inv h), act.act h hh s) = F (g, s) })
        (fromInv : { F : G.Carrier × S → R.Carrier //
              ∀ h hh g s, F (G.mul g (G.inv h), act.act h hh s) = F (g, s) } →
            (AssocBundle G H S act → R.Carrier)),
        (∀ φ g s, (toInv φ).1 (g, s) = φ (mkBundle G H S act g s)) ∧
        (∀ φ, fromInv (toInv φ) = φ) ∧
        (∀ F, toInv (fromInv F) = F) ∧
        (∀ φ₁ φ₂ g s,
          (toInv (fun p => R.add (φ₁ p) (φ₂ p))).1 (g, s) =
            R.add ((toInv φ₁).1 (g, s)) ((toInv φ₂).1 (g, s))) ∧
        (∀ φ₁ φ₂ g s,
          (toInv (fun p => R.mul (φ₁ p) (φ₂ p))).1 (g, s) =
            R.mul ((toInv φ₁).1 (g, s)) ((toInv φ₂).1 (g, s)))) ∧
    (∀ (F : DiscreteField),
      ∃ (GSL : Grp) (B : SubGrp GSL) (atlas : LocalSectionAtlas GSL B)
        (toMat : GSL.Carrier → SL2Carrier F) (ofMat : SL2Carrier F → GSL.Carrier)
        (i0 i1 : atlas.Idx),
        (∀ g, ofMat (toMat g) = g) ∧
        (∀ m, toMat (ofMat m) = m) ∧
        (toMat GSL.one).1 = id2 F ∧
        (∀ x y, (toMat (GSL.mul x y)).1 = mul2 F (toMat x).1 (toMat y).1) ∧
        (∀ g, B.mem g ↔ BorelPred F (toMat g)) ∧
        i0 ≠ i1 ∧
        (∀ i, i = i0 ∨ i = i1) ∧
        (∀ (m : SL2Carrier F),
          (atlas.openSet i0 (mkCoset GSL B (ofMat m)) ↔ m.1.a ≠ F.zero) ∧
          (atlas.openSet i1 (mkCoset GSL B (ofMat m)) ↔ m.1.c ≠ F.zero) ∧
          (∀ (h0 : atlas.openSet i0 (mkCoset GSL B (ofMat m))),
            (toMat (atlas.sectionMap i0 ⟨mkCoset GSL B (ofMat m), h0⟩)).1 =
              ⟨F.one, F.zero, F.mul m.1.c (F.inv m.1.a), F.one⟩) ∧
          (∀ (h1 : atlas.openSet i1 (mkCoset GSL B (ofMat m))),
            (toMat (atlas.sectionMap i1 ⟨mkCoset GSL B (ofMat m), h1⟩)).1 =
              ⟨F.mul m.1.a (F.inv m.1.c), F.neg F.one, F.one, F.zero⟩) ∧
          (∀ (h0 : atlas.openSet i0 (mkCoset GSL B (ofMat m)))
             (h1 : atlas.openSet i1 (mkCoset GSL B (ofMat m))),
            let t := GSL.mul (GSL.inv (atlas.sectionMap i1 ⟨mkCoset GSL B (ofMat m), h1⟩))
                             (atlas.sectionMap i0 ⟨mkCoset GSL B (ofMat m), h0⟩)
            B.mem t ∧
            (toMat t).1 = ⟨F.mul m.1.c (F.inv m.1.a), F.one, F.zero, F.mul m.1.a (F.inv m.1.c)⟩))) := by
  sorry

end OMA.S_mo_95274
