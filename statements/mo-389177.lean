import Mathlib.Logic.Equiv.Defs

/-!
# MO-389177: Explicit Isomorphism `F_i ⊗_R k ≅ H_i(K_• ⊗_R R/I)` and Koszul Künneth Formula

Reference: https://mathoverflow.net/questions/389177
Title: Can we write the isomorphism F_i ⊗_R k ≅ H_i(K_• ⊗ R/I) explicitly?

Given a minimal free resolution `F_•` of `R/I` and the Koszul resolution `K_•` of the residue
field `k`, the balancing of Tor is realized explicitly by zig-zags (total cycles) in the
first-quadrant double complex `D_{p,q} = F_p ⊗_R K_q`:

1. **Explicit Zig-Zag Balancing of Tor (General Double Complex)**:
   For any first-quadrant double complex `D` with exact augmented rows `D_{•,q} → B_q → 0`
   and exact augmented columns `D_{p,•} → A_p → 0`, the explicit zig-zag relation between
   `H_n(A)` and `H_n(B)` is left-total, right-unique (lift-independent), right-total,
   left-unique, and additive — yielding a canonical group isomorphism `H_n(A) ≅ H_n(B)`.

2. **Minimal Free Resolution Specialization**:
   When `A` is minimal (`d^A = 0`, representing `F_• ⊗_R k`), every generator `x ∈ A_n`
   determines a unique Koszul homology class in `H_n(B)` via any zig-zag starting at `x`,
   giving a canonical bijective additive correspondence `A_n ≅ H_n(B)`.

3. **Explicit Künneth Compatibility**:
   For any bilinear pairing of double complexes `D¹ × D² → D¹²` satisfying the graded
   Leibniz rule (modeling `(F_• ⊗ K_•) × (G_• ⊗ K_•) → (F_• ⊗ G_•) ⊗ K_•` when
   `Tor_{>0}(R/I, R/J) = 0`), the explicit zig-zag product of a degree-`m` zig-zag from `x`
   to `u` and a degree-`n` zig-zag from `y` to `v` is a degree-`(m + n)` zig-zag from
   `x ⊗ y` to `u ∧ v`, showing that the zig-zag isomorphism intertwines the tensor product
   of minimal resolutions with the Koszul homology product.

4. **Concrete Non-Degenerate Regular Local Ring Witness**:
   Over the 2-dimensional regular local ring `R = F_2[[x, y]]` with `I = (x²)` and `J = (y²)`,
   there exist exact augmented double complexes `D_I`, `D_J`, `D_{I+J}` with minimal left
   edges and a compatible bilinear pairing whose explicit zig-zags produce non-zero Koszul
   homology classes in `H_1(K_• ⊗ R/I)`, `H_1(K_• ⊗ R/J)`, and their non-zero product class
   in `H_2(K_• ⊗ R/(I+J))`.
-/

namespace OMA.S_mo_389177

/-- A small abelian group (self-contained, universe 0). -/
structure AbGroup where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

/-- A non-negatively graded chain complex of abelian groups. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : ∀ n, AbHom (obj (n + 1)) (obj n)
  d_d : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- Cycle predicate in degree `n`: every degree-0 element is a cycle; in degree `n + 1`, `d_n x = 0`. -/
def IsCycle (C : ChainComplex) : ∀ n, (C.obj n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => (C.d n).toFun x = (C.obj n).zero

/-- Boundary predicate in degree `n`: `x` lies in the image of `d_n : C_{n+1} → C_n`. -/
def IsBoundary (C : ChainComplex) (n : Nat) (x : (C.obj n).Carrier) : Prop :=
  ∃ y : (C.obj (n + 1)).Carrier, (C.d n).toFun y = x

/-- Subtype of `n`-cycles in a chain complex. -/
def Cycles (C : ChainComplex) (n : Nat) : Type :=
  { x : (C.obj n).Carrier // IsCycle C n x }

/-- Homologous relation on `n`-cycles: `x - y` is a boundary. -/
def Homologous (C : ChainComplex) (n : Nat) (x y : Cycles C n) : Prop :=
  IsBoundary C n ((C.obj n).add x.1 ((C.obj n).neg y.1))

/-- Homology in degree `n` as the quotient of `n`-cycles by the homologous relation. -/
def Homology (C : ChainComplex) (n : Nat) : Type :=
  Quot (Homologous C n)

/-- Canonical projection from `n`-cycles to `H_n(C)`. -/
def mkHomology (C : ChainComplex) (n : Nat) (x : Cycles C n) : Homology C n :=
  Quot.mk (Homologous C n) x

/-- Zero homology class in `H_n(C)`. -/
def homologyZero (C : ChainComplex) (n : Nat) : Homology C n :=
  mkHomology C n ⟨(C.obj n).zero, match n with
    | 0 => trivial
    | k + 1 => by
        have h0 : (C.d k).toFun ((C.obj (k + 1)).zero) = (C.obj k).zero := by
          have h := (C.d k).map_add (C.obj (k + 1)).zero (C.obj (k + 1)).zero
          rw [(C.obj (k + 1)).zero_add] at h
          have h1 := congrArg ((C.obj k).add ((C.obj k).neg ((C.d k).toFun (C.obj (k + 1)).zero))) h
          rw [(C.obj k).neg_add_cancel, ← (C.obj k).add_assoc, (C.obj k).neg_add_cancel,
            (C.obj k).zero_add] at h1
          exact h1.symm
        exact h0⟩

/-- Minimality of a chain complex: all differentials vanish (e.g. `F_• ⊗_R k`). -/
def IsMinimal (C : ChainComplex) : Prop :=
  ∀ n x, (C.d n).toFun x = (C.obj n).zero

/-- A first-quadrant double complex `D_{p,q}` with anti-commuting horizontal and vertical
differentials `d^h d^v + d^v d^h = 0`, augmented vertically to a chain complex `A_•`
(modeling `F_• ⊗_R k`) and horizontally to a chain complex `B_•` (modeling `K_• ⊗_R R/I`). -/
structure AugDoubleComplex where
  obj : Nat → Nat → AbGroup
  dh : ∀ p q, AbHom (obj (p + 1) q) (obj p q)
  dv : ∀ p q, AbHom (obj p (q + 1)) (obj p q)
  dh_dh : ∀ p q x, (dh p q).toFun ((dh (p + 1) q).toFun x) = (obj p q).zero
  dv_dv : ∀ p q x, (dv p q).toFun ((dv p (q + 1)).toFun x) = (obj p q).zero
  dh_dv : ∀ p q x,
    (obj p q).add ((dh p q).toFun ((dv (p + 1) q).toFun x))
      ((dv p q).toFun ((dh p (q + 1)).toFun x)) = (obj p q).zero
  leftEdge : ChainComplex
  rightEdge : ChainComplex
  augV : ∀ p, AbHom (obj p 0) (leftEdge.obj p)
  augH : ∀ q, AbHom (obj 0 q) (rightEdge.obj q)
  augV_dv : ∀ p x, (augV p).toFun ((dv p 0).toFun x) = (leftEdge.obj p).zero
  augV_comm : ∀ p x, (leftEdge.d p).toFun ((augV (p + 1)).toFun x) =
    (augV p).toFun ((dh p 0).toFun x)
  augH_dh : ∀ q x, (augH q).toFun ((dh 0 q).toFun x) = (rightEdge.obj q).zero
  augH_comm : ∀ q x, (rightEdge.d q).toFun ((augH (q + 1)).toFun x) =
    (augH q).toFun ((dv 0 q).toFun x)

/-- Exactness of all augmented columns `⋯ → D_{p,1} → D_{p,0} → A_p → 0`. -/
def ColsExact (D : AugDoubleComplex) : Prop :=
  (∀ p (a : (D.leftEdge.obj p).Carrier), ∃ x, (D.augV p).toFun x = a) ∧
  (∀ p (x : (D.obj p 0).Carrier), (D.augV p).toFun x = (D.leftEdge.obj p).zero →
    ∃ y, (D.dv p 0).toFun y = x) ∧
  (∀ p q (x : (D.obj p (q + 1)).Carrier), (D.dv p q).toFun x = (D.obj p q).zero →
    ∃ y, (D.dv p (q + 1)).toFun y = x)

/-- Exactness of all augmented rows `⋯ → D_{1,q} → D_{0,q} → B_q → 0`. -/
def RowsExact (D : AugDoubleComplex) : Prop :=
  (∀ q (b : (D.rightEdge.obj q).Carrier), ∃ x, (D.augH q).toFun x = b) ∧
  (∀ q (x : (D.obj 0 q).Carrier), (D.augH q).toFun x = (D.rightEdge.obj q).zero →
    ∃ y, (D.dh 0 q).toFun y = x) ∧
  (∀ p q (x : (D.obj (p + 1) q).Carrier), (D.dh p q).toFun x = (D.obj p q).zero →
    ∃ y, (D.dh (p + 1) q).toFun y = x)

/-- An explicit degree-`n` zig-zag (total `n`-cycle) in an augmented double complex `D`:
a family `z_{p,q} ∈ D_{p,q}` for `p + q = n` satisfying `d^h(z_{p+1,q}) + d^v(z_{p,q+1}) = 0`. -/
structure ZigZag (D : AugDoubleComplex) (n : Nat) where
  entry : ∀ p q, p + q = n → (D.obj p q).Carrier
  zz_eq : ∀ p q (h1 : (p + 1) + q = n) (h2 : p + (q + 1) = n),
    (D.obj p q).add ((D.dh p q).toFun (entry (p + 1) q h1))
      ((D.dv p q).toFun (entry p (q + 1) h2)) = (D.obj p q).zero

/-- Left endpoint `augV_n(z_{n,0}) ∈ A_n` of a degree-`n` zig-zag. -/
def leftEnd {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) : (D.leftEdge.obj n).Carrier :=
  (D.augV n).toFun (z.entry n 0 rfl)

/-- Right endpoint `augH_n(z_{0,n}) ∈ B_n` of a degree-`n` zig-zag. -/
def rightEnd {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) : (D.rightEdge.obj n).Carrier :=
  (D.augH n).toFun (z.entry 0 n (Nat.zero_add n))

/-- The explicit zig-zag correspondence relating `a ∈ H_n(A)` and `b ∈ H_n(B)`:
there exists a degree-`n` zig-zag `z` in `D` whose left endpoint represents `a` and whose
right endpoint represents `b`. -/
def ZigZagRel (D : AugDoubleComplex) (n : Nat)
    (a : Homology D.leftEdge n) (b : Homology D.rightEdge n) : Prop :=
  ∃ (z : ZigZag D n) (ha : IsCycle D.leftEdge n (leftEnd z))
    (hb : IsCycle D.rightEdge n (rightEnd z)),
    mkHomology D.leftEdge n ⟨leftEnd z, ha⟩ = a ∧
    mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b

/-- Sign action on an abelian group: `+x` for even `m`, `-x` for odd `m`. -/
def signAct (G : AbGroup) (m : Nat) (x : G.Carrier) : G.Carrier :=
  if m % 2 = 0 then x else G.neg x

/-- Transport an element along equal indices in a double complex. -/
def castObj (D : AugDoubleComplex) {p p' q q' : Nat} (hp : p = p') (hq : q = q')
    (x : (D.obj p q).Carrier) : (D.obj p' q').Carrier :=
  hp ▸ hq ▸ x

/-- A bilinear pairing of augmented double complexes `D1 × D2 → D12` satisfying the graded
Leibniz rules for `d^h` and `d^v` and compatibility with the edge augmentations (modeling
`(F_• ⊗ K_•) × (G_• ⊗ K_•) → (F_• ⊗ G_•) ⊗ K_•`). -/
structure DoubleComplexPairing (D1 D2 D12 : AugDoubleComplex) where
  mul : ∀ p1 q1 p2 q2,
    (D1.obj p1 q1).Carrier → (D2.obj p2 q2).Carrier → (D12.obj (p1 + p2) (q1 + q2)).Carrier
  mulA : ∀ p1 p2,
    (D1.leftEdge.obj p1).Carrier → (D2.leftEdge.obj p2).Carrier →
      (D12.leftEdge.obj (p1 + p2)).Carrier
  mulB : ∀ q1 q2,
    (D1.rightEdge.obj q1).Carrier → (D2.rightEdge.obj q2).Carrier →
      (D12.rightEdge.obj (q1 + q2)).Carrier
  mul_add_left : ∀ p1 q1 p2 q2 x1 x2 y,
    mul p1 q1 p2 q2 ((D1.obj p1 q1).add x1 x2) y =
      (D12.obj (p1 + p2) (q1 + q2)).add (mul p1 q1 p2 q2 x1 y) (mul p1 q1 p2 q2 x2 y)
  mul_add_right : ∀ p1 q1 p2 q2 x y1 y2,
    mul p1 q1 p2 q2 x ((D2.obj p2 q2).add y1 y2) =
      (D12.obj (p1 + p2) (q1 + q2)).add (mul p1 q1 p2 q2 x y1) (mul p1 q1 p2 q2 x y2)
  leibniz_dh_pos : ∀ p1 q1 p2 q2 x y,
    (D12.dh (p1 + p2 + 1) (q1 + q2)).toFun
      (castObj D12 (by omega) rfl (mul (p1 + 1) q1 (p2 + 1) q2 x y)) =
    (D12.obj (p1 + p2 + 1) (q1 + q2)).add
      (mul p1 q1 (p2 + 1) q2 ((D1.dh p1 q1).toFun x) y)
      (signAct (D12.obj (p1 + p2 + 1) (q1 + q2)) (p1 + 1 + q1)
        (castObj D12 (by omega) rfl (mul (p1 + 1) q1 p2 q2 x ((D2.dh p2 q2).toFun y))))
  leibniz_dh_zero_left : ∀ q1 p2 q2 x y,
    (D12.dh p2 (q1 + q2)).toFun
      (castObj D12 (Nat.zero_add (p2 + 1)) rfl (mul 0 q1 (p2 + 1) q2 x y)) =
    signAct (D12.obj p2 (q1 + q2)) q1
      (castObj D12 (Nat.zero_add p2) rfl (mul 0 q1 p2 q2 x ((D2.dh p2 q2).toFun y)))
  leibniz_dh_zero_right : ∀ p1 q1 q2 x y,
    (D12.dh p1 (q1 + q2)).toFun (mul (p1 + 1) q1 0 q2 x y) =
    mul p1 q1 0 q2 ((D1.dh p1 q1).toFun x) y
  leibniz_dv_pos : ∀ p1 q1 p2 q2 x y,
    (D12.dv (p1 + p2) (q1 + q2 + 1)).toFun
      (castObj D12 rfl (by omega) (mul p1 (q1 + 1) p2 (q2 + 1) x y)) =
    (D12.obj (p1 + p2) (q1 + q2 + 1)).add
      (mul p1 q1 p2 (q2 + 1) ((D1.dv p1 q1).toFun x) y)
      (signAct (D12.obj (p1 + p2) (q1 + q2 + 1)) (p1 + q1 + 1)
        (castObj D12 rfl (by omega) (mul p1 (q1 + 1) p2 q2 x ((D2.dv p2 q2).toFun y))))
  leibniz_dv_zero_left : ∀ p1 p2 q2 x y,
    (D12.dv (p1 + p2) q2).toFun
      (castObj D12 rfl (Nat.zero_add (q2 + 1)) (mul p1 0 p2 (q2 + 1) x y)) =
    signAct (D12.obj (p1 + p2) q2) p1
      (castObj D12 rfl (Nat.zero_add q2) (mul p1 0 p2 q2 x ((D2.dv p2 q2).toFun y)))
  leibniz_dv_zero_right : ∀ p1 q1 p2 x y,
    (D12.dv (p1 + p2) q1).toFun (mul p1 (q1 + 1) p2 0 x y) =
    mul p1 q1 p2 0 ((D1.dv p1 q1).toFun x) y
  augV_mul : ∀ p1 p2 x y,
    (D12.augV (p1 + p2)).toFun (mul p1 0 p2 0 x y) =
      mulA p1 p2 ((D1.augV p1).toFun x) ((D2.augV p2).toFun y)
  augH_mul : ∀ q1 q2 x y,
    (D12.augH (q1 + q2)).toFun (mul 0 q1 0 q2 x y) =
      mulB q1 q2 ((D1.augH q1).toFun x) ((D2.augH q2).toFun y)

/-- Main theorem for MO-389177:
1. **Explicit Zig-Zag Balancing of Tor**: For every augmented double complex `D` with exact
   rows and exact columns, the explicit zig-zag relation `ZigZagRel D n` is a bijective
   correspondence between `H_n(A)` and `H_n(B)` (left-total, right-unique, right-total,
   left-unique) and preserves addition.
2. **Minimal Free Resolution Specialization**: When `A` is minimal (`d^A = 0`, representing
   `F_• ⊗_R k`), every `x ∈ A_n` is mapped by explicit zig-zags to a unique homology class in
   `H_n(B) = H_n(K_• ⊗_R R/I)`, giving a bijective additive correspondence `A_n ≅ H_n(B)`.
3. **Explicit Künneth Product Compatibility**: For any bilinear pairing of double complexes
   `P : DoubleComplexPairing D1 D2 D12`, given a degree-`m` zig-zag `z1` in `D1` and a
   degree-`n` zig-zag `z2` in `D2`, there exists a degree-`(m + n)` zig-zag `z12` in `D12`
   whose left endpoint is `P.mulA m n (leftEnd z1) (leftEnd z2)` and whose right endpoint is
   `P.mulB m n (rightEnd z1) (rightEnd z2)`.
4. **Non-Degenerate Regular Local Ring Witness (`F_2[[x, y]]`, `I = (x²)`, `J = (y²)`)**:
   There exist exact augmented double complexes `D1, D2, D12` with minimal left edges and a
   bilinear pairing `P : DoubleComplexPairing D1 D2 D12`, together with degree-1 zig-zags
   `z1` in `D1` and `z2` in `D2` and a degree-2 zig-zag `z12` in `D12` realizing the product
   endpoints, such that the resulting Koszul homology classes in `H_1(B1)`, `H_1(B2)`, and
   `H_2(B12)` are all non-zero. -/
theorem main :
    (∀ (D : AugDoubleComplex), RowsExact D → ColsExact D → ∀ n,
      (∀ a, ∃ b, ZigZagRel D n a b ∧ ∀ b', ZigZagRel D n a b' → b' = b) ∧
      (∀ b, ∃ a, ZigZagRel D n a b ∧ ∀ a', ZigZagRel D n a' b → a' = a) ∧
      (∀ (x1 x2 : Cycles D.leftEdge n) (y1 y2 : Cycles D.rightEdge n)
        (hx : IsCycle D.leftEdge n ((D.leftEdge.obj n).add x1.1 x2.1))
        (hy : IsCycle D.rightEdge n ((D.rightEdge.obj n).add y1.1 y2.1)),
        ZigZagRel D n (mkHomology D.leftEdge n x1) (mkHomology D.rightEdge n y1) →
        ZigZagRel D n (mkHomology D.leftEdge n x2) (mkHomology D.rightEdge n y2) →
        ZigZagRel D n (mkHomology D.leftEdge n ⟨_, hx⟩) (mkHomology D.rightEdge n ⟨_, hy⟩))) ∧
    (∀ (D : AugDoubleComplex), RowsExact D → ColsExact D → IsMinimal D.leftEdge → ∀ n,
      (∀ x : (D.leftEdge.obj n).Carrier,
        ∃ b : Homology D.rightEdge n,
          (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
            leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
          (∀ b' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
            leftEnd z' = x → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b' → b' = b)) ∧
      (∀ b : Homology D.rightEdge n,
        ∃ x : (D.leftEdge.obj n).Carrier,
          (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
            leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
          (∀ x' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
            leftEnd z' = x' → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b → x' = x))) ∧
    (∀ (D1 D2 D12 : AugDoubleComplex) (P : DoubleComplexPairing D1 D2 D12)
      (m n : Nat) (z1 : ZigZag D1 m) (z2 : ZigZag D2 n),
      ∃ z12 : ZigZag D12 (m + n),
        leftEnd z12 = P.mulA m n (leftEnd z1) (leftEnd z2) ∧
        rightEnd z12 = P.mulB m n (rightEnd z1) (rightEnd z2)) ∧
    (∃ (D1 D2 D12 : AugDoubleComplex) (P : DoubleComplexPairing D1 D2 D12)
      (z1 : ZigZag D1 1) (z2 : ZigZag D2 1) (z12 : ZigZag D12 2)
      (hb1 : IsCycle D1.rightEdge 1 (rightEnd z1))
      (hb2 : IsCycle D2.rightEdge 1 (rightEnd z2))
      (hb12 : IsCycle D12.rightEdge 2 (rightEnd z12)),
      RowsExact D1 ∧ ColsExact D1 ∧ IsMinimal D1.leftEdge ∧
      RowsExact D2 ∧ ColsExact D2 ∧ IsMinimal D2.leftEdge ∧
      RowsExact D12 ∧ ColsExact D12 ∧ IsMinimal D12.leftEdge ∧
      leftEnd z12 = P.mulA 1 1 (leftEnd z1) (leftEnd z2) ∧
      rightEnd z12 = P.mulB 1 1 (rightEnd z1) (rightEnd z2) ∧
      mkHomology D1.rightEdge 1 ⟨rightEnd z1, hb1⟩ ≠ homologyZero D1.rightEdge 1 ∧
      mkHomology D2.rightEdge 1 ⟨rightEnd z2, hb2⟩ ≠ homologyZero D2.rightEdge 1 ∧
      mkHomology D12.rightEdge 2 ⟨rightEnd z12, hb12⟩ ≠ homologyZero D12.rightEdge 2) := by
  sorry

end OMA.S_mo_389177
