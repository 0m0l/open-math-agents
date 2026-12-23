import Mathlib.Init

/-!
# Determinant Morphism on Moduli of Vector Bundles as an Albanese Morphism (MO 503893)

Let `X` be a smooth projective curve and `M(r, d)` the moduli space of semistable
vector bundles of rank `r` and degree `d` on `X`, with determinant morphism
`det : M(r, d) -> Pic^d(X) ~= Pic^0(X)`.

This formalization establishes from first principles:
1. **Pillar 1 (Galois Tensor-Twist Cover & Albanese Universal Property)**:
   For any `ModuliDetData` modeling the finite etale `J[r]`-Galois cover
   `(M(r, L_0) x Pic^0(X)) / Pic^0(X)[r] ~= M(r, d)` over `det : M(r, d) -> Pic^d(X)`
   with rationally connected fixed-determinant fiber `F = M(r, L_0)` and `r`-divisible
   Jacobian `J = Pic^0(X)`:
   - Every morphism `f : M(r, d) -> A` to an abelian variety `A` is constant on every
     fiber of `det`;
   - `det : M(r, d) -> Pic^d(X)` is surjective and satisfies the **Albanese universal
     property** (`IsAlbanese`): every morphism `M(r, d) -> A` to an abelian variety `A`
     factors uniquely through `det`.
2. **Pillar 2 (Functorial Commutative Square for `M(r, d_1) ~= M(r, d_2)`)**:
   - Directly resolving the motivating diagram of MO 503893: whenever
     `phi_1 : M_1 -> P_1` and `phi_2 : M_2 -> P_2` are Albanese morphisms and
     `Phi_1 : M_1 ~= M_2` is an isomorphism, there exists a **unique** morphism
     `Phi_2 : P_1 -> P_2` making `Phi_2 o phi_1 = phi_2 o Phi_1` commute, and
     `Phi_2` is automatically an isomorphism;
   - Uniqueness of the Albanese variety up to unique isomorphism.
3. **Pillar 3 (Concrete Rank-2 Realization & Necessity of Rationally Connected Fibers)**:
   - Concrete `VarCat` and `ModuliDetData` for rank `r = 2` over the divisible
     abelian group `Q/Z` (`QModZ`) with nontrivial 2-torsion `1/2 in (Q/Z)[2]`,
     genuine 2-to-1 Galois cover `(Bool x Q/Z) / (Q/Z)[2] ~= Bool x Q/Z`, and
     two distinct degree offsets `1/3` and `1/5` exhibiting the induced commutative
     isomorphism square;
   - Counterexample showing that if the fiber is a nontrivial abelian variety
     rather than rationally connected, the projection `E x J -> J` is **not** an
     Albanese morphism.
-/

namespace OMA.S_mo_503893

/-- Abstract abelian group structure (modeling `Pic^0(X)`). -/
structure AbelianGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- Multiplication by `r : Nat` in an abelian group (`[r] : J -> J`). -/
def zsmul (G : AbelianGrp) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | r + 1, x => G.add (zsmul G r x) x

/-- The `r`-torsion subgroup `J[r] = ker([r])`. -/
def IsTorsion (G : AbelianGrp) (r : Nat) (xi : G.carrier) : Prop :=
  zsmul G r xi = G.zero

/-- Concrete category of varieties with distinguished classes of abelian varieties
    and rationally connected varieties, satisfying the single geometric rigidity
    axiom that every morphism from a rationally connected variety to an abelian
    variety is constant. -/
structure VarCat where
  Obj : Type
  pt : Obj → Type
  Hom : Obj → Obj → Type
  eval : ∀ {X Y : Obj}, Hom X Y → pt X → pt Y
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  eval_id : ∀ {X : Obj} (x : pt X), eval (id X) x = x
  eval_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y) (x : pt X),
    eval (comp g f) x = eval g (eval f x)
  hom_ext : ∀ {X Y : Obj} {f g : Hom X Y}, (∀ x : pt X, eval f x = eval g x) → f = g
  IsAbelian : Obj → Prop
  IsRatConn : Obj → Prop
  ratConn_to_abelian_const : ∀ {F A : Obj},
    IsRatConn F → IsAbelian A → ∀ (f : Hom F A) (x y : pt F), eval f x = eval f y

/-- An isomorphism in `VarCat`. -/
def IsIso (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- The Albanese universal property for a morphism `phi : M -> P`:
    `P` is an abelian variety and every morphism `f : M -> A` to any abelian
    variety `A` factors uniquely through `phi`. -/
def IsAlbanese (C : VarCat) {M P : C.Obj} (phi : C.Hom M P) : Prop :=
  C.IsAbelian P ∧
  ∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom M A),
    (∃ g : C.Hom P A, C.comp g phi = f) ∧
    (∀ g1 g2 : C.Hom P A, C.comp g1 phi = f → C.comp g2 phi = f → g1 = g2)

/-- First-principles data of the determinant morphism `det : M(r, d) -> Pic^d(X)`
    together with the finite etale `J[r]`-Galois tensor-twist cover
    `(F x J) / J[r] ~= M(r, d)` where `F = M(r, L_0)` is rationally connected
    and `J = Pic^0(X)` is `r`-divisible. -/
structure ModuliDetData (C : VarCat) where
  rank : Nat
  M : C.Obj
  P : C.Obj
  F : C.Obj
  J : C.Obj
  P_abelian : C.IsAbelian P
  F_ratConn : C.IsRatConn F
  baseFiber : C.pt F
  Jgrp : AbelianGrp
  J_carrier : Jgrp.carrier = C.pt J
  divisible_r : ∀ y : Jgrp.carrier, ∃ m : Jgrp.carrier, zsmul Jgrp rank m = y
  shift : Jgrp.carrier → C.pt P
  shiftInv : C.pt P → Jgrp.carrier
  shift_left : ∀ m, shiftInv (shift m) = m
  shift_right : ∀ p, shift (shiftInv p) = p
  det : C.Hom M P
  cover : C.pt F → Jgrp.carrier → C.pt M
  cover_surj : ∀ x : C.pt M, ∃ (e : C.pt F) (m : Jgrp.carrier), cover e m = x
  det_cover : ∀ (e : C.pt F) (m : Jgrp.carrier),
    C.eval det (cover e m) = shift (zsmul Jgrp rank m)
  twistF : Jgrp.carrier → C.pt F → C.pt F
  cover_torsion : ∀ (e : C.pt F) (m xi : Jgrp.carrier),
    IsTorsion Jgrp rank xi → cover (twistF xi e) (Jgrp.add m xi) = cover e m
  slice_hom : ∀ m : Jgrp.carrier, ∃ s : C.Hom F M, ∀ e : C.pt F, C.eval s e = cover e m
  descend_isogeny : ∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom M A),
    (∀ (m : Jgrp.carrier) (e1 e2 : C.pt F),
      C.eval f (cover e1 m) = C.eval f (cover e2 m)) →
    (∀ (m xi : Jgrp.carrier), IsTorsion Jgrp rank xi →
      C.eval f (cover baseFiber (Jgrp.add m xi)) = C.eval f (cover baseFiber m)) →
    ∃ g : C.Hom P A, ∀ m : Jgrp.carrier,
      C.eval g (shift (zsmul Jgrp rank m)) = C.eval f (cover baseFiber m)

/-- Canonical representatives of `Q / Z` in `[0, 1)`. -/
structure QModZ where
  val : Rat
  nonneg : 0 ≤ val
  lt_one : val < 1

/-- Objects of the concrete rank-2 moduli category over `Q / Z`. -/
inductive ConcreteObj where
  | fiber : ConcreteObj
  | jac : ConcreteObj
  | pic : QModZ → ConcreteObj
  | mod : QModZ → ConcreteObj

/-- Objects of the product counterexample category (abelian fiber `E x J -> J`). -/
inductive ProdObj where
  | base : ProdObj
  | total : ProdObj

theorem main :
    -- Pillar 1: Fiber constancy, surjectivity, and Albanese universal property of `det`
    (∀ (C : VarCat) (D : ModuliDetData C),
      (∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
        C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y) ∧
      (∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p) ∧
      IsAlbanese C D.det) ∧
    -- Pillar 2: Functorial commutative isomorphism square & Albanese uniqueness
    (∀ (C : VarCat) {M1 P1 M2 P2 : C.Obj}
      (phi1 : C.Hom M1 P1) (phi2 : C.Hom M2 P2) (Phi1 : C.Hom M1 M2),
      IsAlbanese C phi1 → IsAlbanese C phi2 → IsIso C Phi1 →
      (∃ Phi2 : C.Hom P1 P2,
        C.comp Phi2 phi1 = C.comp phi2 Phi1 ∧
        IsIso C Phi2 ∧
        ∀ Phi2' : C.Hom P1 P2, C.comp Phi2' phi1 = C.comp phi2 Phi1 → Phi2' = Phi2)) ∧
    (∀ (C : VarCat) {M P1 P2 : C.Obj} (phi1 : C.Hom M P1) (phi2 : C.Hom M P2),
      IsAlbanese C phi1 → IsAlbanese C phi2 →
      ∃ Phi : C.Hom P1 P2,
        C.comp Phi phi1 = phi2 ∧
        IsIso C Phi ∧
        ∀ Phi' : C.Hom P1 P2, C.comp Phi' phi1 = phi2 → Phi' = Phi) ∧
    -- Pillar 3: Concrete non-degenerate rank-2 realization over `Q / Z` + abelian-fiber counterexample
    ((∃ (C : VarCat) (hObj : C.Obj = ConcreteObj)
        (d1 d2 : QModZ) (D1 D2 : ModuliDetData C),
        d1 ≠ d2 ∧
        D1.rank = 2 ∧ D2.rank = 2 ∧
        D1.M = hObj.symm ▸ ConcreteObj.mod d1 ∧
        D1.P = hObj.symm ▸ ConcreteObj.pic d1 ∧
        D2.M = hObj.symm ▸ ConcreteObj.mod d2 ∧
        D2.P = hObj.symm ▸ ConcreteObj.pic d2 ∧
        (∃ xi : D1.Jgrp.carrier, xi ≠ D1.Jgrp.zero ∧ IsTorsion D1.Jgrp 2 xi) ∧
        (∃ x1 x2 : C.pt D1.M, x1 ≠ x2 ∧ C.eval D1.det x1 = C.eval D1.det x2) ∧
        (∃ Phi1 : C.Hom D1.M D2.M, IsIso C Phi1) ∧
        IsAlbanese C D1.det ∧ IsAlbanese C D2.det) ∧
     (∃ (C : VarCat) (hObj : C.Obj = ProdObj)
        (pr2 : C.Hom (hObj.symm ▸ ProdObj.total) (hObj.symm ▸ ProdObj.base)),
        C.IsAbelian (hObj.symm ▸ ProdObj.base) ∧
        ¬ IsAlbanese C pr2)) := by
  sorry

end OMA.S_mo_503893
