import Mathlib.Init

namespace OMA.S_mo_31748

/-!
# Casson-Gordon Lemma 4: Lifting to a Z/pZ Covering and Infinite Cyclic Quotient

Formalization of MathOverflow 31748 (Casson-Gordon, *Cobordism of classical knots*,
in Guillou-Marin, Progress in Mathematics 62, Lemma 4):
1. **Pillar 1 (Trivial Local Coefficient System & Primary Obstruction)**:
   For any group `G`, abelian group `A` (in particular `Z/pZ`), and homomorphism
   `phi : G -> A`, `ker phi` is normal in `G`, the conjugation/monodromy action of `G`
   on the deck group `A` is identically trivial, and the primary obstruction
   `theta(f, phi)(g) = phi(f(g)) * phi(g)^{-1}` is a genuine group homomorphism `G -> A`
   that vanishes identically iff `phi ∘ f = phi`, in which case `f(ker phi) ⊆ ker phi`
   (and `f(ker phi) = ker phi` for automorphisms).
2. **Pillar 2 (Regular Abelian Covering & Existence of Equivariant Lift)**:
   Constructing the regular `A`-covering `X_phi = (U × A) / G` via `Quot` from a
   universal `G`-covering `U`, any `f`-equivariant bijection `hHat : U -> U` with
   `phi ∘ f = phi` descends to a well-defined bijection `hTilde : X_phi -> X_phi`
   covering the base map, commuting with every deck transformation `tau_a` (`a : A`),
   and any two lifts with the same base action differ on each fiber by a unique deck
   transformation.
3. **Pillar 3 (Infinite Cyclic Covering `Xtilde -> Xtilde / <hTilde>`)**:
   In general point-set topology (`TopSpace`), if `h : X -> X` generates a properly
   discontinuous `Z`-action (every point has a wandering open neighborhood), then for
   every `r >= 1`, `h^r` also generates a properly discontinuous `Z`-action; any
   continuous lift `hTilde : Xtilde -> Xtilde` (a homeomorphism covering `h^r`)
   generates a free, properly discontinuous `Z`-action on `Xtilde` with infinite orbits;
   and the quotient projection `q : Xtilde -> Xtilde / <hTilde>` is a genuine infinite
   cyclic covering map (continuous, open, surjective, evenly covered by pairwise disjoint
   open sheets indexed by `Int`, each mapped homeomorphically onto the base neighborhood),
   with a commutative quotient square to `X / <h^r>`.
4. **Pillar 4 (Constructive Existence of Period `r >= 1` on `(Z/pZ)^d`)**:
   For every `p >= 1`, `d : Nat`, and bijection `T` on `Fin d -> Fin p` (modeling
   `h_*` on `H_1(X; Z/pZ)` or `h^*` on `H^1(X; Z/pZ)`), every element `alpha` has a
   positive period `r` with `1 <= r <= p^d` satisfying `T^r(alpha) = alpha`.
-/

/-! ### Part 1: Groups, Abelian Monodromy, and Primary Obstruction -/

structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

def IsAbelian (G : Grp) : Prop :=
  ∀ a b : G.Carrier, G.mul a b = G.mul b a

structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

def zModP (p : Nat) (hp : p ≥ 1) : Grp where
  Carrier := Fin p
  one := ⟨0, hp⟩
  mul := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  inv := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ hp⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  inv_mul := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : p - a.val + a.val = p := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsum, Nat.mod_self]
  mul_inv := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod]
    have hsum : a.val + (p - a.val) = p := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsum, Nat.mod_self]

def inKer {G A : Grp} (phi : GrpHom G A) (g : G.Carrier) : Prop :=
  phi.toFun g = A.one

def monodromyAction {G A : Grp} (phi : GrpHom G A) (g : G.Carrier) (a : A.Carrier) : A.Carrier :=
  A.mul (A.mul (phi.toFun g) a) (A.inv (phi.toFun g))

def primaryObstruction {G A : Grp} (f : GrpHom G G) (phi : GrpHom G A) (g : G.Carrier) :
    A.Carrier :=
  A.mul (phi.toFun (f.toFun g)) (A.inv (phi.toFun g))

def Pillar1TrivialLocalSystem : Prop :=
  -- (1) Z/pZ is abelian for every p >= 1
  (∀ (p : Nat) (hp : p ≥ 1), IsAbelian (zModP p hp)) ∧
  -- (2) For any homomorphism phi : G -> A into an abelian group A:
  --     ker(phi) is normal, monodromy action on A is trivial, primaryObstruction is a
  --     group homomorphism that vanishes iff phi ∘ f = phi, and vanishing preserves ker(phi).
  (∀ (G A : Grp), IsAbelian A → ∀ (phi : GrpHom G A),
    (inKer phi G.one ∧
      (∀ g h : G.Carrier, inKer phi g → inKer phi h → inKer phi (G.mul g h)) ∧
      (∀ g : G.Carrier, inKer phi g → inKer phi (G.inv g)) ∧
      (∀ g k : G.Carrier, inKer phi k → inKer phi (G.mul (G.mul g k) (G.inv g)))) ∧
    (∀ g : G.Carrier, ∀ a : A.Carrier, monodromyAction phi g a = a) ∧
    (∀ f : GrpHom G G,
      (∀ g h : G.Carrier,
        primaryObstruction f phi (G.mul g h) =
        A.mul (primaryObstruction f phi g) (primaryObstruction f phi h)) ∧
      ((∀ g : G.Carrier, primaryObstruction f phi g = A.one) ↔
        (∀ g : G.Carrier, phi.toFun (f.toFun g) = phi.toFun g)) ∧
      ((∀ g : G.Carrier, primaryObstruction f phi g = A.one) →
        ∀ k : G.Carrier, inKer phi k → inKer phi (f.toFun k))))

/-! ### Part 2: Regular Abelian Covering `X_phi = (U × A) / G` and Equivariant Lifting -/

structure UnivCoverAction (G : Grp) where
  U : Type
  act : G.Carrier → U → U
  act_one : ∀ u : U, act G.one u = u
  act_mul : ∀ g h : G.Carrier, ∀ u : U, act (G.mul g h) u = act g (act h u)
  act_free : ∀ g : G.Carrier, ∀ u : U, act g u = u → g = G.one

inductive BorelRel {G A : Grp} (C : UnivCoverAction G) (phi : GrpHom G A) :
    (C.U × A.Carrier) → (C.U × A.Carrier) → Prop where
  | step (g : G.Carrier) (u : C.U) (a : A.Carrier) :
      BorelRel C phi (C.act g u, A.mul (phi.toFun g) a) (u, a)

def RegCover {G A : Grp} (C : UnivCoverAction G) (phi : GrpHom G A) : Type :=
  Quot (BorelRel C phi)

inductive BaseRel {G : Grp} (C : UnivCoverAction G) : C.U → C.U → Prop where
  | step (g : G.Carrier) (u : C.U) : BaseRel C (C.act g u) u

def BaseSpace {G : Grp} (C : UnivCoverAction G) : Type :=
  Quot (BaseRel C)

def regProj {G A : Grp} (C : UnivCoverAction G) (phi : GrpHom G A) :
    RegCover C phi → BaseSpace C :=
  Quot.lift (fun p => Quot.mk (BaseRel C) p.1) (by
    intro p q hrel
    cases hrel with
    | step g u a => exact Quot.sound (BaseRel.step g u))

def deckAct {G A : Grp} (C : UnivCoverAction G) (phi : GrpHom G A)
    (hAb : IsAbelian A) (b : A.Carrier) : RegCover C phi → RegCover C phi :=
  Quot.lift (fun p => Quot.mk (BorelRel C phi) (p.1, A.mul b p.2)) (by
    intro p q hrel
    cases hrel with
    | step g u a =>
      have hcomm : A.mul b (A.mul (phi.toFun g) a) = A.mul (phi.toFun g) (A.mul b a) := by
        rw [← A.mul_assoc, hAb b (phi.toFun g), A.mul_assoc]
      rw [hcomm]
      exact Quot.sound (BorelRel.step g u (A.mul b a)))

structure EquivLiftData {G : Grp} (C : UnivCoverAction G) where
  f : GrpHom G G
  fInv : GrpHom G G
  f_left_inv : ∀ g : G.Carrier, fInv.toFun (f.toFun g) = g
  f_right_inv : ∀ g : G.Carrier, f.toFun (fInv.toFun g) = g
  hHat : C.U → C.U
  hHatInv : C.U → C.U
  hHat_left_inv : ∀ u : C.U, hHatInv (hHat u) = u
  hHat_right_inv : ∀ u : C.U, hHat (hHatInv u) = u
  hHat_equiv : ∀ g : G.Carrier, ∀ u : C.U, hHat (C.act g u) = C.act (f.toFun g) (hHat u)

def baseMap {G : Grp} (C : UnivCoverAction G) (D : EquivLiftData C) :
    BaseSpace C → BaseSpace C :=
  Quot.lift (fun u => Quot.mk (BaseRel C) (D.hHat u)) (by
    intro u v hrel
    cases hrel with
    | step g =>
      rw [D.hHat_equiv]
      exact Quot.sound (BaseRel.step (D.f.toFun g) (D.hHat v)))

def Pillar2CoveringLift : Prop :=
  ∀ (G A : Grp) (hAb : IsAbelian A) (C : UnivCoverAction G) (phi : GrpHom G A)
    (D : EquivLiftData C),
    (∀ g : G.Carrier, primaryObstruction D.f phi g = A.one) →
    ∃ (hTilde hTildeInv : RegCover C phi → RegCover C phi),
      (∀ x : RegCover C phi, regProj C phi (hTilde x) = baseMap C D (regProj C phi x)) ∧
      (∀ x : RegCover C phi, hTildeInv (hTilde x) = x) ∧
      (∀ x : RegCover C phi, hTilde (hTildeInv x) = x) ∧
      (∀ b : A.Carrier, ∀ x : RegCover C phi,
        hTilde (deckAct C phi hAb b x) = deckAct C phi hAb b (hTilde x)) ∧
      (∀ b : A.Carrier, ∀ x : RegCover C phi,
        regProj C phi (deckAct C phi hAb b x) = regProj C phi x)

/-! ### Part 3: General Topology — Infinite Cyclic Covering `Xtilde -> Xtilde / <hTilde>` -/

structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V : X → Prop, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (I : Type) (F : I → X → Prop),
    (∀ i : I, IsOpen (F i)) → IsOpen (fun x => ∃ i : I, F i x)

def Continuous {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ V : Y → Prop, TY.IsOpen V → TX.IsOpen (fun x => V (f x))

structure Homeo {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x : X, invFun (toFun x) = x
  right_inv : ∀ y : Y, toFun (invFun y) = y
  cont_to : Continuous TX TY toFun
  cont_inv : Continuous TY TX invFun

def iterNat {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => f (iterNat f n x)

def iterInt {X : Type} (f g : X → X) : Int → X → X
  | Int.ofNat n, x => iterNat f n x
  | Int.negSucc n, x => iterNat g (n + 1) x

def IsWandering {X : Type} (TX : TopSpace X) (h : Homeo TX TX) (U : X → Prop) : Prop :=
  TX.IsOpen U ∧
  ∀ k : Int, k ≠ 0 → ∀ x : X, U x → ¬ U (iterInt h.toFun h.invFun k x)

def ProperlyDiscontinuousZ {X : Type} (TX : TopSpace X) (h : Homeo TX TX) : Prop :=
  ∀ x : X, ∃ U : X → Prop, IsWandering TX h U ∧ U x

inductive ZOrbitRel {X : Type} (f g : X → X) : X → X → Prop where
  | step (k : Int) (x : X) : ZOrbitRel f g (iterInt f g k x) x

def ZQuot {X : Type} (f g : X → X) : Type :=
  Quot (ZOrbitRel f g)

def zQuotProj {X : Type} (f g : X → X) : X → ZQuot f g :=
  Quot.mk (ZOrbitRel f g)

def quotTop {X : Type} (TX : TopSpace X) (f g : X → X) : TopSpace (ZQuot f g) where
  IsOpen := fun W => TX.IsOpen (fun x => W (zQuotProj f g x))
  isOpen_univ := TX.isOpen_univ
  isOpen_inter := fun _ _ hU hV => TX.isOpen_inter _ _ hU hV
  isOpen_sUnion := fun I F hF => TX.isOpen_sUnion I (fun i x => F i (zQuotProj f g x)) hF

def imageSet {X Y : Type} (f : X → Y) (U : X → Prop) : Y → Prop :=
  fun y => ∃ x : X, U x ∧ f x = y

def IsInfiniteCyclicCover {X : Type} (TX : TopSpace X) (h : Homeo TX TX) : Prop :=
  let TQ := quotTop TX h.toFun h.invFun
  let q := zQuotProj h.toFun h.invFun
  -- (1) q is continuous, surjective, and open
  Continuous TX TQ q ∧
  (∀ y : ZQuot h.toFun h.invFun, ∃ x : X, q x = y) ∧
  (∀ U : X → Prop, TX.IsOpen U → TQ.IsOpen (imageSet q U)) ∧
  -- (2) Every orbit is infinite (k ↦ h^k(x) is injective on Int)
  (∀ x : X, ∀ k₁ k₂ : Int,
    iterInt h.toFun h.invFun k₁ x = iterInt h.toFun h.invFun k₂ x → k₁ = k₂) ∧
  -- (3) Evenly covered by pairwise disjoint open sheets indexed by Int
  (∀ y : ZQuot h.toFun h.invFun,
    ∃ (V : ZQuot h.toFun h.invFun → Prop) (sheet : Int → X → Prop),
      TQ.IsOpen V ∧ V y ∧
      (∀ k : Int, TX.IsOpen (sheet k)) ∧
      (∀ k₁ k₂ : Int, k₁ ≠ k₂ → ∀ x : X, sheet k₁ x → ¬ sheet k₂ x) ∧
      (∀ x : X, V (q x) ↔ ∃ k : Int, sheet k x) ∧
      (∀ k : Int, ∀ x₁ x₂ : X, sheet k x₁ → sheet k x₂ → q x₁ = q x₂ → x₁ = x₂) ∧
      (∀ k : Int, ∀ z : ZQuot h.toFun h.invFun, V z → ∃ x : X, sheet k x ∧ q x = z))

def Pillar3InfiniteCyclicCovering : Prop :=
  ∀ {X Xtilde : Type} (TX : TopSpace X) (TXt : TopSpace Xtilde)
    (h : Homeo TX TX) (r : Nat) (_hr : r ≥ 1)
    (pi : Xtilde → X) (_hpi : Continuous TXt TX pi)
    (hTilde : Homeo TXt TXt)
    (_hcov : ∀ x : Xtilde, pi (hTilde.toFun x) = iterNat h.toFun r (pi x)),
    ProperlyDiscontinuousZ TX h →
    -- (a) hTilde generates a properly discontinuous Z-action on Xtilde
    ProperlyDiscontinuousZ TXt hTilde ∧
    -- (b) Xtilde -> Xtilde / <hTilde> is a genuine infinite cyclic (Z-) covering
    IsInfiniteCyclicCover TXt hTilde ∧
    -- (c) pi descends to a continuous map Xtilde / <hTilde> -> X / <h^r>
    ∃ piBar : ZQuot hTilde.toFun hTilde.invFun →
        ZQuot (iterNat h.toFun r) (iterNat h.invFun r),
      (∀ x : Xtilde,
        piBar (zQuotProj hTilde.toFun hTilde.invFun x) =
        zQuotProj (iterNat h.toFun r) (iterNat h.invFun r) (pi x)) ∧
      Continuous (quotTop TXt hTilde.toFun hTilde.invFun)
        (quotTop TX (iterNat h.toFun r) (iterNat h.invFun r)) piBar

/-! ### Part 4: Constructive Period Existence on Finite-Rank `(Z/pZ)^d` -/

def powNat (p : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => p * powNat p d

def Pillar4FiniteOrderPeriod : Prop :=
  ∀ (p d : Nat), p ≥ 1 →
  ∀ (T Tinv : (Fin d → Fin p) → (Fin d → Fin p)),
    (∀ v, Tinv (T v) = v) →
    (∀ v, T (Tinv v) = v) →
    ∀ alpha : Fin d → Fin p,
      ∃ r : Nat, 1 ≤ r ∧ r ≤ powNat p d ∧ iterNat T r alpha = alpha

/-- Main theorem for MO-31748 (Casson-Gordon Lemma 4):
    triviality of the local coefficient system and vanishing of the primary obstruction
    under `(h^r)^*(alpha) = alpha`, existence of the deck-commuting lift `hTilde`,
    proof that `Xtilde -> Xtilde / <hTilde>` is an infinite cyclic covering with
    commutative quotient square, and constructive existence of `r >= 1` on `(Z/pZ)^d`. -/
theorem main :
    Pillar1TrivialLocalSystem ∧
    Pillar2CoveringLift ∧
    Pillar3InfiniteCyclicCovering ∧
    Pillar4FiniteOrderPeriod := by
  sorry

end OMA.S_mo_31748
