import Mathlib.Init

namespace OMA.S_mo_281899

/-!
# Functoriality of Parahorics under Morphisms of Reductive Groups (mo-281899)

We formalize four core structural theorems of Bruhat-Tits theory governing the functoriality
of parahoric subgroups and Moy-Prasad filtrations along a morphism `f : G → H` of reductive
groups and a Landvogt `G(K)`-equivariant building map `fhat : ℬ(G, K) → ℬ(H, K)`:

1. **Equivariant Building Maps, Pointwise/Facet Stabilizers, and Kottwitz-Kernel Parahorics**:
   Any `f`-equivariant building map `fhat` induces group homomorphisms on pointwise stabilizers
   `G_x → H_{fhat x}`, preserves facet stabilizers `G_F → H_{fhat(F)}`, reverses facet-closure
   inclusions (`F₁ ⊆ F₂ ⇒ G_{F₂} ⊆ G_{F₁}`, e.g. Iwahori `⊆` parahoric), composes functorially,
   and restricts to Kottwitz-kernel parahorics `P_x → Q_{fhat x}` whenever `κ_H ∘ f = fbar ∘ κ_G`.
2. **Valuated Root Groups & Moy-Prasad Filtration Functoriality**:
   On an additive root group `U` with an ultrametric valuation `val : U → Option Int`
   (`none = ∞`), every Moy-Prasad filtration level `mpSub V r` (`val u ≥ r`) is a subgroup,
   decreases monotonically with depth `r₁ ≤ r₂`, and is functorially preserved by every
   valuation-non-decreasing homomorphism.
3. **Type `Ã₁` Affine Weyl Group Action on the Standard Apartment `ℤ` & Diagonal Embedding**:
   The affine Weyl group `W_aff = ℤ ⋊ μ₂` acts on the standard apartment `ℤ` by
   `(t, false) · x = x + 2t` and `(t, true) · x = 2t - x`; the hyperspecial vertex `0` has
   stabilizer `{(0, false), (0, true)}`, the alcove `{0, 1}` has trivial pointwise stabilizer,
   and the diagonal embedding `W_aff ↪ W_aff × W_aff` is equivariant on `ℤ → ℤ × ℤ`.
4. **Central-Shift Invariance in Enlarged Buildings `ℬ(H, K) × T`**:
   Shifting `fhat : B_G → B_H` by any central cocharacter `c : T` produces an `f`-equivariant
   map into the enlarged building `B_H × T` whose pointwise stabilizers are strictly unchanged.
-/

/-- A group `G` acting on a Bruhat-Tits building `B`. -/
structure BuildingAction (G B : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  act : G → B → B
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  one_mul : ∀ g, mul one g = g
  mul_left_inv : ∀ g, mul (inv g) g = one
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)

/-- Group homomorphism between two `BuildingAction` groups. -/
def isGroupHom {G1 B1 G2 B2 : Type}
    (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2) (f : G1 → G2) : Prop :=
  f A1.one = A2.one ∧
  (∀ g h, f (A1.mul g h) = A2.mul (f g) (f h)) ∧
  (∀ g, f (A1.inv g) = A2.inv (f g))

/-- Landvogt `f`-equivariance of a building map `fhat : B₁ → B₂`. -/
def isEquivariantMap {G1 B1 G2 B2 : Type}
    (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
    (f : G1 → G2) (fhat : B1 → B2) : Prop :=
  ∀ g x, fhat (A1.act g x) = A2.act (f g) (fhat x)

/-- Pointwise stabilizer `G_x = {g ∈ G | g · x = x}`. -/
def ptStab {G B : Type} (A : BuildingAction G B) (x : B) (g : G) : Prop :=
  A.act g x = x

/-- Facet pointwise stabilizer `G_F = {g ∈ G | ∀ x ∈ F, g · x = x}`. -/
def facetStab {G B : Type} (A : BuildingAction G B) (F : B → Prop) (g : G) : Prop :=
  ∀ x, F x → A.act g x = x

/-- Kottwitz-kernel parahoric subgroup `P_x = G_x ∩ ker(κ)`. -/
def parahoricSub {G B K : Type} (A : BuildingAction G B) (kappa : G → K) (kOne : K)
    (x : B) (g : G) : Prop :=
  ptStab A x g ∧ kappa g = kOne

/-- Ordering on `Option Int` where `none = +∞` (top element) and `some a ≤ some b ↔ a ≤ b`. -/
def leVal : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Additive root group `U` equipped with an ultrametric valuation `val : U → Option Int`. -/
structure ValuatedRootGroup (U : Type) where
  zero : U
  add : U → U → U
  neg : U → U
  val : U → Option Int
  val_zero : val zero = none
  val_neg : ∀ u, val (neg u) = val u
  val_add_ge : ∀ r u v, leVal (some r) (val u) → leVal (some r) (val v) →
    leVal (some r) (val (add u v))

/-- Moy-Prasad filtration subgroup `U_{≥ r} = {u ∈ U | val(u) ≥ r}`. -/
def mpSub {U : Type} (V : ValuatedRootGroup U) (r : Int) (u : U) : Prop :=
  leVal (some r) (V.val u)

/-- Affine Weyl group multiplication on `ℤ × Bool` (`ℤ ⋊ μ₂`). -/
def affMul (p q : Int × Bool) : Int × Bool :=
  (if p.2 then p.1 - q.1 else p.1 + q.1, xor p.2 q.2)

/-- Affine Weyl group inverse on `ℤ × Bool`. -/
def affInv (p : Int × Bool) : Int × Bool :=
  (if p.2 then p.1 else -p.1, p.2)

/-- Standard apartment action of `W_aff = ℤ ⋊ μ₂` on `ℤ`. -/
def affAct (p : Int × Bool) (x : Int) : Int :=
  if p.2 then 2 * p.1 - x else x + 2 * p.1

/-- Product building action of `G₁ × G₂` on `B₁ × B₂`. -/
def prodBuildingAction {G1 B1 G2 B2 : Type}
    (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2) :
    BuildingAction (G1 × G2) (B1 × B2) where
  one := (A1.one, A2.one)
  mul := fun p q => (A1.mul p.1 q.1, A2.mul p.2 q.2)
  inv := fun p => (A1.inv p.1, A2.inv p.2)
  act := fun p x => (A1.act p.1 x.1, A2.act p.2 x.2)
  mul_assoc := fun ⟨g1, g2⟩ ⟨h1, h2⟩ ⟨k1, k2⟩ => by
    simp only [A1.mul_assoc, A2.mul_assoc]
  one_mul := fun ⟨g1, g2⟩ => by simp only [A1.one_mul, A2.one_mul]
  mul_left_inv := fun ⟨g1, g2⟩ => by simp only [A1.mul_left_inv, A2.mul_left_inv]
  act_one := fun ⟨x1, x2⟩ => by simp only [A1.act_one, A2.act_one]
  act_mul := fun ⟨g1, g2⟩ ⟨h1, h2⟩ ⟨x1, x2⟩ => by simp only [A1.act_mul, A2.act_mul]

/-- Enlarged building action on `B × T` where `G` acts trivially on the central cocharacter factor `T`. -/
def enlargedAction {G B T : Type} (A : BuildingAction G B) : BuildingAction G (B × T) where
  one := A.one
  mul := A.mul
  inv := A.inv
  act := fun g y => (A.act g y.1, y.2)
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_left_inv := A.mul_left_inv
  act_one := fun ⟨y1, y2⟩ => by simp only [A.act_one]
  act_mul := fun g h ⟨y1, y2⟩ => by simp only [A.act_mul]

/--
Main theorem for `mo-281899`: functoriality of Bruhat-Tits stabilizers and Kottwitz-kernel
parahorics, Moy-Prasad filtration functoriality, type `Ã₁` affine Weyl apartment action and
diagonal embedding, and central-shift invariance in enlarged buildings.
-/
theorem main :
    ((∀ (G1 B1 G2 B2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2),
      isEquivariantMap A1 A2 f fhat →
      (∀ x g, ptStab A1 x g → ptStab A2 (fhat x) (f g)) ∧
      (∀ (F : B1 → Prop) g, facetStab A1 F g →
        facetStab A2 (fun y => ∃ x, F x ∧ fhat x = y) (f g)) ∧
      (∀ (F1 F2 : B1 → Prop) g, (∀ x, F1 x → F2 x) → facetStab A1 F2 g → facetStab A1 F1 g)) ∧
      (∀ (G1 B1 G2 B2 G3 B3 : Type)
        (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2) (A3 : BuildingAction G3 B3)
        (f1 : G1 → G2) (f2 : G2 → G3) (fhat1 : B1 → B2) (fhat2 : B2 → B3),
      isEquivariantMap A1 A2 f1 fhat1 →
      isEquivariantMap A2 A3 f2 fhat2 →
      isEquivariantMap A1 A3 (fun g => f2 (f1 g)) (fun x => fhat2 (fhat1 x))) ∧
      (∀ (G1 B1 G2 B2 K1 K2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2)
        (k1 : G1 → K1) (k2 : G2 → K2) (kOne1 : K1) (kOne2 : K2) (fbar : K1 → K2),
      isEquivariantMap A1 A2 f fhat →
      fbar kOne1 = kOne2 →
      (∀ g, k2 (f g) = fbar (k1 g)) →
      ∀ x g, parahoricSub A1 k1 kOne1 x g → parahoricSub A2 k2 kOne2 (fhat x) (f g))) ∧
    ((∀ (U : Type) (V : ValuatedRootGroup U) (r : Int),
        mpSub V r V.zero ∧
        (∀ u v, mpSub V r u → mpSub V r v → mpSub V r (V.add u v)) ∧
        (∀ u, mpSub V r u → mpSub V r (V.neg u))) ∧
      (∀ (U : Type) (V : ValuatedRootGroup U) (r1 r2 : Int) (u : U),
        r1 ≤ r2 → mpSub V r2 u → mpSub V r1 u) ∧
      (∀ (U1 U2 : Type) (V1 : ValuatedRootGroup U1) (V2 : ValuatedRootGroup U2)
        (phi : U1 → U2) (r : Int) (u : U1),
        (∀ x, leVal (V1.val x) (V2.val (phi x))) →
        mpSub V1 r u → mpSub V2 r (phi u))) ∧
    (∃ (W : BuildingAction (Int × Bool) Int),
      W.one = (0, false) ∧
      W.mul = affMul ∧
      W.inv = affInv ∧
      W.act = affAct ∧
      (∀ p, ptStab W 0 p ↔ p = (0, false) ∨ p = (0, true)) ∧
      (∀ p, facetStab W (fun x => x = 0 ∨ x = 1) p ↔ p = (0, false)) ∧
      isGroupHom W (prodBuildingAction W W) (fun p => (p, p)) ∧
      isEquivariantMap W (prodBuildingAction W W) (fun p => (p, p)) (fun x => (x, x))) ∧
    (∀ (G1 B1 G2 B2 T : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2) (c : T),
      isEquivariantMap A1 A2 f fhat →
      isEquivariantMap A1 (enlargedAction A2) f (fun x => (fhat x, c)) ∧
      ∀ y h, ptStab (enlargedAction A2) (y, c) h ↔ ptStab A2 y h) := by
  sorry

end OMA.S_mo_281899
