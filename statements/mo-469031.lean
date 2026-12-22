import Mathlib.Logic.Equiv.Defs

/-!
# Isbell duality for monoids and groups

Source: https://mathoverflow.net/questions/469031/isbell-duality-for-monoids-and-groups

Formalization of Isbell conjugacy `(O ⊣ Spec) : Sets_M^L ⇄ (Sets_M^R)^op` for the
delooping `BM` of a monoid or group `M` (MathOverflow #469031):
1. **Contravariant Isbell Adjunction**: For every monoid `M`, left `M`-set `X`,
   and right `M`-set `Y`, `O(X) = LeftHom X M_reg` and `Spec(Y) = RightHom Y M_reg`
   satisfy the exact bijection `RightHom Y (O X) ≃ LeftHom X (Spec Y)`.
2. **Idempotent Left Ideals Are Always Isbell Self-Dual**: For every monoid `M`
   and every idempotent `e ∈ M` (`e * e = e`), the cyclic left `M`-set
   `M e = { m ∈ M // m * e = m }` is Isbell self-dual: the evaluation unit
   `η_{M e} : M e → Spec(O(M e))` is an isomorphism of left `M`-sets (in particular,
   the regular representation `M_reg` is Isbell self-dual for `e = 1`).
3. **Group Stabilizer Obstruction**: For any group `G` and left `G`-set `X`,
   if `X` has a point with a non-trivial stabilizer (`∃ x, ∃ g ≠ 1, g • x = x`),
   then `O(X) = LeftHom X G_reg` is empty.
4. **Concrete Separation on `ℤ/2ℤ`**: For `G = Z2` (`Bool` with `xor`), the
   1-point trivial `Z2`-set `Unit` is Isbell self-dual, whereas the 2-point
   trivial `Z2`-set `Bool` is NOT Isbell self-dual (its evaluation unit `η` is
   not injective).
-/

namespace OMA.S_mo_469031

/-- A monoid. -/
structure Mon where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- A group (extending `Mon` with two-sided inverses). -/
structure Grp extends Mon where
  inv : Carrier → Carrier
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A left `M`-set. -/
structure LeftAct (M : Mon) where
  Carrier : Type
  act : M.Carrier → Carrier → Carrier
  one_act : ∀ x, act M.one x = x
  mul_act : ∀ a b x, act (M.mul a b) x = act a (act b x)

/-- A right `M`-set. -/
structure RightAct (M : Mon) where
  Carrier : Type
  act : Carrier → M.Carrier → Carrier
  act_one : ∀ y, act y M.one = y
  act_mul : ∀ y a b, act y (M.mul a b) = act (act y a) b

/-- Equivariant map of left `M`-sets. -/
structure LeftHom {M : Mon} (X Y : LeftAct M) where
  toFun : X.Carrier → Y.Carrier
  map_act : ∀ a x, toFun (X.act a x) = Y.act a (toFun x)

/-- Equivariant map of right `M`-sets. -/
structure RightHom {M : Mon} (X Y : RightAct M) where
  toFun : X.Carrier → Y.Carrier
  map_act : ∀ y a, toFun (X.act y a) = Y.act (toFun y) a

/-- Left regular `M`-set `(M, ·)`. -/
def leftReg (M : Mon) : LeftAct M where
  Carrier := M.Carrier
  act := M.mul
  one_act := M.one_mul
  mul_act := M.mul_assoc

/-- Right regular `M`-set `(M, ·)`. -/
def rightReg (M : Mon) : RightAct M where
  Carrier := M.Carrier
  act := M.mul
  act_one := M.mul_one
  act_mul y a b := (M.mul_assoc y a b).symm

/-- Isbell `O` functor: `O(X) = LeftHom X M_reg` with right `M`-action `(f • m)(x) = f(x) * m`. -/
def isbellO (M : Mon) (X : LeftAct M) : RightAct M where
  Carrier := LeftHom X (leftReg M)
  act f m :=
    { toFun := fun x => M.mul (f.toFun x) m
      map_act := fun a x => by
        change M.mul (f.toFun (X.act a x)) m = M.mul a (M.mul (f.toFun x) m)
        rw [f.map_act a x]; exact M.mul_assoc a (f.toFun x) m }
  act_one f := by cases f; congr 1; funext x; exact M.mul_one _
  act_mul f a b := by cases f; congr 1; funext x; exact (M.mul_assoc _ a b).symm

/-- Isbell `Spec` functor: `Spec(Y) = RightHom Y M_reg` with left `M`-action `(m • g)(y) = m * g(y)`. -/
def isbellSpec (M : Mon) (Y : RightAct M) : LeftAct M where
  Carrier := RightHom Y (rightReg M)
  act m g :=
    { toFun := fun y => M.mul m (g.toFun y)
      map_act := fun y a => by
        change M.mul m (g.toFun (Y.act y a)) = M.mul (M.mul m (g.toFun y)) a
        rw [g.map_act y a]; exact (M.mul_assoc m (g.toFun y) a).symm }
  one_act g := by cases g; congr 1; funext y; exact M.one_mul _
  mul_act a b g := by cases g; congr 1; funext y; exact M.mul_assoc a b _

/-- Evaluation unit `η_X : X → Spec(O(X))`, `x ↦ (f ↦ f(x))`. -/
def isbellUnit (M : Mon) (X : LeftAct M) : LeftHom X (isbellSpec M (isbellO M X)) where
  toFun x :=
    { toFun := fun f => f.toFun x
      map_act := fun _ _ => rfl }
  map_act a x := by
    show RightHom.mk _ _ = RightHom.mk _ _
    congr 1
    funext f
    exact f.map_act a x

/-- A left `M`-set `X` is Isbell self-dual if `isbellUnit M X` has a two-sided equivariant inverse. -/
def IsIsbellSelfDual (M : Mon) (X : LeftAct M) : Prop :=
  ∃ inv : LeftHom (isbellSpec M (isbellO M X)) X,
    (∀ x : X.Carrier, inv.toFun ((isbellUnit M X).toFun x) = x) ∧
    (∀ Φ : (isbellSpec M (isbellO M X)).Carrier, (isbellUnit M X).toFun (inv.toFun Φ) = Φ)

/-- Cyclic idempotent left ideal `M e = { m ∈ M // m * e = m }` for `e * e = e`. -/
def idemLeftAct (M : Mon) (e : M.Carrier) : LeftAct M where
  Carrier := { m : M.Carrier // M.mul m e = m }
  act a x := ⟨M.mul a x.1, by rw [M.mul_assoc, x.2]⟩
  one_act x := Subtype.ext (M.one_mul x.1)
  mul_act a b x := Subtype.ext (M.mul_assoc a b x.1)

/-- The group `ℤ/2ℤ` on `Bool` with `xor`. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv a := a
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Trivial left action of `M` on a type `T`. -/
def trivLeftAct (M : Mon) (T : Type) : LeftAct M where
  Carrier := T
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Complete resolution of MathOverflow #469031:
(1) Contravariant Isbell adjunction `RightHom Y (isbellO M X) ≃ LeftHom X (isbellSpec M Y)`.
(2) Every idempotent left ideal `idemLeftAct M e` (`e * e = e`) is Isbell self-dual.
(3) For any group `G` and left `G`-set `X` with a non-trivial stabilizer, `(isbellO G.toMon X).Carrier` is empty.
(4) For `G = z2Grp`, `trivLeftAct z2Grp.toMon Unit` is Isbell self-dual while
    `trivLeftAct z2Grp.toMon Bool` is not Isbell self-dual. -/
theorem main :
    (∀ (M : Mon) (X : LeftAct M) (Y : RightAct M),
      Nonempty (RightHom Y (isbellO M X) ≃ LeftHom X (isbellSpec M Y))) ∧
    (∀ (M : Mon) (e : M.Carrier), M.mul e e = e →
      IsIsbellSelfDual M (idemLeftAct M e)) ∧
    (∀ (G : Grp) (X : LeftAct G.toMon),
      (∃ (x : X.Carrier) (g : G.Carrier), g ≠ G.one ∧ X.act g x = x) →
      (isbellO G.toMon X).Carrier → False) ∧
    (IsIsbellSelfDual z2Grp.toMon (trivLeftAct z2Grp.toMon Unit) ∧
      ¬ IsIsbellSelfDual z2Grp.toMon (trivLeftAct z2Grp.toMon Bool)) := by
  sorry

end OMA.S_mo_469031
