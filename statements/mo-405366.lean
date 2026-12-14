import Mathlib

/-!
# An inequality for Ext over representation-finite string algebras

Source: https://mathoverflow.net/questions/405366
Credit: @pankajarm

What is stated:
MathOverflow 405366 considers the inequality
`dim(Ext^1(M, N)) >= min(dim(Ext^1(M, M)), dim(Ext^1(N, N)))`
for all finite-dimensional indecomposable modules `M, N` over a finite-dimensional `K`-algebra `A`,
and asks in particular whether this inequality always holds for representation-finite string
algebras.

We answer this question in the negative over every field `K` using the connected 5-dimensional
radical-square-zero string algebra `StringAlg K` given by the quiver with two vertices `1, 2`,
loops `a : 1 -> 1`, `b : 2 -> 2`, an arrow `c : 1 -> 2`, and all length-2 paths zero
(`a^2 = b^2 = c*a = b*c = 0`, whose separated quiver is Dynkin type `A_4`):
1. `StringAlg K` is 5-dimensional over `K` and connected (its only central idempotents are `0`
   and `1`), with Jacobson-radical basis `{a, b, c}` satisfying `J^2 = 0`.
2. `StringAlg K` is representation-finite: there is a finite list of finite-dimensional modules
   such that every finite-dimensional indecomposable `StringAlg K`-module is isomorphic to one
   of them (in fact there are 8 indecomposables).
3. There exist two finite-dimensional indecomposable `StringAlg K`-modules `M, N` (namely the
   simple modules `S_2, S_1`) such that
   `dim Ext^1(M, N) < min(dim Ext^1(M, M), dim Ext^1(N, N))` (specifically `0 < min(1, 1) = 1`).

Here `Ext1 K A M N` is defined as the canonical `K`-vector space of 1-cocycles (derivations
`A -> Hom_K(M, N)`) modulo 1-coboundaries (inner derivations), which over a field `K` is
canonically isomorphic to Yoneda `Ext^1_A(M, N)`.
-/

namespace OMA.S_mo_405366

/-- The 5-dimensional connected radical-square-zero string algebra over `K` with quiver
`a : 1 -> 1`, `b : 2 -> 2`, `c : 1 -> 2` and `a^2 = b^2 = c*a = b*c = 0`.
Coordinates `0, 1, 2, 3, 4` correspond to the basis `e_1, e_2, a, b, c`. -/
structure StringAlg (K : Type) where
  e1 : K
  e2 : K
  a : K
  b : K
  c : K

def saZero {K : Type} [CommRing K] : StringAlg K := ⟨0, 0, 0, 0, 0⟩
def saOne {K : Type} [CommRing K] : StringAlg K := ⟨1, 1, 0, 0, 0⟩
def saAdd {K : Type} [CommRing K] (x y : StringAlg K) : StringAlg K :=
  ⟨x.e1 + y.e1, x.e2 + y.e2, x.a + y.a, x.b + y.b, x.c + y.c⟩
def saNeg {K : Type} [CommRing K] (x : StringAlg K) : StringAlg K :=
  ⟨-x.e1, -x.e2, -x.a, -x.b, -x.c⟩
def saSub {K : Type} [CommRing K] (x y : StringAlg K) : StringAlg K :=
  ⟨x.e1 - y.e1, x.e2 - y.e2, x.a - y.a, x.b - y.b, x.c - y.c⟩
def saMul {K : Type} [CommRing K] (x y : StringAlg K) : StringAlg K :=
  ⟨x.e1 * y.e1, x.e2 * y.e2, x.e1 * y.a + x.a * y.e1,
    x.e2 * y.b + x.b * y.e2, x.e2 * y.c + x.c * y.e1⟩
def saSmul {K : Type} [CommRing K] (k : K) (x : StringAlg K) : StringAlg K :=
  ⟨k * x.e1, k * x.e2, k * x.a, k * x.b, k * x.c⟩

instance {K : Type} [CommRing K] : Zero (StringAlg K) := ⟨saZero⟩
instance {K : Type} [CommRing K] : One (StringAlg K) := ⟨saOne⟩
instance {K : Type} [CommRing K] : Add (StringAlg K) := ⟨saAdd⟩
instance {K : Type} [CommRing K] : Neg (StringAlg K) := ⟨saNeg⟩
instance {K : Type} [CommRing K] : Sub (StringAlg K) := ⟨saSub⟩
instance {K : Type} [CommRing K] : Mul (StringAlg K) := ⟨saMul⟩
instance {K : Type} [CommRing K] : SMul K (StringAlg K) := ⟨saSmul⟩

instance {K : Type} [CommRing K] : Ring (StringAlg K) where
  add_assoc x y z := by
    cases x; cases y; cases z
    change saAdd (saAdd _ _) _ = saAdd _ (saAdd _ _)
    simp only [saAdd, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  zero_add x := by
    cases x; change saAdd saZero _ = _
    simp only [saAdd, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  add_zero x := by
    cases x; change saAdd _ saZero = _
    simp only [saAdd, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    cases x; change saAdd (saNeg _) _ = saZero
    simp only [saAdd, saNeg, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  add_comm x y := by
    cases x; cases y; change saAdd _ _ = saAdd _ _
    simp only [saAdd, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  sub_eq_add_neg x y := by
    cases x; cases y; change saSub _ _ = saAdd _ (saNeg _)
    simp only [saSub, saAdd, saNeg, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    change saMul (saMul _ _) _ = saMul _ (saMul _ _)
    simp only [saMul, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  one_mul x := by
    cases x; change saMul saOne _ = _
    simp only [saMul, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  mul_one x := by
    cases x; change saMul _ saOne = _
    simp only [saMul, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  left_distrib x y z := by
    cases x; cases y; cases z
    change saMul _ (saAdd _ _) = saAdd (saMul _ _) (saMul _ _)
    simp only [saMul, saAdd, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  right_distrib x y z := by
    cases x; cases y; cases z
    change saMul (saAdd _ _) _ = saAdd (saMul _ _) (saMul _ _)
    simp only [saMul, saAdd, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  zero_mul x := by
    cases x; change saMul saZero _ = saZero
    simp only [saMul, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  mul_zero x := by
    cases x; change saMul _ saZero = saZero
    simp only [saMul, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩

instance {K : Type} [CommRing K] : Algebra K (StringAlg K) where
  algebraMap :=
    { toFun := fun k => ⟨k, k, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by
        change StringAlg.mk _ _ _ _ _ = saMul _ _
        simp only [saMul, StringAlg.mk.injEq]; exact ⟨trivial, trivial, by ring, by ring, by ring⟩
      map_zero' := rfl
      map_add' := fun x y => by
        change StringAlg.mk _ _ _ _ _ = saAdd _ _
        simp only [saAdd, StringAlg.mk.injEq]; exact ⟨trivial, trivial, by ring, by ring, by ring⟩ }
  commutes' k x := by
    cases x; change saMul ⟨k, k, 0, 0, 0⟩ _ = saMul _ ⟨k, k, 0, 0, 0⟩
    simp only [saMul, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  smul_def' k x := by
    cases x; change saSmul k _ = saMul ⟨k, k, 0, 0, 0⟩ _
    simp only [saSmul, saMul, StringAlg.mk.injEq]; exact ⟨trivial, trivial, by ring, by ring, by ring⟩

/-- A left `A`-module is indecomposable if it is nontrivial and has no nontrivial direct-sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- The `K`-vector space of 1-cocycles (derivations `A -> Hom_K(M, N)`). -/
abbrev Cocycles (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M N : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N] :
    Submodule K (A →ₗ[K] (M →ₗ[K] N)) where
  carrier := {δ | ∀ (x y : A) (m : M), δ (x * y) m = x • δ y m + δ x (y • m)}
  zero_mem' _ _ _ := by simp
  add_mem' {δ₁ δ₂} h₁ h₂ x y m := by
    simp only [LinearMap.add_apply, h₁ x y m, h₂ x y m, smul_add]
    abel
  smul_mem' c {δ} h x y m := by
    simp only [LinearMap.smul_apply, h x y m, smul_add, smul_comm c x]

/-- The `K`-subspace of 1-coboundaries (inner derivations) inside `Cocycles`. -/
abbrev Coboundaries (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M N : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N] :
    Submodule K (Cocycles K A M N) where
  carrier := {δ | ∃ f : M →ₗ[K] N, ∀ (x : A) (m : M), δ.1 x m = x • f m - f (x • m)}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := fun {δ₁ δ₂} ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨f₁ + f₂, fun x m => by
    simp only [Submodule.coe_add, LinearMap.add_apply, hf₁ x m, hf₂ x m, smul_add]
    abel⟩
  smul_mem' := fun c {δ} ⟨f, hf⟩ => ⟨c • f, fun x m => by
    simp only [SetLike.val_smul, LinearMap.smul_apply, hf x m, smul_sub, smul_comm c x]⟩

/-- First Ext group `Ext^1_A(M, N)` over a field `K`, realized as 1-cocycles modulo
1-coboundaries. -/
abbrev Ext1 (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M N : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N] : Type :=
  ↥(Cocycles K A M N) ⧸ (Coboundaries K A M N)

/-- Over every field `K`, `StringAlg K` is a connected 5-dimensional representation-finite string
algebra for which the Ext^1 inequality fails on a pair of finite-dimensional indecomposable
modules. -/
theorem main :
    ∀ (K : Type) [Field K],
      Module.finrank K (StringAlg K) = 5 ∧
      (∀ z : StringAlg K, (∀ x, z * x = x * z) → z * z = z → z = 0 ∨ z = 1) ∧
      (∃ (n : ℕ) (Rep : Fin n → Type)
          (_ : ∀ i, AddCommGroup (Rep i)) (_ : ∀ i, Module K (Rep i))
          (_ : ∀ i, Module (StringAlg K) (Rep i))
          (_ : ∀ i, IsScalarTower K (StringAlg K) (Rep i)),
        (∀ i, Module.Finite K (Rep i)) ∧
        (∀ (M : Type) [AddCommGroup M] [Module K M] [Module (StringAlg K) M]
            [IsScalarTower K (StringAlg K) M],
          Module.Finite K M → IsIndecomposable (StringAlg K) M →
          ∃ i : Fin n, Nonempty (M ≃ₗ[StringAlg K] Rep i))) ∧
      (∃ (M N : Type)
          (_ : AddCommGroup M) (_ : Module K M) (_ : Module (StringAlg K) M)
          (_ : IsScalarTower K (StringAlg K) M)
          (_ : AddCommGroup N) (_ : Module K N) (_ : Module (StringAlg K) N)
          (_ : IsScalarTower K (StringAlg K) N),
        Module.Finite K M ∧ Module.Finite K N ∧
        IsIndecomposable (StringAlg K) M ∧ IsIndecomposable (StringAlg K) N ∧
        Module.finrank K (Ext1 K (StringAlg K) M N) <
          min (Module.finrank K (Ext1 K (StringAlg K) M M))
              (Module.finrank K (Ext1 K (StringAlg K) N N))) := by
  sorry

end OMA.S_mo_405366
