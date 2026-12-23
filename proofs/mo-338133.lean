import OMAStatements.S_mo_338133
import Mathlib

namespace OMA_mo_338133

open CategoryTheory

universe u

section Kronecker

variable (K : Type u) [Field K]

/-- The 4-dimensional Kronecker path algebra over `K`:
`(d₁, d₂, x, y)` represents `d₁ e₁ + d₂ e₂ + x α + y β` with `e₂ α e₁ = α`, `e₂ β e₁ = β`. -/
private def KAlg : Type u := K × K × K × K

private instance : AddCommGroup (KAlg K) := inferInstanceAs (AddCommGroup (K × K × K × K))

private def kalgMul (a b : KAlg K) : KAlg K :=
  (a.1 * b.1, a.2.1 * b.2.1, a.2.1 * b.2.2.1 + a.2.2.1 * b.1, a.2.1 * b.2.2.2 + a.2.2.2 * b.1)

private def kalgOne : KAlg K := (1, 1, 0, 0)

private instance : Ring (KAlg K) :=
  { (inferInstance : AddCommGroup (KAlg K)) with
    mul := kalgMul K
    one := kalgOne K
    left_distrib := fun a b c => by
      rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases c with ⟨c1, c2, cx, cy⟩
      change ((a1 * (b1 + c1), a2 * (b2 + c2), a2 * (bx + cx) + ax * (b1 + c1),
        a2 * (by_ + cy) + ay * (b1 + c1)) : K × K × K × K) =
        (a1 * b1 + a1 * c1, a2 * b2 + a2 * c2,
        (a2 * bx + ax * b1) + (a2 * cx + ax * c1), (a2 * by_ + ay * b1) + (a2 * cy + ay * c1))
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    right_distrib := fun a b c => by
      rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases c with ⟨c1, c2, cx, cy⟩
      change (((a1 + b1) * c1, (a2 + b2) * c2, (a2 + b2) * cx + (ax + bx) * c1,
        (a2 + b2) * cy + (ay + by_) * c1) : K × K × K × K) =
        (a1 * c1 + b1 * c1, a2 * c2 + b2 * c2,
        (a2 * cx + ax * c1) + (b2 * cx + bx * c1), (a2 * cy + ay * c1) + (b2 * cy + by_ * c1))
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    zero_mul := fun a => by
      rcases a with ⟨a1, a2, ax, ay⟩
      change ((0 * a1, 0 * a2, 0 * ax + 0 * a1, 0 * ay + 0 * a1) : K × K × K × K) = (0, 0, 0, 0)
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    mul_zero := fun a => by
      rcases a with ⟨a1, a2, ax, ay⟩
      change ((a1 * 0, a2 * 0, a2 * 0 + ax * 0, a2 * 0 + ay * 0) : K × K × K × K) = (0, 0, 0, 0)
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    mul_assoc := fun a b c => by
      rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases c with ⟨c1, c2, cx, cy⟩
      change (((a1 * b1) * c1, (a2 * b2) * c2, (a2 * b2) * cx + (a2 * bx + ax * b1) * c1,
        (a2 * b2) * cy + (a2 * by_ + ay * b1) * c1) : K × K × K × K) =
        (a1 * (b1 * c1), a2 * (b2 * c2), a2 * (b2 * cx + bx * c1) + ax * (b1 * c1),
        a2 * (b2 * cy + by_ * c1) + ay * (b1 * c1))
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    one_mul := fun a => by
      rcases a with ⟨a1, a2, ax, ay⟩
      change ((1 * a1, 1 * a2, 1 * ax + 0 * a1, 1 * ay + 0 * a1) : K × K × K × K) = (a1, a2, ax, ay)
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    mul_one := fun a => by
      rcases a with ⟨a1, a2, ax, ay⟩
      change ((a1 * 1, a2 * 1, a2 * 0 + ax * 1, a2 * 0 + ay * 1) : K × K × K × K) = (a1, a2, ax, ay)
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩ }

private instance : Algebra K (KAlg K) where
  algebraMap := {
    toFun := fun k => (k, k, 0, 0)
    map_one' := rfl
    map_mul' := fun a b => by
      change ((a * b, a * b, (0 : K), (0 : K)) : K × K × K × K) =
        (a * b, a * b, a * 0 + 0 * b, a * 0 + 0 * b)
      simp
    map_zero' := rfl
    map_add' := fun a b => by
      change ((a + b, a + b, (0 : K), (0 : K)) : K × K × K × K) = (a + b, a + b, 0 + 0, 0 + 0)
      simp
  }
  smul := fun k a => (k * a.1, k * a.2.1, k * a.2.2.1, k * a.2.2.2)
  commutes' := fun k a => by
    rcases a with ⟨a1, a2, ax, ay⟩
    change ((k * a1, k * a2, k * ax + 0 * a1, k * ay + 0 * a1) : K × K × K × K) =
      (a1 * k, a2 * k, a2 * 0 + ax * k, a2 * 0 + ay * k)
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  smul_def' := fun k a => by
    rcases a with ⟨a1, a2, ax, ay⟩
    change ((k * a1, k * a2, k * ax, k * ay) : K × K × K × K) =
      (k * a1, k * a2, k * ax + 0 * a1, k * ay + 0 * a1)
    simp

private def algEquivFin4 : KAlg K ≃ₗ[K] (Fin 4 → K) where
  toFun a := ![a.1, a.2.1, a.2.2.1, a.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv a := by rcases a with ⟨a1, a2, ax, ay⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩
    ext i; fin_cases i <;> rfl
  map_smul' k a := by
    rcases a with ⟨a1, a2, ax, ay⟩
    ext i; fin_cases i <;> rfl

private lemma alg_finiteDimensional : FiniteDimensional K (KAlg K) :=
  (algEquivFin4 K).symm.finiteDimensional

private lemma alg_finrank : Module.finrank K (KAlg K) = 4 := by
  rw [(algEquivFin4 K).finrank_eq, Module.finrank_fin_fun]

/-- Left projective ideal `P₁ = A e₂` (1-dimensional over `K`). -/
private def KP1 : Type u := K

private def kp1ToK (m : KP1 K) : K := m
private def kp1OfK (x : K) : KP1 K := x

private instance : AddCommGroup (KP1 K) := inferInstanceAs (AddCommGroup K)

private instance : Module (KAlg K) (KP1 K) where
  smul a m := kp1OfK K (a.2.1 * kp1ToK K m)
  one_smul m := one_mul (kp1ToK K m)
  mul_smul a b m := mul_assoc a.2.1 b.2.1 (kp1ToK K m)
  smul_zero a := mul_zero a.2.1
  smul_add a m n := mul_add a.2.1 (kp1ToK K m) (kp1ToK K n)
  add_smul a b m := add_mul a.2.1 b.2.1 (kp1ToK K m)
  zero_smul m := zero_mul (kp1ToK K m)

/-- Left projective ideal `P₂ = A e₁` (3-dimensional over `K`). -/
private def KP2 : Type u := K × K × K

private instance : AddCommGroup (KP2 K) := inferInstanceAs (AddCommGroup (K × K × K))

private instance : Module (KAlg K) (KP2 K) where
  smul a m := (a.1 * m.1, a.2.1 * m.2.1 + a.2.2.1 * m.1, a.2.1 * m.2.2 + a.2.2.2 * m.1)
  one_smul m := by
    rcases m with ⟨m1, mx, my⟩
    change ((1 * m1, 1 * mx + 0 * m1, 1 * my + 0 * m1) : K × K × K) = (m1, mx, my)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  mul_smul a b m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases m with ⟨m1, mx, my⟩
    change (((a1 * b1) * m1, (a2 * b2) * mx + (a2 * bx + ax * b1) * m1,
      (a2 * b2) * my + (a2 * by_ + ay * b1) * m1) : K × K × K) =
      (a1 * (b1 * m1), a2 * (b2 * mx + bx * m1) + ax * (b1 * m1),
      a2 * (b2 * my + by_ * m1) + ay * (b1 * m1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  smul_zero a := by
    rcases a with ⟨a1, a2, ax, ay⟩
    change ((a1 * 0, a2 * 0 + ax * 0, a2 * 0 + ay * 0) : K × K × K) = (0, 0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  smul_add a m n := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases m with ⟨m1, mx, my⟩; rcases n with ⟨n1, nx, ny⟩
    change ((a1 * (m1 + n1), a2 * (mx + nx) + ax * (m1 + n1), a2 * (my + ny) + ay * (m1 + n1)) : K × K × K) =
      (a1 * m1 + a1 * n1, (a2 * mx + ax * m1) + (a2 * nx + ax * n1),
      (a2 * my + ay * m1) + (a2 * ny + ay * n1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  add_smul a b m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases m with ⟨m1, mx, my⟩
    change (((a1 + b1) * m1, (a2 + b2) * mx + (ax + bx) * m1, (a2 + b2) * my + (ay + by_) * m1) : K × K × K) =
      (a1 * m1 + b1 * m1, (a2 * mx + ax * m1) + (b2 * mx + bx * m1),
      (a2 * my + ay * m1) + (b2 * my + by_ * m1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  zero_smul m := by
    rcases m with ⟨m1, mx, my⟩
    change ((0 * m1, 0 * mx + 0 * m1, 0 * my + 0 * m1) : K × K × K) = (0, 0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- The 2-dimensional uniserial module `M = P₂ / K·β`. -/
private def KMod : Type u := K × K

private instance : AddCommGroup (KMod K) := inferInstanceAs (AddCommGroup (K × K))

private instance : Module K (KMod K) := inferInstanceAs (Module K (K × K))

private instance : Module (KAlg K) (KMod K) where
  smul a m := (a.1 * m.1, a.2.1 * m.2 + a.2.2.1 * m.1)
  one_smul m := by
    rcases m with ⟨v1, v2⟩
    change ((1 * v1, 1 * v2 + 0 * v1) : K × K) = (v1, v2)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩
  mul_smul a b m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases m with ⟨v1, v2⟩
    change (((a1 * b1) * v1, (a2 * b2) * v2 + (a2 * bx + ax * b1) * v1) : K × K) =
      (a1 * (b1 * v1), a2 * (b2 * v2 + bx * v1) + ax * (b1 * v1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩
  smul_zero a := by
    rcases a with ⟨a1, a2, ax, ay⟩
    change ((a1 * 0, a2 * 0 + ax * 0) : K × K) = (0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩
  smul_add a m n := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases m with ⟨u1, u2⟩; rcases n with ⟨w1, w2⟩
    change ((a1 * (u1 + w1), a2 * (u2 + w2) + ax * (u1 + w1)) : K × K) =
      (a1 * u1 + a1 * w1, (a2 * u2 + ax * u1) + (a2 * w2 + ax * w1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩
  add_smul a b m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases m with ⟨v1, v2⟩
    change (((a1 + b1) * v1, (a2 + b2) * v2 + (ax + bx) * v1) : K × K) =
      (a1 * v1 + b1 * v1, (a2 * v2 + ax * v1) + (b2 * v2 + bx * v1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩
  zero_smul m := by
    rcases m with ⟨v1, v2⟩
    change ((0 * v1, 0 * v2 + 0 * v1) : K × K) = (0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩

private instance : IsScalarTower K (KAlg K) (KMod K) where
  smul_assoc k a m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases m with ⟨v1, v2⟩
    change (((k * a1) * v1, (k * a2) * v2 + (k * ax) * v1) : K × K) =
      (k * (a1 * v1), k * (a2 * v2 + ax * v1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring⟩

private def modEquivFin2 : KMod K ≃ₗ[K] (Fin 2 → K) where
  toFun m := ![m.1, m.2]
  invFun v := (v 0, v 1)
  left_inv m := by rcases m with ⟨v1, v2⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' m n := by
    rcases m with ⟨u1, u2⟩; rcases n with ⟨w1, w2⟩
    ext i; fin_cases i <;> rfl
  map_smul' k m := by
    rcases m with ⟨v1, v2⟩
    ext i; fin_cases i <;> rfl

private lemma mod_finrank : Module.finrank K (KMod K) = 2 := by
  rw [(modEquivFin2 K).finrank_eq, Module.finrank_fin_fun]

/-- The 4-dimensional nonsplit self-extension `0 → M → E → M → 0`. -/
private def KExt : Type u := K × K × K × K

private instance : AddCommGroup (KExt K) := inferInstanceAs (AddCommGroup (K × K × K × K))

private instance : Module (KAlg K) (KExt K) where
  smul a e :=
    (a.1 * e.1, a.2.1 * e.2.1 + a.2.2.1 * e.1 + a.2.2.2 * e.2.2.1,
     a.1 * e.2.2.1, a.2.1 * e.2.2.2 + a.2.2.1 * e.2.2.1)
  one_smul e := by
    rcases e with ⟨u1, u2, w1, w2⟩
    change ((1 * u1, 1 * u2 + 0 * u1 + 0 * w1, 1 * w1, 1 * w2 + 0 * w1) : K × K × K × K) =
      (u1, u2, w1, w2)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  mul_smul a b e := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases e with ⟨u1, u2, w1, w2⟩
    change (((a1 * b1) * u1,
      (a2 * b2) * u2 + (a2 * bx + ax * b1) * u1 + (a2 * by_ + ay * b1) * w1,
      (a1 * b1) * w1, (a2 * b2) * w2 + (a2 * bx + ax * b1) * w1) : K × K × K × K) =
      (a1 * (b1 * u1),
      a2 * (b2 * u2 + bx * u1 + by_ * w1) + ax * (b1 * u1) + ay * (b1 * w1),
      a1 * (b1 * w1), a2 * (b2 * w2 + bx * w1) + ax * (b1 * w1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  smul_zero a := by
    rcases a with ⟨a1, a2, ax, ay⟩
    change ((a1 * 0, a2 * 0 + ax * 0 + ay * 0, a1 * 0, a2 * 0 + ax * 0) : K × K × K × K) =
      (0, 0, 0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  smul_add a e₁ e₂ := by
    rcases a with ⟨a1, a2, ax, ay⟩
    rcases e₁ with ⟨u1, u2, w1, w2⟩; rcases e₂ with ⟨u1', u2', w1', w2'⟩
    change ((a1 * (u1 + u1'), a2 * (u2 + u2') + ax * (u1 + u1') + ay * (w1 + w1'),
      a1 * (w1 + w1'), a2 * (w2 + w2') + ax * (w1 + w1')) : K × K × K × K) =
      (a1 * u1 + a1 * u1',
      (a2 * u2 + ax * u1 + ay * w1) + (a2 * u2' + ax * u1' + ay * w1'),
      a1 * w1 + a1 * w1', (a2 * w2 + ax * w1) + (a2 * w2' + ax * w1'))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  add_smul a b e := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩; rcases e with ⟨u1, u2, w1, w2⟩
    change (((a1 + b1) * u1, (a2 + b2) * u2 + (ax + bx) * u1 + (ay + by_) * w1,
      (a1 + b1) * w1, (a2 + b2) * w2 + (ax + bx) * w1) : K × K × K × K) =
      (a1 * u1 + b1 * u1,
      (a2 * u2 + ax * u1 + ay * w1) + (b2 * u2 + bx * u1 + by_ * w1),
      a1 * w1 + b1 * w1, (a2 * w2 + ax * w1) + (b2 * w2 + bx * w1))
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  zero_smul e := by
    rcases e with ⟨u1, u2, w1, w2⟩
    change ((0 * u1, 0 * u2 + 0 * u1 + 0 * w1, 0 * w1, 0 * w2 + 0 * w1) : K × K × K × K) =
      (0, 0, 0, 0)
    simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mod_isUniserial :
    OMA.S_mo_338133.IsUniserial (ModuleCat.of (KAlg K) (KMod K)) := by
  intro U V
  have hclass : ∀ W : Submodule (KAlg K) (KMod K),
      W = ⊥ ∨ (∀ m : KMod K, m ∈ W ↔ m.1 = 0) ∨ W = ⊤ := by
    intro W
    by_cases h1 : ∃ m ∈ W, m.1 ≠ 0
    · right; right
      obtain ⟨m, hmW, hm1⟩ := h1
      rcases m with ⟨m1, m2⟩
      dsimp only at hm1
      rw [eq_top_iff]
      intro w _
      rcases w with ⟨w1, w2⟩
      let e1 : KMod K := (1, 0)
      let e2 : KMod K := (0, 1)
      let m0 : KMod K := (m1, m2)
      have hm0W : m0 ∈ W := hmW
      have he1 : e1 ∈ W := by
        let a : KAlg K := (m1⁻¹, 0, 0, 0)
        have hsm := W.smul_mem a hm0W
        have heq : a • m0 = e1 := by
          change ((m1⁻¹ * m1, 0 * m2 + 0 * m1) : K × K) = (1, 0)
          simp [inv_mul_cancel₀ hm1]
        rwa [heq] at hsm
      have he2 : e2 ∈ W := by
        let a : KAlg K := (0, 0, m1⁻¹, 0)
        have hsm := W.smul_mem a hm0W
        have heq : a • m0 = e2 := by
          change ((0 * m1, 0 * m2 + m1⁻¹ * m1) : K × K) = (0, 1)
          simp [inv_mul_cancel₀ hm1]
        rwa [heq] at hsm
      let v1 : KMod K := (w1, 0)
      let v2 : KMod K := (0, w2)
      have hw1 : v1 ∈ W := by
        let a : KAlg K := (w1, 0, 0, 0)
        have hsm := W.smul_mem a he1
        have heq : a • e1 = v1 := by
          change ((w1 * 1, 0 * 0 + 0 * 1) : K × K) = (w1, 0)
          simp
        rwa [heq] at hsm
      have hw2 : v2 ∈ W := by
        let a : KAlg K := (0, w2, 0, 0)
        have hsm := W.smul_mem a he2
        have heq : a • e2 = v2 := by
          change ((0 * 0, w2 * 1 + 0 * 0) : K × K) = (0, w2)
          simp
        rwa [heq] at hsm
      have hadd : ((w1, w2) : KMod K) = v1 + v2 := by
        change ((w1, w2) : K × K) = (w1 + 0, 0 + w2)
        simp
      rw [hadd]
      exact W.add_mem hw1 hw2
    · push Not at h1
      by_cases h2 : ∃ m ∈ W, m.2 ≠ 0
      · right; left
        obtain ⟨m, hmW, hm2⟩ := h2
        rcases m with ⟨m1, m2⟩
        dsimp only at hm2
        let e2 : KMod K := (0, 1)
        let m0 : KMod K := (m1, m2)
        have hm0W : m0 ∈ W := hmW
        have he2 : e2 ∈ W := by
          let a : KAlg K := (0, m2⁻¹, 0, 0)
          have hsm := W.smul_mem a hm0W
          have heq : a • m0 = e2 := by
            change ((0 * m1, m2⁻¹ * m2 + 0 * m1) : K × K) = (0, 1)
            simp [inv_mul_cancel₀ hm2]
          rwa [heq] at hsm
        intro ⟨w1, w2⟩
        constructor
        · exact h1 (w1, w2)
        · intro hw1
          dsimp only at hw1
          subst hw1
          let a : KAlg K := (0, w2, 0, 0)
          have hsm := W.smul_mem a he2
          have heq : a • e2 = ((0, w2) : KMod K) := by
            change ((0 * 0, w2 * 1 + 0 * 0) : K × K) = (0, w2)
            simp
          rwa [heq] at hsm
      · push Not at h2
        left
        rw [eq_bot_iff]
        intro ⟨w1, w2⟩ hw
        have hw1 := h1 (w1, w2) hw
        have hw2 := h2 (w1, w2) hw
        dsimp only at hw1 hw2
        change ((w1, w2) : K × K) = (0, 0)
        simp [hw1, hw2]
  rcases hclass U with rfl | hU | rfl
  · exact Or.inl bot_le
  · rcases hclass V with rfl | hV | rfl
    · exact Or.inr bot_le
    · left
      intro w hw
      exact (hV w).mpr ((hU w).mp hw)
    · exact Or.inl le_top
  · exact Or.inr le_top

private def extIncl : KMod K →ₗ[KAlg K] KExt K where
  toFun m := (m.1, m.2, 0, 0)
  map_add' m n := by
    rcases m with ⟨u1, u2⟩; rcases n with ⟨w1, w2⟩
    change ((u1 + w1, u2 + w2, (0 : K), (0 : K)) : K × K × K × K) = (u1 + w1, u2 + w2, 0 + 0, 0 + 0)
    simp
  map_smul' a m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases m with ⟨v1, v2⟩
    change ((a1 * v1, a2 * v2 + ax * v1, (0 : K), (0 : K)) : K × K × K × K) =
      (a1 * v1, a2 * v2 + ax * v1 + ay * 0, a1 * 0, a2 * 0 + ax * 0)
    simp

private def extProj : KExt K →ₗ[KAlg K] KMod K where
  toFun e := (e.2.2.1, e.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma mod_hasNonsplitSelfExtension :
    OMA.S_mo_338133.HasNonsplitSelfExtension (ModuleCat.of (KAlg K) (KMod K)) := by
  refine ⟨ModuleCat.of (KAlg K) (KExt K), extIncl K, extProj K, ?_, ?_, ?_, ?_⟩
  · intro ⟨u1, u2⟩ ⟨w1, w2⟩ h
    change ((u1, u2, (0 : K), (0 : K)) : K × K × K × K) = (w1, w2, 0, 0) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · intro ⟨v1, v2⟩
    exact ⟨(0, 0, v1, v2), rfl⟩
  · ext ⟨u1, u2, w1, w2⟩
    constructor
    · rintro ⟨⟨v1, v2⟩, h⟩
      change ((v1, v2, (0 : K), (0 : K)) : K × K × K × K) = (u1, u2, w1, w2) at h
      simp only [Prod.mk.injEq] at h
      change ((w1, w2) : K × K) = (0, 0)
      simp [← h.2.2.1, ← h.2.2.2]
    · intro h
      change ((w1, w2) : K × K) = (0, 0) at h
      simp only [Prod.mk.injEq] at h
      refine ⟨(u1, u2), ?_⟩
      change ((u1, u2, (0 : K), (0 : K)) : K × K × K × K) = (u1, u2, w1, w2)
      simp [h.1, h.2]
  · rintro ⟨s, hs⟩
    let m0 : KMod K := (1, 0)
    let e : KExt K := s m0
    have heq : extProj K e = m0 := LinearMap.congr_fun hs m0
    have hw1 : e.2.2.1 = 1 := congrArg Prod.fst heq
    let β : KAlg K := (0, 0, 0, 1)
    have hβm : β • m0 = 0 := by
      change (((0 : K) * 1, 0 * 0 + 0 * 1) : K × K) = (0, 0)
      simp
    have h0 : β • e = 0 := by
      have hmap := s.map_smul β m0
      rw [hβm, map_zero] at hmap
      exact hmap.symm
    have hcontra : (1 : K) = 0 := by
      have hu2 := congrArg (fun p : KExt K => p.2.1) h0
      change 0 * e.2.1 + 0 * e.1 + 1 * e.2.2.1 = 0 at hu2
      rw [hw1] at hu2
      simp at hu2
    exact one_ne_zero hcontra

private lemma not_projective_mod :
    ¬ Projective (ModuleCat.of (KAlg K) (KMod K)) := by
  intro hP
  obtain ⟨E, _, q, _, hq_surj, _, hnosplit⟩ := mod_hasNonsplitSelfExtension K
  let qHom : E ⟶ ModuleCat.of (KAlg K) (KMod K) := ModuleCat.ofHom q
  have hEpi : Epi qHom := (ModuleCat.epi_iff_surjective qHom).mpr hq_surj
  obtain ⟨sHom, hsHom⟩ := Projective.factors (𝟙 (ModuleCat.of (KAlg K) (KMod K))) qHom
  refine hnosplit ⟨sHom.hom, ?_⟩
  ext m
  have h := ConcreteCategory.congr_hom hsHom m
  simpa [qHom] using h

private def p1Incl : KP1 K →ₗ[KAlg K] KAlg K where
  toFun m := (0, kp1ToK K m, 0, 0)
  map_add' m n := by
    change ((0 : K), kp1ToK K m + kp1ToK K n, (0 : K), (0 : K)) =
      (0 + 0, kp1ToK K m + kp1ToK K n, 0 + 0, 0 + 0)
    simp
  map_smul' a m := by
    rcases a with ⟨a1, a2, ax, ay⟩
    change (((0 : K), a2 * kp1ToK K m, (0 : K), (0 : K)) : K × K × K × K) =
      (a1 * 0, a2 * kp1ToK K m, a2 * 0 + ax * 0, a2 * 0 + ay * 0)
    simp

private def p1Retr : KAlg K →ₗ[KAlg K] KP1 K where
  toFun a := kp1OfK K a.2.1
  map_add' _ _ := rfl
  map_smul' a b := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases b with ⟨b1, b2, bx, by_⟩
    rfl

private def p2Incl : KP2 K →ₗ[KAlg K] KAlg K where
  toFun m := (m.1, 0, m.2.1, m.2.2)
  map_add' m n := by
    rcases m with ⟨m1, mx, my⟩; rcases n with ⟨n1, nx, ny⟩
    change ((m1 + n1, (0 : K), mx + nx, my + ny) : K × K × K × K) =
      (m1 + n1, 0 + 0, mx + nx, my + ny)
    simp
  map_smul' a m := by
    rcases a with ⟨a1, a2, ax, ay⟩; rcases m with ⟨m1, mx, my⟩
    change ((a1 * m1, (0 : K), a2 * mx + ax * m1, a2 * my + ay * m1) : K × K × K × K) =
      (a1 * m1, a2 * 0, a2 * mx + ax * m1, a2 * my + ay * m1)
    simp

private def p2Retr : KAlg K →ₗ[KAlg K] KP2 K where
  toFun a := (a.1, a.2.2.1, a.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def resF : KP1 K →ₗ[KAlg K] KP2 K where
  toFun m := (0, 0, kp1ToK K m)
  map_add' m n := by
    change (((0 : K), (0 : K), kp1ToK K m + kp1ToK K n) : K × K × K) =
      (0 + 0, 0 + 0, kp1ToK K m + kp1ToK K n)
    simp
  map_smul' a m := by
    rcases a with ⟨a1, a2, ax, ay⟩
    change (((0 : K), (0 : K), a2 * kp1ToK K m) : K × K × K) =
      (a1 * 0, a2 * 0 + ax * 0, a2 * kp1ToK K m + ay * 0)
    simp

private def resG : KP2 K →ₗ[KAlg K] KMod K where
  toFun m := (m.1, m.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projective_alg : Projective (ModuleCat.of (KAlg K) (KAlg K)) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit (KAlg K))

private lemma hasProjDimLT_p1 :
    HasProjectiveDimensionLT (ModuleCat.of (KAlg K) (KP1 K)) 1 := by
  have : Projective (ModuleCat.of (KAlg K) (KAlg K)) := projective_alg K
  have hret : Retract (ModuleCat.of (KAlg K) (KP1 K)) (ModuleCat.of (KAlg K) (KAlg K)) := {
    i := ModuleCat.ofHom (p1Incl K)
    r := ModuleCat.ofHom (p1Retr K)
    retract := by
      ext m
      change p1Retr K (p1Incl K m) = m
      rfl
  }
  exact hret.hasProjectiveDimensionLT 1

private lemma projective_p2 : Projective (ModuleCat.of (KAlg K) (KP2 K)) := by
  have : Projective (ModuleCat.of (KAlg K) (KAlg K)) := projective_alg K
  have hret : Retract (ModuleCat.of (KAlg K) (KP2 K)) (ModuleCat.of (KAlg K) (KAlg K)) := {
    i := ModuleCat.ofHom (p2Incl K)
    r := ModuleCat.ofHom (p2Retr K)
    retract := by
      ext m
      change p2Retr K (p2Incl K m) = m
      rfl
  }
  have hlt : HasProjectiveDimensionLT (ModuleCat.of (KAlg K) (KP2 K)) 1 :=
    hret.hasProjectiveDimensionLT 1
  exact projective_iff_hasProjectiveDimensionLT_one.mpr hlt

private lemma mod_projectiveDimension :
    projectiveDimension (ModuleCat.of (KAlg K) (KMod K)) = 1 := by
  let S : ShortComplex (ModuleCat.{u} (KAlg K)) :=
    ShortComplex.mk (ModuleCat.ofHom (resF K)) (ModuleCat.ofHom (resG K)) (by
      ext m
      change resG K (resF K m) = 0
      rfl)
  have hMono : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr fun m₁ m₂ h => by
    change (((0 : K), (0 : K), kp1ToK K m₁) : K × K × K) = (0, 0, kp1ToK K m₂) at h
    exact congrArg (fun p : K × K × K => p.2.2) h
  have hEpi : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr fun ⟨v1, v2⟩ =>
    ⟨(v1, v2, 0), rfl⟩
  have hExact : S.Exact := (ShortComplex.moduleCat_exact_iff S).mpr fun ⟨d1, x, y⟩ hm => by
    change ((d1, x) : K × K) = (0, 0) at hm
    simp only [Prod.mk.injEq] at hm
    refine ⟨kp1OfK K y, ?_⟩
    change (((0 : K), (0 : K), y) : K × K × K) = (d1, x, y)
    simp [hm.1, hm.2]
  have hSE : S.ShortExact := ShortComplex.ShortExact.mk hExact
  have hle1 : projectiveDimension (ModuleCat.of (KAlg K) (KMod K)) ≤ 1 := by
    change projectiveDimension S.X₃ ≤ (1 : ℕ)
    rw [projectiveDimension_le_iff]
    change HasProjectiveDimensionLT S.X₃ (0 + 2)
    rw [hSE.hasProjectiveDimensionLT_X₃_iff 0 (projective_p2 K)]
    exact hasProjDimLT_p1 K
  have hge1 : (1 : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of (KAlg K) (KMod K)) := by
    change ((1 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of (KAlg K) (KMod K))
    rw [projectiveDimension_ge_iff, ← projective_iff_hasProjectiveDimensionLT_one]
    exact not_projective_mod K
  exact le_antisymm hle1 hge1

end Kronecker

private lemma solution_aux :
    ∀ (K : Type u) [Field K],
      ∃ (A : Type u) (r : Ring A),
        letI := r
        ∃ a : Algebra K A,
          letI := a
          ∃ (M : ModuleCat.{u} A) (m : Module K M),
            letI := m
            IsScalarTower K A M ∧ FiniteDimensional K A ∧
            Module.finrank K A = 4 ∧ Module.finrank K M = 2 ∧
            OMA.S_mo_338133.IsUniserial M ∧ OMA.S_mo_338133.HasNonsplitSelfExtension M ∧
            projectiveDimension M = 1 := by
  intro K _
  exact ⟨KAlg K, inferInstance, inferInstance, ModuleCat.of (KAlg K) (KMod K), inferInstance,
    inferInstance, alg_finiteDimensional K, alg_finrank K, mod_finrank K,
    mod_isUniserial K, mod_hasNonsplitSelfExtension K, mod_projectiveDimension K⟩

end OMA_mo_338133

theorem OMA.solution : type_of% @OMA.S_mo_338133.main := OMA_mo_338133.solution_aux
