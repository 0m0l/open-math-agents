import OMAStatements.S_mo_288257
import Mathlib

namespace OMA_H_S
open OMA.S_mo_288257
open scoped InnerProductSpace

lemma core {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hR : IsAlgCurvatureTensor R) (hS : IsAlgCurvatureTensor S)
    (h : ∀ x y, R x y y x = S x y y x) : R = S := by
  obtain ⟨a1, a2, a3, a4⟩ := hR
  obtain ⟨b1, b2, b3, b4⟩ := hS
  let D : V → V → V → V → ℝ := fun x y z w => R x y z w - S x y z w
  have dv : ∀ x y z w, D x y z w = R x y z w - S x y z w := fun _ _ _ _ => rfl
  have dA : ∀ a b y z w, D (a+b) y z w = D a y z w + D b y z w := fun a b y z w => by simp only [dv, map_add, LinearMap.add_apply]; ring
  have dB : ∀ x a b z w, D x (a+b) z w = D x a z w + D x b z w := fun x a b z w => by simp only [dv, map_add, LinearMap.add_apply]; ring
  have dC : ∀ x y a b w, D x y (a+b) w = D x y a w + D x y b w := fun x y a b w => by simp only [dv, map_add, LinearMap.add_apply]; ring
  have dE : ∀ x y z a b, D x y z (a+b) = D x y z a + D x y z b := fun x y z a b => by simp only [dv, map_add]; ring
  have nA : ∀ a y z w, D (-a) y z w = -D a y z w := fun a y z w => by
          have e := dA a (-a) y z w
          have o : D 0 y z w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
  have nB : ∀ x a z w, D x (-a) z w = -D x a z w := fun x a z w => by
          have e := dB x a (-a) z w
          have o : D x 0 z w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
  have nC : ∀ x y a w, D x y (-a) w = -D x y a w := fun x y a w => by
          have e := dC x y a (-a) w
          have o : D x y 0 w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
  have nE : ∀ x y z a, D x y z (-a) = -D x y z a := fun x y z a => by
          have e := dE x y z a (-a)
          have o : D x y z 0 = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
  have s1 : ∀ x y z w, D x y z w = -D y x z w := fun x y z w => by
    rw [dv, dv, a1 x y, b1 x y]; ring
  have s2 : ∀ x y z w, D x y z w = -D x y w z := fun x y z w => by
    rw [dv, dv, a2 x y z, b2 x y z]; ring
  have s3 : ∀ x y z w, D x y z w = D z w x y := fun x y z w => by
    rw [dv, dv, a3 x y, b3 x y]
  have s4 : ∀ x y z w, D x y z w + D y z x w + D z x y w = 0 := fun x y z w => by
    rw [dv, dv, dv]; linarith [a4 x y z w, b4 x y z w]
  have h0 : ∀ x y, D x y y x = 0 := fun x y => by rw [dv, h]; ring
  have h1 : ∀ x y z, D x y y z = 0 := by
    intro x y z
    have e := h0 (x+z) y
    simp only [dA, dB, dC, dE] at e
    have : D z y y x = D x y y z := by
      rw [s3, s1, s2]; ring
    linarith [h0 x y, h0 z y]
  have h2 : ∀ x y w z, D x y w z + D x w y z = 0 := by
    intro x y w z
    have e := h1 x (y+w) z
    simp only [dA, dB, dC, dE] at e
    linarith [h1 x y z, h1 x w z]
  have z : ∀ x y z w, D x y z w = 0 := by
    intro x y z w
    have B := s4 x y z w
    have e1 : D y z x w = D z x y w := by
      have := h2 z y x w
      linarith [s1 y z x w]
    have e2 : D z x y w = D x y z w := by
      have := h2 x z y w
      linarith [s1 z x y w]
    linarith
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro u
  apply LinearMap.ext; intro w
  have := z x y u w
  rw [dv] at this
  linarith

end OMA_H_S

open OMA.S_mo_288257 OMA_H_S
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_288257.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ R S hR hS h
    refine core R S hR hS (fun x y => ?_)
    by_cases g : ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 = 0
    · have zz : ∀ T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsAlgCurvatureTensor T → T x y y x = 0 := by
        intro T hT
        have self : ∀ a c d, T a a c d = 0 := fun a c d => by linarith [hT.1 a a c d]
        by_cases hx : x = 0
        · simp [hx]
        have key : (‖x‖^2) • y - ⟪x, y⟫_ℝ • x = 0 := by
          rw [← inner_self_eq_zero (𝕜 := ℝ)]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm x y]
          rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y]
          linear_combination (‖x‖^2) * g
        have n : ‖x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
        have hy : y = ((‖x‖^2)⁻¹ * ⟪x, y⟫_ℝ) • x := by
          rw [mul_smul, ← sub_eq_zero.1 key, inv_smul_smul₀ n]
        rw [hy]
        simp [self]
      rw [zz R hR, zz S hS]
    · have := h x y g
      unfold secCurv at this
      exact (div_left_inj' g).1 this
  · intro V _ _ J R S hJ hR hS h
    obtain ⟨hJ2, hJi⟩ := hJ
    have RS : R = S := by
      refine core R S hR.1 hS.1 (fun x y => ?_)
      let D : V → V → V → V → ℝ := fun x y z w => R x y z w - S x y z w
      have dv : ∀ x y z w, D x y z w = R x y z w - S x y z w := fun _ _ _ _ => rfl
      have dA : ∀ a b y z w, D (a+b) y z w = D a y z w + D b y z w := fun a b y z w => by simp only [dv, map_add, LinearMap.add_apply]; ring
      have dB : ∀ x a b z w, D x (a+b) z w = D x a z w + D x b z w := fun x a b z w => by simp only [dv, map_add, LinearMap.add_apply]; ring
      have dC : ∀ x y a b w, D x y (a+b) w = D x y a w + D x y b w := fun x y a b w => by simp only [dv, map_add, LinearMap.add_apply]; ring
      have dE : ∀ x y z a b, D x y z (a+b) = D x y z a + D x y z b := fun x y z a b => by simp only [dv, map_add]; ring
      have nA : ∀ a y z w, D (-a) y z w = -D a y z w := fun a y z w => by
          have e := dA a (-a) y z w
          have o : D 0 y z w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
      have nB : ∀ x a z w, D x (-a) z w = -D x a z w := fun x a z w => by
          have e := dB x a (-a) z w
          have o : D x 0 z w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
      have nC : ∀ x y a w, D x y (-a) w = -D x y a w := fun x y a w => by
          have e := dC x y a (-a) w
          have o : D x y 0 w = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
      have nE : ∀ x y z a, D x y z (-a) = -D x y z a := fun x y z a => by
          have e := dE x y z a (-a)
          have o : D x y z 0 = 0 := by simp [dv]
          rw [add_neg_cancel, o] at e
          linarith
      have s1 : ∀ x y z w, D x y z w = -D y x z w := fun x y z w => by
        rw [dv, dv, hR.1.1 x y, hS.1.1 x y]; ring
      have s2 : ∀ x y z w, D x y z w = -D x y w z := fun x y z w => by
        rw [dv, dv, hR.1.2.1 x y z, hS.1.2.1 x y z]; ring
      have s3 : ∀ x y z w, D x y z w = D z w x y := fun x y z w => by
        rw [dv, dv, hR.1.2.2.1 x y, hS.1.2.2.1 x y]
      have s4 : ∀ x y z w, D x y z w + D y z x w + D z x y w = 0 := fun x y z w => by
        rw [dv, dv, dv]; linarith [hR.1.2.2.2 x y z w, hS.1.2.2.2 x y z w]
      have j1 : ∀ x y z w, D (J x) (J y) z w = D x y z w := fun x y z w => by
        rw [dv, dv, hR.2, hS.2]
      have j2 : ∀ x y z w, D x y (J z) (J w) = D x y z w := fun x y z w => by
        rw [s3, j1, s3]
      have H : ∀ x, D x (J x) (J x) x = 0 := by
        intro x
        by_cases hx : x = 0
        · simp [hx, dv]
        have := h x hx
        unfold holSecCurv at this
        rw [dv, (div_left_inj' (pow_ne_zero 4 (norm_ne_zero_iff.2 hx))).1 this]; ring
      have main : ∀ x y, D x y y x + 3 * D x (J y) (J y) x = 0 := by
        intro x y
        have p := H (x+y)
        have m := H (x-y)
        simp only [sub_eq_add_neg x y, map_add, map_neg] at m
        simp only [map_add] at p
        simp only [dA, dB, dC, dE, nA, nB, nC, nE] at p m
        have t1 : D y (J y) (J x) x = D x (J x) (J y) y := by
          rw [s3, s1, s2]; ring
        have t2 : D y (J x) (J x) y = D x (J y) (J y) x := by
          have a := j1 (J x) y y (J x)
          have b := j2 x (J y) y (J x)
          rw [hJ2] at a b
          simp only [nA, nB, nC, nE] at a b
          have c : D y (J x) (J x) y = D (J x) y y (J x) := by rw [s1, s2]; ring
          linarith
        have t3 : D y (J x) (J y) x = D x (J y) (J x) y := by
          rw [s3, s1, s2]; ring
        have e : D x (J y) (J x) y = D x (J y) (J y) x := by
          have a := j2 x (J y) (J x) y
          rw [hJ2] at a
          simp only [nA, nB, nC, nE] at a
          linarith [s2 x (J y) x (J y)]
        have B := s4 x (J y) (J x) y
        have u1 : D (J y) (J x) x y = D x y y x := by
          rw [j1, s1, s2]; ring
        have u2 : D (J x) x (J y) y = -D x (J x) (J y) y := s1 _ _ _ _
        linarith [H x, H y]
      have a := main x y
      have b := main x (J y)
      rw [hJ2] at b
      simp only [nA, nB, nC, nE, neg_neg] at b
      have : D x y y x = 0 := by linarith
      rw [dv] at this
      linarith
    subst RS
    refine ⟨rfl, fun _ _ _ _ => rfl, fun u v z w => ?_⟩
    obtain ⟨⟨a1, a2, a3, a4⟩, k⟩ := hR
    have n1 : ∀ x y z w, R (-x) y z w = -R x y z w := fun x y z w => by
      have e : R (x + -x) y z w = R x y z w + R (-x) y z w := by simp only [map_add, LinearMap.add_apply]
      have o : R 0 y z w = 0 := by simp
      rw [add_neg_cancel, o] at e
      linarith
    have n2 : ∀ x y z w, R x (-y) z w = -R x y z w := fun x y z w => by
      have e : R x (y + -y) z w = R x y z w + R x (-y) z w := by simp only [map_add, LinearMap.add_apply]
      have o : R x 0 z w = 0 := by simp
      rw [add_neg_cancel, o] at e
      linarith
    have n3 : ∀ x y z w, R x y (-z) w = -R x y z w := fun x y z w => by
      have e : R x y (z + -z) w = R x y z w + R x y (-z) w := by simp only [map_add, LinearMap.add_apply]
      have o : R x y 0 w = 0 := by simp
      rw [add_neg_cancel, o] at e
      linarith
    have n4 : ∀ x y z w, R x y z (-w) = -R x y z w := fun x y z w => by
      have e : R x y z (w + -w) = R x y z w + R x y z (-w) := by simp only [map_add, LinearMap.add_apply]
      have o : R x y z 0 = 0 := by simp
      rw [add_neg_cancel, o] at e
      linarith
    have k2 : ∀ x y z w, R x y (J z) (J w) = R x y z w := fun x y z w => by
      rw [a3, k, a3]
    have l : ∀ x y z w, R (J x) y z w = -R x (J y) z w := fun x y z w => by
      rw [← k (J x) y, hJ2, n1]
    have r : ∀ x y z w, R x y (J z) w = -R x y z (J w) := fun x y z w => by
      rw [← k2 x y (J z) w, hJ2, n3]
    have sym : ∀ u v z w, R u v z w - R u (J v) z (J w) = R z v u w - R z (J v) u (J w) := by
      intro u v z w
      have p := a4 u v z w
      have q := a4 u (J v) z (J w)
      rw [k2] at q
      linarith [a1 v z u w, a1 (J v) z u (J w)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [chernCurv, l, k, hJ2, n1, n2, n3, n4] <;> ring
    · apply Complex.ext <;> simp [chernCurv, hJ2, n1, n2, n3, n4] <;> ring
    · apply Complex.ext <;> simp [chernCurv, r, k2, hJ2, n1, n2, n3, n4] <;> ring
    · apply Complex.ext <;> simp [chernCurv, hJ2, n1, n2, n3, n4] <;> ring
    · apply Complex.ext
      · simp only [chernCurv]
        rw [sym]
      · have := sym u (J v) z w
        simp only [hJ2, map_neg, LinearMap.neg_apply] at this
        simp only [chernCurv]
        linarith
    · have z1 : ∀ c d, R u u c d = 0 := fun c d => by linarith [a1 u u c d]
      have z2 : ∀ c d, R c d u u = 0 := fun c d => by linarith [a2 c d u u]
      apply Complex.ext
      · simp only [chernCurv]
        rw [z1, a2 u (J u) u (J u)]; ring
      · simp only [chernCurv]
        rw [z1, z2]; ring
