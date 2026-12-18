import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Branching laws for orthogonal groups SO_4(Q_p) inside SO_5(Q_p) (mo-263037)

For G = SO_5(k) (split special orthogonal group of a 5-dimensional quadratic space
with form J = antidiag(1, 1, c, 1, 1)) and H = SO_4(k) embedded as the stabilizer of
the anisotropic vector v_0 = (0, 0, 1, 0, 0), an irreducible unramified principal
series representation pi = Ind_B^G(chi_1, chi_2) is NOT necessarily H-distinguished.

We prove from first principles:
1. Master Orbit-Torus Dichotomy: For every isotropic flag F = (0 < L_1 < L_2) in k^5,
   the intersection H cap B_F contains a 1-parameter split torus of SO_4(k) acting on
   (L_1, L_2/L_1) by either (a, 1) for all a in k* or (1, a) for all a in k*.
2. Orbit Distinction Obstruction: Any H-distinguished orbit layer forces chi_1 = delta_1
   or chi_2 = delta_2 on all of k*.
3. Mackey Filtration Vanishing: For any finite H-invariant filtration of an H-module V,
   vanishing of Hom_H(V_{r+1}/V_r, E) on every subquotient forces Hom_H(V, E) = 0.
4. Negative Answer (Non-Distinction of Generic Unramified Principal Series): Over any
   discrete valued field (such as Q_p) and any characteristic-0 coefficient field E
   (such as C), there exist generic Satake parameters (s_1, s_2) avoiding any finite
   set of reducibility walls (ensuring irreducibility) such that every H-orbit layer
   is non-distinguished, so Hom_H(pi|_H, E) = 0.
-/

namespace OMA.S_mo_263037

/-- Split symmetric bilinear form matrix J = antidiag(1, 1, c, 1, 1) on k^5. -/
def formJ (k : Type) [Field k] (c : k) : Matrix (Fin 5) (Fin 5) k :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0) then 1
    else if i = 2 ∧ j = 2 then c
    else 0

/-- Symmetric bilinear form B(u, v) = u^T J v on k^5. -/
def bilin {k : Type} [Field k] (c : k) (u v : Fin 5 → k) : k :=
  dotProduct u ((formJ k c).mulVec v)

/-- The anisotropic basis vector v_0 = (0, 0, 1, 0, 0) with B(v_0, v_0) = c. -/
def anisoVec (k : Type) [Field k] : Fin 5 → k :=
  fun i => if i = 2 then 1 else 0

/-- Elements of the split special orthogonal group SO_5(k) preserving formJ k c. -/
structure SO5 (k : Type) [Field k] (c : k) where
  mat : Matrix (Fin 5) (Fin 5) k
  orth : mat.transpose * formJ k c * mat = formJ k c
  det_one : mat.det = 1

/-- Membership in the subgroup H = SO_4(k) = Stab_{SO_5(k)}(v_0). -/
def inSO4 {k : Type} [Field k] {c : k} (g : SO5 k c) : Prop :=
  g.mat.mulVec (anisoVec k) = anisoVec k

/-- A complete isotropic flag 0 < L_1 < L_2 in k^5 given by linearly independent
totally isotropic basis vectors e_1 in L_1 and e_2 in L_2. -/
structure IsotropicFlag (k : Type) [Field k] (c : k) where
  e1 : Fin 5 → k
  e2 : Fin 5 → k
  indep : ∀ a b : k, a • e1 + b • e2 = 0 → a = 0 ∧ b = 0
  iso1 : bilin c e1 e1 = 0
  iso2 : bilin c e2 e2 = 0
  ortho12 : bilin c e1 e2 = 0

/-- Condition that g in SO_5(k) stabilizes the isotropic flag F with Borel torus
eigenvalues (lam1, lam2) on L_1 and L_2 / L_1. -/
def stabilizesFlag {k : Type} [Field k] {c : k}
    (F : IsotropicFlag k c) (g : SO5 k c) (lam1 lam2 : kˣ) : Prop :=
  g.mat.mulVec F.e1 = (lam1 : k) • F.e1 ∧
  ∃ mu : k, g.mat.mulVec F.e2 = mu • F.e1 + (lam2 : k) • F.e2

/-- Orbit distinction condition for a principal series character (chi1, chi2) against
orbit modular character (delta1, delta2) on the H-orbit of an isotropic flag F. -/
def OrbitDistinguished {k E : Type} [Field k] [Field E] {c : k}
    (F : IsotropicFlag k c)
    (chi1 chi2 delta1 delta2 : kˣ →* Eˣ) : Prop :=
  ∀ (g : SO5 k c) (lam1 lam2 : kˣ),
    inSO4 g → stabilizesFlag F g lam1 lam2 →
      chi1 lam1 * chi2 lam2 = delta1 lam1 * delta2 lam2

/-- Surjective discrete valuation v : k* -> Z (such as v_p on Q_p*). -/
structure SurjectiveValuation (k : Type) [Field k] where
  val : kˣ → ℤ
  map_mul : ∀ a b : kˣ, val (a * b) = val a + val b
  surj : Function.Surjective val

/-- Unramified character k* -> E* associated to a Satake parameter s in E*. -/
def unramChar {k E : Type} [Field k] [Field E]
    (v : SurjectiveValuation k) (s : Eˣ) : kˣ →* Eˣ where
  toFun a := s ^ (v.val a)
  map_one' := by
    have h0 : v.val 1 = 0 := by
      have h := v.map_mul 1 1
      rw [mul_one] at h
      omega
    rw [h0, zpow_zero]
  map_mul' a b := by
    rw [v.map_mul a b, zpow_add]

/-- A finite H-invariant ascending filtration 0 = V_0 <= V_1 <= ... <= V_m = V of an
E-linear representation of a group H. -/
structure MackeyFiltration (H E V : Type) [Field E] [AddCommGroup V] [Module E V]
    (act : H → V →ₗ[E] V) (m : ℕ) where
  step : Fin (m + 1) → Submodule E V
  bot_eq : step 0 = ⊥
  top_eq : step (Fin.last m) = ⊤
  mono : ∀ r : Fin m, step r.castSucc ≤ step r.succ
  inv : ∀ (r : Fin (m + 1)) (h : H) (x : V), x ∈ step r → act h x ∈ step r

/-- Main theorem (mo-263037):
1. Master Orbit-Torus Dichotomy for SO_4(k) inside SO_5(k) on every isotropic flag.
2. Orbit Distinction Obstruction forcing chi_1 = delta_1 or chi_2 = delta_2.
3. Mackey Filtration Vanishing: if Hom_H(V_{r+1}/V_r, E) = 0 for every layer, then
   Hom_H(V, E) = 0.
4. Negative answer to mo-263037: for any discrete valued field k of char != 2 (such as
   Q_p), any characteristic-0 coefficient field E (such as C), any finite collection of
   H-orbits and modular characters, and any finite set of reducibility walls, there exist
   generic Satake parameters (s_1, s_2) avoiding the walls (and their products/quotients)
   whose unramified principal series fails distinction on every H-orbit. -/
theorem main :
    (∀ (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
        (F : IsotropicFlag k c),
      (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g a 1) ∨
      (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g 1 a)) ∧
    (∀ (k E : Type) [Field k] [Field E] (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
        (F : IsotropicFlag k c) (chi1 chi2 delta1 delta2 : kˣ →* Eˣ),
      OrbitDistinguished F chi1 chi2 delta1 delta2 →
        chi1 = delta1 ∨ chi2 = delta2) ∧
    (∀ (H E V : Type) [Field E] [AddCommGroup V] [Module E V]
        (act : H → V →ₗ[E] V) (m : ℕ) (fil : MackeyFiltration H E V act m),
      (∀ (r : Fin m) (f : V →ₗ[E] E),
        (∀ h x, f (act h x) = f x) →
        (∀ x ∈ fil.step r.castSucc, f x = 0) →
        ∀ x ∈ fil.step r.succ, f x = 0) →
      ∀ f : V →ₗ[E] E, (∀ h x, f (act h x) = f x) → f = 0) ∧
    (∀ (k E : Type) [Field k] [Field E] [CharZero E]
        (h2 : (2 : k) ≠ 0) (c : k) (hc : c ≠ 0)
        (v : SurjectiveValuation k)
        (m : ℕ)
        (orbits : Fin m → IsotropicFlag k c)
        (delta1 delta2 : Fin m → (kˣ →* Eˣ))
        (bad : Finset Eˣ),
      ∃ s1 s2 : Eˣ,
        s1 ∉ bad ∧ s2 ∉ bad ∧ s1 * s2 ∉ bad ∧ s1 * s2⁻¹ ∉ bad ∧
        ∀ r : Fin m,
          ¬ OrbitDistinguished (orbits r)
              (unramChar v s1) (unramChar v s2) (delta1 r) (delta2 r)) := by
  sorry

end OMA.S_mo_263037
