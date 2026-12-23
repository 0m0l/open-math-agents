import Mathlib

/-!
# Fixed monodromy does not determine the limiting Hodge numbers
Source: https://mathoverflow.net/questions/419898

Two weight-four nilpotent orbits on the same rank-eight integral datum, with the
same pure Hodge numbers and the same square-zero monodromy, can differ in the
weight-five bidegree (4,1). The matrices are integral and the vector space is
their complexification. A polarized filtration is specified using a Hodge basis
whose conjugation pairs have complementary Hodge degrees and satisfy the
Hodge–Riemann bilinear relations. For square-zero monodromy the exponential is
the identity plus `zN`, and the weight-five graded piece is the quotient by
the kernel of `N`, identified here with the image of `N`. Its Hodge filtration
is the image filtration under this quotient map. The source has no posted answer.
-/

namespace OMA.S_mo_419898

open Module
open scoped BigOperators

abbrev J := Fin 2 × Fin 2 × Fin 2
abbrev H := J → ℂ
abbrev Filtration := ℤ → Submodule ℂ H

def conjugateVector (x : H) : H := fun i => star (x i)

def conjugateSubspace (W : Submodule ℂ H) : Submodule ℂ H where
  carrier := {x | conjugateVector x ∈ W}
  zero_mem' := by
    change conjugateVector 0 ∈ W
    rw [show conjugateVector 0 = 0 by ext i; simp [conjugateVector]]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change conjugateVector (x + y) ∈ W
    rw [show conjugateVector (x + y) = conjugateVector x + conjugateVector y by
      ext i; simp [conjugateVector]]
    exact W.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change conjugateVector (c • x) ∈ W
    rw [show conjugateVector (c • x) = star c • conjugateVector x by
      ext i; simp [conjugateVector, smul_eq_mul, star_mul', mul_comm]]
    exact W.smul_mem _ hx

def pairing (Q : Matrix J J ℤ) (x y : H) : ℂ :=
  ∑ i, ∑ j, x i * (Q i j : ℂ) * y j

def Polarized (Q : Matrix J J ℤ) (F : Filtration) : Prop :=
  ∃ (b : Basis J ℂ H) (c : J → J) (p : J → ℤ),
    (∀ i, conjugateVector (b i) = b (c i) ∧ p i + p (c i) = 4) ∧
    (∀ k, F k = Submodule.span ℂ (b '' {i | k ≤ p i})) ∧
    (∀ i j, j ≠ c i → pairing Q (b i) (b j) = 0) ∧
    (∀ i, 0 < (((Complex.I : ℂ) ^ (2 * p i - 4)) * pairing Q (b i) (b (c i))).re)

noncomputable def monodromy (M : Matrix J J ℤ) : H →ₗ[ℂ] H :=
  (M.map (Int.castRingHom ℂ)).mulVecLin

def translated (N : H →ₗ[ℂ] H) (z : ℂ) (F : Filtration) : Filtration :=
  fun k => (F k).map (LinearMap.id + z • N)

def IsOrbit (Q : Matrix J J ℤ) (N : H →ₗ[ℂ] H) (F : Filtration) : Prop :=
  Antitone F ∧ (∀ k, (F k).map N ≤ F (k - 1)) ∧
    ∃ t : ℝ, ∀ z : ℂ, t < z.im → Polarized Q (translated N z F)

noncomputable def h41 (N : H →ₗ[ℂ] H) (F : Filtration) : ℕ :=
  Module.finrank ℂ ((F 4).map N ⊓ (conjugateSubspace (F 1)).map N :
    Submodule ℂ H)

theorem main :
    ∃ (Q M : Matrix J J ℤ) (F G : Filtration),
      Q.transpose = Q ∧ (∀ x, (∀ y, pairing Q x y = 0) → x = 0) ∧
      ((monodromy M).comp (monodromy M)) = 0 ∧
      (∀ x y, pairing Q (monodromy M x) y + pairing Q x (monodromy M y) = 0) ∧
      (∀ k, Module.finrank ℂ (F k) = Module.finrank ℂ (G k)) ∧
      IsOrbit Q (monodromy M) F ∧ IsOrbit Q (monodromy M) G ∧
      h41 (monodromy M) F ≠ h41 (monodromy M) G := by
  sorry

end OMA.S_mo_419898
