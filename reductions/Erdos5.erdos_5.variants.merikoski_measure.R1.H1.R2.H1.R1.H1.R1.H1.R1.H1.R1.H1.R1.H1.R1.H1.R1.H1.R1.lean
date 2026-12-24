import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the folded Goldfeld lemma into its two classical halves:
- H1: the Goldfeld residue lower bound. For real primitive characters chi1 (conductor d1)
  and chi (conductor d different from d1), put psi = chi * chi1 lifted to level d d1.
  Then F = zeta L(chi1) L(chi) L(psi) has nonnegative Dirichlet coefficients. If
  L(beta, chi1) = 0, or no real primitive character has a real zero in [beta, 1),
  then F(beta) is at most 0, so the residue L(1, chi1) L(1, chi) L(1, psi) of F at 1
  is at least c (1 - beta) (d d1)^(-E (1 - beta)), with absolute constants E and c.
- H2: the upper bound for L at 1. For every nontrivial Dirichlet character psi of
  level N, the norm of L(1, psi) is at most A N^(1/16) (in fact it is O(log N)).
The main proof shows psi is nontrivial (equal conductors would force d = d1) and
multiplies the two bounds.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators

-- Goldfeld residue lower bound, with the product character lifted to level d d1.
def H1 : Prop :=
  ∃ E c : ℝ, 0 < E ∧ 0 < c ∧
    ∀ (d₁ : ℕ) [NeZero d₁], 2 < d₁ →
    ∀ χ₁ : DirichletCharacter ℂ d₁, χ₁.IsPrimitive → χ₁ ^ 2 = 1 →
    ∀ β : ℝ, 99 / 100 ≤ β → β < 1 →
    (χ₁.LFunction (β : ℂ) = 0 ∨
      ∀ (d' : ℕ) [NeZero d'], 2 < d' →
        ∀ ψ : DirichletCharacter ℂ d', ψ.IsPrimitive → ψ ^ 2 = 1 →
          ∀ σ : ℝ, β ≤ σ → σ < 1 → ψ.LFunction (σ : ℂ) ≠ 0) →
    ∀ (d : ℕ) [NeZero d], 2 < d → d ≠ d₁ →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      c * (1 - β) * ((d : ℝ) * d₁) ^ (-(E * (1 - β))) ≤
        ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ *
          ‖(DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
            DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁).LFunction 1‖

-- Upper bound for L(1, psi) for every nontrivial Dirichlet character psi.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) [NeZero N], ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 →
    ‖ψ.LFunction 1‖ ≤ A * (N : ℝ) ^ (1 / 16 : ℝ)

lemma prod_ne_one {d d₁ : ℕ} [NeZero d] [NeZero d₁] (hdd : d ≠ d₁)
    {χ : DirichletCharacter ℂ d} {χ₁ : DirichletCharacter ℂ d₁}
    (hp : χ.IsPrimitive) (hp₁ : χ₁.IsPrimitive) (hs₁ : χ₁ ^ 2 = 1) :
    DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ ≠ 1 := by
  intro h
  have h2 : DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ = 1 := by
    rw [← map_mul, ← pow_two, hs₁, map_one]
  have h3 : DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ =
      DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁ := by
    have e1 := eq_inv_of_mul_eq_one_left h
    have e2 := eq_inv_of_mul_eq_one_left h2
    rw [e1, ← e2]
  have h4 := congrArg DirichletCharacter.conductor h3
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at h4
  rw [DirichletCharacter.isPrimitive_def] at hp hp₁
  exact hdd (by rw [← hp, ← hp₁]; exact h4)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨E, c, hE, hc, hG⟩ ⟨A, hA, hU⟩
  refine ⟨E, c, A, hE, hc, hA, ?_⟩
  intro d₁ _ hd₁ χ₁ hp₁ hs₁ β hβ0 hβ1 hW d _ hd hdd χ hp hs
  have key := hG d₁ hd₁ χ₁ hp₁ hs₁ β hβ0 hβ1 hW d hd hdd χ hp hs
  have hne := prod_ne_one hdd hp hp₁ hs₁
  have hb := hU (d * d₁) _ hne
  push_cast at hb
  have h0 : 0 ≤ ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ := by positivity
  calc c * (1 - β) * ((d : ℝ) * d₁) ^ (-(E * (1 - β)))
      ≤ ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ *
          ‖(DirichletCharacter.changeLevel (dvd_mul_right d d₁) χ *
            DirichletCharacter.changeLevel (dvd_mul_left d₁ d) χ₁).LFunction 1‖ := key
    _ ≤ ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ * (A * ((d : ℝ) * d₁) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hb h0
    _ = A * ((d : ℝ) * d₁) ^ (1 / 16 : ℝ) * ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖ := by ring

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
