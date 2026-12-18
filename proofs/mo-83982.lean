import OMAStatements.S_mo_83982
import Mathlib

/-! Proof: v has all coordinates odd, so it is characteristic: v·Qx ≡ x·Qx (mod 2) for every x.
An integral isometry g with g u = v (or g v = u, using that det g = ±1 makes g invertible)
would transport this to e₀, where u·Qe₀ = 0 but e₀·Qe₀ = 1. -/
namespace MO83982
open OMA.S_mo_83982 Matrix

lemma iso (g : Matrix (Fin 9) (Fin 9) ℤ) (hg : g.transpose * Q * g = Q) (x y : Fin 9 → ℤ) :
    (g *ᵥ x) ⬝ᵥ (Q *ᵥ (g *ᵥ y)) = x ⬝ᵥ (Q *ᵥ y) := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc,
    hg, ← dotProduct_mulVec]

lemma charv (x : Fin 9 → ℤ) : Even (v ⬝ᵥ (Q *ᵥ x) - x ⬝ᵥ (Q *ᵥ x)) := by
  simp only [v, Q, mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  have h : ∀ i, Even (x i * (x i - 1)) := fun i => Int.even_mul_pred_self (x i)
  obtain ⟨k0, h0⟩ := h 0
  obtain ⟨k1, h1⟩ := h 1
  obtain ⟨k2, h2⟩ := h 2
  obtain ⟨k3, h3⟩ := h 3
  obtain ⟨k4, h4⟩ := h 4
  obtain ⟨k5, h5⟩ := h 5
  obtain ⟨k6, h6⟩ := h 6
  obtain ⟨k7, h7⟩ := h 7
  obtain ⟨k8, h8⟩ := h 8
  refine ⟨-(k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7) + k8 - x 8, ?_⟩
  linear_combination -h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7 + h8

lemma e0Q : (Pi.single 0 1 : Fin 9 → ℤ) ⬝ᵥ (Q *ᵥ Pi.single 0 1) = 1 := by decide
lemma ue0 : u ⬝ᵥ (Q *ᵥ Pi.single 0 1) = 0 := by decide

theorem final :
    u ⬝ᵥ (Q.mulVec u) = -1 ∧ v ⬝ᵥ (Q.mulVec v) = -1 ∧
    ¬ ∃ g : Matrix (Fin 9) (Fin 9) ℤ,
        g.transpose * Q * g = Q ∧ (g.mulVec u = v ∨ g.mulVec v = u) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨g, hg, h | h⟩
  · have c := charv (g *ᵥ Pi.single 0 1)
    rw [← h, iso g hg, iso g hg, ue0, e0Q] at c
    norm_num at c
  · have hdet : IsUnit g.det := by
      have := congrArg Matrix.det hg
      rw [det_mul, det_mul, det_transpose] at this
      have hQ : Q.det = -1 := by simp [Q, det_diagonal, Fin.prod_univ_succ]
      rw [hQ] at this
      have : g.det * g.det = 1 := by linarith
      exact isUnit_iff_exists_inv.2 ⟨_, this⟩
    obtain ⟨k, hk⟩ := ((isUnit_iff_isUnit_det g).2 hdet).exists_right_inv
    set x := k *ᵥ Pi.single 0 1 with hx
    have hgx : g *ᵥ x = Pi.single 0 1 := by rw [hx, mulVec_mulVec, hk, one_mulVec]
    have c := charv x
    rw [← iso g hg, ← iso g hg x x, h, hgx, ue0, e0Q] at c
    norm_num at c

end MO83982

theorem OMA.solution : type_of% @OMA.S_mo_83982.main := MO83982.final
