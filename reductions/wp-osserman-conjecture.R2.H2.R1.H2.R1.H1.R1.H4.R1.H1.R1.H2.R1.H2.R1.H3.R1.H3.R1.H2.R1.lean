import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-
Real matrix functions on S^(8c+3) have an even class in complex K-theory: reduction to real Bott
periodicity and to a finite-dimensional statement on Clifford matrices.

1. By H1, w + l + 1 extends over the ball for a real orthogonal linear Clifford map l.
2. By H2, the complexification of l is equivalent to u + u with u linear.
3. diag (u, u) diag (u, u^-1) = diag (u^2, 1), and diag (u, u^-1) is a product of four matrices that
   extend over the ball. So w + u^2 + 1 extends over the ball, and u^2 is an even function.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

open scoped BigOperators ContinuousMap
open Matrix

/-- Real Bott periodicity on S^(8c+3): an invertible real matrix function extends to the ball after a direct
sum with an orthogonal linear Clifford map and an identity block. -/
def H1 : Prop :=
  ∀ c : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (8 * c + 4) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (8 * c + 4) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix κ κ ℝ), (∀ a, IsUnit (w a).det) →
      ∃ (m t : ℕ) (l : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
        (W : C(B, Matrix (κ ⊕ (Fin m ⊕ Fin t)) (κ ⊕ (Fin m ⊕ Fin t)) ℝ)),
        (∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) ∧
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (l a.val) 0 0 1)

/-- Quaternionic structure (finite-dimensional algebra): the complexification of an orthogonal real linear
Clifford map on R^(8c+4) is equivalent to the double of a complex linear map. -/
def H2 : Prop :=
  ∀ (c m : ℕ) (l : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ),
    (∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) →
    ∃ (k : ℕ) (u : (Fin (8 * c + 4) → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
      (P Q' : Matrix (Fin k ⊕ Fin k) (Fin m) ℂ) (P' Q : Matrix (Fin m) (Fin k ⊕ Fin k) ℂ),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      ∀ a, P * (l a).map (fun y : ℝ => (y : ℂ)) * Q = fromBlocks (u a) 0 0 (u a)

lemma cmul {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map (fun y : ℝ => (y : ℂ)) = M.map (fun y : ℝ => (y : ℂ)) * N.map (fun y : ℝ => (y : ℂ)) := by
  ext i j
  simp [Matrix.mul_apply]

lemma cone {α : Type} [DecidableEq α] : (1 : Matrix α α ℝ).map (fun y : ℝ => (y : ℂ)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma cdet {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) (h : IsUnit M.det) :
    IsUnit (M.map (fun y : ℝ => (y : ℂ))).det := by
  have h1 := congrArg det ((cmul M M⁻¹).symm.trans (by rw [mul_nonsing_inv _ h, cone]))
  rw [det_mul, det_one] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- diag (u, u^-1) as a product of four factors that extend over the ball -/
lemma white {k : Type} [Fintype k] [DecidableEq k] (u d : Matrix k k ℂ) :
    IsUnit (fromBlocks 1 u 0 1 * fromBlocks 1 0 (-d) 1 * fromBlocks 1 u 0 1 * fromBlocks 0 (-1) 1 0 :
      Matrix (k ⊕ k) (k ⊕ k) ℂ).det ∧
    (u * d = 1 → d * u = 1 → fromBlocks 1 u 0 1 * fromBlocks 1 0 (-d) 1 * fromBlocks 1 u 0 1 *
      fromBlocks 0 (-1) 1 0 = fromBlocks u 0 0 d) := by
  constructor
  · have hJ : (fromBlocks 0 (-1) 1 0 * fromBlocks 0 1 (-1) 0 : Matrix (k ⊕ k) (k ⊕ k) ℂ) = 1 := by
      simp [fromBlocks_multiply]
    have h1 := congrArg det hJ
    rw [det_mul, det_one] at h1
    have h2 := IsUnit.of_mul_eq_one _ h1
    rw [det_mul, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
    simpa using h2
  · intro h1 h2
    simp [fromBlocks_multiply, h1, h2]

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro H_1 H_2 c κ _ _ S B w hw
  obtain ⟨m, t, l, W, hl, hW, hb⟩ := H_1 c κ w hw
  obtain ⟨k, u, P, Q', P', Q, h1, h2, h3, h4, hu⟩ := H_2 c m l hl
  let C : ∀ {α β : Type}, Matrix α β ℝ → Matrix α β ℂ := fun M => M.map (fun y : ℝ => (y : ℂ))
  let d : (Fin (8 * c + 4) → ℝ) → Matrix (Fin k) (Fin k) ℂ := fun a => (Q' * C (l a)ᵀ * P').toBlocks₁₁
  have cu : Continuous fun a : Fin (8 * c + 4) → ℝ => u a := LinearMap.continuous_of_finiteDimensional u
  have cl : Continuous fun a : Fin (8 * c + 4) → ℝ => l a := LinearMap.continuous_of_finiteDimensional l
  have cd : Continuous d := by
    have q1 : Continuous fun a : Fin (8 * c + 4) → ℝ => Q' * C (l a)ᵀ * P' :=
      (continuous_const.matrix_mul (cl.matrix_transpose.matrix_map Complex.continuous_ofReal)).matrix_mul
        continuous_const
    exact continuous_matrix fun i j => q1.matrix_elem (Sum.inl i) (Sum.inl j)
  have ud : ∀ a : S, u a.val * d a.val = 1 := by
    intro a
    have e1 : fromBlocks (u a.val) 0 0 (u a.val) * (Q' * C (l a.val)ᵀ * P') = 1 := by
      rw [← hu]
      calc _ = P * C (l a.val) * (Q * Q') * C (l a.val)ᵀ * P' := by simp only [Matrix.mul_assoc, C]
        _ = P * (C (l a.val) * C (l a.val)ᵀ) * P' := by rw [h3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          change P * ((l a.val).map (fun y : ℝ => (y : ℂ)) * (l a.val)ᵀ.map (fun y : ℝ => (y : ℂ))) * P' = 1
          rw [← cmul, (hl _).1, a.property, one_smul, cone, Matrix.mul_one, h1]
    have e2 := congrArg toBlocks₁₁ e1
    rw [← fromBlocks_toBlocks (Q' * C (l a.val)ᵀ * P'), fromBlocks_multiply, toBlocks_fromBlocks₁₁,
      Matrix.zero_mul, add_zero, ← fromBlocks_one, toBlocks_fromBlocks₁₁] at e2
    exact e2
  let D : B → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := fun x =>
    fromBlocks 1 (u x.val) 0 1 * fromBlocks 1 0 (-d x.val) 1 * fromBlocks 1 (u x.val) 0 1 * fromBlocks 0 (-1) 1 0
  have hD : ∀ x, IsUnit (D x).det := fun x => (white _ _).1
  have cD : Continuous D := by
    have q2 : Continuous fun x : B => (fromBlocks 1 (u x.val) 0 1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :=
      continuous_const.matrix_fromBlocks (cu.comp continuous_subtype_val) continuous_const continuous_const
    have q3 : Continuous fun x : B => (fromBlocks 1 0 (-d x.val) 1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) :=
      continuous_const.matrix_fromBlocks continuous_const (cd.comp continuous_subtype_val).neg continuous_const
    exact ((q2.matrix_mul q3).matrix_mul q2).matrix_mul continuous_const
  let L : Matrix (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) (κ ⊕ (Fin m ⊕ Fin t)) ℂ := fromBlocks 1 0 0 (fromBlocks P 0 0 1)
  let L' : Matrix (κ ⊕ (Fin m ⊕ Fin t)) (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) ℂ := fromBlocks 1 0 0 (fromBlocks P' 0 0 1)
  let R : Matrix (κ ⊕ (Fin m ⊕ Fin t)) (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) ℂ := fromBlocks 1 0 0 (fromBlocks Q 0 0 1)
  let R' : Matrix (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) (κ ⊕ (Fin m ⊕ Fin t)) ℂ := fromBlocks 1 0 0 (fromBlocks Q' 0 0 1)
  let F : B → Matrix (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) ℂ := fun x =>
    fromBlocks 1 0 0 (fromBlocks (D x) 0 0 1)
  have hLL : L * L' = 1 := by simp [L, L', fromBlocks_multiply, h1]
  have hRR : R * R' = 1 := by simp [R, R', fromBlocks_multiply, h3]
  have hF : ∀ x, IsUnit (F x).det := fun x => by
    simp only [F, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one]
    exact hD x
  have cF : Continuous F := continuous_const.matrix_fromBlocks continuous_const continuous_const
    (cD.matrix_fromBlocks continuous_const continuous_const continuous_const)
  let G : B → Matrix (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) (κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t)) ℂ := fun x =>
    L * C (W x) * R * F x
  have cG : Continuous G := ((continuous_const.matrix_mul (W.continuous.matrix_map Complex.continuous_ofReal)).matrix_mul
    continuous_const).matrix_mul cF
  have hG : ∀ x, IsUnit (G x).det := by
    intro x
    have e1 : L * C (W x) * R * (R' * (C (W x))⁻¹ * L') = 1 := by
      calc _ = L * (C (W x) * (R * R') * (C (W x))⁻¹) * L' := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRR, Matrix.mul_one, mul_nonsing_inv _ (cdet _ (hW x)), Matrix.mul_one, hLL]
    have e2 := congrArg det e1
    rw [det_mul, det_one] at e2
    change IsUnit (L * C (W x) * R * F x).det
    rw [det_mul]
    exact (IsUnit.of_mul_eq_one _ e2).mul (hF x)
  have hGb : ∀ (a : S) (x : B), x.val = a.val →
      G x = fromBlocks (C (w a)) 0 0 (fromBlocks (fromBlocks (u a.val * u a.val) 0 0 1) 0 0 1) := by
    intro a x hx
    have e1 : D x = fromBlocks (u a.val) 0 0 (d a.val) := by
      change fromBlocks 1 (u x.val) 0 1 * fromBlocks 1 0 (-d x.val) 1 * fromBlocks 1 (u x.val) 0 1 * fromBlocks 0 (-1) 1 0 = _
      rw [hx]
      exact (white _ _).2 (ud a) (mul_eq_one_comm.1 (ud a))
    have e2 : C (W x) = fromBlocks (C (w a)) 0 0 (fromBlocks (C (l a.val)) 0 0 1) := by
      rw [hb a x hx]
      ext i j
      rcases i with i | i | i <;> rcases j with j | j | j <;> simp [C, Matrix.one_apply, apply_ite]
    change L * C (W x) * R * fromBlocks 1 0 0 (fromBlocks (D x) 0 0 1) = _
    have e3 : P * C (l a.val) * Q = _ := hu a.val
    rw [e2, e1]
    simp only [L, R, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, e3, ud a]
  let φ : (κ ⊕ Fin k) ⊕ Fin (k + t) ≃ κ ⊕ ((Fin k ⊕ Fin k) ⊕ Fin t) :=
    ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans
      ((Equiv.sumAssoc κ (Fin k) (Fin k ⊕ Fin t)).trans
        ((Equiv.refl κ).sumCongr (Equiv.sumAssoc (Fin k) (Fin k) (Fin t)).symm))
  have hu2 : Continuous fun a : S => u a.val * u a.val :=
    (cu.comp continuous_subtype_val).matrix_mul (cu.comp continuous_subtype_val)
  refine ⟨k, k + t, ⟨fun a => u a.val * u a.val, hu2⟩, fun a b hab => ?_,
    ⟨fun x => (G x).submatrix φ φ, cG.matrix_submatrix _ _⟩, fun x => ?_, fun a x hx => ?_⟩
  · change u b.val * u b.val = u a.val * u a.val
    rw [hab, map_neg, neg_mul_neg]
  · change IsUnit ((G x).submatrix φ φ).det
    rw [det_submatrix_equiv_self]
    exact hG x
  · change (G x).submatrix φ φ = fromBlocks (fromBlocks (C (w a)) 0 0 (u a.val * u a.val)) 0 0 1
    rw [hGb a x hx, ← submatrix_one_equiv (finSumFinEquiv (m := k) (n := t)).symm]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j
    all_goals first
      | rfl
      | (simp only [submatrix_apply, φ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
         generalize finSumFinEquiv.symm i = i'
         generalize finSumFinEquiv.symm j = j'
         rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [Matrix.one_apply])
      | (simp only [submatrix_apply, φ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
         generalize finSumFinEquiv.symm i = i'
         rcases i' with i' | i' <;> simp [Matrix.one_apply])
      | (simp only [submatrix_apply, φ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
         generalize finSumFinEquiv.symm j = j'
         rcases j' with j' | j' <;> simp [Matrix.one_apply])

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
