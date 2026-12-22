import OMAStatements.S_mo_157690
import Mathlib

open OMA.S_mo_157690 in
theorem OMA.solution : type_of% @OMA.S_mo_157690.main := by
  intro n A _ _ x D hD hcomm hQ
  have hL : ∀ (i : Fin n) (a b : A), D i (a * b) = a * D i b + b * D i a := by
    intro i a b; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hDQ : ∀ i, D i (quadric x) = 2 * x i := by
    intro i
    simp only [quadric, map_sum, hL, hD]
    simp only [mul_ite, mul_one, mul_zero, ← two_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hD1 : ∀ i, D i (1 : A) = 0 := fun i => (D i).map_one_eq_zero
  have hD2 : ∀ i, D i (2 : A) = 0 := fun i => by
    rw [show (2 : A) = 1 + 1 by norm_num, map_add, hD1, add_zero]
  -- D_i (D_i (Q g))
  have hDDQ : ∀ i g, D i (D i (quadric x * g)) =
      quadric x * D i (D i g) + 4 * (x i * D i g) + 2 * g := by
    intro i g
    rw [hL, hDQ, map_add, hL, hL, hL, hDQ, hD, if_pos rfl, hD2]
    ring
  have hQs : quadric x = ∑ i, x i * x i := rfl
  have hEQ : ∀ g, euler x D (quadric x * g) = quadric x * euler x D g + 2 * quadric x * g := by
    intro g
    simp only [euler, hL, hDQ]
    calc ∑ i, x i * (quadric x * D i g + g * (2 * x i))
        = ∑ i, (quadric x * (x i * D i g) + 2 * g * (x i * x i)) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = quadric x * ∑ i, x i * D i g + 2 * g * ∑ i, x i * x i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = quadric x * ∑ i, x i * D i g + 2 * quadric x * g := by
          rw [← hQs]; ring
  have part1 : ∀ g, laplacian D (quadric x * g) - quadric x * laplacian D g =
      2 * (n : A) * g + 4 * euler x D g := by
    intro g
    simp only [laplacian, euler, hDDQ, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlin_lap : ∀ a b : A, laplacian D (a - b) = laplacian D a - laplacian D b := by
    intro a b; simp only [laplacian, map_sub, Finset.sum_sub_distrib]
  have hlin_eul : ∀ a b : A, euler x D (a - b) = euler x D a - euler x D b := by
    intro a b; simp only [euler, map_sub, mul_sub, Finset.sum_sub_distrib]
  have hsmul_lap : ∀ (c : ℂ) (a : A), laplacian D (c • a) = c • laplacian D a := by
    intro c a; simp only [laplacian, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Derivation.map_smul, Derivation.map_smul]
  have hij : ∀ i j f, D i (D i (x j * D j f)) =
      x j * D j (D i (D i f)) + 2 * (if i = j then D i (D j f) else 0) := by
    intro i j f
    have hc : D i (D i (D j f)) = D j (D i (D i f)) := by
      rw [hcomm j i (D i f), hcomm j i f]
    rw [hL, map_add, hL, hL, hD, hc]
    by_cases h : i = j
    · subst h; simp [hD1]; ring
    · simp [h]
  have hLE : ∀ f, laplacian D (euler x D f) = euler x D (laplacian D f) + 2 * laplacian D f := by
    intro f
    simp only [laplacian, euler, map_sum, hij, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
    · simp
  have h2smul : ∀ a : A, (2 : ℂ) • a = 2 * a := by
    intro a; rw [Algebra.smul_def, map_ofNat]
  refine ⟨part1, ?_, ?_⟩
  · intro w f hf
    have := hLE f
    rw [hf, hsmul_lap] at this
    rw [sub_smul, h2smul]
    linear_combination -this
  · intro f h hf hh ⟨g, hg⟩
    refine ⟨laplacian D g, ?_⟩
    set c : ℂ := 2 - (n : ℂ) / 2 with hc
    have hE : euler x D (quadric x * g) = c • (quadric x * g) := by
      rw [← hg, hlin_eul, hf, hh, smul_sub]
    rw [hEQ] at hE
    have hEg : euler x D g = c • g - 2 * g := by
      have h0 : quadric x * (euler x D g + 2 * g - c • g) = 0 := by
        rw [mul_sub, mul_smul_comm, ← hE]; ring
      have := hQ _ h0
      linear_combination this
    rw [← hlin_lap, hg]
    have hp := part1 g
    rw [hEg] at hp
    have h4 : (4 : A) * (c • g) = (8 - 2 * (n : A)) * g := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ A) 4, ← map_mul,
        show (4 : ℂ) * c = 8 - 2 * (n : ℂ) by rw [hc]; ring]
      simp [map_sub, map_mul, map_natCast, map_ofNat]
    linear_combination hp + h4
