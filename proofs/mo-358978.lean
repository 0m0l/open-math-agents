import OMAStatements.S_mo_358978
import Mathlib

lemma OMA.qi_aux_inv {A d e : ℝ} (hA : 1 ≤ A) (h : 1 / A * d ≤ e) : d ≤ A * e := by
  have hA0 : 0 < A := by linarith
  have := mul_le_mul_of_nonneg_left h hA0.le
  rwa [← mul_assoc, mul_one_div_cancel hA0.ne', one_mul] at this

lemma OMA.qi_aux_le {A d e : ℝ} (hA : 1 ≤ A) (h : d ≤ A * e) : 1 / A * d ≤ e := by
  have hA0 : 0 < A := by linarith
  rw [one_div, inv_mul_le_iff₀ hA0]; exact h

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun x y => ⟨by simp, by simp⟩,
      fun z => ⟨z, by simp⟩⟩
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hd, hs⟩
    choose ψ hψ using hs
    have hA0 : 0 < A := by linarith
    refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, by positivity, by positivity,
      fun z w => ⟨?_, ?_⟩, fun x => ⟨φ x, ?_⟩⟩
    · -- lower bound
      have h1 := (hd (ψ z) (ψ w)).2
      have h2 : dist z w ≤ dist z (φ (ψ z)) + dist (φ (ψ z)) (φ (ψ w)) + dist (φ (ψ w)) w :=
        dist_triangle4 _ _ _ _
      have h3 := hψ z
      have h4 := hψ w
      rw [dist_comm] at h4
      have h5 : dist z w ≤ A * (dist (ψ z) (ψ w) + (B + 2 * C)) := by
        have : B + 2 * C ≤ A * (B + 2 * C) := le_mul_of_one_le_left (by positivity) hA
        nlinarith
      have h6 := OMA.qi_aux_le hA h5
      have : B + 2 * C ≤ A * (B + 2 * C) := le_mul_of_one_le_left (by positivity) hA
      have h7 : 1 / A * dist z w ≤ dist (ψ z) (ψ w) + A * (B + 2 * C) := by
        have h8 : 1 / A * dist z w ≤ dist (ψ z) (ψ w) + (B + 2 * C) := h6
        linarith
      linarith
    · have h1 := (hd (ψ z) (ψ w)).1
      have h2 : dist (φ (ψ z)) (φ (ψ w)) ≤ dist (φ (ψ z)) z + dist z w + dist w (φ (ψ w)) :=
        dist_triangle4 _ _ _ _
      have h3 := hψ z
      rw [dist_comm] at h3
      have h4 := hψ w
      have h5 : 1 / A * dist (ψ z) (ψ w) ≤ dist z w + (B + 2 * C) := by linarith
      have h6 := OMA.qi_aux_inv hA h5
      linarith
    · have h1 := (hd (ψ (φ x)) x).1
      have h3 := hψ (φ x)
      rw [dist_comm] at h3
      have h5 : 1 / A * dist (ψ (φ x)) x ≤ B + C := by linarith
      have h6 := OMA.qi_aux_inv hA h5
      rw [dist_comm]; linarith
  · intro M₁ M₂ M₃ _ _ _ ⟨φ, A, B, C, hA, hB, hC, hd, hs⟩ ⟨φ', A', B', C', hA', hB', hC', hd', hs'⟩
    have hA0 : 0 < A := by linarith
    have hA0' : 0 < A' := by linarith
    refine ⟨φ' ∘ φ, A * A', A' * B + B', C' + A' * C + B', by nlinarith, by positivity,
      by positivity, fun x y => ⟨?_, ?_⟩, fun z => ?_⟩
    · have h1 := (hd x y).1
      have h2 := (hd' (φ x) (φ y)).1
      have e : 1 / (A * A') * dist x y = 1 / A' * (1 / A * dist x y) := by
        field_simp
      have h3 : 1 / A' * (1 / A * dist x y - B) ≤ 1 / A' * dist (φ x) (φ y) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 1 / A' * B ≤ A' * B := by
        have : 1 / A' ≤ 1 := by rw [div_le_one hA0']; exact hA'
        have : 1 ≤ A' := hA'
        nlinarith
      simp only [Function.comp]
      rw [e]; nlinarith
    · have h1 := (hd x y).2
      have h2 := (hd' (φ x) (φ y)).2
      simp only [Function.comp]
      nlinarith
    · obtain ⟨y, hy⟩ := hs' z
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x, ?_⟩
      have h1 := (hd' y (φ x)).2
      have h2 : dist z (φ' (φ x)) ≤ dist z (φ' y) + dist (φ' y) (φ' (φ x)) := dist_triangle _ _ _
      have h3 : A' * dist y (φ x) ≤ A' * C := mul_le_mul_of_nonneg_left hx hA0'.le
      simp only [Function.comp]
      linarith

