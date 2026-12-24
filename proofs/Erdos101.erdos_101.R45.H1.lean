import OMAReductions.R_Erdos101_erdos_101_R45
import Mathlib

/-!
# Erdos101.erdos_101.R45.H1: secant power of a point and the radical center

The first conjunct is a polynomial identity. For the second, equal power with respect to two
circles with distinct centres is one linear equation, so each line of `B` through two distinct
points of a radical axis is exactly that axis. Two of the axes have independent normals (the
centres are not collinear), so they meet in exactly one point, which also lies on the third axis
because the three linear equations sum to zero.
-/

namespace OMA.R45H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mkpt (x y : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2), R 0 = x ∧ R 1 = y :=
  ⟨!₂[x, y], by simp, by simp⟩

lemma axis {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {U V : EuclideanSpace ℝ (Fin 2)} (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) {n0 n1 c : ℝ}
    (hn : n0 ≠ 0 ∨ n1 ≠ 0) (eU : n0 * U 0 + n1 * U 1 = c) (eV : n0 * V 0 + n1 * V 1 = c)
    (X : EuclideanSpace ℝ (Fin 2)) : X ∈ L ↔ n0 * X 0 + n1 * X 1 = c := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hU hV hUV, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lm, lm]
    linear_combination (1 - t) * eU + t * eV
  · intro eX
    have cross : (X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0) = 0 := by
      rcases hn with hn | hn
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (V 1 - U 1) * (eX - eU) - (X 1 - U 1) * (eV - eU)
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (X 0 - U 0) * (eV - eU) - (V 0 - U 0) * (eX - eU)
    have hw : (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 ≠ 0 := by
      intro h
      apply hUV
      have h0 : (V 0 - U 0) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h1 : (V 1 - U 1) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
    have hinv := mul_inv_cancel₀ hw
    refine ⟨((X 0 - U 0) * (V 0 - U 0) + (X 1 - U 1) * (V 1 - U 1)) *
      ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹, pt_eq ?_ ?_⟩
    · rw [lm]
      linear_combination (X 0 - U 0) * hinv - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 1 - U 1) * cross
    · rw [lm]
      linear_combination (X 1 - U 1) * hinv + ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 0 - U 0) * cross

lemma rad (O O' X : EuclideanSpace ℝ (Fin 2)) (ρ ρ' : ℝ)
    (h : (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 - ρ = (X 0 - O' 0) ^ 2 + (X 1 - O' 1) ^ 2 - ρ') :
    (2 * (O' 0 - O 0)) * X 0 + (2 * (O' 1 - O 1)) * X 1 =
      (O' 0 ^ 2 + O' 1 ^ 2) - (O 0 ^ 2 + O 1 ^ 2) + ρ - ρ' := by
  linear_combination h

lemma nz {O O' : EuclideanSpace ℝ (Fin 2)} (h : O ≠ O') :
    2 * (O' 0 - O 0) ≠ 0 ∨ 2 * (O' 1 - O 1) ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (pt_eq (by linarith [hc.1]) (by linarith [hc.2]))

lemma solve2 (a0 a1 b0 b1 c d : ℝ) (h : a0 * b1 - a1 * b0 ≠ 0) :
    ∃ x y : ℝ, a0 * x + a1 * y = c ∧ b0 * x + b1 * y = d :=
  ⟨(c * b1 - a1 * d) * (a0 * b1 - a1 * b0)⁻¹, (a0 * d - c * b0) * (a0 * b1 - a1 * b0)⁻¹,
    by linear_combination c * mul_inv_cancel₀ h, by linear_combination d * mul_inv_cancel₀ h⟩

lemma uniq2 {a0 a1 b0 b1 c d x y x' y' : ℝ} (h : a0 * b1 - a1 * b0 ≠ 0)
    (e1 : a0 * x + a1 * y = c) (e2 : b0 * x + b1 * y = d)
    (e1' : a0 * x' + a1 * y' = c) (e2' : b0 * x' + b1 * y' = d) : x' = x ∧ y' = y := by
  have k1 : (x' - x) * (a0 * b1 - a1 * b0) = 0 := by
    linear_combination b1 * (e1' - e1) - a1 * (e2' - e2)
  have k2 : (y' - y) * (a0 * b1 - a1 * b0) = 0 := by
    linear_combination a0 * (e2' - e2) - b0 * (e1' - e1)
  have := (mul_eq_zero.mp k1).resolve_right h
  have := (mul_eq_zero.mp k2).resolve_right h
  constructor <;> linarith

end OMA.R45H1Proof

open OMA.R45H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro S B hB
  refine ⟨?_, ?_⟩
  · intro O P Q ρ t hP hQ
    rw [lm, lm]
    linear_combination (1 - t) * hP + t * hQ
  · intro O₁ O₂ O₃ ρ₁ ρ₂ ρ₃ hdet L₁₂ h12 L₂₃ h23 L₃₁ h31 U₁₂ V₁₂ U₂₃ V₂₃ U₃₁ V₃₁
      hne12 hU12 hV12 pU12 pV12 hne23 hU23 hV23 pU23 pV23 hne31 hU31 hV31 pU31 pV31
    have d12 : O₁ ≠ O₂ := by intro h; apply hdet; subst h; ring
    have d23 : O₂ ≠ O₃ := by intro h; apply hdet; subst h; ring
    have d31 : O₃ ≠ O₁ := by intro h; apply hdet; subst h; ring
    have ax12 := axis (hB _ h12) hne12 hU12 hV12 (nz d12) (rad _ _ _ _ _ pU12) (rad _ _ _ _ _ pV12)
    have ax23 := axis (hB _ h23) hne23 hU23 hV23 (nz d23) (rad _ _ _ _ _ pU23) (rad _ _ _ _ _ pV23)
    have ax31 := axis (hB _ h31) hne31 hU31 hV31 (nz d31) (rad _ _ _ _ _ pU31) (rad _ _ _ _ _ pV31)
    have hD : (2 * (O₂ 0 - O₁ 0)) * (2 * (O₃ 1 - O₂ 1)) - (2 * (O₂ 1 - O₁ 1)) * (2 * (O₃ 0 - O₂ 0))
        ≠ 0 := by
      have e : (2 * (O₂ 0 - O₁ 0)) * (2 * (O₃ 1 - O₂ 1)) - (2 * (O₂ 1 - O₁ 1)) * (2 * (O₃ 0 - O₂ 0))
          = 4 * ((O₂ 0 - O₁ 0) * (O₃ 1 - O₁ 1) - (O₂ 1 - O₁ 1) * (O₃ 0 - O₁ 0)) := by ring
      rw [e]
      exact mul_ne_zero (by norm_num) hdet
    obtain ⟨x, y, ex, ey⟩ := solve2 _ _ _ _
      ((O₂ 0 ^ 2 + O₂ 1 ^ 2) - (O₁ 0 ^ 2 + O₁ 1 ^ 2) + ρ₁ - ρ₂)
      ((O₃ 0 ^ 2 + O₃ 1 ^ 2) - (O₂ 0 ^ 2 + O₂ 1 ^ 2) + ρ₂ - ρ₃) hD
    obtain ⟨R, hR0, hR1⟩ := mkpt x y
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · rw [ax12, hR0, hR1]; exact ex
    · rw [ax23, hR0, hR1]; exact ey
    · rw [ax31, hR0, hR1]; linear_combination -ex - ey
    · intro R' h1 h2
      rw [ax12] at h1
      rw [ax23] at h2
      obtain ⟨u0, u1⟩ := uniq2 hD ex ey h1 h2
      exact pt_eq (by rw [u0, hR0]) (by rw [u1, hR1])
