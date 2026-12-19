import OMAReductions.R_Erdos101_erdos_101_R48
import Mathlib

-- Step Erdos101.erdos_101.R48.H1: circumcenter, Euler line, nine-point circle and altitude
-- concurrency.
-- Credit: @faddat

/-!
The circumcenter `O` is given by Cramer's rule, the orthocenter is `H = A + B + C - 2 O`. Each
line of `B` through two distinct points satisfying one linear equation with a nonzero normal is
exactly the solution line of that equation, which gives the altitude concurrency and uniqueness.
-/

namespace OMA.R48H1Proof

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


lemma nz3 {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    C 0 - B 0 ≠ 0 ∨ C 1 - B 1 ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h0, h1⟩ := hc
  apply h
  linear_combination (B 0 - A 0) * h1 - (B 1 - A 1) * h0

end OMA.R48H1Proof

open OMA.R48H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48.H1 := by
  intro S B hB A B₀ C hΔ
  set D := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) with hDdef
  have hi : D * D⁻¹ = 1 := mul_inv_cancel₀ hΔ
  set nb := (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 with hnb
  set nc := (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 with hnc
  obtain ⟨O, hO0, hO1⟩ := mkpt (A 0 + (nb * (C 1 - A 1) - nc * (B₀ 1 - A 1)) * D⁻¹ / 2)
    (A 1 + ((B₀ 0 - A 0) * nc - (C 0 - A 0) * nb) * D⁻¹ / 2)
  obtain ⟨H, hH0, hH1⟩ := mkpt (A 0 + B₀ 0 + C 0 - 2 * O 0) (A 1 + B₀ 1 + C 1 - 2 * O 1)
  have eB : (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    rw [hO0, hO1, hnb, hnc]
    linear_combination (-((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2)) * hi
  have eC : (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    rw [hO0, hO1, hnb, hnc]
    linear_combination (-((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)) * hi
  refine ⟨O, H, eB, eC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lm, hH0]; ring
  · rw [lm, hH1]; ring
  · simp only [lm]; rw [hH0, hH1]; ring
  · simp only [lm]; rw [hH0, hH1]; linear_combination eB
  · simp only [lm]; rw [hH0, hH1]; linear_combination eC
  · intro L₁ hL₁ L₂ hL₂ L₃ hL₃ X₁ X₂ X₃ hA1 hX1 hne1 p1 hB2 hX2 hne2 p2 hC3 hX3 hne3 p3
    have nz1 : C 0 - B₀ 0 ≠ 0 ∨ C 1 - B₀ 1 ≠ 0 := nz3 hΔ
    have nz2 : A 0 - C 0 ≠ 0 ∨ A 1 - C 1 ≠ 0 := nz3 (A := B₀) (B := C) (C := A) (by
      intro h; apply hΔ; linear_combination h)
    have nz3' : B₀ 0 - A 0 ≠ 0 ∨ B₀ 1 - A 1 ≠ 0 := nz3 (A := C) (B := A) (C := B₀) (by
      intro h; apply hΔ; linear_combination h)
    have ax1 := axis (hB _ hL₁) (Ne.symm hne1) hA1 hX1 nz1
      (c := (C 0 - B₀ 0) * A 0 + (C 1 - B₀ 1) * A 1) rfl (by linear_combination p1)
    have ax2 := axis (hB _ hL₂) (Ne.symm hne2) hB2 hX2 nz2
      (c := (A 0 - C 0) * B₀ 0 + (A 1 - C 1) * B₀ 1) rfl (by linear_combination p2)
    have ax3 := axis (hB _ hL₃) (Ne.symm hne3) hC3 hX3 nz3'
      (c := (B₀ 0 - A 0) * C 0 + (B₀ 1 - A 1) * C 1) rfl (by linear_combination p3)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ax1, hH0, hH1]; linear_combination eC - eB
    · rw [ax2, hH0, hH1]; linear_combination -eC
    · rw [ax3, hH0, hH1]; linear_combination eB
    · intro H' h1 h2
      rw [ax1] at h1
      rw [ax2] at h2
      have g1 : (C 0 - B₀ 0) * H 0 + (C 1 - B₀ 1) * H 1 = (C 0 - B₀ 0) * A 0 + (C 1 - B₀ 1) * A 1 := by
        rw [hH0, hH1]; linear_combination eC - eB
      have g2 : (A 0 - C 0) * H 0 + (A 1 - C 1) * H 1 = (A 0 - C 0) * B₀ 0 + (A 1 - C 1) * B₀ 1 := by
        rw [hH0, hH1]; linear_combination -eC
      have k1 : (H' 0 - H 0) * D = 0 := by
        rw [hDdef]
        linear_combination (A 1 - C 1) * (h1 - g1) - (C 1 - B₀ 1) * (h2 - g2)
      have k2 : (H' 1 - H 1) * D = 0 := by
        rw [hDdef]
        linear_combination (C 0 - B₀ 0) * (h2 - g2) - (A 0 - C 0) * (h1 - g1)
      have z1 := (mul_eq_zero.mp k1).resolve_right hΔ
      have z2 := (mul_eq_zero.mp k2).resolve_right hΔ
      exact pt_eq (by linarith) (by linarith)
