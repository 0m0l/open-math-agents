import OMAReductions.R_Erdos101_erdos_101_R53
import Mathlib

-- Step Erdos101.erdos_101.R53.H1: Steiner's orthologic triangles theorem (reciprocal concurrency).
-- Credit: @faddat

/-!
A line of `B` through `X` all of whose points satisfy `(U - X) · n = 0` with `n ≠ 0` is exactly that
line. The three perpendiculars from `X, Y, Z` to the sides have normals summing to zero, so they are
concurrent iff `K = X · (C - B) + Y · (A - C) + Z · (B - A) = 0` (two of them always meet, the normals
being independent), and the distance condition equals `2 K`. The perpendiculars from `A, B, C` give
`K' = -K` in the same way.
-/

namespace OMA.R53H1Proof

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


lemma solve2 (a0 a1 b0 b1 c d : ℝ) (h : a0 * b1 - a1 * b0 ≠ 0) :
    ∃ x y : ℝ, a0 * x + a1 * y = c ∧ b0 * x + b1 * y = d :=
  ⟨(c * b1 - a1 * d) * (a0 * b1 - a1 * b0)⁻¹, (a0 * d - c * b0) * (a0 * b1 - a1 * b0)⁻¹,
    by linear_combination c * mul_inv_cancel₀ h, by linear_combination d * mul_inv_cancel₀ h⟩

lemma nz3 {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    C 0 - B 0 ≠ 0 ∨ C 1 - B 1 ≠ 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h0, h1⟩ := hc
  apply h
  linear_combination (B 0 - A 0) * h1 - (B 1 - A 1) * h0

lemma perpL {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X : EuclideanSpace ℝ (Fin 2)} {n0 n1 : ℝ} (hX : X ∈ L)
    (hperp : ∀ U ∈ L, (U 0 - X 0) * n0 + (U 1 - X 1) * n1 = 0) (hn : n0 ≠ 0 ∨ n1 ≠ 0)
    (U : EuclideanSpace ℝ (Fin 2)) : U ∈ L ↔ (U 0 - X 0) * n0 + (U 1 - X 1) * n1 = 0 := by
  have hL' := hL
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL'
  have ha : a ∈ affineSpan ℝ {a, b} := left_mem_affineSpan_pair ℝ a b
  have hb : b ∈ affineSpan ℝ {a, b} := right_mem_affineSpan_pair ℝ a b
  obtain ⟨V, hV, hXV⟩ : ∃ V, V ∈ affineSpan ℝ {a, b} ∧ X ≠ V := by
    by_cases h : X = a
    · exact ⟨b, hb, by rw [h]; exact hab⟩
    · exact ⟨a, ha, h⟩
  have eV := hperp V hV
  rw [axis hL hXV hX hV hn (c := n0 * X 0 + n1 * X 1) rfl (by linear_combination eV)]
  constructor <;> intro h <;> linarith

end OMA.R53H1Proof

open OMA.R53H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R53.H1 := by
  intro S B hB A B₀ C X Y Z hΔ hΔ' L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃ hX1 pX hY2 pY hZ3 pZ
    hA4 pA hB5 pB hC6 pC
  have eL1 := perpL (hB _ hL₁) hX1 pX (nz3 hΔ)
  have eL2 := perpL (hB _ hL₂) hY2 pY (nz3 (A := B₀) (B := C) (C := A) (by
    intro h; apply hΔ; linear_combination h))
  have eL3 := perpL (hB _ hL₃) hZ3 pZ (nz3 (A := C) (B := A) (C := B₀) (by
    intro h; apply hΔ; linear_combination h))
  have eM1 := perpL (hB _ hM₁) hA4 pA (nz3 hΔ')
  have eM2 := perpL (hB _ hM₂) hB5 pB (nz3 (A := Y) (B := Z) (C := X) (by
    intro h; apply hΔ'; linear_combination h))
  have eM3 := perpL (hB _ hM₃) hC6 pC (nz3 (A := Z) (B := X) (C := Y) (by
    intro h; apply hΔ'; linear_combination h))
  have keyL : (∃ Pv : EuclideanSpace ℝ (Fin 2), Pv ∈ L₁ ∧ Pv ∈ L₂ ∧ Pv ∈ L₃) ↔ (X 0 * (C 0 - B₀ 0) + X 1 * (C 1 - B₀ 1) + Y 0 * (A 0 - C 0) + Y 1 * (A 1 - C 1) + Z 0 * (B₀ 0 - A 0) + Z 1 * (B₀ 1 - A 1)) = 0 := by
    constructor
    · rintro ⟨Pv, h1, h2, h3⟩
      rw [eL1] at h1
      rw [eL2] at h2
      rw [eL3] at h3
      linear_combination -(h1 + h2 + h3)
    · intro hK
      obtain ⟨x, y, ex, ey⟩ := solve2 (C 0 - B₀ 0) (C 1 - B₀ 1) (A 0 - C 0) (A 1 - C 1)
        ((C 0 - B₀ 0) * X 0 + (C 1 - B₀ 1) * X 1) ((A 0 - C 0) * Y 0 + (A 1 - C 1) * Y 1)
        (by intro h; apply hΔ; linear_combination h)
      obtain ⟨Pv, hP0, hP1⟩ := mkpt x y
      refine ⟨Pv, ?_, ?_, ?_⟩
      · rw [eL1, hP0, hP1]; linear_combination ex
      · rw [eL2, hP0, hP1]; linear_combination ey
      · rw [eL3, hP0, hP1]; linear_combination -ex - ey - hK
  have keyM : (∃ Pv : EuclideanSpace ℝ (Fin 2), Pv ∈ M₁ ∧ Pv ∈ M₂ ∧ Pv ∈ M₃) ↔ (A 0 * (Z 0 - Y 0) + A 1 * (Z 1 - Y 1) + B₀ 0 * (X 0 - Z 0) + B₀ 1 * (X 1 - Z 1) + C 0 * (Y 0 - X 0) + C 1 * (Y 1 - X 1)) = 0 := by
    constructor
    · rintro ⟨Pv, h1, h2, h3⟩
      rw [eM1] at h1
      rw [eM2] at h2
      rw [eM3] at h3
      linear_combination -(h1 + h2 + h3)
    · intro hK
      obtain ⟨x, y, ex, ey⟩ := solve2 (Z 0 - Y 0) (Z 1 - Y 1) (X 0 - Z 0) (X 1 - Z 1)
        ((Z 0 - Y 0) * A 0 + (Z 1 - Y 1) * A 1) ((X 0 - Z 0) * B₀ 0 + (X 1 - Z 1) * B₀ 1)
        (by intro h; apply hΔ'; linear_combination h)
      obtain ⟨Pv, hP0, hP1⟩ := mkpt x y
      refine ⟨Pv, ?_, ?_, ?_⟩
      · rw [eM1, hP0, hP1]; linear_combination ex
      · rw [eM2, hP0, hP1]; linear_combination ey
      · rw [eM3, hP0, hP1]; linear_combination -ex - ey - hK
  refine ⟨keyL.trans ⟨fun h => by linear_combination 2 * h, fun h => by linear_combination h / 2⟩,
    keyL.trans (Iff.trans ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩ keyM.symm)⟩
