import OMAReductions.R_Erdos101_erdos_101_R51
import Mathlib

namespace E101R51W
open EuclideanGeometry

lemma cross_zero {p q X Y Z : ℝ²} (hX : X ∈ line[ℝ, p, q]) (hY : Y ∈ line[ℝ, p, q])
    (hZ : Z ∈ line[ℝ, p, q]) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨r, rfl⟩ := hX
  obtain ⟨s, rfl⟩ := hY
  obtain ⟨t, rfl⟩ := hZ
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

lemma lm (X Y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap X Y t) i = X i + t * (Y i - X i) := by
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

lemma pt_ext {X Y : ℝ²} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma nz (x0 x1 y0 y1 : ℝ) (h : (y0 - x0) ^ 2 + (y1 - x1) ^ 2 = 0) :
    y0 - x0 = 0 ∧ y1 - x1 = 0 := by
  constructor <;> nlinarith [sq_nonneg (y0 - x0), sq_nonneg (y1 - x1)]

lemma wzero (u0 u1 v0 v1 w0 w1 : ℝ) (h1 : u0 * w1 - u1 * w0 = 0) (h2 : v0 * w1 - v1 * w0 = 0)
    (h : u0 * v1 - u1 * v0 ≠ 0) : w0 = 0 ∧ w1 = 0 := by
  have key : (w0 ^ 2 + w1 ^ 2) * (u0 * v1 - u1 * v0) = 0 := by
    linear_combination (w0 * v0 + w1 * v1) * h1 - (w0 * u0 + w1 * u1) * h2
  have hw := (mul_eq_zero.mp key).resolve_right h
  constructor <;> nlinarith [sq_nonneg w0, sq_nonneg w1]

end E101R51W

open EuclideanGeometry E101R51W in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R51.H1 := by
  intro S B hB A B₀ C Δ a₂ b₂ c₂ hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ hA1 hD1 hB2 hD2 hC3 hD3
  have hΔd : Δ = (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) := rfl
  have had : a₂ = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 := rfl
  have hbd : b₂ = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := rfl
  have hcd : c₂ = (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 := rfl
  clear_value Δ a₂ b₂ c₂
  have ha0 : 0 < a₂ := by
    rcases (show 0 ≤ a₂ by rw [had]; positivity).lt_or_eq with h | h
    · exact h
    · obtain ⟨e0, e1⟩ := nz _ _ _ _ (by rw [← had]; exact h.symm)
      exact absurd (by rw [hΔd]; linear_combination (B₀ 0 - A 0) * e1 - (B₀ 1 - A 1) * e0) hΔ
  have hb0 : 0 < b₂ := by
    rcases (show 0 ≤ b₂ by rw [hbd]; positivity).lt_or_eq with h | h
    · exact h
    · obtain ⟨e0, e1⟩ := nz _ _ _ _ (by rw [← hbd]; exact h.symm)
      exact absurd (by rw [hΔd]; linear_combination -(B₀ 0 - A 0) * e1 + (B₀ 1 - A 1) * e0) hΔ
  have hc0 : 0 < c₂ := by
    rcases (show 0 ≤ c₂ by rw [hcd]; positivity).lt_or_eq with h | h
    · exact h
    · obtain ⟨e0, e1⟩ := nz _ _ _ _ (by rw [← hcd]; exact h.symm)
      exact absurd (by rw [hΔd]; linear_combination (C 1 - A 1) * e0 - (C 0 - A 0) * e1) hΔ
  have hbc : b₂ + c₂ ≠ 0 := by positivity
  have hca : c₂ + a₂ ≠ 0 := by positivity
  have hab : a₂ + b₂ ≠ 0 := by positivity
  have hs : a₂ + b₂ + c₂ ≠ 0 := by positivity
  obtain ⟨K, hKd⟩ : ∃ K : ℝ², K = AffineMap.lineMap A (AffineMap.lineMap B₀ C (c₂ / (b₂ + c₂)))
      ((b₂ + c₂) / (a₂ + b₂ + c₂)) := ⟨_, rfl⟩
  have hK : ∀ i, K i = (a₂ * A i + b₂ * B₀ i + c₂ * C i) / (a₂ + b₂ + c₂) := by
    intro i
    rw [hKd, lm, lm]
    field_simp
    ring
  have hK1 : K ∈ L₁ := by rw [hKd]; exact AffineMap.lineMap_mem _ hA1 hD1
  have hK2 : K ∈ L₂ := by
    have e : K = AffineMap.lineMap B₀ (AffineMap.lineMap C A (a₂ / (c₂ + a₂)))
        ((c₂ + a₂) / (a₂ + b₂ + c₂)) := by
      apply pt_ext <;> (rw [hK, lm, lm]; field_simp; ring)
    rw [e]; exact AffineMap.lineMap_mem _ hB2 hD2
  have hK3 : K ∈ L₃ := by
    have e : K = AffineMap.lineMap C (AffineMap.lineMap A B₀ (b₂ / (a₂ + b₂)))
        ((a₂ + b₂) / (a₂ + b₂ + c₂)) := by
      apply pt_ext <;> (rw [hK, lm, lm]; field_simp; ring)
    rw [e]; exact AffineMap.lineMap_mem _ hC3 hD3
  refine ⟨⟨K, hK1, hK2, hK3⟩, ?_, ?_⟩
  · intro Q hQ1 hQ2
    obtain ⟨⟨p1, -, q1, -, -, rfl⟩, -⟩ := hB L₁ hL₁
    obtain ⟨⟨p2, -, q2, -, -, rfl⟩, -⟩ := hB L₂ hL₂
    have c1 := cross_zero hA1 hD1 hQ1
    have c1k := cross_zero hA1 hD1 hK1
    have c2 := cross_zero hB2 hD2 hQ2
    have c2k := cross_zero hB2 hD2 hK2
    rw [lm, lm] at c1 c1k c2 c2k
    have t1p : 0 < c₂ / (b₂ + c₂) := by positivity
    have t1l : c₂ / (b₂ + c₂) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have t2p : 0 < a₂ / (c₂ + a₂) := by positivity
    have t2l : a₂ / (c₂ + a₂) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hfac : 0 < (1 - c₂ / (b₂ + c₂)) * (1 - a₂ / (c₂ + a₂)) + c₂ / (b₂ + c₂) := by
      have := mul_pos (sub_pos.mpr t1l) (sub_pos.mpr t2l)
      linarith
    obtain ⟨w0, w1⟩ := wzero
      (B₀ 0 + c₂ / (b₂ + c₂) * (C 0 - B₀ 0) - A 0) (B₀ 1 + c₂ / (b₂ + c₂) * (C 1 - B₀ 1) - A 1)
      (C 0 + a₂ / (c₂ + a₂) * (A 0 - C 0) - B₀ 0) (C 1 + a₂ / (c₂ + a₂) * (A 1 - C 1) - B₀ 1)
      (Q 0 - K 0) (Q 1 - K 1) (by linear_combination c1 - c1k) (by linear_combination c2 - c2k)
      (by
        have e : (B₀ 0 + c₂ / (b₂ + c₂) * (C 0 - B₀ 0) - A 0) *
              (C 1 + a₂ / (c₂ + a₂) * (A 1 - C 1) - B₀ 1) -
            (B₀ 1 + c₂ / (b₂ + c₂) * (C 1 - B₀ 1) - A 1) *
              (C 0 + a₂ / (c₂ + a₂) * (A 0 - C 0) - B₀ 0) =
            ((1 - c₂ / (b₂ + c₂)) * (1 - a₂ / (c₂ + a₂)) + c₂ / (b₂ + c₂)) * Δ := by
          rw [hΔd]; ring
        rw [e]
        exact mul_ne_zero hfac.ne' hΔ)
    have hQK : Q = K := pt_ext (by linarith) (by linarith)
    subst hQK
    refine ⟨hK3, ?_, ?_, ?_⟩ <;> (rw [hK, hK, hΔd]; field_simp; ring)
  · intro P
    obtain ⟨Xa, hXa⟩ : ∃ x : ℝ, x = (C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0) :=
      ⟨_, rfl⟩
    obtain ⟨Xb, hXb⟩ : ∃ x : ℝ, x = (A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0) :=
      ⟨_, rfl⟩
    obtain ⟨Xc, hXc⟩ : ∃ x : ℝ, x = (B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0) :=
      ⟨_, rfl⟩
    have hsum : Δ = Xa + Xb + Xc := by rw [hΔd, hXa, hXb, hXc]; ring
    rw [← hXa, ← hXb, ← hXc, hsum]
    have e : (a₂ + b₂ + c₂) * (b₂ * c₂ * Xa ^ 2 + c₂ * a₂ * Xb ^ 2 + a₂ * b₂ * Xc ^ 2) -
        a₂ * b₂ * c₂ * (Xa + Xb + Xc) ^ 2 =
        c₂ * (a₂ * Xb - b₂ * Xa) ^ 2 + a₂ * (b₂ * Xc - c₂ * Xb) ^ 2 +
          b₂ * (c₂ * Xa - a₂ * Xc) ^ 2 := by ring
    have h1 := mul_nonneg hc0.le (sq_nonneg (a₂ * Xb - b₂ * Xa))
    have h2 := mul_nonneg ha0.le (sq_nonneg (b₂ * Xc - c₂ * Xb))
    have h3 := mul_nonneg hb0.le (sq_nonneg (c₂ * Xa - a₂ * Xc))
    linarith
