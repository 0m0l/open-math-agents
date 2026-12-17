import OMAReductions.R_Erdos101_erdos_101_R47
import Mathlib

namespace E101R47W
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

lemma foot (x0 x1 y0 y1 z0 z1 p0 p1 : ℝ)
    (hc : (y0 - x0) * (z1 - x1) - (y1 - x1) * (z0 - x0) = 0)
    (hd : (p0 - z0) * (y0 - x0) + (p1 - z1) * (y1 - x1) = 0)
    (hn : (y0 - x0) ^ 2 + (y1 - x1) ^ 2 ≠ 0) :
    z0 = x0 + (y0 - x0) * ((p0 - x0) * (y0 - x0) + (p1 - x1) * (y1 - x1)) /
        ((y0 - x0) ^ 2 + (y1 - x1) ^ 2) ∧
    z1 = x1 + (y1 - x1) * ((p0 - x0) * (y0 - x0) + (p1 - x1) * (y1 - x1)) /
        ((y0 - x0) ^ 2 + (y1 - x1) ^ 2) := by
  constructor
  · have : (y0 - x0) * ((p0 - x0) * (y0 - x0) + (p1 - x1) * (y1 - x1)) /
        ((y0 - x0) ^ 2 + (y1 - x1) ^ 2) = z0 - x0 := by
      rw [div_eq_iff hn]
      linear_combination (y1 - x1) * hc + (y0 - x0) * hd
    linarith
  · have : (y1 - x1) * ((p0 - x0) * (y0 - x0) + (p1 - x1) * (y1 - x1)) /
        ((y0 - x0) ^ 2 + (y1 - x1) ^ 2) = z1 - x1 := by
      rw [div_eq_iff hn]
      linear_combination -(y0 - x0) * hc + (y1 - x1) * hd
    linarith

lemma nz (x0 x1 y0 y1 : ℝ) (h : (y0 - x0) ^ 2 + (y1 - x1) ^ 2 = 0) :
    y0 - x0 = 0 ∧ y1 - x1 = 0 := by
  constructor <;> nlinarith [sq_nonneg (y0 - x0), sq_nonneg (y1 - x1)]

lemma alg (a0 a1 b0 b1 c0 c1 p0 p1 f10 f11 f20 f21 f30 f31 : ℝ)
    (hD : (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) ≠ 0)
    (hc1 : (c0 - b0) * (f11 - b1) - (c1 - b1) * (f10 - b0) = 0)
    (hd1 : (p0 - f10) * (c0 - b0) + (p1 - f11) * (c1 - b1) = 0)
    (hc2 : (c0 - a0) * (f21 - a1) - (c1 - a1) * (f20 - a0) = 0)
    (hd2 : (p0 - f20) * (c0 - a0) + (p1 - f21) * (c1 - a1) = 0)
    (hc3 : (b0 - a0) * (f31 - a1) - (b1 - a1) * (f30 - a0) = 0)
    (hd3 : (p0 - f30) * (b0 - a0) + (p1 - f31) * (b1 - a1) = 0) :
    (((b0 - a0) ^ 2 + (b1 - a1) ^ 2) *
    ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) *
    ((c0 - b0) ^ 2 + (c1 - b1) ^ 2) *
    ((f20 - f10) * (f31 - f11) - (f21 - f11) * (f30 - f10)) =
    -(((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) ^ 2) *
    (((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
    ((p0 - a0) ^ 2 + (p1 - a1) ^ 2) +
    ((c0 - a0) * (p1 - a1) - (c1 - a1) * (p0 - a0)) *
    ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) +
    ((p0 - a0) * (b1 - a1) - (p1 - a1) * (b0 - a0)) *
    ((c0 - a0) ^ 2 + (c1 - a1) ^ 2))) ∧
    (((f20 - f10) * (f31 - f11) - (f21 - f11) * (f30 - f10) = 0) ↔
    (((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
    ((p0 - a0) ^ 2 + (p1 - a1) ^ 2) +
    ((c0 - a0) * (p1 - a1) - (c1 - a1) * (p0 - a0)) *
    ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) +
    ((p0 - a0) * (b1 - a1) - (p1 - a1) * (b0 - a0)) *
    ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) = 0)) := by
  have n1 : (c0 - b0) ^ 2 + (c1 - b1) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨e0, e1⟩ := nz b0 b1 c0 c1 h
    exact hD (by linear_combination (b0 - a0) * e1 - (b1 - a1) * e0)
  have n2 : (c0 - a0) ^ 2 + (c1 - a1) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨e0, e1⟩ := nz a0 a1 c0 c1 h
    exact hD (by linear_combination (b0 - a0) * e1 - (b1 - a1) * e0)
  have n3 : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨e0, e1⟩ := nz a0 a1 b0 b1 h
    exact hD (by linear_combination (c1 - a1) * e0 - (c0 - a0) * e1)
  obtain ⟨g10, g11⟩ := foot b0 b1 c0 c1 f10 f11 p0 p1 hc1 hd1 n1
  obtain ⟨g20, g21⟩ := foot a0 a1 c0 c1 f20 f21 p0 p1 hc2 hd2 n2
  obtain ⟨g30, g31⟩ := foot a0 a1 b0 b1 f30 f31 p0 p1 hc3 hd3 n3
  have key : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) *
      ((c0 - b0) ^ 2 + (c1 - b1) ^ 2) *
      ((f20 - f10) * (f31 - f11) - (f21 - f11) * (f30 - f10)) =
      -(((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) ^ 2) *
        (((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) * ((p0 - a0) ^ 2 + (p1 - a1) ^ 2) +
          ((c0 - a0) * (p1 - a1) - (c1 - a1) * (p0 - a0)) * ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) +
          ((p0 - a0) * (b1 - a1) - (p1 - a1) * (b0 - a0)) * ((c0 - a0) ^ 2 + (c1 - a1) ^ 2)) := by
    subst g10 g11 g20 g21 g30 g31
    field_simp
    ring
  refine ⟨key, ?_⟩
  have hprod : ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) *
      ((c0 - b0) ^ 2 + (c1 - b1) ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero n3 n2) n1
  have hD2 : -(((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hD)
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hD2
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_left hprod

end E101R47W

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R47.H1 := by
  intro S B hB A B₀ C P F₁ F₂ F₃ hD L₁ hL₁ L₂ hL₂ L₃ hL₃ hB1 hC1 hF1 hd1 hC2 hA2 hF2 hd2 hA3 hB3 hF3 hd3
  obtain ⟨⟨p1, -, q1, -, -, rfl⟩, -⟩ := hB L₁ hL₁
  obtain ⟨⟨p2, -, q2, -, -, rfl⟩, -⟩ := hB L₂ hL₂
  obtain ⟨⟨p3, -, q3, -, -, rfl⟩, -⟩ := hB L₃ hL₃
  exact E101R47W.alg (A 0) (A 1) (B₀ 0) (B₀ 1) (C 0) (C 1) (P 0) (P 1) (F₁ 0) (F₁ 1) (F₂ 0) (F₂ 1)
    (F₃ 0) (F₃ 1) hD (E101R47W.cross_zero hB1 hC1 hF1) hd1 (E101R47W.cross_zero hA2 hC2 hF2) hd2
    (E101R47W.cross_zero hA3 hB3 hF3) hd3
