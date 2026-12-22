import OMAReductions.R_oeis_a377224_R1_H3_R1
import Mathlib

namespace Ternary25
open OMA.R_oeis_a377224_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem planes11 : ∀ x y z : ZMod 11, (x^2+y^2+z^2 : ZMod 11) ∈ [0, 2, 6, 7, 8, 10] → ((1)*x + (8)*y + (10)*z)=0 ∨ ((1)*x + (8)*y + (1)*z)=0 ∨ ((1)*x + (10)*y + (8)*z)=0 ∨ ((1)*x + (10)*y + (3)*z)=0 ∨ ((1)*x + (1)*y + (8)*z)=0 ∨ ((1)*x + (3)*y + (10)*z)=0 ∨ ((1)*x + (7)*y + (7)*z)=0 ∨ ((1)*x + (7)*y + (4)*z)=0 ∨ ((1)*x + (4)*y + (7)*z)=0 ∨ ((1)*x + (3)*y + (1)*z)=0 ∨ ((1)*x + (1)*y + (3)*z)=0 ∨ ((1)*x + (4)*y + (4)*z)=0 := by decide

private theorem matrix11_0 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (8)*y + (10)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-2)*x + (6)*y + (-9)*z) := by
    refine ⟨(-2)*t + ((0)*x + (2)*y + (1)*z), ?_⟩
    linear_combination (-2) * ht
  have hf : (5:ℤ) ∣ ((-2)*x + (6)*y + (-9)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-2)*x + (6)*y + (-9)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-9)*x + (-6)*y + (-2)*z) := by
    refine ⟨(-9)*t + ((0)*x + (6)*y + (8)*z), ?_⟩
    linear_combination (-9) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-9)*x + (-6)*y + (-2)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-6)*x + (7)*y + (6)*z) := by
    refine ⟨(-6)*t + ((0)*x + (5)*y + (6)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-6)*x + (7)*y + (6)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-2)*x + (6)*y + (-9)*z)^2+((-9)*x + (-6)*y + (-2)*z)^2+((-6)*x + (7)*y + (6)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_1 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (8)*y + (1)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-6)*x + (7)*y + (-6)*z) := by
    refine ⟨(-6)*t + ((0)*x + (5)*y + (0)*z), ?_⟩
    linear_combination (-6) * ht
  have hf : (5:ℤ) ∣ ((-6)*x + (7)*y + (-6)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-6)*x + (7)*y + (-6)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-9)*x + (-6)*y + (2)*z) := by
    refine ⟨(-9)*t + ((0)*x + (6)*y + (1)*z), ?_⟩
    linear_combination (-9) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-9)*x + (-6)*y + (2)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((2)*x + (-6)*y + (-9)*z) := by
    refine ⟨(2)*t + ((0)*x + (-2)*y + (-1)*z), ?_⟩
    linear_combination (2) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((2)*x + (-6)*y + (-9)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-6)*x + (7)*y + (-6)*z)^2+((-9)*x + (-6)*y + (2)*z)^2+((2)*x + (-6)*y + (-9)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_2 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (10)*y + (8)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-2)*x + (-9)*y + (6)*z) := by
    refine ⟨(-2)*t + ((0)*x + (1)*y + (2)*z), ?_⟩
    linear_combination (-2) * ht
  have hf : (5:ℤ) ∣ ((-2)*x + (-9)*y + (6)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-2)*x + (-9)*y + (6)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-9)*x + (-2)*y + (-6)*z) := by
    refine ⟨(-9)*t + ((0)*x + (8)*y + (6)*z), ?_⟩
    linear_combination (-9) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-9)*x + (-2)*y + (-6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-6)*x + (6)*y + (7)*z) := by
    refine ⟨(-6)*t + ((0)*x + (6)*y + (5)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-6)*x + (6)*y + (7)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-2)*x + (-9)*y + (6)*z)^2+((-9)*x + (-2)*y + (-6)*z)^2+((-6)*x + (6)*y + (7)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_3 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (10)*y + (3)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-9)*x + (-2)*y + (6)*z) := by
    refine ⟨(-9)*t + ((0)*x + (8)*y + (3)*z), ?_⟩
    linear_combination (-9) * ht
  have hf : (5:ℤ) ∣ ((-9)*x + (-2)*y + (6)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-9)*x + (-2)*y + (6)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-2)*x + (-9)*y + (-6)*z) := by
    refine ⟨(-2)*t + ((0)*x + (1)*y + (0)*z), ?_⟩
    linear_combination (-2) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-2)*x + (-9)*y + (-6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((6)*x + (-6)*y + (7)*z) := by
    refine ⟨(6)*t + ((0)*x + (-6)*y + (-1)*z), ?_⟩
    linear_combination (6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((6)*x + (-6)*y + (7)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-9)*x + (-2)*y + (6)*z)^2+((-2)*x + (-9)*y + (-6)*z)^2+((6)*x + (-6)*y + (7)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_4 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (1)*y + (8)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-6)*x + (-6)*y + (7)*z) := by
    refine ⟨(-6)*t + ((0)*x + (0)*y + (5)*z), ?_⟩
    linear_combination (-6) * ht
  have hf : (5:ℤ) ∣ ((-6)*x + (-6)*y + (7)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-6)*x + (-6)*y + (7)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-9)*x + (2)*y + (-6)*z) := by
    refine ⟨(-9)*t + ((0)*x + (1)*y + (6)*z), ?_⟩
    linear_combination (-9) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-9)*x + (2)*y + (-6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((2)*x + (-9)*y + (-6)*z) := by
    refine ⟨(2)*t + ((0)*x + (-1)*y + (-2)*z), ?_⟩
    linear_combination (2) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((2)*x + (-9)*y + (-6)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-6)*x + (-6)*y + (7)*z)^2+((-9)*x + (2)*y + (-6)*z)^2+((2)*x + (-9)*y + (-6)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_5 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (3)*y + (10)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((-9)*x + (6)*y + (-2)*z) := by
    refine ⟨(-9)*t + ((0)*x + (3)*y + (8)*z), ?_⟩
    linear_combination (-9) * ht
  have hf : (5:ℤ) ∣ ((-9)*x + (6)*y + (-2)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((-9)*x + (6)*y + (-2)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((6)*x + (7)*y + (-6)*z) := by
    refine ⟨(6)*t + ((0)*x + (-1)*y + (-6)*z), ?_⟩
    linear_combination (6) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((6)*x + (7)*y + (-6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-2)*x + (-6)*y + (-9)*z) := by
    refine ⟨(-2)*t + ((0)*x + (0)*y + (1)*z), ?_⟩
    linear_combination (-2) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-2)*x + (-6)*y + (-9)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-9)*x + (6)*y + (-2)*z)^2+((6)*x + (7)*y + (-6)*z)^2+((-2)*x + (-6)*y + (-9)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_6 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (7)*y + (7)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((7)*x + (-6)*y + (-6)*z) := by
    refine ⟨(7)*t + ((0)*x + (-5)*y + (-5)*z), ?_⟩
    linear_combination (7) * ht
  have hf : (5:ℤ) ∣ ((7)*x + (-6)*y + (-6)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((7)*x + (-6)*y + (-6)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-6)*x + (-9)*y + (2)*z) := by
    refine ⟨(-6)*t + ((0)*x + (3)*y + (4)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((-6)*x + (-9)*y + (2)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-6)*x + (2)*y + (-9)*z) := by
    refine ⟨(-6)*t + ((0)*x + (4)*y + (3)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-6)*x + (2)*y + (-9)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((7)*x + (-6)*y + (-6)*z)^2+((-6)*x + (-9)*y + (2)*z)^2+((-6)*x + (2)*y + (-9)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_7 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (7)*y + (4)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((6)*x + (-2)*y + (-9)*z) := by
    refine ⟨(6)*t + ((0)*x + (-4)*y + (-3)*z), ?_⟩
    linear_combination (6) * ht
  have hf : (5:ℤ) ∣ ((6)*x + (-2)*y + (-9)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((6)*x + (-2)*y + (-9)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((7)*x + (-6)*y + (6)*z) := by
    refine ⟨(7)*t + ((0)*x + (-5)*y + (-2)*z), ?_⟩
    linear_combination (7) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((7)*x + (-6)*y + (6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-6)*x + (-9)*y + (-2)*z) := by
    refine ⟨(-6)*t + ((0)*x + (3)*y + (2)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-6)*x + (-9)*y + (-2)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((6)*x + (-2)*y + (-9)*z)^2+((7)*x + (-6)*y + (6)*z)^2+((-6)*x + (-9)*y + (-2)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_8 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (4)*y + (7)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  have hp0 : (11:ℤ) ∣ ((6)*x + (-9)*y + (-2)*z) := by
    refine ⟨(6)*t + ((0)*x + (-3)*y + (-4)*z), ?_⟩
    linear_combination (6) * ht
  have hf : (5:ℤ) ∣ ((6)*x + (-9)*y + (-2)*z) := by omega
  obtain ⟨w0, hw0⟩ : (55:ℤ) ∣ ((6)*x + (-9)*y + (-2)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((7)*x + (6)*y + (-6)*z) := by
    refine ⟨(7)*t + ((0)*x + (-2)*y + (-5)*z), ?_⟩
    linear_combination (7) * ht
  obtain ⟨w1, hw1⟩ : (11:ℤ) ∣ ((7)*x + (6)*y + (-6)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-6)*x + (-2)*y + (-9)*z) := by
    refine ⟨(-6)*t + ((0)*x + (2)*y + (3)*z), ?_⟩
    linear_combination (-6) * ht
  obtain ⟨w2, hw2⟩ : (11:ℤ) ∣ ((-6)*x + (-2)*y + (-9)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((6)*x + (-9)*y + (-2)*z)^2+((7)*x + (6)*y + (-6)*z)^2+((-6)*x + (-2)*y + (-9)*z)^2 = 121*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_9 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (3)*y + (1)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := hs
  have hp0 : (11:ℤ) ∣ ((8)*x + (-31)*y + (8)*z) := by
    refine ⟨(8)*t + ((0)*x + (-5)*y + (0)*z), ?_⟩
    linear_combination (8) * ht
  have ht0 : (3:ℤ) ∣ ((8)*x + (-31)*y + (8)*z) := by
    refine ⟨(8)*v + ((0)*x + (-13)*y + (0)*z), ?_⟩
    linear_combination (8) * hv
  have hf : (5:ℤ) ∣ ((8)*x + (-31)*y + (8)*z) := by omega
  obtain ⟨w0, hw0⟩ : (165:ℤ) ∣ ((8)*x + (-31)*y + (8)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((1)*x + (-8)*y + (-32)*z) := by
    refine ⟨(1)*t + ((0)*x + (-1)*y + (-3)*z), ?_⟩
    linear_combination (1) * ht
  have ht1 : (3:ℤ) ∣ ((1)*x + (-8)*y + (-32)*z) := by
    refine ⟨(1)*v + ((0)*x + (-3)*y + (-11)*z), ?_⟩
    linear_combination (1) * hv
  obtain ⟨w1, hw1⟩ : (33:ℤ) ∣ ((1)*x + (-8)*y + (-32)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-32)*x + (-8)*y + (1)*z) := by
    refine ⟨(-32)*t + ((0)*x + (8)*y + (3)*z), ?_⟩
    linear_combination (-32) * ht
  have ht2 : (3:ℤ) ∣ ((-32)*x + (-8)*y + (1)*z) := by
    refine ⟨(-32)*v + ((0)*x + (8)*y + (11)*z), ?_⟩
    linear_combination (-32) * hv
  obtain ⟨w2, hw2⟩ : (33:ℤ) ∣ ((-32)*x + (-8)*y + (1)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((8)*x + (-31)*y + (8)*z)^2+((1)*x + (-8)*y + (-32)*z)^2+((-32)*x + (-8)*y + (1)*z)^2 = 1089*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_10 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (1)*y + (3)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := hs
  have hp0 : (11:ℤ) ∣ ((8)*x + (8)*y + (-31)*z) := by
    refine ⟨(8)*t + ((0)*x + (0)*y + (-5)*z), ?_⟩
    linear_combination (8) * ht
  have ht0 : (3:ℤ) ∣ ((8)*x + (8)*y + (-31)*z) := by
    refine ⟨(8)*v + ((0)*x + (0)*y + (-13)*z), ?_⟩
    linear_combination (8) * hv
  have hf : (5:ℤ) ∣ ((8)*x + (8)*y + (-31)*z) := by omega
  obtain ⟨w0, hw0⟩ : (165:ℤ) ∣ ((8)*x + (8)*y + (-31)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((1)*x + (-32)*y + (-8)*z) := by
    refine ⟨(1)*t + ((0)*x + (-3)*y + (-1)*z), ?_⟩
    linear_combination (1) * ht
  have ht1 : (3:ℤ) ∣ ((1)*x + (-32)*y + (-8)*z) := by
    refine ⟨(1)*v + ((0)*x + (-11)*y + (-3)*z), ?_⟩
    linear_combination (1) * hv
  obtain ⟨w1, hw1⟩ : (33:ℤ) ∣ ((1)*x + (-32)*y + (-8)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-32)*x + (1)*y + (-8)*z) := by
    refine ⟨(-32)*t + ((0)*x + (3)*y + (8)*z), ?_⟩
    linear_combination (-32) * ht
  have ht2 : (3:ℤ) ∣ ((-32)*x + (1)*y + (-8)*z) := by
    refine ⟨(-32)*v + ((0)*x + (11)*y + (8)*z), ?_⟩
    linear_combination (-32) * hv
  obtain ⟨w2, hw2⟩ : (33:ℤ) ∣ ((-32)*x + (1)*y + (-8)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((8)*x + (8)*y + (-31)*z)^2+((1)*x + (-32)*y + (-8)*z)^2+((-32)*x + (1)*y + (-8)*z)^2 = 1089*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

private theorem matrix11_11 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (h : (11:ℤ) ∣ ((1)*x + (4)*y + (4)*z)) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := hs
  have hp0 : (11:ℤ) ∣ ((-31)*x + (8)*y + (8)*z) := by
    refine ⟨(-31)*t + ((0)*x + (12)*y + (12)*z), ?_⟩
    linear_combination (-31) * ht
  have ht0 : (3:ℤ) ∣ ((-31)*x + (8)*y + (8)*z) := by
    refine ⟨(-31)*v + ((0)*x + (13)*y + (13)*z), ?_⟩
    linear_combination (-31) * hv
  have hf : (5:ℤ) ∣ ((-31)*x + (8)*y + (8)*z) := by omega
  obtain ⟨w0, hw0⟩ : (165:ℤ) ∣ ((-31)*x + (8)*y + (8)*z) := by omega
  have hp1 : (11:ℤ) ∣ ((-8)*x + (1)*y + (-32)*z) := by
    refine ⟨(-8)*t + ((0)*x + (3)*y + (0)*z), ?_⟩
    linear_combination (-8) * ht
  have ht1 : (3:ℤ) ∣ ((-8)*x + (1)*y + (-32)*z) := by
    refine ⟨(-8)*v + ((0)*x + (3)*y + (-8)*z), ?_⟩
    linear_combination (-8) * hv
  obtain ⟨w1, hw1⟩ : (33:ℤ) ∣ ((-8)*x + (1)*y + (-32)*z) := by omega
  have hp2 : (11:ℤ) ∣ ((-8)*x + (-32)*y + (1)*z) := by
    refine ⟨(-8)*t + ((0)*x + (0)*y + (3)*z), ?_⟩
    linear_combination (-8) * ht
  have ht2 : (3:ℤ) ∣ ((-8)*x + (-32)*y + (1)*z) := by
    refine ⟨(-8)*v + ((0)*x + (-8)*y + (3)*z), ?_⟩
    linear_combination (-8) * hv
  obtain ⟨w2, hw2⟩ : (33:ℤ) ∣ ((-8)*x + (-32)*y + (1)*z) := by omega
  refine ⟨w0,w1,w2,?_⟩
  have gram : ((-31)*x + (8)*y + (8)*z)^2+((-8)*x + (1)*y + (-32)*z)^2+((-8)*x + (-32)*y + (1)*z)^2 = 1089*(x^2+y^2+z^2) := by ring
  rw [hw0,hw1,hw2] at gram
  linarith only [gram]

theorem aligned11 (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2) (hs : 3 ∣ x+y+z) (hq : ((x^2+y^2+z^2:ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) : ∃ k u v : ℤ, 25*k^2+u^2+v^2 = x^2+y^2+z^2 := by
  push_cast at hq
  have h := planes11 (x:ZMod 11) y z hq
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · apply matrix11_0 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_1 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_2 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_3 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_4 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_5 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_6 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_7 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_8 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_9 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_10 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h
  · apply matrix11_11 x y z hx hy hz hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h

private theorem aligned_or_three (x y z : ℤ) (hx : x%5=2) (hy : y%5=2) (hz : z%5=2)
    (hm : (x^2+y^2+z^2)%3=0) :
    (3:ℤ) ∣ x+y+z ∨ ∃ k b c : ℤ, 25*k^2+b^2+c^2=x^2+y^2+z^2 := by
  have congr := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add ((Int.mod_modEq z 3).pow 2)
  have hsum : ((x%3)^2+(y%3)^2+(z%3)^2)%3=0 := congr.eq.trans hm
  have hr : 3 ∣ x+y+z ∨ (x+2*y+2*z)%3=0 ∨ (y+2*z+2*x)%3=0 ∨ (z+2*x+2*y)%3=0 := by
    by_contra! h
    have X : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    have Y : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    have Z : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
    rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z <;> simp [X,Y,Z] at hsum <;> omega
  rcases hr with yes | h | h | h
  · exact Or.inl yes
  · exact Or.inr (rotate_div3 x y z _ rfl hx hy hz h)
  · exact Or.inr (rotate_div3 y z x _ (by ring) hy hz hx h)
  · exact Or.inr (rotate_div3 z x y _ (by ring) hz hx hy h)

theorem rotate (m : ℕ) (h5 : (m:ℤ)%5=2) (h3 : (m:ℤ)%3=0)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2=m) (hq : ((m:ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) :
    ∃ k u v : ℤ, 25*k^2+u^2+v^2 = (m:ℤ) := by
  obtain ⟨a,b,c,he⟩ := h
  rcases mod5_cases_of_sum_three_sq a b c (by rwa [he]) with (ha|hb|hc) | ⟨ha,hb,hc⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero ha
    exact ⟨k,b,c, by linarith only [he]⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero hb
    exact ⟨k,a,c, by linarith only [he]⟩
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero hc
    exact ⟨k,a,b, by linarith only [he]⟩
  obtain ⟨x,hx,hx5,_⟩ := align_mod5_two a ha
  obtain ⟨y,hy,hy5,_⟩ := align_mod5_two b hb
  obtain ⟨z,hz,hz5,_⟩ := align_mod5_two c hc
  have hm : x^2+y^2+z^2=m := by rwa [hx,hy,hz]
  rw [←hm] at h3 hq ⊢
  rcases aligned_or_three x y z hx5 hy5 hz5 h3 with hs | done
  ·
    exact aligned11 x y z hx5 hy5 hz5 hs hq
  · exact done
end Ternary25
namespace OMA.R_oeis_a377224_R1_H3_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n%9=2 → ((((20*n+2:ℕ):ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) → ∃ a b c : ℤ, a^2+b^2+c^2=20*(n:ℤ)+2

def H2 : Prop := ∀ n : ℕ, n%9=2 → ¬ ((((20*n+2:ℕ):ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]) → ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1_H3_R1.H1 := by
  intro gauss other n hn
  by_cases h : (((20*n+2:ℕ):ℤ):ZMod 11) ∈ [0, 2, 6, 7, 8, 10]
  · have hs := gauss n hn h
    norm_cast at hs ⊢
    apply Ternary25.rotate (20*n+2) (by omega) (by omega) _ h
    exact_mod_cast hs
  · exact other n hn h
end OMA.R_oeis_a377224_R1_H3_R1_H1_R1
