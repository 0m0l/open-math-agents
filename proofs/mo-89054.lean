import OMAStatements.S_mo_89054
import Mathlib

namespace OMA89054

theorem bin313 (x y : ℤ) (v : ℤ) (h : 3 * x ^ 2 + x * y + 3 * y ^ 2 = v) (hv : v ≤ 21) :
    v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 12 ∨ v = 13 ∨ v = 17 ∨ v = 20 ∨ 21 < v := by
  have hx : x ^ 2 ≤ 9 := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (6 * x + y)]
  have hy : y ^ 2 ≤ 9 := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (6 * x + y)]
  have hx1 : -3 ≤ x := by nlinarith
  have hx2 : x ≤ 3 := by nlinarith
  have hy1 : -3 ≤ y := by nlinarith
  have hy2 : y ≤ 3 := by nlinarith
  subst h
  interval_cases x <;> interval_cases y <;> omega

theorem bin37 (x y : ℤ) (v : ℤ) (h : 3 * x ^ 2 + 7 * y ^ 2 = v) (hv : v ≤ 21) :
    v = 0 ∨ v = 3 ∨ v = 7 ∨ v = 10 ∨ v = 12 ∨ v = 19 ∨ 21 < v := by
  have hx1 : -2 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 2 := by nlinarith [sq_nonneg y]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x]
  subst h
  interval_cases x <;> interval_cases y <;> omega

end OMA89054

open OMA.S_mo_89054 in
theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro A B m n ⟨x1, y1, z1, w1, rfl⟩ ⟨x2, y2, z2, w2, rfl⟩
    exact ⟨x1*x2 - A*y1*y2 - B*z1*z2 - A*B*w1*w2, x1*y2 + y1*x2 + B*z1*w2 - B*w1*z2,
      x1*z2 + z1*x2 - A*y1*w2 + A*w1*y2, x1*w2 + w1*x2 + y1*z2 - z1*y2, by ring⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 1, 0, 0, by norm_num⟩
  · rintro ⟨x, y, z, w, h⟩
    have h1 := OMA89054.bin37 x y (3 * x ^ 2 + 7 * y ^ 2) rfl (by nlinarith [sq_nonneg z, sq_nonneg w])
    have h2 := OMA89054.bin37 z w (3 * z ^ 2 + 7 * w ^ 2) rfl (by nlinarith [sq_nonneg x, sq_nonneg y])
    omega
  · exact ⟨0, 0, 1, 0, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num⟩
  · rintro ⟨x, y, z, w, h⟩
    have p1 : 0 ≤ 3 * x ^ 2 + x * y + 3 * y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
    have p2 : 0 ≤ 3 * z ^ 2 + z * w + 3 * w ^ 2 := by nlinarith [sq_nonneg (z + w), sq_nonneg (z - w)]
    have h1 := OMA89054.bin313 x y _ rfl (by linarith)
    have h2 := OMA89054.bin313 z w _ rfl (by linarith)
    omega
