import OMAStatements.S_mo_155850

namespace OMA.S_mo_155850.Sol1

theorem entries (a b c s t x y : ℝ)
    (h : s • !![a, b; b, c] + t • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![x, y; y, -x]) :
    s * a + t = x ∧ s * b = y ∧ s * c + t = -x := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp at h00 h01 h11
  exact ⟨h00, h01, h11⟩

theorem key : ∀ a b c : ℝ, (a ≠ c ∨ b ≠ 0) →
    ∃! p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      ∃ s t : ℝ, 0 < s ∧
        s • !![a, b; b, c] + t • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![p.1, p.2; p.2, -p.1] := by
  intro a b c hne
  set d := (a - c) / 2 with hd
  have hpos : 0 < d ^ 2 + b ^ 2 := by
    rcases hne with h | h
    · have : d ≠ 0 := by
        intro h0; apply h; rw [hd] at h0; linarith
      positivity
    · positivity
  set r := Real.sqrt (d ^ 2 + b ^ 2) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = d ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨(d / r, b / r), ⟨?_, 1 / r, -(1 / r) * (a + c) / 2, by positivity, ?_⟩, ?_⟩
  · simp only
    have : r ^ 2 ≠ 0 := by positivity
    calc (d / r) ^ 2 + (b / r) ^ 2 = (d ^ 2 + b ^ 2) / r ^ 2 := by ring
      _ = 1 := by rw [← hr2]; exact div_self this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · rintro ⟨x, y⟩ ⟨hn, s, t, hs, h⟩
    obtain ⟨e1, e2, e3⟩ := entries a b c s t x y h
    have hx : x = s * d := by rw [hd]; linarith
    have hy : y = s * b := e2.symm
    have hs2 : s ^ 2 * r ^ 2 = 1 := by
      simp only at hn; rw [hx, hy] at hn; rw [hr2]; linarith [hn]
    have hsr : s * r = 1 := by
      have : (s * r) ^ 2 = 1 := by rw [mul_pow]; exact hs2
      have hp : 0 < s * r := mul_pos hs hrpos
      nlinarith
    have hs' : s = 1 / r := by field_simp; linarith
    simp only [Prod.mk.injEq]
    constructor
    · rw [hx, hs']; ring
    · rw [hy, hs']; ring

end OMA.S_mo_155850.Sol1

open OMA.S_mo_155850.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_155850.main := key
