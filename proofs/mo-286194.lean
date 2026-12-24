import OMAStatements.S_mo_286194
import Mathlib

open OMA.S_mo_286194

theorem OMA.solution : type_of% @OMA.S_mo_286194.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro hs
      by_cases hz : 1 + z = 0
      · have hz' : z = -1 := by linarith
        subst z
        have hx : x = 0 := by nlinarith [sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x]
        exact ⟨0, 0, 1, 0, by norm_num, by norm_num [Hopf, hx, hy]⟩
      have hp : 0 < (1 + z) / 2 := by
        have : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact lt_of_le_of_ne (by linarith) (by intro h; apply hz; linarith)
      let a := Real.sqrt ((1 + z) / 2)
      have ha : a ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      have ha2 : a ^ 2 = (1 + z) / 2 := Real.sq_sqrt hp.le
      have hc : (x / (2*a))^2 + (-y / (2*a))^2 = (1-z)/2 := by
        field_simp
        rw [ha2]
        linarith
      refine ⟨a, 0, x / (2*a), -y / (2*a), by linarith, ?_⟩
      simp only [Hopf, Prod.mk.injEq]
      exact ⟨by field_simp; ring, by field_simp; ring, by linarith⟩
    · rintro ⟨a, b, c, d, hs, he⟩
      simp only [Hopf, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      linear_combination (a^2+b^2+c^2+d^2+1) * hs
  · intro a b c d e f g h hs ht
    simp only [Hopf, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hz⟩
      let u := a*e+b*f+c*g+d*h
      let v := a*f-b*e+c*h-d*g
      have he : e = u*a-v*b := by
        dsimp [u, v]
        linear_combination -e/2 * (hs + ht + hz) - g/2 * hx + h/2 * hy
      have hf : f = u*b+v*a := by
        dsimp [u, v]
        linear_combination -f/2 * (hs + ht + hz) - h/2 * hx - g/2 * hy
      have hg : g = u*c-v*d := by
        dsimp [u, v]
        linear_combination -g/2 * (hs + ht - hz) - e/2 * hx - f/2 * hy
      have hh : h = u*d+v*c := by
        dsimp [u, v]
        linear_combination -h/2 * (hs + ht - hz) - f/2 * hx + e/2 * hy
      refine ⟨u, v, ?_, he, hf, hg, hh⟩
      rw [he, hf, hg, hh] at ht
      linear_combination ht - (u^2+v^2) * hs
    · rintro ⟨u, v, huv, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -2*(a*c+b*d) * huv
      · linear_combination -2*(b*c-a*d) * huv
      · linear_combination -(a^2+b^2-c^2-d^2) * huv
  · intro a b c d e f g h hs _ hv
    linear_combination 4*(e^2+f^2+g^2+h^2) * hs - 4*(a*f-b*e+c*h-d*g) * hv
