import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2

open OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

private theorem proveH2 : H2 := by
  intro a g p q d e u v hg hp hpq hd hda hpg hqg hdu hev hde w D s delta
  have hga : g < a := by
    have h := Nat.mul_le_mul_right g (show 2 ≤ p by omega)
    omega
  let A := a - g
  let x := p - 1
  let y := q - 1
  have hx : 0 < x := by dsimp [x]; omega
  have hxy : x < y := by dsimp [x, y]; omega
  have hA : 0 < A := by dsimp [A]; omega
  have hAg : a = A + g := by dsimp [A]; omega
  have hX : x * g = A + y * u := by
    change d = y * u at hdu
    have hh : p = x + 1 := by dsimp [x]; omega
    rw [hh, add_mul, one_mul, hAg, hdu] at hpg
    omega
  have hY : y * g = A + x * v := by
    change e = x * v at hev
    have hh : q = y + 1 := by dsimp [y]; omega
    rw [hh, add_mul, one_mul, hAg, hev] at hqg
    omega
  have hgood : u < v := by
    have hdiff : d < e := by
      have h := Nat.mul_lt_mul_of_pos_right hpq hg
      omega
    by_contra! h
    have hle := Nat.mul_le_mul hxy.le h
    change d = y * u at hdu
    change e = x * v at hev
    omega
  have hu : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    simp [hz] at hdu
    omega
  have hw : 0 < w := Nat.mul_pos hu (by omega)
  have hc : a * a - g = w * (x * y) := by
    rw [← hde, hdu, hev]
    change y * u * (x * v) = u * v * (x * y)
    ring
  have hleft : x * (g * g) = A * (g + u) + x * w := by
    dsimp only [w]
    linear_combination g * hX + u * hY
  have hright : y * (g * g) = A * (g + v) + y * w := by
    dsimp only [w]
    linear_combination g * hY + v * hX
  have hW : w < g * g := by
    have hpos : 0 < A * (g + u) := Nat.mul_pos hA (by omega)
    exact Nat.lt_of_mul_lt_mul_left (show x * w < x * (g * g) by omega)
  have hD : 0 < D := by dsimp [D]; omega
  have hDadd : g * g = D + w := by dsimp [D]; omega
  rw [hDadd, mul_add] at hleft hright
  have hL : x * D = A * (g + u) := by omega
  have hR : y * D = A * (g + v) := by omega
  have hquot : (a * a - g) / w = x * y := by
    rw [hc, Nat.mul_div_cancel_left _ hw]
  have hsum : s = u + v := by
    have hprod : x * y * D ^ 2 = A ^ 2 * (g * (u + v)) + A ^ 2 * (g * g + w) := by
      calc
        x * y * D ^ 2 = (x * D) * (y * D) := by ring
        _ = A * (g + u) * (A * (g + v)) := by rw [hL, hR]
        _ = _ := by dsimp only [w]; ring
    change ((a * a - g) / w * D ^ 2 - A ^ 2 * (g * g + w)) / (A ^ 2 * g) = _
    rw [hquot, hprod, Nat.add_sub_cancel_right]
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < A ^ 2 * g)]
  have hdelta : delta = (v - u) ^ 2 := by
    change s ^ 2 - 4 * w = _
    rw [hsum]
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hgood.le
    dsimp only [w]
    rw [hf, Nat.add_sub_cancel_left]
    have hh : (u + (u + f)) ^ 2 = 4 * (u * (u + f)) + f ^ 2 := by ring
    rw [hh, Nat.add_sub_cancel_left]
  have hsqrt : delta.sqrt = v - u := by rw [hdelta, Nat.sqrt_eq']
  refine ⟨hga, hw, ⟨x * y, hc⟩, hW, hgood, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsqrt, hdelta]
  · rw [hsum, hsqrt]
    omega
  · rw [hsum, hsqrt]
    omega
  · change A * (g + u) / D + 1 = p
    rw [← hL, Nat.mul_div_cancel _ hD]
    dsimp [x]
    omega
  · change A * (g + v) / D + 1 = q
    rw [← hR, Nat.mul_div_cancel _ hD]
    dsimp [y]
    omega

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2.proveH2
