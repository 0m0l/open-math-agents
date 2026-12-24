import OMAStatements.S_arxiv_2107_03197

/-!
# Reduction of the perfect triangle problem to primitive ordered integer triples

Given any rational triple `(a, b, c)` satisfying the perfect triangle conditions, clearing
denominators and dividing by the greatest common divisor yields a primitive positive integer
triple `(A, B, C)` with `Nat.gcd A (Nat.gcd B C) = 1`. By symmetry of the Heron and median
square conditions under permuting `(a, b, c)`, we may assume `A ≤ B ≤ C` (with `C < A + B`).

This reduces `OMA.S_arxiv_2107_03197.main` to primitive ordered triples `0 < A ≤ B ≤ C < A + B`
split by the parity of `C` (`Even C` in `H1`, `Odd C` in `H2`).
-/

namespace OMA.R_arxiv_2107_03197_R1

private lemma ordered_triple {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b)
    (hs0 : IsSquare ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)))
    (hs1 : IsSquare (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2))
    (hs2 : IsSquare (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2))
    (hs3 : IsSquare (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2)) :
    ∃ x y z : ℚ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ z < x + y ∧
      IsSquare ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) ∧
      IsSquare (2 * y ^ 2 + 2 * z ^ 2 - x ^ 2) ∧
      IsSquare (2 * x ^ 2 + 2 * z ^ 2 - y ^ 2) ∧
      IsSquare (2 * x ^ 2 + 2 * y ^ 2 - z ^ 2) := by
  have swap12 : ∀ u v w : ℚ, 0 < u → 0 < v → 0 < w → u < v + w → v < u + w → w < u + v →
      IsSquare ((u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w)) →
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) →
      IsSquare ((v + u + w) * (-v + u + w) * (v - u + w) * (v + u - w)) ∧
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) ∧
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) ∧
      IsSquare (2 * v ^ 2 + 2 * u ^ 2 - w ^ 2) := by
    intro u v w _ _ _ _ _ _ h0 h1 h2 h3
    refine ⟨?_, h2, h1, ?_⟩
    · convert h0 using 1; ring
    · convert h3 using 1; ring
  have swap23 : ∀ u v w : ℚ, 0 < u → 0 < v → 0 < w → u < v + w → v < u + w → w < u + v →
      IsSquare ((u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w)) →
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) →
      IsSquare ((u + w + v) * (-u + w + v) * (u - w + v) * (u + w - v)) ∧
      IsSquare (2 * w ^ 2 + 2 * v ^ 2 - u ^ 2) ∧
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) ∧
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) := by
    intro u v w _ _ _ _ _ _ h0 h1 h2 h3
    refine ⟨?_, ?_, h3, h2⟩
    · convert h0 using 1; ring
    · convert h1 using 1; ring
  by_cases h12 : a ≤ b
  · by_cases h23 : b ≤ c
    · exact ⟨a, b, c, ha, h12, h23, hca, hs0, hs1, hs2, hs3⟩
    · obtain ⟨s0', s1', s2', s3'⟩ := swap23 a b c ha hb hc hab hbc hca hs0 hs1 hs2 hs3
      by_cases h13 : a ≤ c
      · exact ⟨a, c, b, ha, h13, le_of_not_ge h23, by linarith, s0', s1', s2', s3'⟩
      · obtain ⟨t0, t1, t2, t3⟩ := swap12 a c b ha hc hb (by linarith) (by linarith) (by linarith)
          s0' s1' s2' s3'
        exact ⟨c, a, b, hc, le_of_not_ge h13, h12, by linarith, t0, t1, t2, t3⟩
  · obtain ⟨s0', s1', s2', s3'⟩ := swap12 a b c ha hb hc hab hbc hca hs0 hs1 hs2 hs3
    by_cases h13 : a ≤ c
    · exact ⟨b, a, c, hb, le_of_not_ge h12, h13, by linarith, s0', s1', s2', s3'⟩
    · obtain ⟨t0, t1, t2, t3⟩ := swap23 b a c hb ha hc (by linarith) (by linarith) (by linarith)
        s0' s1' s2' s3'
      by_cases h23 : b ≤ c
      · exact ⟨b, c, a, hb, h23, le_of_not_ge h13, by linarith, t0, t1, t2, t3⟩
      · obtain ⟨u0, u1, u2, u3⟩ := swap12 b c a hb hc ha (by linarith) (by linarith) (by linarith)
          t0 t1 t2 t3
        exact ⟨c, b, a, hc, le_of_not_ge h23, le_of_not_ge h12, by linarith, u0, u1, u2, u3⟩

/-- Nonexistence of primitive ordered perfect triangles with `Even C`. -/
def H1 : Prop :=
  ¬ ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
    Nat.gcd A (Nat.gcd B C) = 1 ∧ Even C ∧
    IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) ∧
    IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ)

/-- Nonexistence of primitive ordered perfect triangles with `Odd C`. -/
def H2 : Prop :=
  ¬ ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
    Nat.gcd A (Nat.gcd B C) = 1 ∧ Odd C ∧
    IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) ∧
    IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_03197.main := by
  intro hH1 hH2 ⟨a, b, c, ha, hb, hc, hab, hbc, hca, hs0, hs1, hs2, hs3⟩
  obtain ⟨x, y, z, hx, hxy, hyz, hzxy, hx0, hx1, hx2, hx3⟩ :=
    ordered_triple ha hb hc hab hbc hca hs0 hs1 hs2 hs3
  let D : ℕ := x.den * y.den * z.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos x.pos y.pos) z.pos
  have hD_q : (0 : ℚ) < D := by exact_mod_cast hD_pos
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  let A0 : ℕ := x.num.toNat * y.den * z.den
  let B0 : ℕ := y.num.toNat * x.den * z.den
  let C0 : ℕ := z.num.toNat * x.den * y.den
  have hxD : x * D = (A0 : ℚ) := by
    have hp : (x.num.toNat : ℚ) = x.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le)
    rw [← Rat.num_div_den x]
    dsimp [A0, D]
    push_cast
    rw [hp]
    field_simp
  have hyD : y * D = (B0 : ℚ) := by
    have hp : (y.num.toNat : ℚ) = y.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hy_pos.le)
    rw [← Rat.num_div_den y]
    dsimp [B0, D]
    push_cast
    rw [hp]
    field_simp
  have hzD : z * D = (C0 : ℚ) := by
    have hp : (z.num.toNat : ℚ) = z.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz_pos.le)
    rw [← Rat.num_div_den z]
    dsimp [C0, D]
    push_cast
    rw [hp]
    field_simp
  have hA0_pos : 0 < A0 := by
    have : (0 : ℚ) < A0 := by rw [← hxD]; positivity
    exact_mod_cast this
  let g : ℕ := Nat.gcd A0 (Nat.gcd B0 C0)
  have hg_dvd_A : g ∣ A0 := Nat.gcd_dvd_left _ _
  have hg_dvd_B : g ∣ B0 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg_dvd_C : g ∣ C0 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hA0_pos
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  let A : ℕ := A0 / g
  let B : ℕ := B0 / g
  let C : ℕ := C0 / g
  have hA0_eq : A0 = g * A := (Nat.mul_div_cancel' hg_dvd_A).symm
  have hB0_eq : B0 = g * B := (Nat.mul_div_cancel' hg_dvd_B).symm
  have hC0_eq : C0 = g * C := (Nat.mul_div_cancel' hg_dvd_C).symm
  have hgcd : Nat.gcd A (Nat.gcd B C) = 1 := by
    have hmul : g * Nat.gcd A (Nat.gcd B C) = g * 1 := by
      calc
        g * Nat.gcd A (Nat.gcd B C) = Nat.gcd (g * A) (g * Nat.gcd B C) :=
          (Nat.gcd_mul_left g A (Nat.gcd B C)).symm
        _ = Nat.gcd (g * A) (Nat.gcd (g * B) (g * C)) := by
          rw [Nat.gcd_mul_left g B C]
        _ = g := by rw [← hA0_eq, ← hB0_eq, ← hC0_eq]
        _ = g * 1 := (mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  let k : ℚ := (D : ℚ) / (g : ℚ)
  have hkx : (A : ℚ) = k * x := by
    have hmul : (A : ℚ) * (g : ℚ) = x * D := by
      rw [hxD]
      exact_mod_cast (mul_comm A g ▸ hA0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) x, ← hmul]
    field_simp
  have hky : (B : ℚ) = k * y := by
    have hmul : (B : ℚ) * (g : ℚ) = y * D := by
      rw [hyD]
      exact_mod_cast (mul_comm B g ▸ hB0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) y, ← hmul]
    field_simp
  have hkz : (C : ℚ) = k * z := by
    have hmul : (C : ℚ) * (g : ℚ) = z * D := by
      rw [hzD]
      exact_mod_cast (mul_comm C g ▸ hC0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) z, ← hmul]
    field_simp
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd hA0_pos hg_dvd_A) hg_pos
  have hAB_le : A ≤ B := Nat.div_le_div_right (by
    have : (A0 : ℚ) ≤ B0 := by rw [← hxD, ← hyD]; exact mul_le_mul_of_nonneg_right hxy (by positivity)
    exact_mod_cast this)
  have hBC_le : B ≤ C := Nat.div_le_div_right (by
    have : (B0 : ℚ) ≤ C0 := by rw [← hyD, ← hzD]; exact mul_le_mul_of_nonneg_right hyz (by positivity)
    exact_mod_cast this)
  have hC_lt : C < A + B := by
    have : (C0 : ℚ) < A0 + B0 := by
      rw [← hxD, ← hyD, ← hzD]
      nlinarith
    have hnat : C0 < A0 + B0 := by exact_mod_cast this
    rw [hA0_eq, hB0_eq, hC0_eq, ← mul_add] at hnat
    exact Nat.lt_of_mul_lt_mul_left hnat
  have hsq0 : IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) := by
    have h4 : (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) =
        (k ^ 2) ^ 2 * ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k ^ 2, by ring⟩ hx0
  have hsq1 : IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * y ^ 2 + 2 * z ^ 2 - x ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx1
  have hsq2 : IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * x ^ 2 + 2 * z ^ 2 - y ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx2
  have hsq3 : IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * x ^ 2 + 2 * y ^ 2 - z ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx3
  rcases Nat.even_or_odd C with heven | hodd
  · exact hH1 ⟨A, B, C, hA_pos, hAB_le, hBC_le, hC_lt, hgcd, heven, hsq0, hsq1, hsq2, hsq3⟩
  · exact hH2 ⟨A, B, C, hA_pos, hAB_le, hBC_le, hC_lt, hgcd, hodd, hsq0, hsq1, hsq2, hsq3⟩

end OMA.R_arxiv_2107_03197_R1
