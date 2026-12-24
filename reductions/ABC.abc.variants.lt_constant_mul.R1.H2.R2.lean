import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1

/-!
Reduction `ABC.abc.variants.lt_constant_mul.R1.H2.R2` of the Frey-curve formulation of the
ABC conjecture (`Y^2 + 27 z^2 = 4 X^3`).

Unconditionally proves:
1. Reduction of `ε > 0` to `0 < ε ≤ 1`.
2. `2 ≤ X` (from `4 X^3 = Y^2 + 27 z^2 ≥ 27`).
3. Elimination of `Y = 0` for `B ≥ 2` (`2 < rad(z)`): `Y = 0` with `Coprime X z` forces
   `X = 3, z = 2`, giving `rad(z) = 2`.
4. Sign symmetry `(Y, r, s, t) ↦ (-Y, -r, -s, -t)` reduces WLOG to `0 < Y`.

Splits the remaining `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y` frontier by parity of `z`:
- `H1`: Even `z`.
- `H2`: Odd `z`.
-/

-- Reduction ABC.abc.variants.lt_constant_mul.R1.H2.R2 of step ABC.abc.variants.lt_constant_mul.R1.H2
-- Credit: @danwahl

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2

private lemma radical_pos {z : ℕ} : 1 ≤ ABC.radical z := by
  have hne : ABC.radical z ≠ 0 := by
    simp only [ABC.radical]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  omega

private lemma elim_Y_zero {X z : ℕ} (hcop : X.Coprime z)
    (hB : 2 < ABC.radical z) (heq : (0 : ℤ) ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3) :
    False := by
  have heq_nat : 27 * z ^ 2 = 4 * X ^ 3 := by
    exact_mod_cast (by linarith : (27 : ℤ) * z ^ 2 = 4 * X ^ 3)
  have h3X3 : 3 ∣ 4 * X ^ 3 := ⟨9 * z ^ 2, by omega⟩
  have h3X : 3 ∣ X := by
    have hcop34 : Nat.Coprime 3 4 := by decide
    exact Nat.prime_three.dvd_of_dvd_pow (hcop34.dvd_of_dvd_mul_left h3X3)
  rcases h3X with ⟨u, rfl⟩
  have hu : z ^ 2 = 4 * u ^ 3 := by nlinarith
  have hu_dvd_z2 : u ∣ z ^ 2 := ⟨4 * u ^ 2, by nlinarith⟩
  have hu_cop : u.Coprime z := (Nat.coprime_mul_iff_left.mp hcop).2
  have hu_cop2 : u.Coprime (z ^ 2) := hu_cop.pow_right 2
  have hu1 : u = 1 := by
    have hg : u ∣ Nat.gcd u (z ^ 2) := Nat.dvd_gcd (dvd_refl u) hu_dvd_z2
    rw [hu_cop2.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  subst hu1
  have hz2 : z = 2 := by nlinarith
  subst hz2
  have hrad2 : ABC.radical 2 = 2 := by
    simp [ABC.radical, Nat.Prime.primeFactors Nat.prime_two]
  omega

/-- Even `z`, `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < ABC.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

/-- Odd `z`, `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Odd z → 0 < Y → X.Coprime z → B < ABC.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_lt_constant_mul_R1.H2 := by
  intro h1 h2 ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨B1, hB1⟩ := h1 ε' hε'_pos hε'_le1
  obtain ⟨B2, hB2⟩ := h2 ε' hε'_pos hε'_le1
  refine ⟨max B1 (max B2 2), ?_⟩
  intro X z Y hz hcop hrad heq hroots
  have hrad_ge1 : (1 : ℝ) ≤ (ABC.radical z : ℝ) := by exact_mod_cast radical_pos (z := z)
  have hmono : ((ABC.radical z : ℝ) ^ (1 + ε')) ^ 2 ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
    have hpow : (ABC.radical z : ℝ) ^ (1 + ε') ≤ (ABC.radical z : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by linarith)
    have hnn : 0 ≤ (ABC.radical z : ℝ) ^ (1 + ε') := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hX2 : 2 ≤ X := by
    have h1' : (27 : ℤ) ≤ 4 * (X : ℤ) ^ 3 := by nlinarith [sq_nonneg Y]
    by_contra hlt
    have hcases : X = 0 ∨ X = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num at h1'
  have hYne : Y ≠ 0 := by
    intro hY0
    subst hY0
    exact elim_Y_zero hcop (by omega) heq
  have hpos_case : ∀ Y' : ℤ, 0 < Y' →
      Y' ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
      (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y') →
      2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε')) ^ 2 := by
    intro Y' hY' heq' hroots'
    rcases Nat.even_or_odd z with hev | hodd
    · exact hB1 X z Y' hX2 hz hev hY' hcop (by omega) heq' hroots'
    · exact hB2 X z Y' hX2 hz hodd hY' hcop (by omega) heq' hroots'
  refine le_trans ?_ hmono
  rcases lt_or_gt_of_ne hYne with hneg | hpos
  · obtain ⟨r, s, t, hsum, hsym, hprod⟩ := hroots
    exact hpos_case (-Y) (by omega) (by linarith [show (-Y) ^ 2 = Y ^ 2 by ring])
      ⟨-r, -s, -t, by linarith, by linarith, by linarith⟩
  · exact hpos_case Y hpos heq hroots

end OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2
