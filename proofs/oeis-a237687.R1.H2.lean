import OMAReductions.R_oeis_a237687_R1
import Mathlib

-- Credit: @para1lel

namespace OMA.TriplePrime

private def powerIndex (u : ℕ × ℕ) : ℕ := (u.1 + 2) ^ (3 + u.2)

/-- The sum over all bases at least two and exponents at least three converges. -/
theorem summable_nat_pow_rpow (σ : ℝ) (hσ : 1 / 3 < σ) :
    Summable (fun u : ℕ × ℕ => (((u.1 + 2) ^ (3 + u.2) : ℕ) : ℝ) ^ (-σ)) := by
  let a (m : ℕ) := ((m + 2 : ℕ) : ℝ) ^ (3 * -σ)
  let r := (2 : ℝ) ^ (-σ)
  have ha (m : ℕ) : 0 ≤ a m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase : Summable a := (summable_nat_add_iff 2).mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hgeo := summable_geometric_of_lt_one hr hr₁
  have hmajor : Summable (fun u : ℕ × ℕ => a u.1 * r ^ u.2) := by
    refine (summable_prod_of_nonneg (fun u => mul_nonneg (ha u.1) (pow_nonneg hr _))).mpr
      ⟨fun m => hgeo.mul_left (a m), ?_⟩
    simpa only [tsum_mul_left] using hbase.mul_right (∑' e : ℕ, r ^ e)
  refine hmajor.of_nonneg_of_le (fun u => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
  rintro ⟨m, e⟩
  let b : ℝ := (m + 2 : ℕ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hb₂ : 2 ≤ b := by dsimp [b]; exact_mod_cast (show 2 ≤ m + 2 by omega)
  change (((m + 2) ^ (3 + e) : ℕ) : ℝ) ^ (-σ) ≤ a m * r ^ e
  rw [Nat.cast_pow]
  change (b ^ (3 + e)) ^ (-σ) ≤ a m * r ^ e
  rw [pow_add, Real.mul_rpow (pow_nonneg hb _) (pow_nonneg hb _),
    ← Real.rpow_natCast_mul hb 3, ← Real.rpow_natCast_mul hb e, mul_comm (e : ℝ),
    Real.rpow_mul_natCast hb]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hb _)
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hb₂ (by linarith)) e) (ha m)

private theorem exists_powerIndex {v : ℕ} (hp : IsPrimePow v) (hs : ¬ IsSquare v)
    (hn : ¬ v.Prime) : ∃ u : ℕ × ℕ, powerIndex u = v := by
  obtain ⟨p, e, hp', he, hpe⟩ := (isPrimePow_nat_iff v).mp hp
  have he₁ : e ≠ 1 := by
    rintro rfl
    simp only [pow_one] at hpe
    exact hn (hpe ▸ hp')
  have he₂ : e ≠ 2 := by
    rintro rfl
    exact hs ((isSquare_iff_exists_sq v).mpr ⟨p, hpe.symm⟩)
  refine ⟨(p - 2, e - 3), ?_⟩
  have hp₂ := hp'.two_le
  simpa only [powerIndex, show p - 2 + 2 = p by omega, show 3 + (e - 3) = e by omega]
    using hpe

/-- Dirichlet summability for proper nonsquare prime powers. -/
theorem summable_proper_nonsquare_primePow_rpow (σ : ℝ) (hσ : 1 / 3 < σ) :
    Summable ({v : ℕ | IsPrimePow v ∧ ¬ IsSquare v ∧ ¬ v.Prime}.indicator
      (fun v => (v : ℝ) ^ (-σ))) := by
  let S : Set ℕ := {v : ℕ | IsPrimePow v ∧ ¬ IsSquare v ∧ ¬ v.Prime}
  have hex (v : S) : ∃ u, powerIndex u = v.val :=
    exists_powerIndex v.property.1 v.property.2.1 v.property.2.2
  classical
  let index (v : S) := (hex v).choose
  have hindex (v : S) : powerIndex (index v) = v.val := (hex v).choose_spec
  have hinj : Function.Injective index := fun v w h =>
    Subtype.ext ((hindex v).symm.trans ((congrArg powerIndex h).trans (hindex w)))
  apply summable_subtype_iff_indicator.mp
  have h : Summable (fun u : ℕ × ℕ => (powerIndex u : ℝ) ^ (-σ)) :=
    summable_nat_pow_rpow σ hσ
  have hsub := h.comp_injective hinj
  change Summable (fun v : S => (powerIndex (index v) : ℝ) ^ (-σ)) at hsub
  change Summable (fun v : S => (v.val : ℝ) ^ (-σ))
  simpa only [hindex] using hsub

end OMA.TriplePrime

theorem OMA.solution : OMA.R_oeis_a237687_R1.H2 :=
  OMA.TriplePrime.summable_proper_nonsquare_primePow_rpow
