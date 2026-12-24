import OMAStatements.S_mo_415268

-- Credit: @damred
-- The polynomial identity is due to @vavo (A266003, desk notes 2516459 and
-- 2516489). We use parameter -t and negate the middle polynomial. A positive
-- interval and rational twelfth-power scaling suffice for Sun's 4-3-2 problem.

namespace Sun432

private def X (t : ℚ) : ℚ :=
  273903400289868888 - 842542139179356*t - 159844837636*t^3

private def Y (t : ℚ) : ℚ :=
  49899689105819382984*t^2 + 3542999930643019271040*t
    - 2904860234359028*t^4 - 319078437813708635165796

private def Z (t : ℚ) : ℚ :=
  154463613264133357959544*t^6 - 4133519457922912722166957224*t^4
    - 275842226201373767598715911936*t^3 + 40726968030169615910194447936968*t^2
    + 2821829003060403578231537898489216*t - 141273114472394136716414864533333272

private def D : ℚ := 2^16 * 3^4 * 7^2 * 11^12 * 17^9 * 1069^12

private theorem identity (t : ℚ) : X t ^ 4 + Y t ^ 3 + Z t ^ 2 = D * (t - 32) := by
  unfold X Y Z D
  ring

private theorem positive (t : ℚ) (hl : 64 ≤ t) (hu : t ≤ 65) :
    0 < X t ∧ 0 < Y t ∧ 0 < Z t := by
  have ht : 0 ≤ t := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 64) hl 2
  have h3 := pow_le_pow_left₀ ht hu 3
  have h4 := pow_le_pow_left₀ ht hu 4
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 64) hl 6
  unfold X Y Z
  exact ⟨by linarith only [hu, h3], by linarith only [hl, h2, h4],
    by linarith only [hl, h2, h3, h4, h6]⟩

/-- Every positive rational lies in a rational twelfth-power dilate of [32,33]. -/
private theorem scale (x : ℚ) (hx : 0 < x) :
    ∃ q : ℚ, 0 < q ∧ 32 ≤ x / q^12 ∧ x / q^12 ≤ 33 := by
  let b : ℚ := 501 / 500
  have hb : 0 < b := by norm_num [b]
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow
    (by positivity : 0 < x / 32) (by norm_num [b] : 1 < b^12)
  have he : (b^12)^k = (b^k)^12 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul']
  rw [zpow_add₀ (by positivity : b^12 ≠ 0), zpow_one, he] at hhi
  rw [he] at hlo
  have hq : 0 < (b^k)^12 := by positivity
  refine ⟨b^k, by positivity, (le_div_iff₀ hq).2 ?_, (div_le_iff₀ hq).2 ?_⟩
  · linarith only [hlo]
  · have hb' : b^12 ≤ 33 / 32 := by norm_num [b]
    linarith only [hhi, mul_le_mul_of_nonneg_left hb' hq.le]

theorem represent (r : ℚ) (hr : 0 < r) :
    ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ r = x^4 + y^3 + z^2 := by
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨q, hq, hl, hu⟩ := scale (r / D) (by positivity)
  let t := r / D / q^12 + 32
  obtain ⟨hx, hy, hz⟩ := positive t (by unfold t; linarith) (by unfold t; linarith)
  refine ⟨q^3 * X t, q^4 * Y t, q^6 * Z t, by positivity, by positivity, by positivity, ?_⟩
  calc
    r = q^12 * (D * (t - 32)) := by
      unfold t
      rw [add_sub_cancel_right]
      field_simp
    _ = _ := by rw [← identity]; ring

end Sun432

theorem OMA.solution : type_of% @OMA.S_mo_415268.main := by
  intro r hr
  rcases hr.eq_or_lt with h | h
  · subst r
    exact ⟨0, 0, 0, by norm_num⟩
  · obtain ⟨x, y, z, hx, hy, hz, eq⟩ := Sun432.represent r h
    exact ⟨x, y, z, hx.le, hy.le, hz.le, eq⟩
