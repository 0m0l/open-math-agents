import OMAStatements.S_mo_426874

open MeasureTheory Finset Filter OMA.S_mo_426874
open scoped NNReal ENNReal

private def smallCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc 0 (1 / 8)

private lemma cube_distance {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ smallCube n) (i j : Fin n) :
    |x i - x j| ≤ 1 / 8 := by
  have hi := hx i (Set.mem_univ i)
  have hj := hx j (Set.mem_univ j)
  rw [abs_le]
  exact ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩

private lemma smallCube_subset {n : ℕ} (hn : 2 ≤ n) :
    smallCube n ⊆ neighborRegion n (1 / 2) := by
  intro x hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := hx i (Set.mem_univ i)
    exact ⟨hi.1, by linarith [hi.2]⟩
  · have hCard : 1 < Fintype.card (Fin n) := by simpa using (show 1 < n by omega)
    let _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hCard
    obtain ⟨j, hji⟩ := exists_ne i
    exact ⟨j, hji, (cube_distance hx i j).trans_lt (by norm_num)⟩

private lemma integrand_constant {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ smallCube n) :
    integrand n (1 / 8) (1 / 2) (1 / 2) x =
      ENNReal.ofReal (((2 : ℝ) ^ (n - 1)) ^ n) := by
  have hFactor (i j : Fin n) :
      ((1 / 2 : ℝ) / min (max (1 / 8) |x i - x j|) (1 / 2)) ^ (1 / 2 : ℝ) = 2 := by
    rw [max_eq_left (cube_distance hx i j), min_eq_left (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2),
      show ((1 / 2 : ℝ) / (1 / 8)) = 4 by norm_num, ← Real.sqrt_eq_rpow]
    norm_num
  simp only [integrand, hFactor]
  simp [card_erase_of_mem, prod_const]

private lemma smallCube_volume (n : ℕ) :
    volume (smallCube n) = ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
  rw [smallCube, volume_pi_pi, ENNReal.ofReal_pow (by norm_num)]
  simp [Real.volume_Icc]

private lemma integral_lower {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (((1 / 8 : ℝ) * 2 ^ (n - 1)) ^ n) ≤
      diagonalIntegral n (1 / 8) (1 / 2) (1 / 2) := by
  have hMeas : MeasurableSet (smallCube n) :=
    MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Icc
  calc
    _ = ∫⁻ _ in smallCube n, ENNReal.ofReal (((2 : ℝ) ^ (n - 1)) ^ n) ∂volume := by
      rw [setLIntegral_const, smallCube_volume, ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm]
    _ = ∫⁻ x in smallCube n, integrand n (1 / 8) (1 / 2) (1 / 2) x ∂volume :=
      setLIntegral_congr_fun hMeas fun _ hx ↦ (integrand_constant hx).symm
    _ ≤ _ := lintegral_mono_set (smallCube_subset hn)

theorem OMA.solution : type_of% @OMA.S_mo_426874.main := by
  intro c K
  let D := max (1 : ℝ) K * max (1 : ℝ) c
  have hD : 0 < D := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hPow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hPow.eventually (eventually_gt_atTop (8 * D)))
  let n := max m 1 + 1
  have hn : 2 ≤ n := by omega
  have hBase : D < (1 / 8 : ℝ) * 2 ^ (n - 1) := by
    have h := hm (n - 1) (by omega)
    linarith
  have hPref : (K : ℝ) ≤ max (1 : ℝ) K ^ n :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hC : (c : ℝ) ^ n ≤ max (1 : ℝ) c ^ n :=
    pow_le_pow_left₀ c.coe_nonneg (le_max_right _ _) _
  have hKC : (K : ℝ) * (c : ℝ) ^ n ≤ D ^ n := by
    change (K : ℝ) * (c : ℝ) ^ n ≤ (max (1 : ℝ) K * max (1 : ℝ) c) ^ n
    rw [mul_pow]
    exact mul_le_mul hPref hC (by positivity) (by positivity)
  refine ⟨n, hn, ?_⟩
  apply lt_of_lt_of_le _ (integral_lower hn)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  exact hKC.trans_lt (pow_lt_pow_left₀ hBase hD.le (by omega))
