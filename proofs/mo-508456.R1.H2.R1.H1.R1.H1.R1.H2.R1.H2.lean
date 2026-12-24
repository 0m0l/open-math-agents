import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

open MeasureTheory Set Filter Topology

/-- Lebesgue density: a uniform proportion in each interval forces full measure. -/
theorem density (G : Set ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ W : Set ℝ, MeasurableSet W ∧ W ⊆ G ∩ Ico a b ∧
      c * (b - a) ≤ volume.real W) : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
  set S := Ioo (0 : ℝ) 1 \ G with hS
  have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S
  by_contra hne
  have hbot : (ae (volume.restrict S)).NeBot := by
    rw [ae_neBot]
    intro h0
    exact hne (Measure.restrict_eq_zero.1 h0)
  have hmem : ∀ᵐ t ∂(volume.restrict S), t ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    exact ae_mono (Measure.restrict_mono diff_subset le_rfl) h1
  obtain ⟨t, ht, ht01⟩ := (hd.and hmem).exists
  have hlt : ENNReal.ofReal (1 - c) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  have ev1 := ht.eventually (lt_mem_nhds hlt)
  have ev2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (min t (1 - t)) :=
    Ioo_mem_nhdsGT (lt_min ht01.1 (by linarith [ht01.2]))
  obtain ⟨r, hr1, hr0, hr2⟩ := (ev1.and ev2).exists
  have hr3 := lt_min_iff.1 hr2
  obtain ⟨W, hWm, hWs, hWv⟩ := h (t - r) (t + r) (by linarith) (by linarith) (by linarith)
  rw [Real.closedBall_eq_Icc] at hr1
  have hWI : W ⊆ Icc (t - r) (t + r) := fun u hu ↦ Ico_subset_Icc_self (hWs hu).2
  have hWf : volume W ≠ ⊤ := ((measure_mono hWI).trans_lt measure_Icc_lt_top).ne
  have hsub : S ∩ Icc (t - r) (t + r) ⊆ Icc (t - r) (t + r) \ W :=
    fun u hu ↦ ⟨hu.2, fun hw ↦ hu.1.2 (hWs hw).1⟩
  have hup : volume (S ∩ Icc (t - r) (t + r)) ≤ ENNReal.ofReal ((1 - c) * (2 * r)) := by
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (((measure_mono diff_subset).trans_lt measure_Icc_lt_top).ne)]
    apply ENNReal.ofReal_le_ofReal
    rw [measureReal_diff hWI hWm (h₁ := measure_Icc_lt_top.ne), Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hball : volume (Icc (t - r) (t + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; congr 1; ring
  have h2r : 0 < 2 * r := by linarith
  rw [hball] at hr1
  have hle : volume (S ∩ Icc (t - r) (t + r)) / ENNReal.ofReal (2 * r) ≤
      ENNReal.ofReal (1 - c) := by
    apply ENNReal.div_le_of_le_mul
    rwa [← ENNReal.ofReal_mul' h2r.le]
  exact absurd hr1 (not_lt.2 hle)


/-- Points near a fraction with denominator `q` form a small part of each interval. -/
theorem near_bound (A B ε : ℝ) (q : ℕ) (hq : 0 < q) (hAB : A ≤ B) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume.real (Icc A B ∩ {t : ℝ | ∃ m : ℤ, |(q : ℝ) * t - m| ≤ ε}) ≤
      2 * ε * ((B - A) + 3 / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set F := Finset.Icc ⌈A * q - ε⌉ ⌊B * q + ε⌋ with hF
  have cover : Icc A B ∩ {t : ℝ | ∃ m : ℤ, |(q : ℝ) * t - m| ≤ ε} ⊆
      ⋃ m ∈ F, Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q) := by
    rintro t ⟨⟨h1, h2⟩, m, hm⟩
    have h3 := abs_le.1 hm
    have h4 := mul_le_mul_of_nonneg_right h1 hqR.le
    have h5 := mul_le_mul_of_nonneg_right h2 hqR.le
    simp only [mem_iUnion]
    refine ⟨m, Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hqR]; linarith
    · rw [le_div_iff₀ hqR]; linarith
  have hfin : volume (⋃ m ∈ F, Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ ↦ measure_Icc_lt_top)).ne
  have h1 := measureReal_mono cover hfin
  have h2 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ)) F
    (fun m : ℤ ↦ Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q))
  have h3 : ∀ m : ℤ, volume.real (Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q)) = 2 * ε / q := by
    intro m
    rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]
    ring
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h2
  have hcard : (F.card : ℝ) ≤ (B - A) * q + 3 := by
    rw [hF, Int.card_Icc]
    have h4 := Int.floor_le (B * q + ε)
    have h5 := Int.le_ceil (A * q - ε)
    have h6 := mul_le_mul_of_nonneg_right hAB hqR.le
    by_cases h : 0 ≤ ⌊B * q + ε⌋ + 1 - ⌈A * q - ε⌉
    · have e : (((⌊B * q + ε⌋ + 1 - ⌈A * q - ε⌉).toNat : ℕ) : ℝ) =
          (⌊B * q + ε⌋ : ℝ) + 1 - (⌈A * q - ε⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [e]; linarith
    · rw [Int.toNat_of_nonpos (by omega)]
      push_cast; linarith
  have h4 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * ε / q by positivity)
  have h5 : ((B - A) * q + 3) * (2 * ε / q) = 2 * ε * ((B - A) + 3 / q) := by field_simp
  linarith

/-- Distinct fractions repel. -/
theorem repel (r s : ℚ) (h : r ≠ s) : 1 / ((r.den : ℝ) * s.den) ≤ |(r : ℝ) - s| := by
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have er : (r : ℝ) = r.num / r.den := Rat.cast_def r
  have es : (s : ℝ) = s.num / s.den := Rat.cast_def s
  have e : (r : ℝ) - s = ((r.num * s.den - s.num * r.den : ℤ) : ℝ) / (r.den * s.den) := by
    rw [er, es]; push_cast; field_simp
  have hz : r.num * s.den - s.num * r.den ≠ 0 := by
    intro h0
    apply h
    have : (r : ℝ) - s = 0 := by rw [e, h0]; simp
    exact_mod_cast sub_eq_zero.1 this
  rw [e, abs_div, abs_of_pos (mul_pos hr hs)]
  apply div_le_div_of_nonneg_right _ (mul_pos hr hs).le
  exact_mod_cast Int.one_le_abs hz

theorem finite_fractions (A B : ℝ) (Q : ℕ) :
    {r : ℚ | r.den ≤ Q ∧ (r : ℝ) ∈ Icc A B}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((|A| + |B|) * Q)
  refine Set.Finite.subset (((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (Q + 1)).image
    (fun p ↦ (p.1 : ℚ) / p.2)).finite_toSet) ?_
  rintro r ⟨h1, h2, h3⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have h1' : (r.den : ℝ) ≤ Q := by exact_mod_cast h1
  have e : (r.num : ℝ) = r * r.den := by
    have : (r : ℝ) = r.num / r.den := Rat.cast_def r
    rw [this]; field_simp
  have h4 : |(r : ℝ)| ≤ |A| + |B| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B]
  have h5 : |(r.num : ℝ)| ≤ K := by
    rw [e, abs_mul, abs_of_pos hd]
    exact (mul_le_mul h4 h1' hd.le (by positivity)).trans hK.le
  have h6 : |r.num| ≤ (K : ℤ) := by exact_mod_cast h5
  have h7 := abs_le.1 h6
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range]
  exact ⟨(r.num, r.den), ⟨⟨h7.1, h7.2⟩, by omega⟩, Rat.num_div_den r⟩

/-- Fractions with denominators in `(Q / 8, Q]` have Dirichlet neighbourhoods of large total length. -/
theorem farey (lam : ℝ) (hlam : 0 < lam) : ∃ Q1 : ℕ, ∀ Q : ℕ, Q1 ≤ Q → ∀ A B : ℝ, lam ≤ B - A →
    ∃ F : Finset ℚ, (∀ r ∈ F, Q / 8 < r.den ∧ r.den ≤ Q ∧ A + 1 / Q ≤ (r : ℝ) ∧
      (r : ℝ) ≤ B - 1 / Q) ∧ (B - A) / 4 ≤ ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) := by
  have hces := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro
  have ev1 := hces.eventually (gt_mem_nhds (show (0 : ℝ) < lam / 48 by positivity))
  obtain ⟨Q2, hQ2⟩ := eventually_atTop.1 ev1
  obtain ⟨Q3, hQ3⟩ := exists_nat_gt (32 / lam)
  refine ⟨Q2 + Q3 + 1, fun Q hQ A B hAB ↦ ?_⟩
  have hQ0 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQp : (0 : ℝ) < Q := by linarith
  have hQinv : 1 / (Q : ℝ) ≤ lam / 32 := by
    have h1 : (Q3 : ℝ) ≤ Q := by exact_mod_cast (by omega : Q3 ≤ Q)
    rw [div_lt_iff₀ hlam] at hQ3
    rw [div_le_div_iff₀ hQp (by norm_num)]
    nlinarith
  have hinv0 : 0 < 1 / (Q : ℝ) := by positivity
  have hharm : (Q : ℝ)⁻¹ * ∑ i ∈ Finset.range Q, 1 / ((i : ℝ) + 1) < lam / 48 := by
    simpa using hQ2 Q (by omega)
  set A2 := A + 2 * (1 / (Q : ℝ)) with hA2
  set B2 := B - 2 * (1 / (Q : ℝ)) with hB2
  have hAB2 : A2 ≤ B2 := by linarith
  have hfinS : {r : ℚ | Q / 8 < r.den ∧ r.den ≤ Q ∧
      (r : ℝ) ∈ Icc (A + 1 / (Q : ℝ)) (B - 1 / Q)}.Finite :=
    (finite_fractions (A + 1 / Q) (B - 1 / Q) Q).subset (fun r hr ↦ hr.2)
  refine ⟨hfinS.toFinset, ?_, ?_⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hfinS.mem_toFinset.1 hr
    exact ⟨h1, h2, h3.1, h3.2⟩
  set F := hfinS.toFinset with hF
  let near (i : ℕ) : Set ℝ := Icc A2 B2 ∩ {t : ℝ | ∃ m : ℤ, |((i + 1 : ℕ) : ℝ) * t - m| ≤ 1 / Q}
  let ball (r : ℚ) : Set ℝ := Icc ((r : ℝ) - 1 / (Q * r.den)) (r + 1 / (Q * r.den))
  have cover : Icc A2 B2 ⊆ (⋃ i ∈ Finset.range (Q / 8), near i) ∪ ⋃ r ∈ F, ball r := by
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le t (n := Q) (by omega)
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hr3 : |t - r| ≤ 1 / (Q * r.den) := by
      refine hr1.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    have hr4 : 1 / ((Q : ℝ) * r.den) ≤ 1 / Q := by
      apply one_div_le_one_div_of_le hQp
      exact le_mul_of_one_le_right hQp.le hd
    have hr5 := abs_le.1 hr3
    by_cases hs : r.den ≤ Q / 8
    · left
      simp only [mem_iUnion]
      refine ⟨r.den - 1, Finset.mem_range.2 (by have := r.den_pos; omega), ht, r.num, ?_⟩
      have e1 : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
      have e2 : (r : ℝ) = r.num / r.den := Rat.cast_def r
      have e3 : (r.den : ℝ) * t - r.num = r.den * (t - r) := by
        rw [e2]; field_simp
      rw [e1, e3, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r.den)]
      calc (r.den : ℝ) * |t - r| ≤ r.den * (1 / (Q * r.den)) :=
            mul_le_mul_of_nonneg_left hr3 (by linarith)
        _ = 1 / Q := by field_simp
    · right
      simp only [mem_iUnion]
      refine ⟨r, hfinS.mem_toFinset.2 ⟨by omega, hr2, ?_, ?_⟩, ?_, ?_⟩
      · linarith [ht.1]
      · linarith [ht.2]
      · linarith
      · linarith
  have fin1 : volume (⋃ i ∈ Finset.range (Q / 8), near i) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _)
      (fun _ _ ↦ (measure_mono inter_subset_left).trans_lt measure_Icc_lt_top)).ne
  have fin2 : volume (⋃ r ∈ F, ball r) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ ↦ measure_Icc_lt_top)).ne
  have h1 := measureReal_mono (μ := (volume : Measure ℝ)) cover (measure_union_ne_top fin1 fin2)
  have h2 := measureReal_union_le (μ := (volume : Measure ℝ))
    (⋃ i ∈ Finset.range (Q / 8), near i) (⋃ r ∈ F, ball r)
  have h3 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ)) (Finset.range (Q / 8)) near
  have h4 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ)) F ball
  have h5 : ∑ r ∈ F, volume.real (ball r) = ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) := by
    apply Finset.sum_congr rfl
    intro r _
    have : 0 ≤ 1 / ((Q : ℝ) * r.den) := by positivity
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have h6 : ∑ i ∈ Finset.range (Q / 8), volume.real (near i) ≤
      ∑ i ∈ Finset.range (Q / 8), (2 * (1 / Q) * (B - A) + 6 * ((Q : ℝ)⁻¹ * (1 / ((i : ℝ) + 1)))) := by
    apply Finset.sum_le_sum
    intro i _
    have h7 := near_bound A2 B2 (1 / Q) (i + 1) (by omega) hAB2 hinv0.le
      (by rw [div_le_one hQp]; exact hQ0)
    refine h7.trans ?_
    have h8 : B2 - A2 ≤ B - A := by linarith
    have h9 : 2 * (1 / (Q : ℝ)) * (B2 - A2) ≤ 2 * (1 / Q) * (B - A) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h10 : 2 * (1 / (Q : ℝ)) * (3 / ((i + 1 : ℕ) : ℝ)) = 6 * ((Q : ℝ)⁻¹ * (1 / ((i : ℝ) + 1))) := by
      push_cast; field_simp; ring
    rw [mul_add, h10]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum] at h6
  have h7 : ∑ i ∈ Finset.range (Q / 8), 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range Q, 1 / ((i : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.div_le_self _ _))
      (fun _ _ _ ↦ by positivity)
  have h8 : (Q : ℝ)⁻¹ * ∑ i ∈ Finset.range (Q / 8), 1 / ((i : ℝ) + 1) ≤ lam / 48 :=
    (mul_le_mul_of_nonneg_left h7 (by positivity)).trans hharm.le
  have h9 : ((Q / 8 : ℕ) : ℝ) * (2 * (1 / Q) * (B - A)) ≤ (B - A) / 4 := by
    have h10 : ((Q / 8 : ℕ) : ℝ) ≤ (Q : ℝ) / 8 := by exact_mod_cast Nat.cast_div_le (α := ℝ)
    calc _ ≤ (Q : ℝ) / 8 * (2 * (1 / Q) * (B - A)) :=
          mul_le_mul_of_nonneg_right h10 (mul_nonneg (by positivity) (by linarith))
      _ = _ := by field_simp; ring
  rw [Real.volume_real_Icc_of_le hAB2] at h1
  rw [h5] at h4
  linarith

/-- Near a fraction with denominator `q`, fewer than `q - 1` exceptional points leave a hole. -/
theorem hole (x : ℕ → ℕ) (n a d L : ℕ) (E : Finset ℕ) (α : ℝ) (r : ℚ)
    (hE : E.card < r.den - 1)
    (hx : ∀ i < n, i ∉ E → ∃ j : ℕ, j < L ∧ x i = a + d * j)
    (hα : |(d : ℝ) * α - r| * (L * r.den) ≤ 1 / 4) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧ (∀ i < n, Int.fract (α * (x i : ℝ)) ∉ Ioo l u) ∧
      u - l = 1 / (2 * (r.den : ℝ)) := by
  classical
  set q := r.den with hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast r.den_pos
  set f := Int.fract ((q : ℝ) * (α * a)) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  let T : Finset ℕ := E.image (fun i ↦ ⌊(q : ℝ) * Int.fract (α * (x i : ℝ)) - f⌋.toNat)
  have hT : T.card < (Finset.range (q - 1)).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt Finset.card_image_le hE
  obtain ⟨s, hs, hsT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  have hs1 : s + 2 ≤ q := by have := Finset.mem_range.1 hs; omega
  have hsR : (s : ℝ) + 2 ≤ q := by exact_mod_cast hs1
  refine ⟨(f + s + 1 / 4) / q, (f + s + 3 / 4) / q, by positivity, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hqR.le; linarith
  · rw [div_le_one hqR]; linarith
  · intro i hi hmem
    have h1 := (div_lt_iff₀ hqR).1 hmem.1
    have h2 := (lt_div_iff₀ hqR).1 hmem.2
    by_cases hiE : i ∈ E
    · apply hsT
      refine Finset.mem_image.2 ⟨i, hiE, ?_⟩
      have : ⌊(q : ℝ) * Int.fract (α * (x i : ℝ)) - f⌋ = (s : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [this]; simp
    · obtain ⟨j, hj, hxj⟩ := hx i hi hiE
      have er : (r : ℝ) = r.num / q := Rat.cast_def r
      let z : ℤ := ⌊(q : ℝ) * (α * a)⌋ + j * r.num - q * ⌊α * (x i : ℝ)⌋
      have e : (q : ℝ) * Int.fract (α * (x i : ℝ)) - f - z = ((d : ℝ) * α - r) * (j * q) := by
        have e1 : f = (q : ℝ) * (α * a) - ⌊(q : ℝ) * (α * a)⌋ := rfl
        have e2 : Int.fract (α * (x i : ℝ)) = α * (x i : ℝ) - ⌊α * (x i : ℝ)⌋ := rfl
        have e3 : (x i : ℝ) = a + d * j := by exact_mod_cast hxj
        have e4 : (r : ℝ) * q = r.num := by rw [er]; field_simp
        have e5 : ((d : ℝ) * α - r) * (j * q) = d * α * j * q - r * q * j := by ring
        rw [e1, e2, e5, e4]
        simp only [z]
        push_cast
        generalize (⌊α * (x i : ℝ)⌋ : ℝ) = w
        rw [e3]
        ring
      have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.le
      have h3 : |(q : ℝ) * Int.fract (α * (x i : ℝ)) - f - z| ≤ 1 / 4 := by
        rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j * q by positivity)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjL hqR.le)
          (abs_nonneg _)).trans hα
      have h4 := abs_le.1 h3
      have h5 : (s : ℝ) < z := by linarith
      have h6 : (z : ℝ) < s + 1 := by linarith
      have h7 : (s : ℤ) < z := by exact_mod_cast h5
      have h8 : z < (s : ℤ) + 1 := by exact_mod_cast h6
      omega
  · field_simp; ring

end OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

open MeasureTheory Set OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x hm hp _ hclus
  refine ⟨1, one_pos, fun k ↦ ?_⟩
  set G : Set ℝ := {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)} with hG
  have hz : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
    set P : ℕ := 8 * k + 8 with hPd
    have hPR : (8 : ℝ) ≤ P := by exact_mod_cast (by omega : 8 ≤ P)
    obtain ⟨C, hC, hcl⟩ := hclus (16 * P) (by omega)
    have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
    set η : ℝ := 1 / (8 * P * C) with hη
    have hPC : (8 : ℝ) ≤ P * C := by nlinarith
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 64 := by
      rw [hη]; apply one_div_le_one_div_of_le (by norm_num); linarith
    refine density G (η / 4) (by positivity) ?_
    intro a b ha hab hb
    obtain ⟨Q1, hQ1⟩ := farey (b - a) (by linarith)
    obtain ⟨n, hn, a0, d, hd, E, hE, hx⟩ := hcl (P * (Q1 + 16) + k)
    set Q := n / P with hQ
    have hP0 : 0 < P := by omega
    have hnP : P * (Q1 + 16) ≤ n := by omega
    have hQ1Q : Q1 + 16 ≤ Q := (Nat.le_div_iff_mul_le hP0).2 (by rw [mul_comm]; exact hnP)
    have hQn : Q * P ≤ n := Nat.div_mul_le_self n P
    have hnQ : n < (Q + 1) * P := by
      have := Nat.lt_div_mul_add (a := n) hP0
      rw [← hQ] at this; linarith
    have hEQ : E.card < Q / 8 := by
      by_contra hcon
      have h1 : Q / 8 ≤ E.card := not_lt.1 hcon
      have h2 : Q + 1 ≤ 8 * E.card + 8 := by omega
      have h3 : 2 ≤ E.card := by omega
      have h4 : (Q + 1) * P ≤ (8 * E.card + 8) * P := Nat.mul_le_mul_right P h2
      have h5 : (8 * E.card + 8) * P ≤ (16 * E.card) * P := Nat.mul_le_mul_right P (by omega)
      have h6 : (16 * E.card) * P = 16 * P * E.card := by ring
      omega
    have hQp : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    obtain ⟨F, hF, hsum⟩ := hQ1 Q (by omega) (d * a) (d * b) (by nlinarith)
    let ρ (r : ℚ) : ℝ := η / (Q * r.den)
    have hden (r : ℚ) : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hρ0 (r : ℚ) : 0 < ρ r := by
      have := hden r
      exact div_pos hη0 (mul_pos hQp (by linarith))
    let I (r : ℚ) : Set ℝ := Ico (((r : ℝ) - ρ r) / d) ((r + ρ r) / d)
    have hI (r : ℚ) (t : ℝ) (ht : t ∈ I r) : |(d : ℝ) * t - r| ≤ ρ r := by
      have h1 := (div_le_iff₀ hd0).1 ht.1
      have h2 := (lt_div_iff₀ hd0).1 ht.2
      rw [abs_le]; constructor <;> linarith
    have hdisj : (F : Set ℚ).PairwiseDisjoint I := by
      intro r hr s hs hrs
      rw [Function.onFun, disjoint_left]
      intro t h1 h2
      have h3 := hI r t h1
      have h4 := hI s t h2
      have h5 := repel r s hrs
      have hrQ : (r.den : ℝ) ≤ Q := by exact_mod_cast (hF r hr).2.1
      have hsQ : (s.den : ℝ) ≤ Q := by exact_mod_cast (hF s hs).2.1
      have hrd := hden r
      have hsd := hden s
      have h6 : |(r : ℝ) - s| ≤ ρ r + ρ s := by
        have := abs_sub_le (r : ℝ) (d * t) s
        rw [abs_sub_comm (r : ℝ) (d * t)] at this
        linarith
      have h7 : ρ r ≤ η * (1 / (r.den * s.den)) := by
        simp only [ρ]
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left hη0.le (by positivity)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsQ (by linarith)
      have h8 : ρ s ≤ η * (1 / (r.den * s.den)) := by
        simp only [ρ]
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left hη0.le (by positivity)
        exact mul_le_mul_of_nonneg_right hrQ (by linarith)
      have h9 : 0 < 1 / ((r.den : ℝ) * s.den) := by positivity
      nlinarith
    refine ⟨⋃ r ∈ F, I r, Finset.measurableSet_biUnion _ (fun _ _ ↦ measurableSet_Ico), ?_, ?_⟩
    · intro t ht
      simp only [mem_iUnion] at ht
      obtain ⟨r, hr, htr⟩ := ht
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hF r hr
      have hrd := hden r
      have hrQ : (r.den : ℝ) ≤ Q := by exact_mod_cast hr2
      have h1 := hI r t htr
      have h2 : ρ r < 1 / Q := by
        have h3 : ρ r ≤ η / Q := by
          apply div_le_div_of_nonneg_left hη0.le hQp
          exact le_mul_of_one_le_right hQp.le hrd
        exact h3.trans_lt (div_lt_div_of_pos_right (by linarith) hQp)
      have h3 := abs_le.1 h1
      have h4 : a ≤ t := le_of_mul_le_mul_left (by linarith : (d : ℝ) * a ≤ d * t) hd0
      have h5 : t < b := lt_of_mul_lt_mul_left (by linarith : (d : ℝ) * t < d * b) hd0.le
      have hnQR : (n : ℝ) ≤ 2 * Q * P := by
        have h6 : n ≤ 2 * Q * P := hnQ.le.trans (Nat.mul_le_mul_right P (by omega))
        exact_mod_cast h6
      have hQnR : (Q : ℝ) * P ≤ n := by exact_mod_cast hQn
      have hclose : |(d : ℝ) * t - r| * (((C * n : ℕ) : ℝ) * r.den) ≤ 1 / 4 := by
        calc _ ≤ ρ r * (((C * n : ℕ) : ℝ) * r.den) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = η * (C * n) / Q := by simp only [ρ]; push_cast; field_simp
          _ ≤ η * (C * (2 * Q * P)) / Q := by gcongr
          _ = 1 / 4 := by rw [hη]; field_simp; norm_num
      obtain ⟨l, u, hl, hlu, hu, hemp, hw⟩ :=
        hole x n a0 d (C * n) E t r (by omega) hx hclose
      refine ⟨⟨⟨by linarith, by linarith⟩, n, by omega, l, u, hl, hlu, hu, hemp, ?_⟩, h4, h5⟩
      rw [hw]
      have hPk : (P : ℝ) = 8 * k + 8 := by rw [hPd]; push_cast; ring
      have h6 : (r.den : ℝ) * P ≤ n :=
        (mul_le_mul_of_nonneg_right hrQ (by linarith)).trans hQnR
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hPk] at h6
      nlinarith
    · rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)
        (fun _ _ ↦ measure_Ico_lt_top.ne)]
      have h1 : ∑ r ∈ F, volume.real (I r) = η / d * ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        have h2 := hρ0 r
        have h3 := hden r
        rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hd0.le)]
        simp only [ρ]
        field_simp
        ring
      rw [h1]
      calc η / 4 * (b - a) = η / d * ((d * b - d * a) / 4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsub : Ioo (0 : ℝ) 1 ⊆ G ∪ (Ioo (0 : ℝ) 1 \ G) := fun u hu ↦ by
    by_cases h : u ∈ G
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hz, add_zero, Real.volume_Ioo, sub_zero] at h1
  exact h1
