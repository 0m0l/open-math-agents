import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos99.erdos_99.R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos99.erdos_99.R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

-- Problem: Erdős Problem 99 (Step R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1)


/-!
# Explicit rectangular zigzag terrace construction in the disk

Elementary proof (without Sierpinski's O(R^(2/3)) circle problem) that for all sufficiently large
`n`, there exists a 1-separated `n`-point set in `ℝ²` of diameter strictly less than
`Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) - 1 / 500000`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace ZigzagTerraceProof

lemma exists_dist_eq_diam (A : Finset ℝ²) (hA : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (A ×ˢ A)
    (fun z : ℝ² × ℝ² => dist z.1 z.2) (hA.product hA)
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hz
  refine ⟨z.1, hp, z.2, hq, le_antisymm
    (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) ?_⟩
  exact diam_le_of_forall_dist_le (dist_nonneg (x := z.1) (y := z.2))
    (fun p hp q hq => hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩))

lemma hex_norm_sq (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u + v / 2, Real.sqrt 3 / 2 * v] : ℝ²)‖ ^ 2 = u ^ 2 + u * v + v ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [h3]

lemma hex_int_quad_pos {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    (1 : ℝ) ≤ (u : ℝ) ^ 2 + (u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2 := by
  have hint : (2 : ℤ) ≤ 2 * (u ^ 2 + u * v + v ^ 2) := by
    have hsq : 2 * (u ^ 2 + u * v + v ^ 2) = u ^ 2 + v ^ 2 + (u + v) ^ 2 := by ring
    rw [hsq]
    have hsq1 : ∀ x : ℤ, x ≠ 0 → (1 : ℤ) ≤ x ^ 2 := fun x hx => by
      rcases lt_or_gt_of_ne hx with hlt | hgt <;> nlinarith
    rcases h with hu | hv
    · have hu1 := hsq1 u hu
      by_cases hv0 : v = 0
      · subst hv0; nlinarith
      · have hv1 := hsq1 v hv0
        nlinarith [sq_nonneg (u + v)]
    · have hv1 := hsq1 v hv
      by_cases hu0 : u = 0
      · subst hu0; nlinarith
      · have hu1 := hsq1 u hu0
        nlinarith [sq_nonneg (u + v)]
  have h1 : (1 : ℤ) ≤ u ^ 2 + u * v + v ^ 2 := by omega
  exact_mod_cast h1

lemma planar_ball_volume {p : ℝ²} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball p ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hsqpi, hgam, div_one, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  congr 1; ring

lemma dist_ge_of_coord0 {p q : ℝ²} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  have h1 : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 0
  rw [dist_eq_norm]; linarith

lemma dist_ge_of_coord1 {p q : ℝ²} (h : 1 ≤ |p 1 - q 1|) : 1 ≤ dist p q := by
  have h1 : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
  rw [dist_eq_norm]; linarith

lemma card_int_open_interval_le (S : Finset ℤ) (a b : ℝ)
    (hS : ∀ i ∈ S, a < (i : ℝ) ∧ (i : ℝ) < b) :
    S.card ≤ Nat.floor (b - a) + 1 := by
  have hsub : S ⊆ Finset.Icc (⌊a⌋ + 1) ⌊b⌋ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hS i hi
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have : ⌊a⌋ < i := Int.floor_lt.mpr h1
      omega
    · exact Int.le_floor.mpr h2.le
  have hle1 : S.card ≤ (Finset.Icc (⌊a⌋ + 1) ⌊b⌋).card := Finset.card_le_card hsub
  rw [Int.card_Icc] at hle1
  have hdiff : ⌊b⌋ - ⌊a⌋ ≤ (Nat.floor (b - a) : ℤ) + 1 := by
    have ha : (⌊a⌋ : ℝ) > a - 1 := by linarith [Int.lt_floor_add_one a]
    have hb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    have hfl : b - a < (Nat.floor (b - a) : ℝ) + 1 := Nat.lt_floor_add_one (b - a)
    have hreal : ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) < ((Nat.floor (b - a) : ℤ) : ℝ) + 2 := by
      push_cast; linarith
    have hint : ⌊b⌋ - ⌊a⌋ < (Nat.floor (b - a) : ℤ) + 2 := by exact_mod_cast hreal
    omega
  have htoNat : (⌊b⌋ + 1 - (⌊a⌋ + 1)).toNat ≤ Nat.floor (b - a) + 1 := by omega
  exact hle1.trans htoNat

lemma hex_shift_card_ge (R : ℝ) (hR : 1 ≤ R) :
    ∃ x0 : ℝ², (0 ≤ x0 0 ∧ x0 0 < 1) ∧ (0 ≤ x0 1 ∧ x0 1 < Real.sqrt 3 / 2) ∧
      ∃ S : Finset (ℤ × ℤ),
        (∀ z : ℤ × ℤ, ‖WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2,
            Real.sqrt 3 / 2 * (z.2 : ℝ)] + x0‖ < R → z ∈ S) ∧
        Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2) ≤
          (S.filter (fun z => ‖WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2,
            Real.sqrt 3 / 2 * (z.2 : ℝ)] + x0‖ < R)).card := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < R := by linarith
  let N0 : ℕ := Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2)
  have hN0_pos : 1 ≤ N0 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hs3_lt : Real.sqrt 3 < 2 := by nlinarith
    have hge1 : (1 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3 * R ^ 2 := by
      have : 2 * Real.pi / Real.sqrt 3 ≥ 3 := by
        rw [ge_iff_le, le_div_iff₀ hs3_pos]; nlinarith
      nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hge1).ne'
  let φ : ℤ × ℤ → ℝ² := fun z =>
    WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2, Real.sqrt 3 / 2 * (z.2 : ℝ)]
  let P : Set ℝ² :=
    WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 =>
      Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), Real.sqrt 3 / 2] i))
  have hP_meas : MeasurableSet P :=
    (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hP_vol : volume P = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    have hm : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
        Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), Real.sqrt 3 / 2] i)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    dsimp only [P]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ico, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, ENNReal.ofReal_one, one_mul]
  let M : ℤ := Int.ceil (2 * R + 4) + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  have hmemS : ∀ z : ℤ × ℤ, ∀ x ∈ P, ‖φ z + x‖ < R → z ∈ S := by
    intro z x hxP hlt
    have hx0_lo : 0 ≤ x 0 := (hxP 0 (Set.mem_univ 0)).1
    have hx0_hi : x 0 < 1 := (hxP 0 (Set.mem_univ 0)).2
    have hx1_lo : 0 ≤ x 1 := (hxP 1 (Set.mem_univ 1)).1
    have hx1_hi : x 1 < Real.sqrt 3 / 2 := (hxP 1 (Set.mem_univ 1)).2
    have hx_norm : ‖x‖ ≤ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : x 0 ^ 2 ≤ 1 := by nlinarith
        have h1 : x 1 ^ 2 ≤ 3 / 4 := by
          have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith only [hs3_sq]
          nlinarith
        linarith
      nlinarith [norm_nonneg x]
    have hφ_norm : ‖φ z‖ ≤ R + 2 := by
      have heq : φ z = (φ z + x) - x := by abel
      rw [heq]
      calc ‖(φ z + x) - x‖ ≤ ‖φ z + x‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ R + 2 := by linarith
    have hc0 : |(φ z) 0| ≤ ‖φ z‖ := by simpa using PiLp.norm_apply_le (φ z) 0
    have hc1 : |(φ z) 1| ≤ ‖φ z‖ := by simpa using PiLp.norm_apply_le (φ z) 1
    have hv_abs : |(z.2 : ℝ)| ≤ 2 * R + 4 := by
      have habs1 : |(φ z) 1| = Real.sqrt 3 / 2 * |(z.2 : ℝ)| := by
        change |Real.sqrt 3 / 2 * (z.2 : ℝ)| = _
        rw [abs_mul, abs_of_pos (half_pos hs3_pos)]
      have h1 : Real.sqrt 3 / 2 * |(z.2 : ℝ)| ≤ R + 2 := by linarith
      have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
      nlinarith
    have hu_abs : |(z.1 : ℝ)| ≤ 2 * R + 4 := by
      have h0 : |(z.1 : ℝ) + (z.2 : ℝ) / 2| ≤ R + 2 := by
        have h0eq : (φ z) 0 = (z.1 : ℝ) + (z.2 : ℝ) / 2 := rfl
        rw [← h0eq]; exact hc0.trans hφ_norm
      have htri : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) + (z.2 : ℝ) / 2| + |(z.2 : ℝ)| / 2 := by
        have := abs_add_le ((z.1 : ℝ) + (z.2 : ℝ) / 2) (-(z.2 : ℝ) / 2)
        have heq : (z.1 : ℝ) + (z.2 : ℝ) / 2 + -(z.2 : ℝ) / 2 = (z.1 : ℝ) := by ring
        have habs : |-(z.2 : ℝ) / 2| = |(z.2 : ℝ)| / 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq, habs] at this; exact this
      linarith
    have hM_ge : 2 * R + 4 ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil (2 * R + 4)]
    have huM := abs_le.mp (hu_abs.trans hM_ge)
    have hvM := abs_le.mp (hv_abs.trans hM_ge)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast huM.1, by exact_mod_cast huM.2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast hvM.1, by exact_mod_cast hvM.2⟩⟩
  let E : ℤ × ℤ → Set ℝ² := fun z => P ∩ {x : ℝ² | ‖φ z + x‖ < R}
  have hE_meas : ∀ z : ℤ × ℤ, MeasurableSet (E z) := fun z =>
    hP_meas.inter (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).measurableSet
  have hcover : Metric.ball (0 : ℝ²) R ⊆ ⋃ z ∈ S, (fun x : ℝ² => φ z + x) '' E z := by
    intro y hy
    have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    let v : ℤ := ⌊2 / Real.sqrt 3 * y 1⌋
    let u : ℤ := ⌊y 0 - (v : ℝ) / 2⌋
    let x : ℝ² := y - φ (u, v)
    have hxP : x ∈ P := by
      simp only [P, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
      intro i; fin_cases i
      · constructor
        · change 0 ≤ y 0 - ((u : ℝ) + (v : ℝ) / 2); linarith [Int.floor_le (y 0 - (v : ℝ) / 2)]
        · change y 0 - ((u : ℝ) + (v : ℝ) / 2) < 1; linarith [Int.lt_floor_add_one (y 0 - (v : ℝ) / 2)]
      · have hc : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * y 1) = y 1 := by field_simp [hs3_pos.ne']
        constructor
        · change 0 ≤ y 1 - Real.sqrt 3 / 2 * (v : ℝ)
          have hm := mul_le_mul_of_nonneg_left (Int.floor_le (2 / Real.sqrt 3 * y 1)) (half_pos hs3_pos).le
          linarith
        · change y 1 - Real.sqrt 3 / 2 * (v : ℝ) < Real.sqrt 3 / 2
          have hm := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (2 / Real.sqrt 3 * y 1)) (half_pos hs3_pos)
          linarith
    have hsum : φ (u, v) + x = y := by dsimp only [x]; abel
    have hlt : ‖φ (u, v) + x‖ < R := by rwa [hsum]
    exact Set.mem_biUnion (hmemS (u, v) x hxP hlt) ⟨x, ⟨hxP, hlt⟩, hsum⟩
  have hvol_shift : ∀ z : ℤ × ℤ, volume ((fun x : ℝ² => φ z + x) '' E z) = volume (E z) := by
    intro z
    have himg : (fun x : ℝ² => φ z + x) '' E z = (fun y : ℝ² => -φ z + y) ⁻¹' E z := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨-φ z + y, hy, by abel⟩
    rw [himg]
    exact (measurePreserving_add_left volume (-φ z)).measure_preimage (hE_meas z).nullMeasurableSet
  have hexists_shift : ∃ x0 ∈ P, N0 ≤ (S.filter (fun z => ‖φ z + x0‖ < R)).card := by
    by_contra! hsmall
    have hvol_ball : volume (Metric.ball (0 : ℝ²) R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
      planar_ball_volume hR_pos.le
    have hE_int : ∀ z ∈ S, volume (E z) =
        ∫⁻ x in P, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro z _
      rw [setLIntegral_indicator (hE_meas z), Set.inter_eq_left.mpr Set.inter_subset_left,
        setLIntegral_one]
    have hsum_int : ∑ z ∈ S, volume (E z) =
        ∫⁻ x in P, ∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [Finset.sum_congr rfl hE_int]
      exact (lintegral_finsetSum' S (fun z _ => (measurable_const.indicator (hE_meas z)).aemeasurable)).symm
    have hpointwise : ∀ x ∈ P,
        (∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ ((N0 - 1 : ℕ) : ℝ≥0∞) := by
      intro x hxP
      have hrew : (∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x) =
          ((S.filter (fun z => ‖φ z + x‖ < R)).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases hz : ‖φ z + x‖ < R
        · have hxE : x ∈ E z := ⟨hxP, hz⟩
          simp [hxE, hz]
        · have hxE : x ∉ E z := fun h => hz h.2
          simp [hxE, hz]
      rw [hrew]
      have hlt : (S.filter (fun z => ‖φ z + x‖ < R)).card ≤ N0 - 1 := by
        have := hsmall x hxP; omega
      exact_mod_cast hlt
    have hle_tot : ENNReal.ofReal (Real.pi * R ^ 2) ≤
        ENNReal.ofReal (((N0 - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) := by
      calc ENNReal.ofReal (Real.pi * R ^ 2)
          = volume (Metric.ball (0 : ℝ²) R) := hvol_ball.symm
        _ ≤ volume (⋃ z ∈ S, (fun x : ℝ² => φ z + x) '' E z) := measure_mono hcover
        _ ≤ ∑ z ∈ S, volume ((fun x : ℝ² => φ z + x) '' E z) :=
            MeasureTheory.measure_biUnion_finset_le S _
        _ = ∑ z ∈ S, volume (E z) := by simp only [hvol_shift]
        _ = ∫⁻ x in P, ∑ z ∈ S, (E z).indicator (fun _ => (1 : ℝ≥0∞)) x := hsum_int
        _ ≤ ∫⁻ _x in P, ((N0 - 1 : ℕ) : ℝ≥0∞) := setLIntegral_mono' hP_meas hpointwise
        _ = ((N0 - 1 : ℕ) : ℝ≥0∞) * volume P := by rw [setLIntegral_const, mul_comm]
        _ = ENNReal.ofReal (((N0 - 1 : ℕ) : ℝ) * (Real.sqrt 3 / 2)) := by
            rw [hP_vol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_tot
    have hN01 : ((N0 - 1 : ℕ) : ℝ) = (N0 : ℝ) - 1 := by
      rw [Nat.cast_sub hN0_pos, Nat.cast_one]
    have hfl : (N0 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3 * R ^ 2 :=
      Nat.floor_le (by positivity)
    have hprod : 2 * Real.pi / Real.sqrt 3 * R ^ 2 * (Real.sqrt 3 / 2) = Real.pi * R ^ 2 := by
      field_simp [hs3_pos.ne']
    rw [hN01] at hreal
    nlinarith only [hreal, hfl, hprod, hs3_pos]
  obtain ⟨x0, hx0P, hx0card⟩ := hexists_shift
  exact ⟨x0, ⟨(hx0P 0 (Set.mem_univ 0)).1, (hx0P 0 (Set.mem_univ 0)).2⟩,
    ⟨(hx0P 1 (Set.mem_univ 1)).1, (hx0P 1 (Set.mem_univ 1)).2⟩,
    S, fun z hz => hmemS z x0 hx0P hz, hx0card⟩

lemma zigzag_pt_sep_same (x0 y0 : ℝ) (k1 k2 : ℕ) (hne : k1 ≠ k2) :
    1 ≤ dist (WithLp.toLp 2 ![x0 + (k1 : ℝ) * (Real.sqrt 3 / 2), y0 + if Even k1 then 0 else 1 / 2] : ℝ²)
             (WithLp.toLp 2 ![x0 + (k2 : ℝ) * (Real.sqrt 3 / 2), y0 + if Even k2 then 0 else 1 / 2] : ℝ²) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith only [hs3_sq]
  have hh_lo : (865 : ℝ) / 1000 < Real.sqrt 3 / 2 := by nlinarith only [hs3_sq, hs3_pos]
  by_cases h1 : k1 + 1 = k2 ∨ k2 + 1 = k1
  · have hdx : ((x0 + (k1 : ℝ) * (Real.sqrt 3 / 2)) - (x0 + (k2 : ℝ) * (Real.sqrt 3 / 2))) ^ 2 =
        (Real.sqrt 3 / 2) ^ 2 := by
      rcases h1 with rfl | rfl <;> push_cast <;> ring
    have hdy : ((y0 + if Even k1 then (0 : ℝ) else 1 / 2) -
        (y0 + if Even k2 then 0 else 1 / 2)) ^ 2 = 1 / 4 := by
      rcases h1 with rfl | rfl
      · by_cases he : Even k1
        · have hno : ¬ Even (k1 + 1) := by simp [Nat.even_add_one, he]
          simp only [he, hno, ite_true, ite_false]; ring
        · have hye : Even (k1 + 1) := by simp [Nat.even_add_one, he]
          simp only [he, hye, ite_true, ite_false]; ring
      · by_cases he : Even k2
        · have hno : ¬ Even (k2 + 1) := by simp [Nat.even_add_one, he]
          simp only [he, hno, ite_true, ite_false]; ring
        · have hye : Even (k2 + 1) := by simp [Nat.even_add_one, he]
          simp only [he, hye, ite_true, ite_false]; ring
    have hsq : dist
        (WithLp.toLp 2 ![x0 + (k1 : ℝ) * (Real.sqrt 3 / 2), y0 + if Even k1 then 0 else 1 / 2] : ℝ²)
        (WithLp.toLp 2 ![x0 + (k2 : ℝ) * (Real.sqrt 3 / 2), y0 + if Even k2 then 0 else 1 / 2] : ℝ²) ^ 2 = 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linarith only [hdx, hdy, hh_sq]
    nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x0 + (k1 : ℝ) * (Real.sqrt 3 / 2),
      y0 + if Even k1 then 0 else 1 / 2] : ℝ²))
      (y := (WithLp.toLp 2 ![x0 + (k2 : ℝ) * (Real.sqrt 3 / 2),
      y0 + if Even k2 then 0 else 1 / 2] : ℝ²))]
  · apply dist_ge_of_coord0
    simp only [Matrix.cons_val_zero]
    have h2 : k1 + 2 ≤ k2 ∨ k2 + 2 ≤ k1 := by omega
    rcases h2 with hlt | hgt
    · have hk : (k1 : ℝ) + 2 ≤ (k2 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by nlinarith only [hk, hh_lo])]; nlinarith only [hk, hh_lo]
    · have hk : (k2 : ℝ) + 2 ≤ (k1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by nlinarith only [hk, hh_lo])]; nlinarith only [hk, hh_lo]

lemma zigzag_pt_ball {R xlo xhi ybot ymid : ℝ} (hR : 0 < R)
    (hxlo : 0 < xlo) (hxm_sq : xhi ^ 2 = R ^ 2 - ymid ^ 2)
    (hybot : 0 < ybot) (hymid : ybot + 1 / 2 = ymid)
    (k : ℕ) (hk : xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2) ≤ xhi - 1) :
    ‖(WithLp.toLp 2 ![xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2),
        ybot + if Even k then 0 else 1 / 2] : ℝ²)‖ < R := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx_lo : 0 < xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hy_lo : 0 < ybot + if Even k then (0 : ℝ) else 1 / 2 := by split_ifs <;> linarith
  have hy_hi : ybot + (if Even k then (0 : ℝ) else 1 / 2) ≤ ymid := by split_ifs <;> linarith
  have hsq : ‖(WithLp.toLp 2 ![xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2),
      ybot + if Even k then 0 else 1 / 2] : ℝ²)‖ ^ 2 < R ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hx2 : (xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2)) ^ 2 < xhi ^ 2 := by nlinarith only [hx_lo, hk]
    have hy2 : (ybot + if Even k then (0 : ℝ) else 1 / 2) ^ 2 ≤ ymid ^ 2 := by nlinarith only [hy_lo, hy_hi]
    linarith only [hx2, hy2, hxm_sq]
  nlinarith only [hsq, hR, norm_nonneg (WithLp.toLp 2 ![xlo + 1 + (k : ℝ) * (Real.sqrt 3 / 2),
      ybot + if Even k then 0 else 1 / 2] : ℝ²)]

lemma zigzag_terrace_disk (R : ℝ) (hR : 10 ^ 6 ≤ R) :
    ∃ Q : Finset ℝ²,
      (∀ p ∈ Q, ‖p‖ < R) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q) ∧
      2 * Real.pi / Real.sqrt 3 * R ^ 2 + R / 25000 ≤ (Q.card : ℝ) := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hs3_hi : Real.sqrt 3 < 174 / 100 := by nlinarith only [hs3_sq, hs3_pos]
  let h : ℝ := Real.sqrt 3 / 2
  have hh_pos : 0 < h := half_pos hs3_pos
  have hh_lo : (865 : ℝ) / 1000 < h := by dsimp only [h]; linarith
  have hh_hi : h < 87 / 100 := by dsimp only [h]; linarith
  obtain ⟨x0, ⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩, S, hS_all, hS_card⟩ :=
    hex_shift_card_ge R (by linarith)
  let φ : ℤ × ℤ → ℝ² := fun z =>
    WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2, h * (z.2 : ℝ)]
  let ψ : ℤ × ℤ → ℝ² := fun z => φ z + x0
  have hψ0 : ∀ z : ℤ × ℤ, (ψ z) 0 = (z.1 : ℝ) + (z.2 : ℝ) / 2 + x0 0 := fun _ => rfl
  have hψ1 : ∀ z : ℤ × ℤ, (ψ z) 1 = h * (z.2 : ℝ) + x0 1 := fun _ => rfl
  have hψ_sep : ∀ z w : ℤ × ℤ, z ≠ w → 1 ≤ dist (ψ z) (ψ w) := by
    intro z w hne
    have hneq : z.1 - w.1 ≠ 0 ∨ z.2 - w.2 ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; ext <;> omega
    have hsub : ψ z - ψ w =
        WithLp.toLp 2 ![((z.1 - w.1 : ℤ) : ℝ) + ((z.2 - w.2 : ℤ) : ℝ) / 2,
          Real.sqrt 3 / 2 * ((z.2 - w.2 : ℤ) : ℝ)] := by
      ext i; fin_cases i <;> simp [ψ, φ, h] <;> ring
    have hsq : 1 ≤ dist (ψ z) (ψ w) ^ 2 := by
      rw [dist_eq_norm, hsub, hex_norm_sq]
      exact hex_int_quad_pos hneq
    nlinarith [dist_nonneg (x := ψ z) (y := ψ w)]
  have hψ_inj : Function.Injective ψ := by
    intro z w hzw; by_contra hne
    have h1 := hψ_sep z w hne
    rw [hzw, dist_self] at h1; linarith
  let S_in : Finset (ℤ × ℤ) := S.filter (fun z => ‖ψ z‖ < R)
  have hSin_card : Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2) ≤ S_in.card := hS_card
  -- Terrace index band: y_j in [R * (1 - 1/40000), R * (1 - 1/400000)]
  let ylo : ℝ := R * (1 - 1 / 40000)
  let yhi : ℝ := R * (1 - 1 / 400000)
  let jmin : ℤ := ⌈(ylo - x0 1) / h⌉
  let jmax : ℤ := ⌊(yhi - x0 1) / h⌋
  let J : Finset ℤ := Finset.Icc jmin jmax
  let yrow : ℤ → ℝ := fun j => h * (j : ℝ) + x0 1
  let ybot : ℤ → ℝ := fun j => yrow j + 1 - h
  let ymid : ℤ → ℝ := fun j => yrow j + 3 / 2 - h
  let ynext : ℤ → ℝ := fun j => yrow j + h
  let xnext : ℤ → ℝ := fun j => Real.sqrt (R ^ 2 - ynext j ^ 2)
  let xmid : ℤ → ℝ := fun j => Real.sqrt (R ^ 2 - ymid j ^ 2)
  let L : ℤ → ℝ := fun j => xmid j - xnext j
  let m : ℤ → ℕ := fun j => Nat.floor ((L j - 2) / h) + 1
  let qpt : ℤ → ℕ → ℝ² := fun j k =>
    WithLp.toLp 2 ![xnext j + 1 + (k : ℝ) * h, ybot j + if Even k then 0 else 1 / 2]
  have hJ_y : ∀ j ∈ J, ylo ≤ yrow j ∧ yrow j ≤ yhi := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have h1r : (ylo - x0 1) / h ≤ (j : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast h1)
    have h2r : (j : ℝ) ≤ (yhi - x0 1) / h := (by exact_mod_cast h2 : (j : ℝ) ≤ (jmax : ℝ)).trans (Int.floor_le _)
    constructor
    · have := (div_le_iff₀ hh_pos).mp h1r; dsimp only [yrow]; linarith
    · have := (le_div_iff₀ hh_pos).mp h2r; dsimp only [yrow]; linarith
  have hJ_card : R / 42000 ≤ (J.card : ℝ) := by
    have hlo_hi : (ylo - x0 1) / h + 25 ≤ (yhi - x0 1) / h := by
      have hdiff : yhi - ylo = 9 / 400000 * R := by dsimp only [ylo, yhi]; ring
      have : (yhi - x0 1) / h - (ylo - x0 1) / h = (9 / 400000 * R) / h := by
        rw [← sub_div]; congr 1; linarith
      rw [← sub_nonneg]
      have hdiv : 25 ≤ (9 / 400000 * R) / h := by
        rw [le_div_iff₀ hh_pos]; nlinarith only [hR, hh_hi]
      linarith
    have hjle : jmin ≤ jmax := by
      have h1 : (jmin : ℝ) < (ylo - x0 1) / h + 1 := Int.ceil_lt_add_one _
      have h2 : (yhi - x0 1) / h - 1 < (jmax : ℝ) := by linarith [Int.lt_floor_add_one ((yhi - x0 1) / h)]
      have : (jmin : ℝ) ≤ (jmax : ℝ) := by linarith
      exact_mod_cast this
    have hcard_eq : (J.card : ℝ) = (jmax : ℝ) - (jmin : ℝ) + 1 := by
      dsimp only [J]; rw [Int.card_Icc]
      have hnn : (0 : ℤ) ≤ jmax + 1 - jmin := by omega
      have hcast : ((jmax + 1 - jmin).toNat : ℤ) = jmax + 1 - jmin := Int.toNat_of_nonneg hnn
      have : ((jmax + 1 - jmin).toNat : ℝ) = ((jmax + 1 - jmin : ℤ) : ℝ) := by exact_mod_cast hcast
      rw [this]; push_cast; ring
    have h1 : (jmin : ℝ) < (ylo - x0 1) / h + 1 := Int.ceil_lt_add_one _
    have h2 : (yhi - x0 1) / h - 1 < (jmax : ℝ) := by linarith [Int.lt_floor_add_one ((yhi - x0 1) / h)]
    have hgap : (yhi - ylo) / h = (9 / 400000 * R) / h := by
      congr 1; dsimp only [ylo, yhi]; ring
    have hdiv_ge : 258 / 10000000 * R ≤ (9 / 400000 * R) / h := by
      rw [le_div_iff₀ hh_pos]; nlinarith only [hR, hh_hi]
    have hsub_eq : (yhi - x0 1) / h - (ylo - x0 1) / h = (yhi - ylo) / h := by ring
    nlinarith only [hcard_eq, h1, h2, hgap, hdiv_ge, hsub_eq, hR]
  have hJ_geom : ∀ j ∈ J,
      0 < yrow j ∧ ynext j < R ∧ ymid j < ynext j ∧
      0 < xnext j ∧ xnext j < xmid j ∧ 30 ≤ L j := by
    intro j hj
    obtain ⟨hy1, hy2⟩ := hJ_y j hj
    have hy_pos : 0 < yrow j := by dsimp only [ylo] at hy1; linarith only [hy1, hR]
    have hyn_lt : ynext j < R := by dsimp only [ynext, yhi] at hy2 ⊢; linarith only [hy2, hh_hi, hR]
    have hym_lt : ymid j < ynext j := by dsimp only [ymid, ynext]; linarith only [hh_lo]
    have hym_pos : 0 < ymid j := by dsimp only [ymid]; linarith only [hy_pos, hh_hi]
    have hyn_pos : 0 < ynext j := by linarith only [hym_pos, hym_lt]
    have hsq_next_pos : 0 < R ^ 2 - ynext j ^ 2 := by nlinarith only [hyn_pos, hyn_lt]
    have hsq_mid_pos : 0 < R ^ 2 - ymid j ^ 2 := by nlinarith only [hym_pos, hym_lt, hyn_lt]
    have hxn_pos : 0 < xnext j := Real.sqrt_pos.mpr hsq_next_pos
    have hxm_pos : 0 < xmid j := Real.sqrt_pos.mpr hsq_mid_pos
    have hxn_sq : xnext j ^ 2 = R ^ 2 - ynext j ^ 2 := Real.sq_sqrt hsq_next_pos.le
    have hxm_sq : xmid j ^ 2 = R ^ 2 - ymid j ^ 2 := Real.sq_sqrt hsq_mid_pos.le
    have hxm_gt : xnext j < xmid j := by nlinarith only [hxn_sq, hxm_sq, hxn_pos, hxm_pos, hym_lt, hym_pos]
    have hxm_ub : xmid j ≤ R / 140 := by
      have hsq_ub : R ^ 2 - ymid j ^ 2 ≤ (R / 140) ^ 2 := by
        have hym_ge : ylo ≤ ymid j := by dsimp only [ymid]; linarith only [hy1, hh_hi]
        dsimp only [ylo] at hym_ge
        nlinarith only [hym_ge, hR]
      nlinarith only [hxm_sq, hsq_ub, hxm_pos, hR]
    have hnum_lb : 43 / 100 * R ≤ ynext j ^ 2 - ymid j ^ 2 := by
      have hdiff : 23 / 100 ≤ ynext j - ymid j := by dsimp only [ynext, ymid]; linarith only [hh_lo]
      have hsum : 19 / 10 * R ≤ ynext j + ymid j := by
        dsimp only [ynext, ymid, ylo] at hy1 ⊢; linarith only [hy1, hh_lo, hh_hi, hR]
      nlinarith only [hdiff, hsum, hR]
    have hL_ge : 30 ≤ L j := by
      have hprod : (xmid j - xnext j) * (xmid j + xnext j) = ynext j ^ 2 - ymid j ^ 2 := by
        nlinarith only [hxm_sq, hxn_sq]
      have hden : xmid j + xnext j ≤ R / 70 := by linarith only [hxm_gt, hxm_ub]
      have hden_pos : 0 < xmid j + xnext j := by linarith only [hxm_pos, hxn_pos]
      dsimp only [L]
      nlinarith only [hprod, hden, hden_pos, hnum_lb, hR]
    exact ⟨hy_pos, hyn_lt, hym_lt, hxn_pos, hxm_gt, hL_ge⟩
  let S_rem : ℤ → Finset (ℤ × ℤ) := fun j =>
    S_in.filter (fun z => z.2 = j ∧ xnext j < (ψ z) 0 ∧ (ψ z) 0 < xmid j)
  have hSrem_card : ∀ j ∈ J, (S_rem j).card + 2 ≤ m j := by
    intro j hj
    obtain ⟨_, _, _, _, hxm_gt, hL30⟩ := hJ_geom j hj
    let a : ℝ := xnext j - ((j : ℝ) / 2 + x0 0)
    let b : ℝ := xmid j - ((j : ℝ) / 2 + x0 0)
    have hba : b - a = L j := by dsimp only [a, b, L]; ring
    have hproj_card : (S_rem j).card = ((S_rem j).image Prod.fst).card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro z1 hz1 z2 hz2 h12
      have hz1' := (Finset.mem_filter.mp hz1).2.1
      have hz2' := (Finset.mem_filter.mp hz2).2.1
      ext
      · exact h12
      · exact hz1'.trans hz2'.symm
    have hle_orig : (S_rem j).card ≤ Nat.floor (L j) + 1 := by
      rw [hproj_card, ← hba]
      refine card_int_open_interval_le ((S_rem j).image Prod.fst) a b ?_
      intro i hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hz2, hlo, hhi⟩ := (Finset.mem_filter.mp hz).2
      rw [hψ0, hz2] at hlo hhi
      dsimp only [a, b]; constructor <;> linarith
    have hfl_gap : Nat.floor (L j) + 2 ≤ Nat.floor ((L j - 2) / h) := by
      have h1 : ((Nat.floor (L j) + 2 : ℕ) : ℝ) ≤ (L j - 2) / h := by
        push_cast
        rw [le_div_iff₀ hh_pos]
        have hfl_le : (Nat.floor (L j) : ℝ) ≤ L j := Nat.floor_le (by linarith)
        nlinarith only [hfl_le, hL30, hh_hi, hh_pos]
      exact Nat.le_floor h1
    dsimp only [m]; omega
  let Z_terrace : ℤ → Finset ℝ² := fun j => (Finset.range (m j)).image (qpt j)
  have hk_bound : ∀ j ∈ J, ∀ k < m j, xnext j + 1 + (k : ℝ) * h ≤ xmid j - 1 := by
    intro j hj k hk
    obtain ⟨_, _, _, _, _, hL30⟩ := hJ_geom j hj
    have hkm : k ≤ Nat.floor ((L j - 2) / h) := by dsimp only [m] at hk; omega
    have hkr : (k : ℝ) ≤ (L j - 2) / h :=
      (by exact_mod_cast hkm : (k : ℝ) ≤ (Nat.floor ((L j - 2) / h) : ℝ)).trans
        (Nat.floor_le (div_nonneg (by linarith) hh_pos.le))
    have hkh : (k : ℝ) * h ≤ L j - 2 := (le_div_iff₀ hh_pos).mp hkr
    dsimp only [L] at hkh; linarith
  have hqpt_ball : ∀ j ∈ J, ∀ k < m j, ‖qpt j k‖ < R := by
    intro j hj k hk
    obtain ⟨hy_pos, hyn_lt, hym_lt, hxn_pos, _, _⟩ := hJ_geom j hj
    have hxm_sq : xmid j ^ 2 = R ^ 2 - ymid j ^ 2 := by
      apply Real.sq_sqrt
      have hym_pos : 0 < ymid j := by dsimp only [ymid]; linarith only [hy_pos, hh_hi]
      nlinarith only [hym_pos, hym_lt, hyn_lt]
    exact zigzag_pt_ball (by linarith only [hR]) hxn_pos hxm_sq
      (by dsimp only [ybot]; linarith only [hy_pos, hh_hi])
      (by dsimp only [ybot, ymid]; ring) k (hk_bound j hj k hk)
  have hqpt_sep_same : ∀ j ∈ J, ∀ k1 k2 : ℕ, k1 ≠ k2 → 1 ≤ dist (qpt j k1) (qpt j k2) := by
    intro j _ k1 k2 hne
    exact zigzag_pt_sep_same (xnext j + 1) (ybot j) k1 k2 hne
  have hqpt_sep_diff : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 ≠ j2 →
      ∀ k1 < m j1, ∀ k2 < m j2, 1 ≤ dist (qpt j1 k1) (qpt j2 k2) := by
    suffices hord : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 →
        ∀ k1 < m j1, ∀ k2 < m j2, 1 ≤ dist (qpt j1 k1) (qpt j2 k2) by
      intro j1 hj1 j2 hj2 hne k1 hk1 k2 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hord j1 hj1 j2 hj2 hlt k1 hk1 k2 hk2
      · rw [dist_comm]; exact hord j2 hj2 j1 hj1 hgt k2 hk2 k1 hk1
    intro j1 hj1 j2 hj2 hlt k1 _ k2 hk2
    obtain ⟨hy1, hyn1, _, hxn1_pos, _, _⟩ := hJ_geom j1 hj1
    obtain ⟨hy2, hyn2, hym2, hxn2_pos, hxm2_gt, _⟩ := hJ_geom j2 hj2
    have hj12 : (j1 : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast hlt
    have hym2_gt : ynext j1 < ymid j2 := by
      dsimp only [ynext, ymid, yrow]; nlinarith only [hj12, hh_lo, hh_hi]
    have hyn1_pos : 0 < ynext j1 := by dsimp only [ynext]; linarith only [hy1, hh_pos]
    have hxm2_lt : xmid j2 < xnext j1 := by
      have hsq1 : xnext j1 ^ 2 = R ^ 2 - ynext j1 ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hyn1_pos, hyn1])
      have hym2_pos : 0 < ymid j2 := by dsimp only [ymid]; linarith only [hy2, hh_hi]
      have hsq2 : xmid j2 ^ 2 = R ^ 2 - ymid j2 ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hym2_pos, hym2, hyn2])
      nlinarith only [hsq1, hsq2, hym2_gt, hyn1_pos, hxn1_pos, hxn2_pos, hxm2_gt]
    have hx2_hi : (qpt j2 k2) 0 ≤ xmid j2 - 1 := hk_bound j2 hj2 k2 hk2
    have hx1_lo : xnext j1 + 1 ≤ (qpt j1 k1) 0 := by
      change xnext j1 + 1 ≤ xnext j1 + 1 + (k1 : ℝ) * h
      linarith only [mul_nonneg (Nat.cast_nonneg k1) hh_pos.le]
    apply dist_ge_of_coord0
    rw [abs_of_pos (by linarith only [hxm2_lt, hx2_hi, hx1_lo])]
    linarith only [hxm2_lt, hx2_hi, hx1_lo]
  let S_rem_all : Finset (ℤ × ℤ) := J.biUnion S_rem
  let S_keep : Finset (ℤ × ℤ) := S_in \ S_rem_all
  let Q_keep : Finset ℝ² := S_keep.image ψ
  let Q_zig : Finset ℝ² := J.biUnion Z_terrace
  have hsep_keep_zig : ∀ z ∈ S_keep, ∀ j ∈ J, ∀ k < m j, 1 ≤ dist (ψ z) (qpt j k) := by
    intro z hz j hj k hk
    have hz_in : z ∈ S_in := (Finset.mem_sdiff.mp hz).1
    have hz_nrem : z ∉ S_rem_all := (Finset.mem_sdiff.mp hz).2
    have hz_norm : ‖ψ z‖ < R := (Finset.mem_filter.mp hz_in).2
    obtain ⟨hy_pos, hyn_lt, _, hxn_pos, _, _⟩ := hJ_geom j hj
    have hqx_lo : xnext j + 1 ≤ (qpt j k) 0 := by
      change xnext j + 1 ≤ xnext j + 1 + (k : ℝ) * h
      linarith only [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
    have hqx_hi : (qpt j k) 0 ≤ xmid j - 1 := hk_bound j hj k hk
    have hqy_lo : ybot j ≤ (qpt j k) 1 := by
      change ybot j ≤ ybot j + if Even k then 0 else 1 / 2
      split_ifs <;> linarith only []
    rcases lt_trichotomy z.2 j with hlt | heq | hgt
    · have hjz : (z.2 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      apply dist_ge_of_coord1
      rw [hψ1]
      have hdiff : 1 ≤ (qpt j k) 1 - (h * (z.2 : ℝ) + x0 1) := by
        dsimp only [ybot, yrow] at hqy_lo; nlinarith only [hjz, hqy_lo, hh_pos]
      rw [abs_of_neg (by linarith only [hdiff])]; linarith only [hdiff]
    · have hz_nj : z ∉ S_rem j := fun hmem => hz_nrem (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)
      have hnot : ¬ (xnext j < (ψ z) 0 ∧ (ψ z) 0 < xmid j) := by
        intro hbad; exact hz_nj (Finset.mem_filter.mpr ⟨hz_in, heq, hbad.1, hbad.2⟩)
      apply dist_ge_of_coord0
      by_cases hle : (ψ z) 0 ≤ xnext j
      · rw [abs_of_neg (by linarith only [hle, hqx_lo])]; linarith only [hle, hqx_lo]
      · have hge : xmid j ≤ (ψ z) 0 := by
          push Not at hle; by_contra hlt'; exact hnot ⟨hle, by linarith only [hlt']⟩
        rw [abs_of_pos (by linarith only [hge, hqx_hi])]; linarith only [hge, hqx_hi]
    · have hjz : (j : ℝ) + 1 ≤ (z.2 : ℝ) := by exact_mod_cast hgt
      have hyz : ynext j ≤ (ψ z) 1 := by
        rw [hψ1]; dsimp only [ynext, yrow]; nlinarith only [hjz, hh_pos]
      have hsqz : (ψ z) 0 ^ 2 + (ψ z) 1 ^ 2 < R ^ 2 := by
        have h1 : ‖ψ z‖ ^ 2 < R ^ 2 := by nlinarith only [hz_norm, norm_nonneg (ψ z), hR]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      have hyn_pos : 0 < ynext j := by dsimp only [ynext]; linarith only [hy_pos, hh_pos]
      have hxn_sq : xnext j ^ 2 = R ^ 2 - ynext j ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hyn_pos, hyn_lt])
      have hxz : (ψ z) 0 ≤ xnext j := by
        nlinarith only [hsqz, hyz, hxn_sq, hxn_pos, hyn_pos]
      apply dist_ge_of_coord0
      rw [abs_of_neg (by linarith only [hxz, hqx_lo])]
      linarith only [hxz, hqx_lo]
  have hSrem_disj : (J : Set ℤ).PairwiseDisjoint S_rem := by
    intro j1 _ j2 _ hne
    refine Finset.disjoint_left.mpr (fun z hz1 hz2 => hne ?_)
    exact (Finset.mem_filter.mp hz1).2.1.symm.trans (Finset.mem_filter.mp hz2).2.1
  have hSrem_sub : S_rem_all ⊆ S_in := by
    intro z hz
    obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hzj).1
  have hSkeep_card : S_keep.card + ∑ j ∈ J, (S_rem j).card = S_in.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hSrem_sub
    have h2 : S_rem_all.card = ∑ j ∈ J, (S_rem j).card := Finset.card_biUnion hSrem_disj
    dsimp only [S_keep]; omega
  have hQkeep_card : Q_keep.card = S_keep.card :=
    Finset.card_image_of_injective S_keep hψ_inj
  have hZ_card : ∀ j ∈ J, (Z_terrace j).card = m j := by
    intro j hj
    dsimp only [Z_terrace]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (m j)
    · intro k1 _ k2 _ hq
      by_contra hne
      have h1 := hqpt_sep_same j hj k1 k2 hne
      rw [hq, dist_self] at h1; norm_num at h1
  have hZ_disj : (J : Set ℤ).PairwiseDisjoint Z_terrace := by
    intro j1 hj1 j2 hj2 hne
    refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨k2, hk2, hq⟩ := Finset.mem_image.mp hp2
    have h1 := hqpt_sep_diff j1 hj1 j2 hj2 hne k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2)
    rw [hq, dist_self] at h1; norm_num at h1
  have hQzig_card : Q_zig.card = ∑ j ∈ J, m j := by
    dsimp only [Q_zig]
    rw [Finset.card_biUnion hZ_disj]
    exact Finset.sum_congr rfl hZ_card
  have hQ_disj : Disjoint Q_keep Q_zig := by
    refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp2
    obtain ⟨k, hk, hq⟩ := Finset.mem_image.mp hpj
    have h1 := hsep_keep_zig z hz j hj k (Finset.mem_range.mp hk)
    rw [hq, dist_self] at h1; norm_num at h1
  refine ⟨Q_keep ∪ Q_zig, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hpk | hpz
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hpk
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    · obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpj
      exact hqpt_ball j hj k (Finset.mem_range.mp hk)
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hpk | hpz <;> rcases Finset.mem_union.mp hq with hqk | hqz
    · obtain ⟨z1, _, rfl⟩ := Finset.mem_image.mp hpk
      obtain ⟨z2, _, rfl⟩ := Finset.mem_image.mp hqk
      exact hψ_sep z1 z2 (fun heq => hpq (congrArg ψ heq))
    · obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hpk
      obtain ⟨j2, hj2, hq2⟩ := Finset.mem_biUnion.mp hqz
      obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp hq2
      exact hsep_keep_zig z1 hz1 j2 hj2 k2 (Finset.mem_range.mp hk2)
    · obtain ⟨j1, hj1, hp1⟩ := Finset.mem_biUnion.mp hpz
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hqk
      rw [dist_comm]
      exact hsep_keep_zig z2 hz2 j1 hj1 k1 (Finset.mem_range.mp hk1)
    · obtain ⟨j1, hj1, hp1⟩ := Finset.mem_biUnion.mp hpz
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨j2, hj2, hq2⟩ := Finset.mem_biUnion.mp hqz
      obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp hq2
      by_cases hjj : j1 = j2
      · subst hjj
        exact hqpt_sep_same j1 hj1 k1 k2 (fun heq => hpq (congrArg (qpt j1) heq))
      · exact hqpt_sep_diff j1 hj1 j2 hj2 hjj k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2)
  · rw [Finset.card_union_of_disjoint hQ_disj, hQkeep_card, hQzig_card]
    have hsum_gain : (∑ j ∈ J, (S_rem j).card) + 2 * J.card ≤ ∑ j ∈ J, m j := by
      calc (∑ j ∈ J, (S_rem j).card) + 2 * J.card
          = ∑ j ∈ J, ((S_rem j).card + 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ J, m j := Finset.sum_le_sum hSrem_card
    have hnat : S_in.card + 2 * J.card ≤ S_keep.card + ∑ j ∈ J, m j := by omega
    have hnat2 : Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2) + 2 * J.card ≤
        S_keep.card + ∑ j ∈ J, m j := by omega
    have hfl_gt : 2 * Real.pi / Real.sqrt 3 * R ^ 2 - 1 <
        (Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2) : ℝ) := by
      linarith [Nat.lt_floor_add_one (2 * Real.pi / Real.sqrt 3 * R ^ 2)]
    have hcast : ((Nat.floor (2 * Real.pi / Real.sqrt 3 * R ^ 2) : ℝ) + 2 * (J.card : ℝ)) ≤
        ((S_keep.card + ∑ j ∈ J, m j : ℕ) : ℝ) := by
      exact_mod_cast hnat2
    nlinarith only [hcast, hfl_gt, hJ_card, hR]

theorem zigzag_terrace_diam_bound :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ B : Finset ℝ², B.card = n ∧
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
        diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 13)] with n hn
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hn_r : (10 ^ 13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let D0 : ℝ := Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ))
  have hD0_sq : D0 ^ 2 = 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hD0_pos : 0 < D0 := Real.sqrt_pos.mpr (by positivity)
  have hD0_ge : 2 * 10 ^ 6 + 1 ≤ D0 := by
    have h1 : (2 * 10 ^ 6 + 1 : ℝ) ^ 2 ≤ 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]; nlinarith only [hn_r, hs3_lo, hpi_lt]
    nlinarith only [h1, hD0_sq, hD0_pos]
  let δ : ℝ := 1 / 500000
  let R : ℝ := (D0 - δ) / 2
  have hR_ge : 10 ^ 6 ≤ R := by dsimp only [R, δ]; linarith
  obtain ⟨Q, hQball, hQsep, hQcard⟩ := zigzag_terrace_disk R hR_ge
  have hcard_ge : n ≤ Q.card := by
    have hpi_D0 : 2 * Real.pi / Real.sqrt 3 * (D0 / 2) ^ 2 = (n : ℝ) := by
      have : (D0 / 2) ^ 2 = D0 ^ 2 / 4 := by ring
      rw [this, hD0_sq]; field_simp [hpi_pos.ne', hs3_pos.ne']; ring
    have hdiff : 2 * Real.pi / Real.sqrt 3 * ((D0 / 2) ^ 2 - R ^ 2) ≤ R / 25000 := by
      have halg : (D0 / 2) ^ 2 - R ^ 2 = δ * (D0 - δ / 2) / 2 := by dsimp only [R]; ring
      rw [halg]
      have hcoeff : 2 * Real.pi / Real.sqrt 3 < 5 := by
        rw [div_lt_iff₀ hs3_pos]; nlinarith only [hpi_lt, hs3_lo]
      have hpos_rhs : 0 ≤ δ * (D0 - δ / 2) / 2 := by dsimp only [δ]; nlinarith only [hD0_ge]
      have h1 : 2 * Real.pi / Real.sqrt 3 * (δ * (D0 - δ / 2) / 2) ≤ 5 * (δ * (D0 - δ / 2) / 2) :=
        mul_le_mul_of_nonneg_right hcoeff.le hpos_rhs
      have h2 : 5 * (δ * (D0 - δ / 2) / 2) ≤ R / 25000 := by
        dsimp only [R, δ]; linarith
      exact h1.trans h2
    have hge_r : (n : ℝ) ≤ (Q.card : ℝ) := by linarith
    exact_mod_cast hge_r
  obtain ⟨B, hBQ, hBcard⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨B, hBcard, fun p hp q hq hne => hQsep p (hBQ hp) q (hBQ hq) hne, ?_⟩
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hd_eq⟩ := exists_dist_eq_diam B hBne
  rw [← hd_eq]
  have hpR : ‖p‖ < R := hQball p (hBQ hp)
  have hqR : ‖q‖ < R := hQball q (hBQ hq)
  calc dist p q = ‖p - q‖ := dist_eq_norm p q
    _ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
    _ < R + R := add_lt_add hpR hqR
    _ = D0 - 1 / 500000 := by dsimp only [R, δ]; ring

end ZigzagTerraceProof

theorem OMA.solution :
    OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  ZigzagTerraceProof.zigzag_terrace_diam_bound
