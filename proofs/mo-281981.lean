import OMAStatements.S_mo_281981
import Mathlib

namespace OMA.S_mo_281981

open scoped BigOperators

private lemma grid_covers_281 (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Fin n → Finset ℝ, Covers G ε ∧ cost G ≤ n * (2 * (steps n ε + 1)) := by
  let k : ℕ := steps n ε
  let r : ℝ := 1 + ε / 3
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hnr_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  have hk_ge : 1 + Real.sqrt (n : ℝ) ≤ r ^ k := by
    have hceil : Real.log (1 + Real.sqrt (n : ℝ)) / Real.log r ≤ (k : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log (1 + Real.sqrt (n : ℝ)) ≤ (k : ℝ) * Real.log r :=
      (div_le_iff₀ hlogr).mp hceil
    have hlog_pow : Real.log (1 + Real.sqrt (n : ℝ)) ≤ Real.log (r ^ k) := by
      rw [Real.log_pow]
      exact hmul
    have h1 : 0 < 1 + Real.sqrt (n : ℝ) := by positivity
    have h2 : 0 < r ^ k := pow_pos hr_pos k
    exact (Real.log_le_log_iff h1 h2).mp hlog_pow
  let t : ℕ → ℝ := fun j => (r ^ j - 1) / Real.sqrt (n : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have htk : 1 ≤ t k := by
    dsimp [t]
    rw [le_div_iff₀ hsqn_pos]
    linarith
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = (ε / 3) * (t j + 1 / Real.sqrt (n : ℝ)) := by
    intro j
    dsimp [t, r]
    field_simp [hsqn_pos.ne']
    ring
  let G0 : Finset ℝ :=
    (Finset.range (k + 1)).image t ∪ (Finset.range (k + 1)).image (fun j => -t j)
  have hG0_card : G0.card ≤ 2 * (k + 1) := by
    calc
      G0.card ≤ ((Finset.range (k + 1)).image t).card +
          ((Finset.range (k + 1)).image (fun j => -t j)).card := Finset.card_union_le _ _
      _ ≤ (Finset.range (k + 1)).card + (Finset.range (k + 1)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (k + 1) := by simp [Finset.card_range]; ring
  refine ⟨fun _ => G0, ?_, ?_⟩
  · intro x hx
    have hcoord : ∀ i : Fin n, ∃ y : ℝ, y ∈ G0 ∧
        |x i - y| ≤ (ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ)) := by
      intro i
      have hxi_le : |x i| ≤ 1 := by
        have := PiLp.norm_apply_le x i
        simpa [hx, Real.norm_eq_abs] using this
      let S : Finset ℕ := (Finset.range (k + 1)).filter (fun j => t j ≤ |x i|)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), by rw [ht0]; exact abs_nonneg _⟩⟩
      let j := S.max' hS_ne
      have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
      have htj_le : t j ≤ |x i| := (Finset.mem_filter.mp hj_mem).2
      have hgap : |x i| - t j ≤ (ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ)) := by
        by_cases hjk : j = k
        · rw [hjk]
          have : |x i| - t k ≤ 0 := by linarith
          have hpos : 0 ≤ (ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ)) := by positivity
          linarith
        · have hj1_lt : j + 1 < k + 1 := by omega
          have hj1_not : ¬ (t (j + 1) ≤ |x i|) := by
            intro hle
            have hmem1 : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hle⟩
            have := Finset.le_max' S (j + 1) hmem1
            omega
          push Not at hj1_not
          have h1 : |x i| - t j ≤ t (j + 1) - t j := by linarith
          rw [ht_step j] at h1
          have h2 : (ε / 3) * (t j + 1 / Real.sqrt (n : ℝ)) ≤ (ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ)) := by
            nlinarith
          linarith
      by_cases hsign : 0 ≤ x i
      · refine ⟨t j, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), rfl⟩), ?_⟩
        rw [abs_of_nonneg hsign] at htj_le hgap ⊢
        rw [abs_of_nonneg (sub_nonneg.mpr htj_le)]
        exact hgap
      · push Not at hsign
        refine ⟨-t j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), rfl⟩), ?_⟩
        rw [abs_of_neg hsign] at htj_le hgap ⊢
        have heq : |x i - -t j| = -x i - t j := by
          rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]
          ring
        rw [heq]
        exact hgap
    choose yf hyf_mem hyf_dist using hcoord
    let y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm yf
    refine ⟨y, fun i => hyf_mem i, ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum_x : ∑ i : Fin n, (x i) ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hsum_le : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 < ε ^ 2 := by
      have hterm : ∀ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ (ε / 3) ^ 2 * (2 * (x i) ^ 2 + 2 / (n : ℝ)) := by
        intro i
        have hi : |x i - y i| ≤ (ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ)) := hyf_dist i
        have h1 : ‖(x - y) i‖ ^ 2 = |x i - y i| ^ 2 := by simp [Real.norm_eq_abs]
        rw [h1]
        have h2 : |x i - y i| ^ 2 ≤ ((ε / 3) * (|x i| + 1 / Real.sqrt (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hi 2
        have h3 : (|x i| + 1 / Real.sqrt (n : ℝ)) ^ 2 ≤ 2 * (x i) ^ 2 + 2 / (n : ℝ) := by
          have hsqn : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt hnr_pos.le]
          have hsqabs : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
          have hsub : 0 ≤ (|x i| - 1 / Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
          have hexp : (|x i| + 1 / Real.sqrt (n : ℝ)) ^ 2 + (|x i| - 1 / Real.sqrt (n : ℝ)) ^ 2 =
              2 * |x i| ^ 2 + 2 * (1 / Real.sqrt (n : ℝ)) ^ 2 := by ring
          have h2n : 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) := by ring
          rw [hsqabs, hsqn, h2n] at hexp
          linarith
        calc
          |x i - y i| ^ 2 ≤ (ε / 3) ^ 2 * (|x i| + 1 / Real.sqrt (n : ℝ)) ^ 2 := by
            simpa [mul_pow] using h2
          _ ≤ (ε / 3) ^ 2 * (2 * (x i) ^ 2 + 2 / (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      calc
        ∑ i : Fin n, ‖(x - y) i‖ ^ 2
            ≤ ∑ i : Fin n, (ε / 3) ^ 2 * (2 * (x i) ^ 2 + 2 / (n : ℝ)) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = (ε / 3) ^ 2 * (2 * (∑ i : Fin n, (x i) ^ 2) + ∑ _i : Fin n, (2 / (n : ℝ))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (ε / 3) ^ 2 * (2 * 1 + 2) := by
              rw [hsum_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              congr 1
              field_simp [hnr_pos.ne']
        _ < ε ^ 2 := by nlinarith
    calc
      Real.sqrt (∑ i : Fin n, ‖(x - y) i‖ ^ 2) < Real.sqrt (ε ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum_le
      _ = ε := Real.sqrt_sq hε.le
  · dsimp [cost]
    calc
      ∑ _i : Fin n, G0.card = n * G0.card := by simp
      _ ≤ n * (2 * (k + 1)) := Nat.mul_le_mul_left n hG0_card

private lemma lower_bound_281 (n : ℕ) (hn2 : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (A : Fin n → Finset ℝ) (hA : Covers A ε) :
    (n : ℝ) / ε ≤ (cost A : ℝ) := by
  have hcoord : ∀ i : Fin n, (1 : ℝ) / ε ≤ ((A i).card : ℝ) := by
    intro i
    have hex_j : ∃ j : Fin n, j ≠ i := by
      have : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      exact Fintype.exists_ne_of_one_lt_card this i
    obtain ⟨j, hji⟩ := hex_j
    have hcov_Icc : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε) := by
      intro t ht
      have ht1 : 0 ≤ 1 - t ^ 2 := by
        have := ht.1; have := ht.2; nlinarith
      let xf : Fin n → ℝ := fun k =>
        if k = i then t else if k = j then Real.sqrt (1 - t ^ 2) else 0
      let x : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm xf
      have hx : ‖x‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin n, ‖x k‖ ^ 2 = 1 := by
          have h1 : ∀ k : Fin n, ‖x k‖ ^ 2 =
              (if k = i then t ^ 2 else 0) + (if k = j then 1 - t ^ 2 else 0) := by
            intro k
            change ‖xf k‖ ^ 2 = _
            dsimp [xf]
            by_cases hki : k = i
            · subst hki
              have hne : k ≠ j := hji.symm
              simp [hne, sq_abs]
            · by_cases hkj : k = j
              · subst hkj
                simp [hki, sq_abs, Real.sq_sqrt ht1]
              · simp [hki, hkj]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        rw [hsum, Real.sqrt_one]
      obtain ⟨y, hyA, hydist⟩ := hA x hx
      have hdist_i : |t - y i| < ε := by
        have hxi : x i = t := by simp [x, xf]
        have hle : |x i - y i| ≤ dist x y := by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        rw [hxi] at hle
        exact lt_of_le_of_lt hle hydist
      rw [Set.mem_iUnion₂]
      refine ⟨y i, hyA i, ?_⟩
      rw [Set.mem_Ioo]
      rw [abs_lt] at hdist_i
      constructor <;> linarith
    have hvol : MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) ≤
        MeasureTheory.volume (⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε)) :=
      MeasureTheory.measure_mono hcov_Icc
    have hvol_le : MeasureTheory.volume (⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε)) ≤
        ∑ a ∈ A i, MeasureTheory.volume (Set.Ioo (a - ε) (a + ε)) :=
      MeasureTheory.measure_biUnion_finset_le (A i) _
    have hvol_lhs : MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_Icc]; norm_num
    have hvol_rhs : ∑ a ∈ A i, MeasureTheory.volume (Set.Ioo (a - ε) (a + ε)) =
        ENNReal.ofReal (((A i).card : ℝ) * (2 * ε)) := by
      have hterm : ∀ a : ℝ, MeasureTheory.volume (Set.Ioo (a - ε) (a + ε)) = ENNReal.ofReal (2 * ε) := by
        intro a; rw [Real.volume_Ioo]; congr 1; ring
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle_enn : ENNReal.ofReal 2 ≤ ENNReal.ofReal (((A i).card : ℝ) * (2 * ε)) := by
      calc
        ENNReal.ofReal 2 = MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) := hvol_lhs.symm
        _ ≤ MeasureTheory.volume (⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε)) := hvol
        _ ≤ ∑ a ∈ A i, MeasureTheory.volume (Set.Ioo (a - ε) (a + ε)) := hvol_le
        _ = ENNReal.ofReal (((A i).card : ℝ) * (2 * ε)) := hvol_rhs
    have hle_real : (2 : ℝ) ≤ ((A i).card : ℝ) * (2 * ε) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    rw [div_le_iff₀ hε]
    linarith
  calc
    (n : ℝ) / ε = ∑ _i : Fin n, (1 : ℝ) / ε := by simp [div_eq_mul_inv]
    _ ≤ ∑ i : Fin n, ((A i).card : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = (cost A : ℝ) := by simp [cost]

private theorem w_main_281 : ∀ (n : ℕ) (_hn : 0 < n) (ε : ℝ) (_hε : 0 < ε),
    ∃ A : Fin n → Finset ℝ, Covers A ε ∧
      (∀ B : Fin n → Finset ℝ, Covers B ε → cost A ≤ cost B) ∧
      cost A ≤ n * (2 * (steps n ε + 1)) ∧
      (2 ≤ n → (n : ℝ) / ε ≤ (cost A : ℝ)) ∧
      (n = 1 → cost A = if ε ≤ 1 then 2 else 1) := by
  classical
  intro n hn ε hε
  obtain ⟨G, hGcov, hGcost⟩ := grid_covers_281 n hn ε hε
  have hex : ∃ m : ℕ, ∃ A : Fin n → Finset ℝ, Covers A ε ∧ cost A = m := ⟨cost G, G, hGcov, rfl⟩
  obtain ⟨A, hAcov, hAcost⟩ := Nat.find_spec hex
  have hAmin : ∀ B : Fin n → Finset ℝ, Covers B ε → cost A ≤ cost B := by
    intro B hB
    rw [hAcost]
    exact Nat.find_min' hex ⟨B, hB, rfl⟩
  refine ⟨A, hAcov, hAmin, (hAmin G hGcov).trans hGcost,
    fun hn2 => lower_bound_281 n hn2 ε hε A hAcov, ?_⟩
  intro hn1
  subst hn1
  have hcov_pos : ∀ B : Fin 1 → Finset ℝ, Covers B ε → 1 ≤ cost B := by
    intro B hB
    let x1 : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 1)
    have hx1 : ‖x1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x1]
    obtain ⟨y, hyB, _⟩ := hB x1 hx1
    have hne : (B 0).Nonempty := ⟨y 0, hyB 0⟩
    simpa [cost] using hne.card_pos
  split_ifs with hε1
  · have hle2 : cost A ≤ 2 := by
      let B : Fin 1 → Finset ℝ := fun _ => {-1, 1}
      have hBcov : Covers B ε := by
        intro x hx
        have hsq : (x 0) ^ 2 = 1 := by
          have := congrArg (fun t => t ^ 2) hx
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hpm : x 0 = 1 ∨ x 0 = -1 := sq_eq_one_iff.mp hsq
        refine ⟨x, ?_, by simpa using hε⟩
        intro i; fin_cases i
        rcases hpm with h | h <;> simp [B, h]
      have hBcost : cost B ≤ 2 := by
        simp only [cost, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B]
        exact Finset.card_le_two
      exact (hAmin B hBcov).trans hBcost
    have hge2 : 2 ≤ cost A := by
      by_contra hlt
      have hcard1 : (A 0).card = 1 := by
        have h1 := hcov_pos A hAcov
        simp only [cost, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 hlt
        omega
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
      let x1 : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 1)
      let xm : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => -1)
      have hx1 : ‖x1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x1]
      have hxm : ‖xm‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [xm]
      obtain ⟨y1, hy1, hd1⟩ := hAcov x1 hx1
      obtain ⟨ym, hym, hdm⟩ := hAcov xm hxm
      have hy1c : y1 0 = c := Finset.mem_singleton.mp (hc ▸ hy1 0)
      have hymc : ym 0 = c := Finset.mem_singleton.mp (hc ▸ hym 0)
      have h1 : |1 - c| < ε := by
        have := PiLp.norm_apply_le (x1 - y1) 0
        rw [← dist_eq_norm] at this
        have h0 : (x1 - y1) 0 = 1 - c := by simp [x1, hy1c]
        rw [h0, Real.norm_eq_abs] at this
        exact lt_of_le_of_lt this hd1
      have h2 : |-1 - c| < ε := by
        have := PiLp.norm_apply_le (xm - ym) 0
        rw [← dist_eq_norm] at this
        have h0 : (xm - ym) 0 = -1 - c := by simp [xm, hymc]
        rw [h0, Real.norm_eq_abs] at this
        exact lt_of_le_of_lt this hdm
      rw [abs_lt] at h1 h2
      linarith
    omega
  · push Not at hε1
    have hle1 : cost A ≤ 1 := by
      let B : Fin 1 → Finset ℝ := fun _ => {0}
      have hBcov : Covers B ε := by
        intro x hx
        refine ⟨0, ?_, ?_⟩
        · intro i; simp [B]
        · simpa [dist_zero_right, hx] using hε1
      have hBcost : cost B = 1 := by simp [cost, B]
      exact (hAmin B hBcov).trans hBcost.le
    have hge1 := hcov_pos A hAcov
    omega

end OMA.S_mo_281981

theorem OMA.solution : type_of% @OMA.S_mo_281981.main := OMA.S_mo_281981.w_main_281
