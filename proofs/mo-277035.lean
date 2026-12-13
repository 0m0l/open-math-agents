import OMAStatements.S_mo_277035
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace OMA.S_mo_277035.Proof

open Filter Topology Set MeasureTheory
open OMA.S_mo_277035

private lemma heron_symm_bc (a b c : ℝ) : heron a b c = heron a c b := by
  unfold heron; congr 2; ring

private lemma heron_symm_ab (a b c : ℝ) : heron a b c = heron b a c := by
  unfold heron; congr 2; ring

private lemma heron_homog {lam : ℝ} (_hlam : 0 ≤ lam) (a b c : ℝ) :
    heron (lam * a) (lam * b) (lam * c) = lam ^ 2 * heron a b c := by
  unfold heron
  have h1 : (lam * a + lam * b + lam * c) * (-(lam * a) + lam * b + lam * c) *
      (lam * a - lam * b + lam * c) * (lam * a + lam * b - lam * c) =
      (lam ^ 2) ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

private lemma continuous_heron : Continuous (fun p : ℝ × ℝ × ℝ => heron p.1 p.2.1 p.2.2) := by
  unfold heron
  fun_prop

-- Part 1: triangleMass n = massFormula n for 1 ≤ n
private lemma inner_triangleMass {n a b : ℝ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    (∫ c in (1 : ℝ)..n, if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
      min n (a + b) - max 1 |a - b| := by
  set lo : ℝ := max 1 |a - b|
  set hi : ℝ := min n (a + b)
  have h1n : 1 ≤ n := le_trans ha1 han
  have hlo1 : 1 ≤ lo := le_max_left _ _
  have hhin : hi ≤ n := min_le_left _ _
  have hlohi : lo ≤ hi := by
    refine max_le (le_min h1n (by linarith)) (le_min ?_ ?_)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  let ind : ℝ → ℝ := fun c => if a + b > c ∧ b + c > a ∧ c + a > b then 1 else 0
  have hind_int : ∀ u v : ℝ, IntervalIntegrable ind volume u v := by
    intro u v
    have hmeas : Measurable ind := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt measurable_id measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_const.add measurable_id)).inter
          (measurableSet_lt measurable_const (measurable_id.add measurable_const)))
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun c => ?_)
    dsimp only [ind]; split_ifs <;> norm_num
  have hsplit : ∫ c in (1 : ℝ)..n, ind c =
      (∫ c in (1 : ℝ)..lo, ind c) + (∫ c in lo..hi, ind c) + ∫ c in hi..n, ind c := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hind_int 1 lo) (hind_int lo hi),
      intervalIntegral.integral_add_adjacent_intervals (hind_int 1 hi) (hind_int hi n)]
  have hleft : ∫ c in (1 : ℝ)..lo, ind c = 0 := by
    rw [intervalIntegral.integral_of_le hlo1]
    have hae : ∀ᵐ c ∂volume.restrict (Ioc 1 lo), ind c = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
      dsimp only [ind]
      rw [if_neg]
      rintro ⟨_, h2, h3⟩
      have hlt : |a - b| < c := by rw [abs_lt]; constructor <;> linarith
      have hle : lo ≤ |a - b| := by
        rcases le_or_gt 1 |a - b| with h | h
        · exact (max_eq_right h).le
        · exfalso; have : lo = 1 := max_eq_left h.le; linarith [hc.1, hc.2]
      linarith [hc.2]
    rw [integral_congr_ae hae, integral_zero]
  have hright : ∫ c in hi..n, ind c = 0 := by
    rw [intervalIntegral.integral_of_le hhin]
    have hae : ∀ᵐ c ∂volume.restrict (Ioc hi n), ind c = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
      dsimp only [ind]
      rw [if_neg]
      rintro ⟨h1, _, _⟩
      have hle : a + b ≤ hi := by
        rcases le_or_gt n (a + b) with h | h
        · exfalso; have : hi = n := min_eq_left h; linarith [hc.1, hc.2]
        · exact (min_eq_right h.le).ge
      linarith [hc.1]
    rw [integral_congr_ae hae, integral_zero]
  have hmid : ∫ c in lo..hi, ind c = hi - lo := by
    rw [intervalIntegral.integral_of_le hlohi]
    have hIoo : ∫ c in Ioc lo hi, ind c = ∫ c in Ioo lo hi, ind c :=
      integral_Ioc_eq_integral_Ioo
    rw [hIoo]
    have hae : ∀ᵐ c ∂volume.restrict (Ioo lo hi), ind c = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
      dsimp only [ind]
      rw [if_pos]
      have h1 : c < a + b := lt_of_lt_of_le hc.2 (min_le_right _ _)
      have h2 : |a - b| < c := lt_of_le_of_lt (le_max_right _ _) hc.1
      rw [abs_lt] at h2
      exact ⟨h1, by linarith, by linarith⟩
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le hlohi]
  change ∫ c in (1 : ℝ)..n, ind c = hi - lo
  rw [hsplit, hleft, hright, hmid, zero_add, add_zero]

private lemma integral_max_zero_linear (u v c : ℝ) (_huv : u ≤ v) (hcu : u ≤ c) (hcv : c ≤ v) :
    ∫ x in u..v, max 0 (c - x) = (c - u) ^ 2 / 2 := by
  have hcont : Continuous (fun x : ℝ => max 0 (c - x)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable u c) (hcont.intervalIntegrable c v)]
  have hleft : ∫ x in u..c, max 0 (c - x) = (c - u) ^ 2 / 2 := by
    have hcongr : ∫ x in u..c, max 0 (c - x) = ∫ x in u..c, (c - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hcu] at hx
      exact max_eq_right (by linarith [hx.2])
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable u c),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hright : ∫ x in c..v, max 0 (c - x) = 0 := by
    have hcongr : ∫ x in c..v, max 0 (c - x) = ∫ _x in c..v, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hcv] at hx
      exact max_eq_left (by linarith [hx.1])
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

private lemma integral_max_zero_sub (u v c : ℝ) (hcu : u ≤ c) (hcv : c ≤ v) :
    ∫ x in u..v, max 0 (x - c) = (v - c) ^ 2 / 2 := by
  have hcont : Continuous (fun x : ℝ => max 0 (x - c)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable u c) (hcont.intervalIntegrable c v)]
  have hleft : ∫ x in u..c, max 0 (x - c) = 0 := by
    have hcongr : ∫ x in u..c, max 0 (x - c) = ∫ _x in u..c, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hcu] at hx
      exact max_eq_left (by linarith [hx.2])
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ x in c..v, max 0 (x - c) = (v - c) ^ 2 / 2 := by
    have hcongr : ∫ x in c..v, max 0 (x - c) = ∫ x in c..v, (x - c) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hcv] at hx
      exact max_eq_right (by linarith [hx.1])
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable c v) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  rw [hleft, hright, zero_add]

private lemma triangleMass_eq_massFormula {n : ℝ} (hn : 1 ≤ n) :
    triangleMass n = massFormula n := by
  unfold triangleMass massFormula
  have h1 : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n,
      if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
      ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, (min n (a + b) - max 1 |a - b|) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hn] at ha
    apply intervalIntegral.integral_congr
    intro b hb
    rw [Set.uIcc_of_le hn] at hb
    exact inner_triangleMass ha.1 ha.2 hb.1 hb.2
  rw [h1]
  have hdecomp : ∀ a b : ℝ, min n (a + b) - max 1 |a - b| =
      (n - 1) - max 0 (n - a - b) - max 0 (a - b - 1) - max 0 (b - a - 1) := by
    intro a b
    have hmin : min n (a + b) = n - max 0 (n - a - b) := by
      rcases le_total n (a + b) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    have hmax : max 1 |a - b| = 1 + max 0 (a - b - 1) + max 0 (b - a - 1) := by
      rcases le_total a b with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith : a - b - 1 ≤ 0), add_zero]
        have hba : -(a - b) = b - a := by ring
        rw [hba]
        rcases le_total 1 (b - a) with h2 | h2
        · rw [max_eq_right h2, max_eq_right (by linarith)]; ring
        · rw [max_eq_left h2, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith : b - a - 1 ≤ 0), add_zero]
        rcases le_total 1 (a - b) with h2 | h2
        · rw [max_eq_right h2, max_eq_right (by linarith)]; ring
        · rw [max_eq_left h2, max_eq_left (by linarith)]; ring
    linarith
  simp_rw [hdecomp]
  have hinner_split : ∀ a : ℝ,
      (∫ b in (1 : ℝ)..n, ((n - 1) - max 0 (n - a - b) - max 0 (a - b - 1) - max 0 (b - a - 1))) =
      (n - 1) ^ 2 - (∫ b in (1 : ℝ)..n, max 0 (n - a - b)) -
        (∫ b in (1 : ℝ)..n, max 0 (a - b - 1)) - (∫ b in (1 : ℝ)..n, max 0 (b - a - 1)) := by
    intro a
    have hc1 : Continuous (fun b : ℝ => max 0 (n - a - b)) := by fun_prop
    have hc2 : Continuous (fun b : ℝ => max 0 (a - b - 1)) := by fun_prop
    have hc3 : Continuous (fun b : ℝ => max 0 (b - a - 1)) := by fun_prop
    have hsub1 := intervalIntegral.integral_sub
      (((intervalIntegrable_const (μ := volume) (c := n - 1)).sub (hc1.intervalIntegrable 1 n)).sub
        (hc2.intervalIntegrable 1 n))
      (hc3.intervalIntegrable 1 n)
    have hsub2 := intervalIntegral.integral_sub
      ((intervalIntegrable_const (μ := volume) (c := n - 1)).sub (hc1.intervalIntegrable 1 n))
      (hc2.intervalIntegrable 1 n)
    have hsub3 := intervalIntegral.integral_sub
      (intervalIntegrable_const (μ := volume) (c := n - 1)) (hc1.intervalIntegrable 1 n)
    rw [hsub1, hsub2, hsub3, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hinner_split]
  by_cases hn2 : n ≤ 2
  · have hmax0 : max 0 (n - 2) = 0 := max_eq_left (by linarith)
    rw [hmax0]
    have hcongr : ∫ a in (1 : ℝ)..n, ((n - 1) ^ 2 - (∫ b in (1 : ℝ)..n, max 0 (n - a - b)) -
        (∫ b in (1 : ℝ)..n, max 0 (a - b - 1)) - (∫ b in (1 : ℝ)..n, max 0 (b - a - 1))) =
        ∫ _a in (1 : ℝ)..n, (n - 1) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le hn] at ha
      have hz1 : ∫ b in (1 : ℝ)..n, max 0 (n - a - b) = 0 := by
        have hc : (∫ b in (1 : ℝ)..n, max 0 (n - a - b)) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [ha.1, hb.1])
        rw [hc, intervalIntegral.integral_zero]
      have hz2 : ∫ b in (1 : ℝ)..n, max 0 (a - b - 1) = 0 := by
        have hc : (∫ b in (1 : ℝ)..n, max 0 (a - b - 1)) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [ha.2, hb.1])
        rw [hc, intervalIntegral.integral_zero]
      have hz3 : ∫ b in (1 : ℝ)..n, max 0 (b - a - 1) = 0 := by
        have hc : (∫ b in (1 : ℝ)..n, max 0 (b - a - 1)) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [ha.1, hb.2])
        rw [hc, intervalIntegral.integral_zero]
      dsimp only
      rw [hz1, hz2, hz3]
      ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · push Not at hn2
    have hmax_pos : max 0 (n - 2) = n - 2 := max_eq_right (by linarith)
    rw [hmax_pos]
    have hI1 : ∀ a ∈ Set.Icc (1 : ℝ) n,
        ∫ b in (1 : ℝ)..n, max 0 (n - a - b) = (max 0 (n - 1 - a)) ^ 2 / 2 := by
      intro a ha
      by_cases hle : a ≤ n - 1
      · rw [max_eq_right (by linarith)]
        rw [integral_max_zero_linear 1 n (n - a) hn (by linarith [ha.2]) (by linarith [ha.1])]
        ring
      · rw [max_eq_left (by linarith)]
        have hc : (∫ b in (1 : ℝ)..n, max 0 (n - a - b)) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [hb.1])
        rw [hc, intervalIntegral.integral_zero]
        norm_num
    have hI2 : ∀ a ∈ Set.Icc (1 : ℝ) n,
        ∫ b in (1 : ℝ)..n, max 0 (a - b - 1) = (max 0 (a - 2)) ^ 2 / 2 := by
      intro a ha
      have heq : (fun b : ℝ => max 0 (a - b - 1)) = fun b => max 0 ((a - 1) - b) := by
        ext b; congr 1; ring
      rw [heq]
      by_cases hle : 2 ≤ a
      · rw [max_eq_right (by linarith)]
        rw [integral_max_zero_linear 1 n (a - 1) hn (by linarith) (by linarith [ha.2])]
        ring
      · rw [max_eq_left (by linarith)]
        have hc : (∫ b in (1 : ℝ)..n, max 0 ((a - 1) - b)) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [hb.1])
        rw [hc, intervalIntegral.integral_zero]
        norm_num
    have hI3 : ∀ a ∈ Set.Icc (1 : ℝ) n,
        ∫ b in (1 : ℝ)..n, max 0 (b - a - 1) = (max 0 (n - 1 - a)) ^ 2 / 2 := by
      intro a ha
      have heq : (fun b : ℝ => max 0 (b - a - 1)) = fun b => max 0 (b - (a + 1)) := by
        ext b; congr 1; ring
      rw [heq]
      by_cases hle : a ≤ n - 1
      · rw [max_eq_right (by linarith)]
        have h := integral_max_zero_sub 1 n (a + 1) (by linarith [ha.1]) (by linarith)
        rw [h]; ring
      · rw [max_eq_left (by linarith)]
        have hc : (∫ b in (1 : ℝ)..n, max 0 (b - (a + 1))) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun b hb => by
            rw [Set.uIcc_of_le hn] at hb; exact max_eq_left (by linarith [hb.2])
        rw [hc, intervalIntegral.integral_zero]
        norm_num
    have houter : ∫ a in (1 : ℝ)..n, ((n - 1) ^ 2 - (∫ b in (1 : ℝ)..n, max 0 (n - a - b)) -
        (∫ b in (1 : ℝ)..n, max 0 (a - b - 1)) - (∫ b in (1 : ℝ)..n, max 0 (b - a - 1))) =
        ∫ a in (1 : ℝ)..n, ((n - 1) ^ 2 - (max 0 (n - 1 - a)) ^ 2 - (max 0 (a - 2)) ^ 2 / 2) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [Set.uIcc_of_le hn] at ha
      dsimp only
      rw [hI1 a ha, hI2 a ha, hI3 a ha]
      ring
    rw [houter]
    have hcA : Continuous (fun a : ℝ => (max 0 (n - 1 - a)) ^ 2) := by fun_prop
    have hcB : Continuous (fun a : ℝ => (max 0 (a - 2)) ^ 2 / 2) := by fun_prop
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (hcA.intervalIntegrable 1 n))
        (hcB.intervalIntegrable 1 n),
      intervalIntegral.integral_sub intervalIntegrable_const (hcA.intervalIntegrable 1 n),
      intervalIntegral.integral_const, smul_eq_mul]
    have hA_val : ∫ a in (1 : ℝ)..n, (max 0 (n - 1 - a)) ^ 2 = (n - 2) ^ 3 / 3 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcA.intervalIntegrable 1 (n - 1)) (hcA.intervalIntegrable (n - 1) n)]
      have hL : ∫ a in (1 : ℝ)..(n - 1), (max 0 (n - 1 - a)) ^ 2 = (n - 2) ^ 3 / 3 := by
        have hcongr : ∫ a in (1 : ℝ)..(n - 1), (max 0 (n - 1 - a)) ^ 2 =
            ∫ a in (1 : ℝ)..(n - 1), ((n - 1 - a) ^ 2) := by
          apply intervalIntegral.integral_congr
          intro a ha
          rw [Set.uIcc_of_le (by linarith)] at ha
          dsimp only
          rw [max_eq_right (by linarith [ha.2])]
        rw [hcongr, intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) (n - 1),
          integral_pow]
        ring
      have hR : ∫ a in (n - 1)..n, (max 0 (n - 1 - a)) ^ 2 = 0 := by
        have hcongr : ∫ a in (n - 1)..n, (max 0 (n - 1 - a)) ^ 2 = ∫ _a in (n - 1)..n, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro a ha
          rw [Set.uIcc_of_le (by linarith)] at ha
          dsimp only
          rw [max_eq_left (by linarith [ha.1]), zero_pow (by norm_num)]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hL, hR, add_zero]
    have hB_val : ∫ a in (1 : ℝ)..n, (max 0 (a - 2)) ^ 2 / 2 = (n - 2) ^ 3 / 6 := by
      rw [intervalIntegral.integral_div,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun a : ℝ => (max 0 (a - 2)) ^ 2).intervalIntegrable 1 2)
          ((by fun_prop : Continuous fun a : ℝ => (max 0 (a - 2)) ^ 2).intervalIntegrable 2 n)]
      have hL : ∫ a in (1 : ℝ)..2, (max 0 (a - 2)) ^ 2 = 0 := by
        have hcongr : ∫ a in (1 : ℝ)..2, (max 0 (a - 2)) ^ 2 = ∫ _a in (1 : ℝ)..2, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro a ha
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ha
          dsimp only
          rw [max_eq_left (by linarith [ha.2]), zero_pow (by norm_num)]
        rw [hcongr, intervalIntegral.integral_zero]
      have hR : ∫ a in (2 : ℝ)..n, (max 0 (a - 2)) ^ 2 = (n - 2) ^ 3 / 3 := by
        have hcongr : ∫ a in (2 : ℝ)..n, (max 0 (a - 2)) ^ 2 = ∫ a in (2 : ℝ)..n, ((a - 2) ^ 2) := by
          apply intervalIntegral.integral_congr
          intro a ha
          rw [Set.uIcc_of_le hn2.le] at ha
          dsimp only
          rw [max_eq_right (by linarith [ha.1])]
        rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) 2, integral_pow]
        ring
      rw [hL, hR, zero_add]
      ring
    rw [hA_val, hB_val]
    ring

-- Part 2: chordPrimitive z k = ∫ d in (-k)..k, √(z² - d²)
private lemma chordPrimitive_eq_integral {z k : ℝ} (hz : 0 < z) (hk0 : 0 ≤ k) (hkz : k ≤ z) :
    chordPrimitive z k = ∫ d in (-k)..k, Real.sqrt (z ^ 2 - d ^ 2) := by
  let F : ℝ → ℝ := fun d => (d * Real.sqrt (z ^ 2 - d ^ 2) + z ^ 2 * Real.arcsin (d / z)) / 2
  have hcont : ContinuousOn F (Set.Icc (-k) k) := by
    refine Continuous.continuousOn ?_
    unfold F
    fun_prop
  have hderiv : ∀ d ∈ Set.Ioo (-k) k, HasDerivAt F (Real.sqrt (z ^ 2 - d ^ 2)) d := by
    intro d hd
    have hd_abs : |d| < z := lt_of_lt_of_le (abs_lt.mpr hd) hkz
    have hrad_pos : 0 < z ^ 2 - d ^ 2 := by
      have : d ^ 2 < z ^ 2 := by
        rw [← sq_abs d]
        exact sq_lt_sq' (by linarith [abs_nonneg d]) hd_abs
      linarith
    have h1 : HasDerivAt (fun x : ℝ => z ^ 2 - x ^ 2) (-2 * d) d := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
        have := (hasDerivAt_id d).pow 2
        have hval : (2 : ℕ) * d ^ (2 - 1) * 1 = 2 * d := by norm_num
        rw [← hval]
        exact this
      have hsub := (hasDerivAt_const d (z ^ 2)).sub hsq
      have hval : (0 : ℝ) - 2 * d = -2 * d := by ring
      rw [← hval]
      exact hsub
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (z ^ 2 - x ^ 2))
        (-2 * d / (2 * Real.sqrt (z ^ 2 - d ^ 2))) d :=
      h1.sqrt hrad_pos.ne'
    have hmul : HasDerivAt (fun x : ℝ => x * Real.sqrt (z ^ 2 - x ^ 2))
        (1 * Real.sqrt (z ^ 2 - d ^ 2) + d * (-2 * d / (2 * Real.sqrt (z ^ 2 - d ^ 2)))) d :=
      (hasDerivAt_id d).mul hsqrt
    have hdiv : HasDerivAt (fun x : ℝ => x / z) (1 / z) d :=
      (hasDerivAt_id d).div_const z
    have hdz1 : d / z ≠ -1 := by
      intro h; have : d = -z := by field_simp [hz.ne'] at h; linarith
      linarith [(abs_lt.mp hd_abs).1]
    have hdz2 : d / z ≠ 1 := by
      intro h; have : d = z := by field_simp [hz.ne'] at h; linarith
      linarith [(abs_lt.mp hd_abs).2]
    have harcsin : HasDerivAt (fun x : ℝ => Real.arcsin (x / z))
        ((1 / Real.sqrt (1 - (d / z) ^ 2)) * (1 / z)) d := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arcsin hdz1 hdz2).comp d hdiv
    have hsum := (hmul.add (harcsin.const_mul (z ^ 2))).div_const 2
    have hsqrt_div : Real.sqrt (1 - (d / z) ^ 2) = Real.sqrt (z ^ 2 - d ^ 2) / z := by
      have heq : 1 - (d / z) ^ 2 = (z ^ 2 - d ^ 2) / z ^ 2 := by
        field_simp [hz.ne']
      rw [heq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hz.le]
    have hval : (1 * Real.sqrt (z ^ 2 - d ^ 2) + d * (-2 * d / (2 * Real.sqrt (z ^ 2 - d ^ 2))) +
        z ^ 2 * (1 / Real.sqrt (1 - (d / z) ^ 2) * (1 / z))) / 2 = Real.sqrt (z ^ 2 - d ^ 2) := by
      rw [hsqrt_div]
      set s := Real.sqrt (z ^ 2 - d ^ 2)
      have hsq : s ^ 2 = z ^ 2 - d ^ 2 := Real.sq_sqrt hrad_pos.le
      have hne : s ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      have hterm1 : d * (-2 * d / (2 * s)) = -(d ^ 2) / s := by
        rw [mul_div_assoc']; apply (div_eq_div_iff (mul_ne_zero two_ne_zero hne) hne).mpr; ring
      have hterm2 : z ^ 2 * (1 / (s / z) * (1 / z)) = z ^ 2 / s := by
        rw [one_div_div, mul_one_div, div_div, mul_comm s z, ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero hz.ne' hne) hne]; ring
      rw [one_mul, hterm1, hterm2]
      apply (div_eq_iff two_ne_zero).mpr
      apply (mul_right_cancel₀ hne)
      have hlhs : (s + -(d ^ 2) / s + z ^ 2 / s) * s = s ^ 2 - d ^ 2 + z ^ 2 := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring
      rw [hlhs]
      linarith [hsq]
    rw [← hval]
    exact hsum
  have hint : IntervalIntegrable (fun d => Real.sqrt (z ^ 2 - d ^ 2)) volume (-k) k :=
    (by fun_prop : Continuous fun d : ℝ => Real.sqrt (z ^ 2 - d ^ 2)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -k ≤ k) hcont hderiv hint
  rw [hftc]
  dsimp only [F, chordPrimitive]
  rw [neg_div, Real.arcsin_neg, neg_sq]
  ring

-- Part 3: ∫_1^n ∫_1^n heron a b z = face n z for 1 ≤ z ≤ n
private lemma face_eq_double_integral {n z : ℝ} (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z) = face n z := by
  have hn1 : 1 ≤ n := le_trans hz1 hzn
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let G : ℝ → ℝ → ℝ := fun a s => if a + 1 ≤ s ∧ s ≤ a + n then heron a (s - a) z else 0
  have hinner : ∀ a ∈ Set.Icc (1 : ℝ) n,
      (∫ b in (1 : ℝ)..n, heron a b z) = ∫ s in (2 : ℝ)..(2 * n), G a s := by
    intro a ha
    have hshift : (∫ b in (1 : ℝ)..n, heron a b z) = ∫ s in (a + 1)..(a + n), heron a (s - a) z := by
      have h := intervalIntegral.integral_comp_sub_right (fun b => heron a b z) a (a := a + 1) (b := a + n)
      simpa [add_sub_cancel_left] using h.symm
    rw [hshift]
    have hG_int : ∀ u v : ℝ, IntervalIntegrable (G a) volume u v := by
      intro u v
      have hcont : Continuous (fun s => heron a (s - a) z) :=
        continuous_heron.comp (continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk continuous_const))
      have hmeas : Measurable (G a) :=
        Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)) hcont.measurable measurable_const
      refine (hcont.intervalIntegrable u v).mono_fun' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      dsimp only [G]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold heron; positivity)]
      · rw [norm_zero]; unfold heron; positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int 2 (a + 1)) (hG_int (a + 1) (2 * n)),
      ← intervalIntegral.integral_add_adjacent_intervals (hG_int (a + 1) (a + n)) (hG_int (a + n) (2 * n))]
    have hL : ∫ s in (2 : ℝ)..(a + 1), G a s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [ha.1]), integral_Ioc_eq_integral_Ioo]
      have hae : ∀ᵐ s ∂volume.restrict (Ioo 2 (a + 1)), G a s = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [G]; rw [if_neg]; rintro ⟨h1, _⟩; linarith [hs.2]
      rw [integral_congr_ae hae, integral_zero]
    have hR : ∫ s in (a + n)..(2 * n), G a s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [ha.2]), integral_Ioc_eq_integral_Ioo]
      have hae : ∀ᵐ s ∂volume.restrict (Ioo (a + n) (2 * n)), G a s = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [G]; rw [if_neg]; rintro ⟨_, h2⟩; linarith [hs.1]
      rw [integral_congr_ae hae, integral_zero]
    have hM : ∫ s in (a + 1)..(a + n), G a s = ∫ s in (a + 1)..(a + n), heron a (s - a) z := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp only [G]; rw [if_pos ⟨hs.1, hs.2⟩]
    rw [hL, hR, hM, zero_add, add_zero]
  have hstep1 : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z) =
      ∫ a in (1 : ℝ)..n, ∫ s in (2 : ℝ)..(2 * n), G a s := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hn1] at ha
    exact hinner a ha
  rw [hstep1]
  -- Swap integrals over [1, n] and [2, 2n]
  have hswap : (∫ a in (1 : ℝ)..n, ∫ s in (2 : ℝ)..(2 * n), G a s) =
      ∫ s in (2 : ℝ)..(2 * n), ∫ a in (1 : ℝ)..n, G a s := by
    rw [intervalIntegral.integral_of_le hn1, intervalIntegral.integral_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : (2 : ℝ) ≤ 2 * n),
      intervalIntegral.integral_of_le hn1]
    have hint_prod : Integrable (Function.uncurry G) ((volume.restrict (Ioc 1 n)).prod (volume.restrict (Ioc 2 (2 * n)))) := by
      have hcont : Continuous (fun p : ℝ × ℝ => heron p.1 (p.2 - p.1) z) :=
        continuous_heron.comp (continuous_fst.prodMk ((continuous_snd.sub continuous_fst).prodMk continuous_const))
      have hmeas : Measurable (Function.uncurry G) :=
        Measurable.ite ((measurableSet_le (measurable_fst.add measurable_const) measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add measurable_const))) hcont.measurable measurable_const
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc (1 : ℝ) n ×ˢ Set.Icc (2 : ℝ) (2 * n)) hcont.continuousOn
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc 1 n)).prod (volume.restrict (Ioc 2 (2 * n)))) := by
        have : Fact (volume (Ioc (1 : ℝ) n) < ⊤) := ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have : Fact (volume (Ioc (2 : ℝ) (2 * n)) < ⊤) := ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        infer_instance
      refine Integrable.mono' (integrable_const (max M 0)) hmeas.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      dsimp only [Function.uncurry, G]
      split_ifs
      · exact (hM p ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap]
  -- Evaluate inner integral for each s ∈ [2, 2n]
  have hinner_s : ∀ s ∈ Set.Icc (2 : ℝ) (2 * n),
      (∫ a in (1 : ℝ)..n, G a s) =
        if s < max z 2 then 0 else
          Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8 := by
    intro s hs
    by_cases hsz : s < max z 2
    · rw [if_pos hsz]
      have hsz' : s < z := by
        rcases le_or_gt z 2 with h | h
        · rw [max_eq_right h] at hsz; linarith [hs.1]
        · rw [max_eq_left h.le] at hsz; exact hsz
      have hzero : ∫ a in (1 : ℝ)..n, G a s = ∫ _a in (1 : ℝ)..n, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro a ha
        rw [Set.uIcc_of_le hn1] at ha
        dsimp only [G]
        split_ifs with hcond
        · unfold heron
          have hrad : (a + (s - a) + z) * (-a + (s - a) + z) * (a - (s - a) + z) * (a + (s - a) - z) ≤ 0 := by
            have h1 : 0 < a + (s - a) + z := by linarith [hs.1]
            have h2 : 0 < -a + (s - a) + z := by linarith [hcond.1]
            have h3 : 0 < a - (s - a) + z := by linarith [ha.1]
            have h4 : a + (s - a) - z < 0 := by linarith
            nlinarith [mul_pos (mul_pos h1 h2) h3]
          rw [Real.sqrt_eq_zero_of_nonpos hrad, zero_div]
        · rfl
      rw [hzero, intervalIntegral.integral_zero]
    · rw [if_neg hsz]
      push Not at hsz
      have hzs : z ≤ s := le_trans (le_max_left _ _) hsz
      set lo : ℝ := max 1 (s - n)
      set hi : ℝ := min n (s - 1)
      have hlo1 : 1 ≤ lo := le_max_left _ _
      have hhin : hi ≤ n := min_le_left _ _
      have hlohi : lo ≤ hi := max_le (le_min hn1 (by linarith [hs.1])) (le_min (by linarith [hs.2]) (by linarith [hn1]))
      have hG_int : ∀ u v : ℝ, IntervalIntegrable (fun a => G a s) volume u v := by
        intro u v
        have hcont : Continuous (fun a => heron a (s - a) z) :=
          continuous_heron.comp (continuous_id.prodMk ((continuous_const.sub continuous_id).prodMk continuous_const))
        have hmeas : Measurable (fun a => G a s) :=
          Measurable.ite ((measurableSet_le (measurable_id.add measurable_const) measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))) hcont.measurable measurable_const
        refine (hcont.intervalIntegrable u v).mono_fun' hmeas.aestronglyMeasurable
          (Eventually.of_forall fun a => ?_)
        dsimp only [G]; split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold heron; positivity)]
        · rw [norm_zero]; unfold heron; positivity
      have hsplit : ∫ a in (1 : ℝ)..n, G a s =
          (∫ a in (1 : ℝ)..lo, G a s) + (∫ a in lo..hi, G a s) + ∫ a in hi..n, G a s := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hG_int 1 lo) (hG_int lo hi),
          intervalIntegral.integral_add_adjacent_intervals (hG_int 1 hi) (hG_int hi n)]
      have hL : ∫ a in (1 : ℝ)..lo, G a s = 0 := by
        rw [intervalIntegral.integral_of_le hlo1, integral_Ioc_eq_integral_Ioo]
        have hae : ∀ᵐ a ∂volume.restrict (Ioo 1 lo), G a s = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
          dsimp only [G]; rw [if_neg]; rintro ⟨_, h2⟩
          rcases le_or_gt 1 (s - n) with h | h
          · have : lo = s - n := max_eq_right h; linarith [ha.2]
          · have : lo = 1 := max_eq_left h.le; linarith [ha.1, ha.2]
        rw [integral_congr_ae hae, integral_zero]
      have hR : ∫ a in hi..n, G a s = 0 := by
        rw [intervalIntegral.integral_of_le hhin, integral_Ioc_eq_integral_Ioo]
        have hae : ∀ᵐ a ∂volume.restrict (Ioo hi n), G a s = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
          dsimp only [G]; rw [if_neg]; rintro ⟨h1, _⟩
          rcases le_or_gt n (s - 1) with h | h
          · have : hi = n := min_eq_left h; linarith [ha.1, ha.2]
          · have : hi = s - 1 := min_eq_right h.le; linarith [ha.1]
        rw [integral_congr_ae hae, integral_zero]
      have hM : ∫ a in lo..hi, G a s = ∫ a in lo..hi, heron a (s - a) z := by
        apply intervalIntegral.integral_congr
        intro a ha
        rw [Set.uIcc_of_le hlohi] at ha
        dsimp only [G]
        rw [if_pos ⟨by linarith [ha.2, min_le_right n (s - 1)], by linarith [ha.1, le_max_right 1 (s - n)]⟩]
      rw [hsplit, hL, hR, hM, zero_add, add_zero]
      -- Substitute d = 2 * a - s
      set K : ℝ := min (s - 2) (2 * n - s)
      have hK0 : 0 ≤ K := le_min (by linarith [hs.1]) (by linarith [hs.2])
      have h2lo : 2 * lo - s = -K := by
        dsimp only [lo, K]
        rcases le_total 1 (s - n) with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]; ring
        · rw [max_eq_left h, min_eq_left (by linarith)]; ring
      have h2hi : 2 * hi - s = K := by
        dsimp only [hi, K]
        rcases le_total n (s - 1) with h | h
        · rw [min_eq_left h, min_eq_right (by linarith)]
        · rw [min_eq_right h, min_eq_left (by linarith)]; ring
      have hsub_d : ∫ a in lo..hi, heron a (s - a) z =
          (1 / 2 : ℝ) * ∫ d in (-K)..K, heron ((d + s) / 2) ((s - d) / 2) z := by
        have h := intervalIntegral.integral_comp_mul_sub
          (fun d => heron ((d + s) / 2) ((s - d) / 2) z) (a := lo) (b := hi) (c := (2 : ℝ)) (by norm_num) s
        rw [h2lo, h2hi, smul_eq_mul] at h
        have hcongr : ∫ a in lo..hi, heron ((2 * a - s + s) / 2) ((s - (2 * a - s)) / 2) z =
            ∫ a in lo..hi, heron a (s - a) z := by
          apply intervalIntegral.integral_congr
          intro a _; dsimp only; rw [show (2 * a - s + s) / 2 = a by ring, show (s - (2 * a - s)) / 2 = s - a by ring]
        rw [hcongr] at h
        rw [h]; ring
      rw [hsub_d]
      -- Simplify heron ((d + s) / 2) ((s - d) / 2) z = √((s² - z²)(z² - d²)) / 4
      have hheron_d : ∀ d : ℝ, heron ((d + s) / 2) ((s - d) / 2) z =
          Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 := by
        intro d; unfold heron; congr 2; ring
      simp_rw [hheron_d]
      set k : ℝ := spanAt n z s
      have hk_eq : k = min z K := rfl
      have hk0 : 0 ≤ k := le_min hz_pos.le hK0
      have hkz : k ≤ z := min_le_left _ _
      have hkK : k ≤ K := min_le_right _ _
      have hcont_d : Continuous (fun d : ℝ => Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_d.intervalIntegrable (-K) (-k))
          (hcont_d.intervalIntegrable (-k) K),
        ← intervalIntegral.integral_add_adjacent_intervals (hcont_d.intervalIntegrable (-k) k)
          (hcont_d.intervalIntegrable k K)]
      have hs2_ge : 0 ≤ s ^ 2 - z ^ 2 := by nlinarith
      have hd_left : ∫ d in (-K)..(-k), Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 = 0 := by
        rcases le_or_gt z K with h | h
        · have hk_z : k = z := min_eq_left h
          have hcongr : ∫ d in (-K)..(-k), Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 =
              ∫ _d in (-K)..(-k), (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro d hd
            rw [Set.uIcc_of_le (by linarith)] at hd
            have hzd : z ^ 2 - d ^ 2 ≤ 0 := by nlinarith [hd.2, hk_z]
            dsimp only
            rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs2_ge hzd), zero_div]
          rw [hcongr, intervalIntegral.integral_zero]
        · have hk_K : k = K := min_eq_right h.le
          rw [hk_K, intervalIntegral.integral_same]
      have hd_right : ∫ d in k..K, Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 = 0 := by
        rcases le_or_gt z K with h | h
        · have hk_z : k = z := min_eq_left h
          have hcongr : ∫ d in k..K, Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 =
              ∫ _d in k..K, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro d hd
            rw [Set.uIcc_of_le hkK] at hd
            have hzd : z ^ 2 - d ^ 2 ≤ 0 := by nlinarith [hd.1, hk_z]
            dsimp only
            rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs2_ge hzd), zero_div]
          rw [hcongr, intervalIntegral.integral_zero]
        · have hk_K : k = K := min_eq_right h.le
          rw [hk_K, intervalIntegral.integral_same]
      rw [hd_left, hd_right, zero_add, add_zero]
      have hd_mid : ∫ d in (-k)..k, Real.sqrt ((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 =
          Real.sqrt (s ^ 2 - z ^ 2) * (∫ d in (-k)..k, Real.sqrt (z ^ 2 - d ^ 2)) / 4 := by
        rw [intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_congr
        intro d _
        exact Real.sqrt_mul hs2_ge _
      rw [hd_mid, ← chordPrimitive_eq_integral hz_pos hk0 hkz]
      ring
  have hstep2 : ∫ s in (2 : ℝ)..(2 * n), ∫ a in (1 : ℝ)..n, G a s =
      ∫ s in (2 : ℝ)..(2 * n), if s < max z 2 then 0 else
        Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact hinner_s s hs
  rw [hstep2]
  have hcont_face : Continuous (fun s => Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) := by
    unfold chordPrimitive spanAt; fun_prop
  have hint_ite : ∀ u v : ℝ, IntervalIntegrable
      (fun s => if s < max z 2 then 0 else Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8)
      volume u v := by
    intro u v
    have hmeas : Measurable (fun s => if s < max z 2 then 0 else
        Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hcont_face.measurable
    refine (hcont_face.norm.intervalIntegrable u v).mono_fun' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    dsimp only
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_ite 2 (max z 2)) (hint_ite (max z 2) (2 * n))]
  have hL : ∫ s in (2 : ℝ)..(max z 2), (if s < max z 2 then 0 else
      Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) = 0 := by
    rw [intervalIntegral.integral_of_le (le_max_right z 2), integral_Ioc_eq_integral_Ioo]
    have hae : ∀ᵐ s ∂volume.restrict (Ioo 2 (max z 2)),
        (if s < max z 2 then 0 else Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [if_pos hs.2]
    rw [integral_congr_ae hae, integral_zero]
  have hR : ∫ s in (max z 2)..(2 * n), (if s < max z 2 then 0 else
      Real.sqrt (s ^ 2 - z ^ 2) * chordPrimitive z (spanAt n z s) / 8) = face n z := by
    unfold face
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (max_le (by linarith) (by linarith))] at hs
    dsimp only
    rw [if_neg (not_lt.mpr hs.1)]
  rw [hL, hR, zero_add]

-- Part 4: Euler homogeneity identity 5 * ∫∫∫ heron = 3 * (n * face n n - face n 1)
private lemma integral_heron_swap {p₁ q₁ p₂ q₂ : ℝ} (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    (∫ a in p₁..q₁, ∫ b in p₂..q₂, F a b) = ∫ b in p₂..q₂, ∫ a in p₁..q₁, F a b := by
  have hle_swap : ∀ (a₁ b₁ a₂ b₂ : ℝ), a₁ ≤ b₁ → a₂ ≤ b₂ →
      (∫ a in a₁..b₁, ∫ b in a₂..b₂, F a b) = ∫ b in a₂..b₂, ∫ a in a₁..b₁, F a b := by
    intro a₁ b₁ a₂ b₂ h1 h2
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
    simp_rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h1]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
        have : Fact (volume (Ioc a₁ b₁) < ⊤) := ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have : Fact (volume (Ioc a₂ b₂) < ⊤) := ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        infer_instance
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) hF.continuousOn
      refine Integrable.mono' (integrable_const (max M 0)) hF.measurable.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact (hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
    exact MeasureTheory.integral_integral_swap hint
  rcases le_total p₁ q₁ with h1 | h1 <;> rcases le_total p₂ q₂ with h2 | h2
  · exact hle_swap p₁ q₁ p₂ q₂ h1 h2
  · rw [intervalIntegral.integral_symm q₂ p₂]
    simp_rw [intervalIntegral.integral_symm q₂ p₂, intervalIntegral.integral_neg]
    congr 1
    exact hle_swap p₁ q₁ q₂ p₂ h1 h2
  · rw [intervalIntegral.integral_symm q₁ p₁]
    simp_rw [intervalIntegral.integral_symm q₁ p₁, intervalIntegral.integral_neg]
    congr 1
    exact hle_swap q₁ p₁ p₂ q₂ h1 h2
  · rw [intervalIntegral.integral_symm q₁ p₁, intervalIntegral.integral_symm q₂ p₂]
    simp_rw [intervalIntegral.integral_symm q₂ p₂, intervalIntegral.integral_symm q₁ p₁,
      intervalIntegral.integral_neg, neg_neg]
    exact hle_swap q₁ p₁ q₂ p₂ h1 h2

private lemma continuous_double_heron (p q : ℝ) :
    Continuous (fun c : ℝ => ∫ a in p..q, ∫ b in p..q, heron a b c) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcomp : IsCompact (uIcc p q ×ˢ (uIcc p q ×ˢ Set.Icc (c₀ - 1) (c₀ + 1))) :=
    isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_Icc)
  have huc := hcomp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set L : ℝ := |q - p| ^ 2 + 1
  have hL : 0 < L := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / L) (div_pos hε hL)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun c hc => ?_⟩
  rw [Real.dist_eq] at hc ⊢
  have hc1 : |c - c₀| < 1 := lt_of_lt_of_le hc (min_le_left _ _)
  have hcδ : |c - c₀| < δ := lt_of_lt_of_le hc (min_le_right _ _)
  have hint_b : ∀ a c', IntervalIntegrable (fun b => heron a b c') volume p q :=
    fun a c' => (continuous_heron.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable p q
  have hint_a : ∀ c', IntervalIntegrable (fun a => ∫ b in p..q, heron a b c') volume p q := by
    intro c'
    have hcont_a : Continuous (fun a => ∫ b in p..q, heron a b c') := by
      -- Continuous on compact via parametric bound
      rw [continuous_iff_continuousAt]
      intro a₀
      rw [Metric.continuousAt_iff]
      intro η hη
      have hcomp' : IsCompact (Set.Icc (a₀ - 1) (a₀ + 1) ×ˢ (uIcc p q ×ˢ Set.Icc c' c')) :=
        isCompact_Icc.prod (isCompact_uIcc.prod isCompact_Icc)
      have huc' := hcomp'.uniformContinuousOn_of_continuous continuous_heron.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc'
      set L' : ℝ := |q - p| + 1
      have hL' : 0 < L' := by positivity
      obtain ⟨δ', hδ', hδ'_uc⟩ := huc' (η / L') (div_pos hη hL')
      refine ⟨min 1 δ', lt_min zero_lt_one hδ', fun a ha => ?_⟩
      rw [Real.dist_eq] at ha ⊢
      rw [← intervalIntegral.integral_sub (hint_b a c') (hint_b a₀ c')]
      have hbd : ‖∫ b in p..q, (heron a b c' - heron a₀ b c')‖ ≤ (η / L') * |q - p| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro b hb
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine (hδ'_uc (a, b, c') ⟨⟨by linarith [(abs_lt.mp (lt_of_lt_of_le ha (min_le_left _ _))).1],
            by linarith [(abs_lt.mp (lt_of_lt_of_le ha (min_le_left _ _))).2]⟩,
            Set.Ioc_subset_Icc_self hb, ⟨le_rfl, le_rfl⟩⟩
          (a₀, b, c') ⟨⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hb, ⟨le_rfl, le_rfl⟩⟩ ?_).le
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact lt_of_lt_of_le ha (min_le_right _ _)
      rw [Real.norm_eq_abs] at hbd
      have hmul : (η / L') * |q - p| < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL']
        nlinarith [abs_nonneg (q - p)]
      linarith
    exact hcont_a.intervalIntegrable p q
  rw [← intervalIntegral.integral_sub (hint_a c) (hint_a c₀)]
  have hbd : ‖∫ a in p..q, ((∫ b in p..q, heron a b c) - (∫ b in p..q, heron a b c₀))‖ ≤
      ((ε / L) * |q - p|) * |q - p| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro a ha
    rw [← intervalIntegral.integral_sub (hint_b a c) (hint_b a c₀)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro b hb
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ_uc (a, b, c) ⟨Set.Ioc_subset_Icc_self ha, Set.Ioc_subset_Icc_self hb,
        ⟨by linarith [(abs_lt.mp hc1).1], by linarith [(abs_lt.mp hc1).2]⟩⟩
      (a, b, c₀) ⟨Set.Ioc_subset_Icc_self ha, Set.Ioc_subset_Icc_self hb,
        ⟨by linarith, by linarith⟩⟩ ?_).le
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
      max_eq_right dist_nonneg, Real.dist_eq]
    exact hcδ
  rw [Real.norm_eq_abs] at hbd
  have hmul : (ε / L) * |q - p| * |q - p| < ε := by
    have h1 : (ε / L) * |q - p| * |q - p| = ε * |q - p| ^ 2 / L := by ring
    rw [h1, div_lt_iff₀ hL]
    nlinarith [sq_nonneg |q - p|]
  linarith

private lemma hasDerivAt_scaled_integral {n : ℝ} (_hn : 1 ≤ n)
    (G : ℝ → ℝ) (hG : Continuous G) :
    HasDerivAt (fun lam : ℝ => ∫ x in lam..(lam * n), G x) (n * G n - G 1) 1 := by
  have h1 : HasDerivAt (fun lam : ℝ => ∫ x in (0 : ℝ)..(lam * n), G x) (G (1 * n) * n) 1 := by
    have hftc := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 (1 * n))
      (hG.stronglyMeasurableAtFilter volume (𝓝 (1 * n))) hG.continuousAt
    have hlin : HasDerivAt (fun lam : ℝ => lam * n) n 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const n
    exact hftc.comp 1 hlin
  have h2 : HasDerivAt (fun lam : ℝ => ∫ x in (0 : ℝ)..lam, G x) (G 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 1)
      (hG.stronglyMeasurableAtFilter volume (𝓝 1)) hG.continuousAt
  have hsub := h1.sub h2
  have hsub' : HasDerivAt (fun lam : ℝ => ∫ x in lam..(lam * n), G x) (G (1 * n) * n - G 1) 1 :=
    hsub.congr_of_eventuallyEq (Eventually.of_forall fun lam =>
      (intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable 0 (lam * n))
        (hG.intervalIntegrable 0 lam)).symm)
  have hval : G (1 * n) * n - G 1 = n * G n - G 1 := by rw [one_mul, mul_comm]
  rw [hval] at hsub'
  exact hsub'

private lemma continuous_param_int {α : Type*} [MetricSpace α] [ProperSpace α]
    (p q : ℝ) (F : α → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a : α => ∫ b in p..q, F a b) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcomp : IsCompact (Metric.closedBall a₀ 1 ×ˢ uIcc p q) :=
    (isCompact_closedBall a₀ 1).prod isCompact_uIcc
  have huc := hcomp.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set L : ℝ := |q - p| + 1
  have hL : 0 < L := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / L) (div_pos hε hL)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun a ha => ?_⟩
  rw [Real.dist_eq]
  have hint : ∀ a', IntervalIntegrable (F a') volume p q :=
    fun a' => (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable p q
  rw [← intervalIntegral.integral_sub (hint a) (hint a₀)]
  have hbd : ‖∫ b in p..q, (F a b - F a₀ b)‖ ≤ (ε / L) * |q - p| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro b hb
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ_uc (a, b) ⟨Metric.mem_closedBall.mpr (lt_of_lt_of_le ha (min_le_left _ _)).le,
        Set.Ioc_subset_Icc_self hb⟩
      (a₀, b) ⟨Metric.mem_closedBall_self zero_le_one, Set.Ioc_subset_Icc_self hb⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le ha (min_le_right _ _)
  rw [Real.norm_eq_abs] at hbd
  have hmul : (ε / L) * |q - p| < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    nlinarith [abs_nonneg (q - p)]
  linarith

private noncomputable def heronJ (n u v w : ℝ) : ℝ :=
  ∫ a in u..(u * n), ∫ b in v..(v * n), ∫ c in w..(w * n), heron a b c

private lemma heron_piece_half2 {n ε M M' u0 v0 : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hM' : 0 < M')
    (hM_ge : max M 0 ≤ M')
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) (2 * n) ×ˢ (Set.Icc (0 : ℝ) (2 * n) ×ˢ Set.Icc (0 : ℝ) (2 * n)),
      ‖heron x.1 x.2.1 x.2.2‖ ≤ M)
    (hu_pos : 0 < u0) (hu_le2 : u0 ≤ 2) (hv_pos : 0 < v0) (hv_le2 : v0 ≤ 2)
    (hu_eps : |u0 - 1| < ε / (8 * (n + 1) ^ 2 * M' * (2 * n)))
    (hv_eps : |v0 - 1| < ε / (8 * (n + 1) ^ 2 * M' * (2 * n))) :
    |(∫ a in u0..(u0 * n), ∫ b in v0..(v0 * n), (n * heron a b n - heron a b 1)) -
      (n * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b n) -
       (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b 1))| < ε / 2 := by
  let F : ℝ → ℝ := fun z => ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z
  let midVal : ℝ := ∫ a in u0..(u0 * n), ∫ b in v0..(v0 * n), (n * heron a b n - heron a b 1)
  have hu_le_un : u0 ≤ u0 * n := le_mul_of_one_le_right hu_pos.le hn
  have hun_le : u0 * n ≤ 2 * n := mul_le_mul_of_nonneg_right hu_le2 (by linarith)
  have hvn_le : v0 * n ≤ 2 * n := mul_le_mul_of_nonneg_right hv_le2 (by linarith)
  have hvn_nn : 0 ≤ v0 * n := mul_nonneg hv_pos.le (by linarith)
  have hun_nn : 0 ≤ u0 * n := mul_nonneg hu_pos.le (by linarith)
  change |midVal - (n * F n - F 1)| < ε / 2
  let H : ℝ → ℝ → ℝ := fun a b => n * heron a b n - heron a b 1
  have hH_cont : Continuous (Function.uncurry H) :=
    (continuous_const.mul (continuous_heron.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).sub
      (continuous_heron.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hH_bd : ∀ a ∈ Set.Icc (0 : ℝ) (2 * n), ∀ b ∈ Set.Icc (0 : ℝ) (2 * n), |H a b| ≤ (n + 1) * M' := by
    intro a ha b hb
    dsimp only [H]
    have h1 : |heron a b n| ≤ M' := by
      have := hM (a, b, n) ⟨ha, hb, ⟨by linarith, by linarith⟩⟩
      rw [Real.norm_eq_abs] at this; linarith [le_max_left M 0, hM_ge]
    have h2 : |heron a b 1| ≤ M' := by
      have := hM (a, b, 1) ⟨ha, hb, ⟨by linarith, by linarith⟩⟩
      rw [Real.norm_eq_abs] at this; linarith [le_max_left M 0, hM_ge]
    calc |n * heron a b n - heron a b 1|
        ≤ |n * heron a b n| + |heron a b 1| := abs_sub _ _
      _ = n * |heron a b n| + |heron a b 1| := by rw [abs_mul, abs_of_pos (by linarith : 0 < n)]
      _ ≤ n * M' + M' := by
        have : n * |heron a b n| ≤ n * M' := mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
      _ = (n + 1) * M' := by ring
  have hF_eq : n * F n - F 1 = ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, H a b := by
    dsimp only [F, H]
    have hint_b : ∀ a z, IntervalIntegrable (fun b => heron a b z) volume 1 n :=
      fun a z => (continuous_heron.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have hint_a : ∀ z, IntervalIntegrable (fun a => ∫ b in (1 : ℝ)..n, heron a b z) volume 1 n :=
      fun z => (continuous_param_int 1 n (fun a b => heron a b z)
        (continuous_heron.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hint_a n).const_mul n) (hint_a 1)]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hint_b a n).const_mul n) (hint_b a 1)]
  rw [hF_eq]
  dsimp only [midVal]
  have hHb : ∀ a p q, IntervalIntegrable (H a) volume p q :=
    fun a p q => (hH_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hHa : ∀ p q r s, IntervalIntegrable (fun a => ∫ b in r..s, H a b) volume p q :=
    fun p q r s => (continuous_param_int r s H hH_cont).intervalIntegrable p q
  -- Split into changing b-limits then changing a-limits
  have htri : (∫ a in (u0)..(u0 * n), ∫ b in (v0)..(v0 * n), H a b) -
      (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, H a b) =
      ((∫ a in (u0)..(u0 * n), ∫ b in (v0)..(v0 * n), H a b) -
       (∫ a in (u0)..(u0 * n), ∫ b in (1 : ℝ)..n, H a b)) +
      ((∫ a in (u0)..(u0 * n), ∫ b in (1 : ℝ)..n, H a b) -
       (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, H a b)) := by ring
  rw [htri]
  have htermB : |(∫ a in (u0)..(u0 * n), ∫ b in (v0)..(v0 * n), H a b) -
      (∫ a in (u0)..(u0 * n), ∫ b in (1 : ℝ)..n, H a b)| ≤
      (2 * n) * ((n + 1) ^ 2 * M' * |v0 - 1|) := by
    rw [← intervalIntegral.integral_sub (hHa _ _ _ _) (hHa _ _ _ _), ← Real.norm_eq_abs]
    have hbd_a : ‖∫ a in (u0)..(u0 * n),
        ((∫ b in (v0)..(v0 * n), H a b) - (∫ b in (1 : ℝ)..n, H a b))‖ ≤
        ((n + 1) ^ 2 * M' * |v0 - 1|) * |u0 * n - u0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const; intro a ha
      have ha_box : a ∈ Set.Icc (0 : ℝ) (2 * n) := by
        rw [Set.uIoc_of_le hu_le_un] at ha; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hsub : (∫ b in (v0)..(v0 * n), H a b) - (∫ b in (1 : ℝ)..n, H a b) =
          (∫ b in n..(v0 * n), H a b) - (∫ b in (1 : ℝ)..(v0), H a b) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hHb a 1 (v0)) (hHb a (v0) (v0 * n))
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hHb a 1 n) (hHb a n (v0 * n))
        linarith
      rw [hsub, Real.norm_eq_abs]
      have h1 : |∫ b in n..(v0 * n), H a b| ≤ (n + 1) * M' * |v0 * n - n| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le_const; intro b hb
        rw [Real.norm_eq_abs]
        have hb' := Set.Ioc_subset_Icc_self hb
        have hb_box : b ∈ Set.Icc (0 : ℝ) (2 * n) :=
          ⟨le_trans (le_min (by linarith) hvn_nn) hb'.1, le_trans hb'.2 (max_le (by linarith) hvn_le)⟩
        exact hH_bd a ha_box b hb_box
      have h2 : |∫ b in (1 : ℝ)..(v0), H a b| ≤ (n + 1) * M' * |v0 - 1| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le_const; intro b hb
        rw [Real.norm_eq_abs]
        have hb' := Set.Ioc_subset_Icc_self hb
        have hb_box : b ∈ Set.Icc (0 : ℝ) (2 * n) :=
          ⟨le_trans (le_min zero_le_one hv_pos.le) hb'.1, le_trans hb'.2 (max_le (by linarith) (by linarith))⟩
        exact hH_bd a ha_box b hb_box
      have hvn : |v0 * n - n| = n * |v0 - 1| := by
        rw [show v0 * n - n = n * (v0 - 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < n)]
      rw [hvn] at h1
      exact (abs_sub _ _).trans (by
        have hadd : (n + 1) * M' * (n * |v0 - 1|) + (n + 1) * M' * |v0 - 1| = (n + 1) ^ 2 * M' * |v0 - 1| := by ring
        linarith)
    have hu_len : |u0 * n - u0| ≤ 2 * n := by rw [abs_of_nonneg (by linarith)]; linarith
    calc ‖∫ a in (u0)..(u0 * n), ((∫ b in (v0)..(v0 * n), H a b) - (∫ b in (1 : ℝ)..n, H a b))‖
        ≤ ((n + 1) ^ 2 * M' * |v0 - 1|) * |u0 * n - u0| := hbd_a
      _ ≤ ((n + 1) ^ 2 * M' * |v0 - 1|) * (2 * n) :=
        mul_le_mul_of_nonneg_left hu_len (by positivity)
      _ = (2 * n) * ((n + 1) ^ 2 * M' * |v0 - 1|) := by ring
  have htermA : |(∫ a in (u0)..(u0 * n), ∫ b in (1 : ℝ)..n, H a b) -
      (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, H a b)| ≤
      (2 * n) * ((n + 1) ^ 2 * M' * |u0 - 1|) := by
    have hsub : (∫ a in (u0)..(u0 * n), ∫ b in (1 : ℝ)..n, H a b) -
        (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, H a b) =
        (∫ a in n..(u0 * n), ∫ b in (1 : ℝ)..n, H a b) -
        (∫ a in (1 : ℝ)..(u0), ∫ b in (1 : ℝ)..n, H a b) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hHa 1 (u0) 1 n) (hHa (u0) (u0 * n) 1 n)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hHa 1 n 1 n) (hHa n (u0 * n) 1 n)
      linarith
    rw [hsub]
    have hinner_bd : ∀ a ∈ Set.Icc (0 : ℝ) (2 * n), |∫ b in (1 : ℝ)..n, H a b| ≤ (2 * n) * ((n + 1) * M') := by
      intro a ha
      rw [← Real.norm_eq_abs]
      have hbd : ‖∫ b in (1 : ℝ)..n, H a b‖ ≤ ((n + 1) * M') * |n - 1| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const; intro b hb
        rw [Set.uIoc_of_le hn] at hb; rw [Real.norm_eq_abs]
        exact hH_bd a ha b ⟨by linarith [hb.1], by linarith [hb.2]⟩
      calc ‖∫ b in (1 : ℝ)..n, H a b‖ ≤ ((n + 1) * M') * |n - 1| := hbd
        _ ≤ ((n + 1) * M') * (2 * n) := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity)
        _ = (2 * n) * ((n + 1) * M') := by ring
    have h1 : |∫ a in n..(u0 * n), ∫ b in (1 : ℝ)..n, H a b| ≤
        (2 * n) * ((n + 1) * M') * (n * |u0 - 1|) := by
      rw [← Real.norm_eq_abs]
      have hbd : ‖∫ a in n..(u0 * n), ∫ b in (1 : ℝ)..n, H a b‖ ≤
          ((2 * n) * ((n + 1) * M')) * |u0 * n - n| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const; intro a ha
        have ha' := Set.Ioc_subset_Icc_self ha
        have ha_box : a ∈ Set.Icc (0 : ℝ) (2 * n) :=
          ⟨le_trans (le_min (by linarith) hun_nn) ha'.1, le_trans ha'.2 (max_le (by linarith) hun_le)⟩
        rw [Real.norm_eq_abs]; exact hinner_bd a ha_box
      rw [show u0 * n - n = n * (u0 - 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < n)] at hbd
      exact hbd
    have h2 : |∫ a in (1 : ℝ)..(u0), ∫ b in (1 : ℝ)..n, H a b| ≤
        (2 * n) * ((n + 1) * M') * |u0 - 1| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const; intro a ha
      have ha' := Set.Ioc_subset_Icc_self ha
      have ha_box : a ∈ Set.Icc (0 : ℝ) (2 * n) :=
        ⟨le_trans (le_min zero_le_one hu_pos.le) ha'.1, le_trans ha'.2 (max_le (by linarith) (by linarith))⟩
      rw [Real.norm_eq_abs]; exact hinner_bd a ha_box
    exact (abs_sub _ _).trans (by
      have hadd : (2 * n) * ((n + 1) * M') * (n * |u0 - 1|) + (2 * n) * ((n + 1) * M') * |u0 - 1| =
          (2 * n) * ((n + 1) ^ 2 * M' * |u0 - 1|) := by ring
      linarith)
  have hA_lt : (2 * n) * ((n + 1) ^ 2 * M' * |u0 - 1|) < ε / 4 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n + 1) ^ 2 * M' * (2 * n))).mp hu_eps
    linarith
  have hB_lt : (2 * n) * ((n + 1) ^ 2 * M' * |v0 - 1|) < ε / 4 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n + 1) ^ 2 * M' * (2 * n))).mp hv_eps
    linarith
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma heron_piece_gen {n : ℝ} (hn : 1 ≤ n) (u v : ℝ → ℝ)
    (hu : Tendsto u (𝓝[≠] 1) (𝓝 1)) (hv : Tendsto v (𝓝[≠] 1) (𝓝 1)) :
    Tendsto (fun lam : ℝ => (heronJ n (u lam) (v lam) lam - heronJ n (u lam) (v lam) 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (n * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b n) -
        (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b 1))) := by
  let J : ℝ → ℝ → ℝ → ℝ := heronJ n
  let F : ℝ → ℝ := fun z => ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z
  change Tendsto (fun lam : ℝ => (J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1))
    (𝓝[≠] 1) (𝓝 (n * F n - F 1))
  -- where G(u, v, z) = ∫ a in u..(u*n), ∫ b in v..(v*n), heron a b z → F z!
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * n) ×ˢ (Set.Icc (0 : ℝ) (2 * n) ×ˢ Set.Icc (0 : ℝ) (2 * n))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc := hcomp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set K : ℝ := (2 * n) ^ 2 * (n + 1) + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := huc (ε / (2 * K)) (div_pos hε (by positivity))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn continuous_heron.continuousOn
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  have hδ₂_pos : 0 < min (1 / 2) (min (δ₁ / (2 * n)) (ε / (8 * (n + 1) ^ 2 * M' * (2 * n)))) := by
    positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℝ) hδ₂_pos),
    hu.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ₂_pos),
    hv.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ₂_pos),
    self_mem_nhdsWithin] with lam hlam_b hu_b hv_b hlam_ne
  simp only [Metric.mem_ball, Real.dist_eq] at hlam_b hu_b hv_b
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hlam_ne
  have hlam_sub_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_ne
  have hlam_half : |lam - 1| < 1 / 2 := lt_of_lt_of_le hlam_b (min_le_left _ _)
  have hu_half : |u lam - 1| < 1 / 2 := lt_of_lt_of_le hu_b (min_le_left _ _)
  have hv_half : |v lam - 1| < 1 / 2 := lt_of_lt_of_le hv_b (min_le_left _ _)
  have hlam_δ : |lam - 1| < δ₁ / (2 * n) := lt_of_lt_of_le hlam_b ((min_le_right _ _).trans (min_le_left _ _))
  have hu_eps : |u lam - 1| < ε / (8 * (n + 1) ^ 2 * M' * (2 * n)) :=
    lt_of_lt_of_le hu_b ((min_le_right _ _).trans (min_le_right _ _))
  have hv_eps : |v lam - 1| < ε / (8 * (n + 1) ^ 2 * M' * (2 * n)) :=
    lt_of_lt_of_le hv_b ((min_le_right _ _).trans (min_le_right _ _))
  have hu_pos : 0 < u lam := by linarith [(abs_lt.mp hu_half).1]
  have hu_le2 : u lam ≤ 2 := by linarith [(abs_lt.mp hu_half).2]
  have hv_pos : 0 < v lam := by linarith [(abs_lt.mp hv_half).1]
  have hv_le2 : v lam ≤ 2 := by linarith [(abs_lt.mp hv_half).2]
  have hlam_pos : 0 < lam := by linarith [(abs_lt.mp hlam_half).1]
  have hlam_le2 : lam ≤ 2 := by linarith [(abs_lt.mp hlam_half).2]
  -- Rewrite (J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1)
  have hJdiff : (J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1) =
      ∫ a in (u lam)..(u lam * n), ∫ b in (v lam)..(v lam * n),
        ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1) := by
    dsimp only [J, heronJ]
    rw [one_mul]
    have hint_c : ∀ a b p q, IntervalIntegrable (fun c => heron a b c) volume p q :=
      fun a b p q => (continuous_heron.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hint_b : ∀ a p q, IntervalIntegrable (fun b => ∫ c in p..q, heron a b c) volume (v lam) (v lam * n) := by
      intro a p q
      have hcont : Continuous (fun b => ∫ c in p..q, heron a b c) := by
        rw [continuous_iff_continuousAt]
        intro b₀
        rw [Metric.continuousAt_iff]
        intro η hη
        have hcp : IsCompact (Set.Icc a a ×ˢ (Set.Icc (b₀ - 1) (b₀ + 1) ×ˢ uIcc p q)) :=
          isCompact_Icc.prod (isCompact_Icc.prod isCompact_uIcc)
        have huc' := hcp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc'
        set L' : ℝ := |q - p| + 1
        obtain ⟨δ', hδ', hδ'_uc⟩ := huc' (η / L') (div_pos hη (by positivity))
        refine ⟨min 1 δ', lt_min zero_lt_one hδ', fun b hb => ?_⟩
        rw [Real.dist_eq] at hb ⊢
        rw [← intervalIntegral.integral_sub (hint_c a b p q) (hint_c a b₀ p q)]
        have hbd : ‖∫ c in p..q, (heron a b c - heron a b₀ c)‖ ≤ (η / L') * |q - p| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro c hc
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδ'_uc (a, b, c) ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith [(abs_lt.mp (lt_of_lt_of_le hb (min_le_left _ _))).1],
              by linarith [(abs_lt.mp (lt_of_lt_of_le hb (min_le_left _ _))).2]⟩, Set.Ioc_subset_Icc_self hc⟩
            (a, b₀, c) ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hc⟩ ?_).le
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_left dist_nonneg,
            max_eq_right dist_nonneg, Real.dist_eq]
          exact lt_of_lt_of_le hb (min_le_right _ _)
        rw [Real.norm_eq_abs] at hbd
        have : (η / L') * |q - p| < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < L')]
          nlinarith [abs_nonneg (q - p)]
        linarith
      exact hcont.intervalIntegrable _ _
    have hint_a : ∀ p q, IntervalIntegrable
        (fun a => ∫ b in (v lam)..(v lam * n), ∫ c in p..q, heron a b c) volume (u lam) (u lam * n) := by
      intro p q
      have hcont : Continuous (fun a => ∫ b in (v lam)..(v lam * n), ∫ c in p..q, heron a b c) := by
        rw [continuous_iff_continuousAt]
        intro a₀
        rw [Metric.continuousAt_iff]
        intro η hη
        have hcp : IsCompact (Set.Icc (a₀ - 1) (a₀ + 1) ×ˢ (uIcc (v lam) (v lam * n) ×ˢ uIcc p q)) :=
          isCompact_Icc.prod (isCompact_uIcc.prod isCompact_uIcc)
        have huc' := hcp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc'
        set L' : ℝ := |v lam * n - v lam| * |q - p| + 1
        obtain ⟨δ', hδ', hδ'_uc⟩ := huc' (η / L') (div_pos hη (by positivity))
        refine ⟨min 1 δ', lt_min zero_lt_one hδ', fun a ha => ?_⟩
        rw [Real.dist_eq] at ha ⊢
        rw [← intervalIntegral.integral_sub (hint_b a p q) (hint_b a₀ p q)]
        have hbd : ‖∫ b in (v lam)..(v lam * n), ((∫ c in p..q, heron a b c) - (∫ c in p..q, heron a₀ b c))‖ ≤
            ((η / L') * |q - p|) * |v lam * n - v lam| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro b hb
          rw [← intervalIntegral.integral_sub (hint_c a b p q) (hint_c a₀ b p q)]
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro c hc
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδ'_uc (a, b, c) ⟨⟨by linarith [(abs_lt.mp (lt_of_lt_of_le ha (min_le_left _ _))).1],
              by linarith [(abs_lt.mp (lt_of_lt_of_le ha (min_le_left _ _))).2]⟩,
              Set.Ioc_subset_Icc_self hb, Set.Ioc_subset_Icc_self hc⟩
            (a₀, b, c) ⟨⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hb, Set.Ioc_subset_Icc_self hc⟩ ?_).le
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact lt_of_lt_of_le ha (min_le_right _ _)
        rw [Real.norm_eq_abs] at hbd
        have : (η / L') * |q - p| * |v lam * n - v lam| < η := by
          have h1 : (η / L') * |q - p| * |v lam * n - v lam| = η * (|v lam * n - v lam| * |q - p|) / L' := by ring
          rw [h1, div_lt_iff₀ (by positivity : 0 < L')]
          nlinarith [mul_nonneg (abs_nonneg (v lam * n - v lam)) (abs_nonneg (q - p))]
        linarith
      exact hcont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint_a lam (lam * n)) (hint_a 1 n),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [← intervalIntegral.integral_sub (hint_b a lam (lam * n)) (hint_b a 1 n),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun b _ => ?_
    congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_c a b 1 lam) (hint_c a b lam (lam * n))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_c a b 1 n) (hint_c a b n (lam * n))
    linarith
  -- Now bound distance to (n * F n - F 1) in two halves:
  -- Half 1: replace ((∫_n^{lam*n} - ∫_1^lam)/(lam - 1)) by (n * heron a b n - heron a b 1)
  let midVal : ℝ := ∫ a in (u lam)..(u lam * n), ∫ b in (v lam)..(v lam * n),
    (n * heron a b n - heron a b 1)
  have hu_le_un : u lam ≤ u lam * n := le_mul_of_one_le_right hu_pos.le hn
  have hv_le_vn : v lam ≤ v lam * n := le_mul_of_one_le_right hv_pos.le hn
  have hun_le : u lam * n ≤ 2 * n := mul_le_mul_of_nonneg_right hu_le2 (by linarith)
  have hvn_le : v lam * n ≤ 2 * n := mul_le_mul_of_nonneg_right hv_le2 (by linarith)
  have hlamn_le : lam * n ≤ 2 * n := mul_le_mul_of_nonneg_right hlam_le2 (by linarith)
  have hlamn_nn : 0 ≤ lam * n := mul_nonneg hlam_pos.le (by linarith)
  have hvn_nn : 0 ≤ v lam * n := mul_nonneg hv_pos.le (by linarith)
  have hun_nn : 0 ≤ u lam * n := mul_nonneg hu_pos.le (by linarith)
  have hhalf1 : |((J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1)) - midVal| ≤ ε / 2 := by
    rw [hJdiff]
    dsimp only [midVal]
    have hpt : ∀ a ∈ uIcc (u lam) (u lam * n), ∀ b ∈ uIcc (v lam) (v lam * n),
        |((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1) -
          (n * heron a b n - heron a b 1)| ≤ (n + 1) * (ε / (2 * K)) := by
      intro a ha b hb
      have ha_box : a ∈ Set.Icc (0 : ℝ) (2 * n) := by
        rw [Set.uIcc_of_le hu_le_un] at ha
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hb_box : b ∈ Set.Icc (0 : ℝ) (2 * n) := by
        rw [Set.uIcc_of_le hv_le_vn] at hb
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hint_c : ∀ p q, IntervalIntegrable (fun c => heron a b c) volume p q :=
        fun p q => (continuous_heron.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h1 : |(∫ c in n..(lam * n), heron a b c) / (lam - 1) - n * heron a b n| ≤ n * (ε / (2 * K)) := by
        have hconst : n * heron a b n = (∫ _c in n..(lam * n), heron a b n) / (lam - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : lam * n - n = (lam - 1) * n := by ring
          rw [this]
          field_simp [hlam_sub_ne]
        rw [hconst, ← sub_div, ← intervalIntegral.integral_sub (hint_c n (lam * n)) intervalIntegrable_const,
          abs_div]
        have hbd : ‖∫ c in n..(lam * n), (heron a b c - heron a b n)‖ ≤
            (ε / (2 * K)) * |lam * n - n| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro c hc
          have hc' : c ∈ uIcc n (lam * n) := Set.Ioc_subset_Icc_self hc
          have hc_dist : |c - n| < δ₁ := by
            have h1' : |c - n| ≤ |lam * n - n| := by
              rw [Set.mem_uIcc] at hc'
              rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
                (try linarith [le_abs_self (lam * n - n), neg_le_abs (lam * n - n)])
            have h2' : |lam * n - n| = |lam - 1| * n := by
              rw [show lam * n - n = (lam - 1) * n by ring, abs_mul, abs_of_pos (by linarith : 0 < n)]
            have h3' : |lam - 1| * n < δ₁ / 2 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hlam_δ
              linarith
            linarith
          have hc_box : c ∈ Set.Icc (0 : ℝ) (2 * n) := by
            rw [Set.mem_uIcc] at hc'
            rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδ₁_uc (a, b, c) ⟨ha_box, hb_box, hc_box⟩ (a, b, n) ⟨ha_box, hb_box, ⟨by linarith, by linarith⟩⟩ ?_).le
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
            max_eq_right dist_nonneg, Real.dist_eq]
          exact hc_dist
        rw [Real.norm_eq_abs, show lam * n - n = (lam - 1) * n by ring, abs_mul,
          abs_of_pos (by linarith : 0 < n)] at hbd
        rw [div_le_iff₀ (abs_pos.mpr hlam_sub_ne)]
        linarith
      have h2 : |(∫ c in (1 : ℝ)..lam, heron a b c) / (lam - 1) - heron a b 1| ≤ ε / (2 * K) := by
        have hconst : heron a b 1 = (∫ _c in (1 : ℝ)..lam, heron a b 1) / (lam - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp [hlam_sub_ne]
        rw [hconst, ← sub_div, ← intervalIntegral.integral_sub (hint_c 1 lam) intervalIntegrable_const,
          abs_div]
        have hbd : ‖∫ c in (1 : ℝ)..lam, (heron a b c - heron a b 1)‖ ≤
            (ε / (2 * K)) * |lam - 1| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro c hc
          have hc' : c ∈ uIcc 1 lam := Set.Ioc_subset_Icc_self hc
          have hc_dist : |c - 1| < δ₁ := by
            have h1' : |c - 1| ≤ |lam - 1| := by
              rw [Set.mem_uIcc] at hc'
              rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
                (try linarith [le_abs_self (lam - 1), neg_le_abs (lam - 1)])
            have h2' : |lam - 1| < δ₁ := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hlam_δ
              have h2n : 1 ≤ 2 * n := by linarith
              calc |lam - 1| ≤ |lam - 1| * (2 * n) := le_mul_of_one_le_right (abs_nonneg _) h2n
                _ < δ₁ := this
            linarith
          have hc_box : c ∈ Set.Icc (0 : ℝ) (2 * n) := by
            rw [Set.mem_uIcc] at hc'
            rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδ₁_uc (a, b, c) ⟨ha_box, hb_box, hc_box⟩ (a, b, 1) ⟨ha_box, hb_box, ⟨by linarith, by linarith⟩⟩ ?_).le
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
            max_eq_right dist_nonneg, Real.dist_eq]
          exact hc_dist
        rw [Real.norm_eq_abs] at hbd
        rw [div_le_iff₀ (abs_pos.mpr hlam_sub_ne)]
        linarith
      have htri : ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1) -
          (n * heron a b n - heron a b 1) =
          ((∫ c in n..(lam * n), heron a b c) / (lam - 1) - n * heron a b n) -
          ((∫ c in (1 : ℝ)..lam, heron a b c) / (lam - 1) - heron a b 1) := by ring
      rw [htri]
      exact (abs_sub _ _).trans (by linarith)
    -- Integrate the pointwise bound over a and b
    have hcont_m : Continuous (fun p : ℝ × ℝ => n * heron p.1 p.2 n - heron p.1 p.2 1) :=
      (continuous_const.mul (continuous_heron.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).sub
        (continuous_heron.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    have hint_m_b : ∀ a, IntervalIntegrable (fun b => n * heron a b n - heron a b 1) volume (v lam) (v lam * n) :=
      fun a => (hcont_m.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_m_a : IntervalIntegrable (fun a => ∫ b in (v lam)..(v lam * n), (n * heron a b n - heron a b 1))
        volume (u lam) (u lam * n) :=
      (continuous_param_int (v lam) (v lam * n) (fun a b => n * heron a b n - heron a b 1) hcont_m).intervalIntegrable _ _
    have hcont_q2 : Continuous (Function.uncurry fun a b : ℝ =>
        ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1)) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => ∫ c in n..(lam * n), heron p.1 p.2 c) :=
        continuous_param_int n (lam * n) (fun (p : ℝ × ℝ) c => heron p.1 p.2 c)
          (continuous_heron.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hc2 : Continuous (fun p : ℝ × ℝ => ∫ c in (1 : ℝ)..lam, heron p.1 p.2 c) :=
        continuous_param_int 1 lam (fun (p : ℝ × ℝ) c => heron p.1 p.2 c)
          (continuous_heron.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      exact (hc1.sub hc2).div_const _
    have hint_q_b : ∀ a, IntervalIntegrable
        (fun b => ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1))
        volume (v lam) (v lam * n) :=
      fun a => (hcont_q2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_q_a : IntervalIntegrable
        (fun a => ∫ b in (v lam)..(v lam * n),
          ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1))
        volume (u lam) (u lam * n) :=
      (continuous_param_int (v lam) (v lam * n)
        (fun a b => ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1))
        hcont_q2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint_q_a hint_m_a, ← Real.norm_eq_abs]
    have hbd : ‖∫ a in (u lam)..(u lam * n),
        ((∫ b in (v lam)..(v lam * n),
          ((∫ c in n..(lam * n), heron a b c) - (∫ c in (1 : ℝ)..lam, heron a b c)) / (lam - 1)) -
         (∫ b in (v lam)..(v lam * n), (n * heron a b n - heron a b 1)))‖ ≤
        (((n + 1) * (ε / (2 * K))) * |v lam * n - v lam|) * |u lam * n - u lam| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro a ha
      rw [← intervalIntegral.integral_sub (hint_q_b a) (hint_m_b a)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro b hb
      rw [Real.norm_eq_abs]
      exact hpt a (Set.Ioc_subset_Icc_self ha) b (Set.Ioc_subset_Icc_self hb)
    have hu_len : |u lam * n - u lam| ≤ 2 * n := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hv_len : |v lam * n - v lam| ≤ 2 * n := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hprod_le : |v lam * n - v lam| * |u lam * n - u lam| ≤ (2 * n) ^ 2 := by
      calc |v lam * n - v lam| * |u lam * n - u lam|
          ≤ (2 * n) * (2 * n) := mul_le_mul hv_len hu_len (abs_nonneg _) (by linarith)
        _ = (2 * n) ^ 2 := by ring
    have hK_le : ((n + 1) * (ε / (2 * K))) * |v lam * n - v lam| * |u lam * n - u lam| ≤ ε / 2 := by
      have h1 : ((n + 1) * (ε / (2 * K))) * |v lam * n - v lam| * |u lam * n - u lam| =
          (ε / 2) * ((|v lam * n - v lam| * |u lam * n - u lam|) * (n + 1) / K) := by ring
      rw [h1]
      have h2 : (|v lam * n - v lam| * |u lam * n - u lam|) * (n + 1) / K ≤ 1 := by
        rw [div_le_one hK]
        have hm : (|v lam * n - v lam| * |u lam * n - u lam|) * (n + 1) ≤ (2 * n) ^ 2 * (n + 1) :=
          mul_le_mul_of_nonneg_right hprod_le (by linarith)
        dsimp only [K]; linarith
      calc (ε / 2) * ((|v lam * n - v lam| * |u lam * n - u lam|) * (n + 1) / K)
          ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ε / 2 := mul_one _
    linarith
  have hhalf2 : |midVal - (n * F n - F 1)| < ε / 2 :=
    heron_piece_half2 hn hε hM' (by dsimp only [M']; linarith) hM hu_pos hu_le2 hv_pos hv_le2 hu_eps hv_eps
  rw [Real.dist_eq]
  have htri : (J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1) - (n * F n - F 1) =
      ((J (u lam) (v lam) lam - J (u lam) (v lam) 1) / (lam - 1) - midVal) +
      (midVal - (n * F n - F 1)) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma triple_heron_euler {n : ℝ} (hn : 1 ≤ n) :
    5 * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c) =
      3 * (n * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b n) -
        (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b 1)) := by
  let V : ℝ → ℝ := fun lam =>
    ∫ a in lam..(lam * n), ∫ b in lam..(lam * n), ∫ c in lam..(lam * n), heron a b c
  have hV_scale : ∀ lam : ℝ, 0 < lam → V lam = lam ^ 5 * V 1 := by
    intro lam hlam
    dsimp only [V]
    have h1 : ∀ a b : ℝ, ∫ c in lam..(lam * n), heron a b c =
        lam * ∫ c in (1 : ℝ)..n, heron a b (lam * c) := by
      intro a b
      have h := intervalIntegral.integral_comp_mul_left (fun c => heron a b c) hlam.ne' (a := (1 : ℝ)) (b := n)
      rw [mul_one, smul_eq_mul] at h
      have := congrArg (lam * ·) h
      field_simp [hlam.ne'] at this ⊢
      linarith
    simp_rw [h1, intervalIntegral.integral_const_mul]
    have h2 : ∀ a : ℝ, ∫ b in lam..(lam * n), ∫ c in (1 : ℝ)..n, heron a b (lam * c) =
        lam * ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a (lam * b) (lam * c) := by
      intro a
      have h := intervalIntegral.integral_comp_mul_left
        (fun b => ∫ c in (1 : ℝ)..n, heron a b (lam * c)) hlam.ne' (a := (1 : ℝ)) (b := n)
      rw [mul_one, smul_eq_mul] at h
      have := congrArg (lam * ·) h
      field_simp [hlam.ne'] at this ⊢
      linarith
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have h3 := intervalIntegral.integral_comp_mul_left
      (fun a => ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a (lam * b) (lam * c))
      hlam.ne' (a := (1 : ℝ)) (b := n)
    rw [mul_one, smul_eq_mul] at h3
    have h3' : ∫ a in lam..(lam * n), ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a (lam * b) (lam * c) =
        lam * ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron (lam * a) (lam * b) (lam * c) := by
      have := congrArg (lam * ·) h3
      field_simp [hlam.ne'] at this ⊢
      linarith
    rw [h3']
    simp_rw [heron_homog hlam.le, intervalIntegral.integral_const_mul]
    rw [one_mul]
    ring
  have hd_lhs : HasDerivAt V (5 * V 1) 1 := by
    have hpow : HasDerivAt (fun lam : ℝ => lam ^ 5 * V 1) (5 * V 1) 1 := by
      have h := ((hasDerivAt_id (1 : ℝ)).pow 5).mul_const (V 1)
      have hval : (5 : ℕ) * (1 : ℝ) ^ (5 - 1) * 1 * V 1 = 5 * V 1 := by norm_num
      rw [← hval]
      exact h
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam
    exact hV_scale lam hlam
  -- Compute derivative via 3-way telescope at lam = 1
  let F : ℝ → ℝ := fun z => ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z
  have hF_cont : Continuous F := continuous_double_heron 1 n
  let J : ℝ → ℝ → ℝ → ℝ := heronJ n
  have hJ_sym1 : ∀ u v w : ℝ, J u v w = J u w v := by
    intro u v w
    dsimp only [J, heronJ]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [integral_heron_swap (fun b c => heron a b c)
      (continuous_heron.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))]
    refine intervalIntegral.integral_congr fun c _ => intervalIntegral.integral_congr fun b _ => heron_symm_bc a b c
  have hJ_sym2 : ∀ u v w : ℝ, J u v w = J v u w := by
    intro u v w
    dsimp only [J, heronJ]
    have hcont : Continuous (Function.uncurry fun a b => ∫ c in w..(w * n), heron a b c) := by
      rw [continuous_iff_continuousAt]
      intro ⟨a₀, b₀⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcomp : IsCompact (Set.Icc (a₀ - 1) (a₀ + 1) ×ˢ (Set.Icc (b₀ - 1) (b₀ + 1) ×ˢ uIcc w (w * n))) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_uIcc)
      have huc := hcomp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      set L : ℝ := |w * n - w| + 1
      have hL : 0 < L := by positivity
      obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / L) (div_pos hε hL)
      refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun ⟨a, b⟩ hab => ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hab
      rw [Real.dist_eq]
      have ha1 : |a - a₀| < 1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hab (min_le_left _ _))
      have hb1 : |b - b₀| < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hab (min_le_left _ _))
      have haδ : |a - a₀| < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hab (min_le_right _ _))
      have hbδ : |b - b₀| < δ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hab (min_le_right _ _))
      have hint : ∀ a' b', IntervalIntegrable (fun c => heron a' b' c) volume w (w * n) :=
        fun a' b' => (continuous_heron.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      dsimp only [Function.uncurry]
      rw [← intervalIntegral.integral_sub (hint a b) (hint a₀ b₀)]
      have hbd : ‖∫ c in w..(w * n), (heron a b c - heron a₀ b₀ c)‖ ≤ (ε / L) * |w * n - w| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro c hc
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine (hδ_uc (a, b, c) ⟨⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩,
            ⟨by linarith [(abs_lt.mp hb1).1], by linarith [(abs_lt.mp hb1).2]⟩, Set.Ioc_subset_Icc_self hc⟩
          (a₀, b₀, c) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hc⟩ ?_).le
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, Real.dist_eq]
        exact max_lt haδ hbδ
      rw [Real.norm_eq_abs] at hbd
      have hmul : (ε / L) * |w * n - w| < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        nlinarith [abs_nonneg (w * n - w)]
      linarith
    rw [integral_heron_swap (fun a b => ∫ c in w..(w * n), heron a b c) hcont]
    refine intervalIntegral.integral_congr fun b _ => intervalIntegral.integral_congr fun a _ =>
      intervalIntegral.integral_congr fun c _ => heron_symm_ab a b c
  have hpiece3 : Tendsto (fun lam : ℝ => (J lam 1 1 - J 1 1 1) / (lam - 1)) (𝓝[≠] 1) (𝓝 (n * F n - F 1)) := by
    have hEq : ∀ lam : ℝ, J lam 1 1 = ∫ c in lam..(lam * n), F c := by
      intro lam
      rw [hJ_sym2 lam 1 1, hJ_sym1 1 lam 1]
      dsimp only [J, heronJ, F]
      rw [one_mul]
      have hcont : Continuous (Function.uncurry fun a c => ∫ b in (1 : ℝ)..n, heron a b c) := by
        -- swap c out using integral_heron_swap on (a, c)
        rw [continuous_iff_continuousAt]
        intro ⟨a₀, c₀⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hcomp : IsCompact (Set.Icc (a₀ - 1) (a₀ + 1) ×ˢ (Set.Icc (1 : ℝ) n ×ˢ Set.Icc (c₀ - 1) (c₀ + 1))) :=
          isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        have huc := hcomp.uniformContinuousOn_of_continuous continuous_heron.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        set L : ℝ := |n - 1| + 1
        have hL : 0 < L := by positivity
        obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / L) (div_pos hε hL)
        refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun ⟨a, c⟩ hac => ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hac
        rw [Real.dist_eq]
        have ha1 : |a - a₀| < 1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hac (min_le_left _ _))
        have hc1 : |c - c₀| < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hac (min_le_left _ _))
        have haδ : |a - a₀| < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hac (min_le_right _ _))
        have hcδ : |c - c₀| < δ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hac (min_le_right _ _))
        have hint : ∀ a' c', IntervalIntegrable (fun b => heron a' b c') volume 1 n :=
          fun a' c' => (continuous_heron.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
        dsimp only [Function.uncurry]
        rw [← intervalIntegral.integral_sub (hint a c) (hint a₀ c₀)]
        have hbd : ‖∫ b in (1 : ℝ)..n, (heron a b c - heron a₀ b c₀)‖ ≤ (ε / L) * |n - 1| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro b hb
          rw [Set.uIoc_of_le hn] at hb
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδ_uc (a, b, c) ⟨⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩,
              ⟨hb.1.le, hb.2⟩, ⟨by linarith [(abs_lt.mp hc1).1], by linarith [(abs_lt.mp hc1).2]⟩⟩
            (a₀, b, c₀) ⟨⟨by linarith, by linarith⟩, ⟨hb.1.le, hb.2⟩, ⟨by linarith, by linarith⟩⟩ ?_).le
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq]
          exact max_lt haδ hcδ
        rw [Real.norm_eq_abs] at hbd
        have hmul : (ε / L) * |n - 1| < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hL]; nlinarith [abs_nonneg (n - 1)]
        linarith
      have hsw := integral_heron_swap (p₁ := 1) (q₁ := n) (p₂ := lam) (q₂ := lam * n)
        (fun a c => ∫ b in (1 : ℝ)..n, heron a b c) hcont
      have hinner_sw : ∀ a : ℝ, (∫ b in (1 : ℝ)..n, ∫ c in lam..(lam * n), heron a b c) =
          ∫ c in lam..(lam * n), ∫ b in (1 : ℝ)..n, heron a b c :=
        fun a => integral_heron_swap (fun b c => heron a b c)
          (continuous_heron.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      simp_rw [hinner_sw]
      exact hsw
    have hd := hasDerivAt_scaled_integral hn F hF_cont
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    refine hslope.congr fun lam => ?_
    rw [slope_def_field, hEq lam, hEq 1]
  have hpiece1 := heron_piece_gen hn (fun lam => lam) (fun lam => lam)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hpiece2 : Tendsto (fun lam : ℝ => (J lam lam 1 - J lam 1 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (n * F n - F 1)) := by
    have h := heron_piece_gen hn (fun lam => lam) (fun _ => 1)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds
    refine h.congr fun lam => ?_
    exact congrArg (fun x => (x - heronJ n lam 1 1) / (lam - 1)) (hJ_sym1 lam 1 lam)
  have htotal : Tendsto (fun lam : ℝ => (V lam - V 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (3 * (n * F n - F 1))) := by
    have hsum := (hpiece1.add hpiece2).add hpiece3
    have hval : (n * F n - F 1) + (n * F n - F 1) + (n * F n - F 1) = 3 * (n * F n - F 1) := by ring
    rw [hval] at hsum
    refine hsum.congr fun lam => ?_
    have hV_eq : V lam = J lam lam lam := rfl
    have hV1_eq : V 1 = J 1 1 1 := rfl
    rw [hV_eq, hV1_eq]
    ring
  have hd_rhs : HasDerivAt V (3 * (n * F n - F 1)) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine htotal.congr fun lam => ?_
    rw [slope_def_field]
  have heq := hd_lhs.unique hd_rhs
  dsimp only [V, F] at heq
  simpa only [one_mul] using heq

end OMA.S_mo_277035.Proof

theorem OMA.solution : type_of% @OMA.S_mo_277035.main := by
  intro n hn
  unfold OMA.S_mo_277035.expected OMA.S_mo_277035.answer
  split_ifs with h1
  · unfold OMA.S_mo_277035.heron
    norm_num
  · rw [OMA.S_mo_277035.Proof.triangleMass_eq_massFormula hn]
    have heuler := OMA.S_mo_277035.Proof.triple_heron_euler hn
    rw [OMA.S_mo_277035.Proof.face_eq_double_integral hn le_rfl,
      OMA.S_mo_277035.Proof.face_eq_double_integral le_rfl hn] at heuler
    have htriple : (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n,
        OMA.S_mo_277035.heron a b c) =
        3 * (n * OMA.S_mo_277035.face n n - OMA.S_mo_277035.face n 1) / 5 := by
      linarith
    rw [htriple, div_div]
