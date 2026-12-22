import OMAStatements.S_arxiv_2606_01764
import Mathlib

-- Lemmas A.1, A.2, A.4, A.5, A.6 of arXiv:2606.01764.
-- A.1: log u <= u - 1 at u = (ab/c) x^b. A.4: f' = g'/g is antitone, since
-- g'(x) g(y) - g'(y) g(x) = (y - x)(2xy + p(x + y) + p^2 - 2) with p = rho - 2.
-- A.5: 1/m^z (z-1) < (m-1)^(1-z) - m^(1-z) by exp u > 1 + u, then telescope.
-- A.6: u = exp(-t) is at most the larger root of u^2 - (4t^2+1) u + t.

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01764.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Lemma A.1
    intro a b c ha hb hc
    have hk : 0 < a * b / c := by positivity
    refine ⟨fun x hx => ?_, Real.rpow_pos_of_pos hk _, ?_⟩
    · have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx b
      have hu : 0 < a * b / c * x ^ b := by positivity
      have h1 := Real.log_le_sub_one_of_pos hu
      rw [Real.log_mul hk.ne' hxb.ne', Real.log_rpow hx] at h1
      rw [le_div_iff₀ hb]
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have h3 : c * (a * b / c * x ^ b - 1) = a * b * x ^ b - c := by
        field_simp
      nlinarith
    · have e1 : ((a * b / c) ^ (-1 / b)) ^ b = (a * b / c)⁻¹ := by
        rw [← Real.rpow_mul hk.le, show -1 / b * b = -1 by field_simp]
        exact Real.rpow_neg_one _
      rw [e1, Real.log_rpow hk, inv_div]
      field_simp
      ring
  · -- Lemma A.2
    intro x y hy0 hy1
    rw [abs_le]
    have h1 := Int.le_ceil (x - y)
    have h2 := Int.ceil_lt_add_one (x - y)
    constructor <;> linarith
  · -- Lemma A.4
    intro ρ hρ0 hρ
    have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hs2 : (2 : ℝ) ≤ Real.sqrt 7 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
    have hq : Real.sqrt 7 / 2 ≤ (2 - ρ) - 1 / 2 := by linarith
    have hK : 0 ≤ (ρ - 2) ^ 2 + (ρ - 2) - 3 / 2 := by
      nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ Real.sqrt 7 / 2) hq]
    have hp1 : ρ - 2 ≤ -1 := by linarith
    have hg : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → 0 < 1 + (ρ - 2) * z + z ^ 2 := by
      intro z h0 h1
      nlinarith [mul_nonneg hρ0.le h0,
        mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ 1 - z)]
    have hd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
        HasDerivAt (fun z : ℝ => Real.log (1 + (ρ - 2) * z + z ^ 2))
          ((ρ - 2 + 2 * z) / (1 + (ρ - 2) * z + z ^ 2)) z := by
      intro z h0 h1
      have h : HasDerivAt (fun z : ℝ => 1 + (ρ - 2) * z + z ^ 2) (ρ - 2 + 2 * z) z := by
        have h' := (((hasDerivAt_id z).const_mul (ρ - 2)).const_add 1).add (hasDerivAt_pow 2 z)
        exact h'.congr_deriv (by norm_num)
      exact h.log (hg z h0 h1).ne'
    refine ⟨?_, (hd 0 le_rfl (by norm_num)).deriv.trans (by simp)⟩
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    · intro z hz
      exact (hd z hz.1 hz.2).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro z hz
      exact (hd z hz.1.le hz.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hd x hx.1.le hx.2.le).deriv, (hd y hy.1.le hy.2.le).deriv]
      rw [div_le_div_iff₀ (hg y hy.1.le hy.2.le) (hg x hx.1.le hx.2.le)]
      have hE : 0 ≤ 2 * x * y + (ρ - 2) * (x + y) + (ρ - 2) ^ 2 - 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hx.2.le) (sub_nonneg.2 hy.2.le),
          mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - (ρ - 2))
            (by linarith [hx.2, hy.2] : (0 : ℝ) ≤ 1 - x - y)]
      nlinarith [mul_nonneg (sub_nonneg.2 hxy) hE]
  · -- Lemma A.5
    have hsum : ∀ z : ℝ, 1 < z → Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ z) := by
      intro z hz
      have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hz)
      simpa using h
    refine ⟨?_, ?_⟩
    · intro z hz w hw hzw
      show ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ w < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ z
      apply Summable.tsum_lt_tsum (i := 1) ?_ ?_ (hsum w hw) (hsum z hz)
      · intro n
        beta_reduce
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        apply one_div_le_one_div_of_le (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hzw.le
      · apply one_div_lt_one_div_of_lt (by positivity)
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hzw
    · intro z hz
      have hs : 0 < z - 1 := by linarith
      have key : ∀ m : ℝ, 1 < m →
          1 / m ^ z * (z - 1) < (m - 1) ^ (-(z - 1)) - m ^ (-(z - 1)) := by
        intro m hm
        have hm0 : 0 < m := by linarith
        have hmne : m ≠ 0 := hm0.ne'
        have hr : 0 < (m - 1) / m := div_pos (by linarith) hm0
        have hA : 0 < m ^ (-(z - 1)) := Real.rpow_pos_of_pos hm0 _
        have e1 : 1 / m ^ z = m ^ (-(z - 1)) / m := by
          rw [← Real.rpow_sub_one hmne, one_div, ← Real.rpow_neg hm0.le]
          congr 1
          ring
        have e2 : (m - 1) ^ (-(z - 1)) =
            m ^ (-(z - 1)) * Real.exp (Real.log ((m - 1) / m) * (-(z - 1))) := by
          rw [← Real.rpow_def_of_pos hr, ← Real.mul_rpow hm0.le hr.le]
          congr 1
          field_simp
        have hL : Real.log ((m - 1) / m) ≤ -(1 / m) := by
          have h := Real.log_le_sub_one_of_pos hr
          have e : (m - 1) / m - 1 = -(1 / m) := by
            field_simp
            ring
          linarith
        have hx : (z - 1) / m ≤ Real.log ((m - 1) / m) * (-(z - 1)) := by
          have h := mul_le_mul_of_nonneg_right hL hs.le
          have e : -(1 / m) * (z - 1) = -((z - 1) / m) := by ring
          linarith
        have hx0 : 0 < (z - 1) / m := div_pos hs hm0
        have hexp := Real.add_one_lt_exp (ne_of_gt (lt_of_lt_of_le hx0 hx))
        rw [e1, e2]
        have e3 : m ^ (-(z - 1)) / m * (z - 1) = m ^ (-(z - 1)) * ((z - 1) / m) := by ring
        rw [e3]
        have h6 : (z - 1) / m + 1 < Real.exp (Real.log ((m - 1) / m) * (-(z - 1))) := by
          linarith
        nlinarith [mul_lt_mul_of_pos_left h6 hA]
      have htel : HasSum
          (fun i : ℕ => ((i : ℝ) + 1) ^ (-(z - 1)) - ((i : ℝ) + 2) ^ (-(z - 1))) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
              (((i : ℝ) + 1) ^ (-(z - 1)) - ((i : ℝ) + 2) ^ (-(z - 1))) =
                1 - ((N : ℝ) + 1) ^ (-(z - 1)) := by
            intro N
            induction N with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              ring_nf
          simp_rw [hpart]
          have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-(z - 1))) Filter.atTop
              (nhds 0) :=
            (tendsto_rpow_neg_atTop hs).comp
              (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          simpa using h0.const_sub 1
        · intro i
          have hi : (0 : ℝ) ≤ i := i.cast_nonneg
          rw [sub_nonneg]
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hterm : ∀ b : ℕ, 1 / (((b + 1 : ℕ) : ℝ) + 1) ^ z <
          (((b : ℝ) + 1) ^ (-(z - 1)) - ((b : ℝ) + 2) ^ (-(z - 1))) / (z - 1) := by
        intro b
        have hb : (0 : ℝ) ≤ b := b.cast_nonneg
        rw [lt_div_iff₀ hs]
        have h := key ((b : ℝ) + 2) (by linarith)
        rw [show (b : ℝ) + 2 - 1 = b + 1 by ring] at h
        rw [show (((b + 1 : ℕ) : ℝ) + 1) = (b : ℝ) + 2 by push_cast; ring]
        exact h
      have hS := hsum z hz
      have hlt : ∑' b : ℕ, 1 / (((b + 1 : ℕ) : ℝ) + 1) ^ z <
          ∑' b : ℕ, (((b : ℝ) + 1) ^ (-(z - 1)) - ((b : ℝ) + 2) ^ (-(z - 1))) / (z - 1) :=
        Summable.tsum_lt_tsum (i := 0) (fun b => (hterm b).le) (hterm 0)
          ((summable_nat_add_iff 1).2 hS) (htel.summable.div_const _)
      rw [tsum_div_const, htel.tsum_eq] at hlt
      rw [hS.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      linarith
  · -- Lemma A.6
    intro t ht
    have hu : 0 < Real.exp (-t) := Real.exp_pos _
    have hle : Real.exp (-t) ≤
        (4 * t ^ 2 + 1 + Real.sqrt ((4 * t ^ 2 + 1) ^ 2 - 4 * t)) / 2 := by
      have hsq := Real.sqrt_nonneg ((4 * t ^ 2 + 1) ^ 2 - 4 * t)
      rcases le_or_gt 1 t with h1 | h1
      · have h2 : Real.exp (-t) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          apply one_div_le_one_div_of_le (by norm_num)
          linarith [Real.add_one_le_exp t]
        nlinarith [sq_nonneg t]
      · have ha := Real.abs_exp_sub_one_sub_id_le (x := -t)
          (by rw [abs_neg, abs_of_pos ht]; exact h1.le)
        have hb := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_pos ht]; exact h1.le)
        rw [abs_le] at ha hb
        have hmul : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add]
          simp
        have h2 : Real.exp (-t) + t * Real.exp t ≤ 4 * t ^ 2 + 1 := by
          nlinarith [ha.2, hb.2, mul_le_mul_of_nonneg_left hb.2 ht.le,
            mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 2 - t)]
        have e : Real.exp (-t) * (t * Real.exp t) = t := by
          rw [mul_left_comm, hmul, mul_one]
        have h3 : Real.exp (-t) ^ 2 + t ≤ (4 * t ^ 2 + 1) * Real.exp (-t) := by
          have h := mul_le_mul_of_nonneg_left h2 hu.le
          nlinarith
        have h4 : (2 * Real.exp (-t) - (4 * t ^ 2 + 1)) ^ 2 ≤ (4 * t ^ 2 + 1) ^ 2 - 4 * t := by
          nlinarith
        have h5 := (le_abs_self _).trans (Real.abs_le_sqrt h4)
        linarith
    calc -t = Real.log (Real.exp (-t)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log hu hle

