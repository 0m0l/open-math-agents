import OMAStatements.S_mo_191899
import Mathlib

open Nat Finset Set Real
open Filter
open OMA.S_mo_191899

theorem OMA.solution : type_of% @OMA.S_mo_191899.main := by
  have Hsucc (n : ℕ) :
      H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℝ) := by
    unfold H
    rw [sum_Icc_succ_top (by omega)]
  have hlog_bounds (k : ℕ) (hk : 0 < k) :
      1 / ((k + 1 : ℕ) : ℝ) ≤
          log ((k + 1 : ℕ) : ℝ) - log (k : ℝ) ∧
        log ((k + 1 : ℕ) : ℝ) - log (k : ℝ) ≤
          1 / (k : ℝ) := by
    have hkR : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast hk
    have hsR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      positivity
    have hsR' : (0 : ℝ) < (k : ℝ) + 1 := by
      positivity
    have hkc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      norm_num
    have h1 := log_le_sub_one_of_pos (div_pos hsR hkR)
    rw [log_div (ne_of_gt hsR) (ne_of_gt hkR)] at h1
    have he1 :
        ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      rw [hkc]
      field_simp [hkR.ne'] <;> ring
    rw [he1] at h1
    have h2 := log_le_sub_one_of_pos (div_pos hkR hsR)
    rw [log_div (ne_of_gt hkR) (ne_of_gt hsR)] at h2
    have he2 :
        (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
          -1 / ((k + 1 : ℕ) : ℝ) := by
      rw [hkc]
      field_simp [hsR'.ne'] <;> ring
    rw [he2] at h2
    have h2' :
        1 / ((k + 1 : ℕ) : ℝ) ≤
          log ((k + 1 : ℕ) : ℝ) - log (k : ℝ) := by
      have hneg := neg_le_neg h2
      simpa only [neg_div, neg_neg, neg_sub] using hneg
    exact ⟨h2', h1⟩
  let d : ℕ → ℝ := fun n =>
    if n = 0 then 1 else H n - log (n : ℝ)
  let b : ℕ → ℝ := fun n =>
    H n - log ((n + 1 : ℕ) : ℝ)
  have hbmono : Monotone b := by
    apply monotone_nat_of_le_succ
    intro n
    have hk := (hlog_bounds (n + 1) (succ_pos n)).2
    simp only [b]
    rw [Hsucc]
    linarith
  have hdanti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases hn : n = 0
    · subst n
      norm_num [d, H]
    · have hk := (hlog_bounds n (pos_of_ne_zero hn)).1
      simp only [d, if_neg hn, if_neg (succ_ne_zero n)]
      rw [Hsucc]
      linarith
  have hbd (n : ℕ) : b n ≤ d n := by
    by_cases hn : n = 0
    · subst n
      norm_num [b, d, H]
    · have hnR : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast pos_of_ne_zero hn
      have hlogs :
          log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
        log_le_log hnR (by exact_mod_cast le_succ n)
      simp only [b, d, if_neg hn]
      linarith
  have hdnonneg (n : ℕ) : 0 ≤ d n := by
    have hb0 : b 0 ≤ b n := hbmono (zero_le n)
    have hbz : b 0 = 0 := by
      norm_num [b, H]
    have h := hbd n
    rw [hbz] at hb0
    linarith
  have hDc (n : ℕ) : 1 - log (2 : ℝ) ≤ d n := by
    by_cases hn : n = 0
    · subst n
      simp only [d, if_pos rfl]
      have hnonneg : 0 ≤ log (2 : ℝ) :=
        log_nonneg (by norm_num)
      linarith
    · have hb1 : b 1 ≤ b n :=
        hbmono (one_le_iff_ne_zero.mpr hn)
      have hb1val : b 1 = 1 - log (2 : ℝ) := by
        norm_num [b, H]
      have h := hbd n
      rw [hb1val] at hb1
      linarith
  have hbdd : BddBelow (range d) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hdnonneg n
  have htend : Tendsto d atTop (nhds (⨅ n, d n)) :=
    tendsto_atTop_ciInf hdanti hbdd
  have hdeq :
      (fun n : ℕ => H n - log (n : ℝ)) =ᶠ[atTop] d := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [d, Nat.ne_of_gt hn]
  have htenda :
      Tendsto (fun n : ℕ => H n - log (n : ℝ)) atTop
        (nhds (⨅ n, d n)) :=
    htend.congr' hdeq.symm
  have heuler : eulerGamma = ⨅ n, d n := by
    unfold eulerGamma
    exact htenda.limUnder_eq
  have hlog2 : log (2 : ℝ) < 1 := by
    calc
      log (2 : ℝ) < 0.6931471808 := log_two_lt_d9
      _ < 1 := by norm_num
  have hcinf : 1 - log (2 : ℝ) ≤ ⨅ n, d n :=
    le_ciInf hDc
  have hγ : 0 < eulerGamma := by
    rw [heuler]
    linarith
  have hlower (n : ℕ) (hn : n ≠ 0) :
      log (n : ℝ) + eulerGamma ≤ H n := by
    have hle : (⨅ n, d n) ≤ d n := ciInf_le hbdd n
    rw [heuler]
    simp only [d, if_neg hn] at hle
    linarith
  have hn_props (n : ℕ)
      (hn : 1 < log (log (n : ℝ))) :
      n ≠ 0 ∧ 0 < (n : ℝ) ∧ 1 < log (n : ℝ) := by
    have hn0 : n ≠ 0 := by
      intro h
      subst n
      norm_num at hn
    have hx1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast one_le_iff_ne_zero.mpr hn0
    have hx : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hx1
    have hlog_nonneg : 0 ≤ log (n : ℝ) := log_nonneg hx1
    have hlog : 1 < log (n : ℝ) := by
      by_contra h
      have hle : log (n : ℝ) ≤ 1 := le_of_not_gt h
      have hle0 : log (log (n : ℝ)) ≤ 0 :=
        log_nonpos hlog_nonneg hle
      linarith
    exact ⟨hn0, hx, hlog⟩
  constructor
  · intro n hn hw
    rcases hn_props n hn with ⟨hn0, hx, hlogn⟩
    unfold weakened at hw
    unfold lagarias
    have hL : 1 < log (n : ℝ) + eulerGamma := by
      linarith
    have hb : 0 < log (log (n : ℝ) + eulerGamma) :=
      log_pos hL
    have hD :
        0 < (n : ℝ) * log (log (n : ℝ) + eulerGamma) :=
      mul_pos hx hb
    have hHn : log (n : ℝ) + eulerGamma ≤ H n := hlower n hn0
    have hlogH :
        log (log (n : ℝ) + eulerGamma) ≤ log (H n) :=
      log_le_log (by linarith) hHn
    have hexpH :
        exp (log (n : ℝ) + eulerGamma) ≤ exp (H n) :=
      exp_le_exp.mpr hHn
    have hprod :
        exp (log (n : ℝ) + eulerGamma) *
            log (log (n : ℝ) + eulerGamma) ≤
          exp (H n) * log (H n) :=
      mul_le_mul hexpH hlogH hb.le (exp_nonneg _)
    have hw' :
        sigma n <
          exp eulerGamma *
              ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) +
            (log (n : ℝ) + eulerGamma) := by
      calc
        sigma n <
            (exp eulerGamma +
                (log (n : ℝ) + eulerGamma) /
                  ((n : ℝ) * log (log (n : ℝ) + eulerGamma))) *
              ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) :=
          (div_lt_iff₀ hD).mp hw
        _ = exp eulerGamma *
              ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) +
            (log (n : ℝ) + eulerGamma) := by
          rw [add_mul, div_mul_cancel₀ _ hD.ne']
    have hexpL :
        exp (log (n : ℝ) + eulerGamma) =
          (n : ℝ) * exp eulerGamma := by
      rw [exp_add, exp_log hx]
    have hmain :
        sigma n <
          (log (n : ℝ) + eulerGamma) +
            exp (log (n : ℝ) + eulerGamma) *
              log (log (n : ℝ) + eulerGamma) := by
      calc
        sigma n <
            exp eulerGamma *
                ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) +
              (log (n : ℝ) + eulerGamma) := hw'
        _ = (log (n : ℝ) + eulerGamma) +
              exp (log (n : ℝ) + eulerGamma) *
                log (log (n : ℝ) + eulerGamma) := by
          rw [hexpL]
          ring
    exact hmain.trans_le (by linarith)
  · intro n hn hr
    rcases hn_props n hn with ⟨-, hx, hlogn⟩
    unfold robin at hr
    unfold weakened
    have hL : 1 < log (n : ℝ) + eulerGamma := by
      linarith
    have ha : 0 < log (log (n : ℝ)) := by
      linarith
    have hDa : 0 < (n : ℝ) * log (log (n : ℝ)) :=
      mul_pos hx ha
    have hb : 0 < log (log (n : ℝ) + eulerGamma) :=
      log_pos hL
    have hD :
        0 < (n : ℝ) * log (log (n : ℝ) + eulerGamma) :=
      mul_pos hx hb
    have hloglt :
        log (n : ℝ) < log (n : ℝ) + eulerGamma := by
      linarith
    have hab :
        log (log (n : ℝ)) <
          log (log (n : ℝ) + eulerGamma) :=
      log_lt_log (by linarith) hloglt
    have hden :
        (n : ℝ) * log (log (n : ℝ)) ≤
          (n : ℝ) * log (log (n : ℝ) + eulerGamma) :=
      mul_le_mul_of_nonneg_left hab.le hx.le
    have hs : 0 ≤ sigma n := by
      unfold sigma
      positivity
    have hfrac :
        sigma n /
            ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) ≤
          sigma n / ((n : ℝ) * log (log (n : ℝ))) := by
      rw [div_le_div_iff₀ hD hDa]
      exact mul_le_mul_of_nonneg_left hden hs
    have hbase :
        sigma n /
            ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) <
          exp eulerGamma :=
      lt_of_le_of_lt hfrac hr
    have hpos :
        0 < (log (n : ℝ) + eulerGamma) /
          ((n : ℝ) * log (log (n : ℝ) + eulerGamma)) :=
      div_pos (by linarith) hD
    linarith
