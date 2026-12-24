import OMAStatements.S_mo_79605
import Mathlib
-- Credit: @pankajarm

namespace OMA.X79605
open OMA.S_mo_79605 Filter
open scoped Topology Nat

lemma pow_deriv (ρ : ℂ) (m i : ℕ) :
    iteratedDeriv i (fun z : ℂ => (z - ρ) ^ m) ρ = if i = m then (m ! : ℂ) else 0 := by
  have := congrFun (iteratedDeriv_comp_sub_const (f := fun z : ℂ => z ^ m) (n := i) (s := ρ)) ρ
  rw [this, sub_self, iteratedDeriv_pow]
  split_ifs with h
  · subst h; simp [Nat.descFactorial_self]
  · rcases lt_or_gt_of_ne h with h | h
    · simp [zero_pow (by omega : m - i ≠ 0)]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

end OMA.X79605

open Filter OMA.S_mo_79605 OMA.X79605 in
open scoped Topology Nat in
theorem OMA.solution : type_of% @OMA.S_mo_79605.main := by
  intro ρ hρ
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_one_ne_zero hρ
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hA2 : AnalyticAt ℂ riemannZeta 2 := analyticOn_riemannZeta 2 (by norm_num)
  have hord2 : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    rw [hA2.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  have hordρ : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hρ1 hord2
  set m := (analyticOrderAt riemannZeta ρ).toNat with hm
  have hmo : analyticOrderAt riemannZeta ρ = m := (ENat.natCast_toNat hordρ).symm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h] at hmo
      exact (hA.analyticOrderAt_eq_zero.mp (by simpa using hmo)) hρ
    · exact h
  obtain ⟨g, hg, hgρ, hgeq⟩ := (hA.analyticOrderAt_eq_natCast).mp hmo
  set h : ℂ → ℂ := fun z => (g z)⁻¹ with hh
  have hhA : AnalyticAt ℂ h ρ := hg.inv hgρ
  -- ball where h analytic
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hhA.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ h (Metric.ball ρ r) :=
    fun z hz => (hball z hz).differentiableAt.differentiableWithinAt
  set c : ℕ → ℂ := fun j => iteratedDeriv j h ρ / (j ! : ℂ) with hc
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hgρ
  -- Leibniz identity
  have hF : (riemannZeta * h) =ᶠ[𝓝 ρ] (fun z : ℂ => (z - ρ) ^ m) := by
    filter_upwards [hgeq, hgne] with z hz hz2
    simp only [Pi.mul_apply, hh, hz, smul_eq_mul]
    field_simp
  have hcd : ∀ n : ℕ, ContDiffAt ℂ n riemannZeta ρ := fun n => hA.contDiffAt
  have hhd : ∀ n : ℕ, ContDiffAt ℂ n h ρ := fun n => hhA.contDiffAt
  have hgd : ∀ n : ℕ, ContDiffAt ℂ n g ρ := fun n => hg.contDiffAt
  have hpd : ∀ n : ℕ, ContDiffAt ℂ n (fun z : ℂ => (z - ρ) ^ m) ρ := fun n => by fun_prop
  -- zetaCoeff ρ m = g ρ
  have hzm : zetaCoeff ρ m = g ρ := by
    have e1 : riemannZeta =ᶠ[𝓝 ρ] ((fun z : ℂ => (z - ρ) ^ m) * g) := by
      filter_upwards [hgeq] with z hz; simp [hz]
    unfold zetaCoeff
    rw [e1.iteratedDeriv_eq, iteratedDeriv_mul (hpd m) (hgd m)]
    simp_rw [pow_deriv]
    rw [Finset.sum_eq_single m]
    · simp
      have hmf : ((m ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      field_simp
    · intro b _ hb; simp [hb]
    · intro hb; simp at hb
  refine ⟨m, c, hm0, hmo, ?_, ?_, ?_⟩
  · -- Laurent expansion
    unfold IsLaurentExpansion
    have hb : ∀ᶠ z in 𝓝[≠] ρ, z ∈ Metric.ball ρ r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds ρ hr)
    filter_upwards [hb, nhdsWithin_le_nhds hgeq, self_mem_nhdsWithin] with z hz hz2 hz3
    have hs := Complex.hasSum_taylorSeries_on_ball hdiff hz
    have hzr : z - ρ ≠ 0 := sub_ne_zero.mpr hz3
    have := hs.div_const ((z - ρ) ^ m)
    have e1 : (fun j : ℕ => c j * (z - ρ) ^ j / (z - ρ) ^ m) =
        fun j : ℕ => ((j ! : ℂ)⁻¹ • (z - ρ) ^ j • iteratedDeriv j h ρ) / (z - ρ) ^ m := by
      funext j; simp only [hc, smul_eq_mul]; ring
    have e2 : (riemannZeta z)⁻¹ = h z / (z - ρ) ^ m := by
      rw [hz2, smul_eq_mul, mul_inv, hh]; ring
    rw [e1, e2]; exact this
  · simp only [hc, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hh, hzm]
  · intro n
    have key := hF.iteratedDeriv_eq n
    rw [iteratedDeriv_mul (hcd n) (hhd n), pow_deriv] at key
    have hn : ((n ! : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have : (∑ k ∈ Finset.range (n + 1), zetaCoeff ρ k * c (n - k)) =
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i riemannZeta ρ *
          iteratedDeriv (n - i) h ρ) / (n ! : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkn : k ≤ n := by simp at hk; omega
      simp only [zetaCoeff, hc]
      rw [Nat.cast_choose ℂ hkn]
      have h1 : ((k ! : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have h2 : (((n - k) ! : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
      field_simp
    rw [this, key]
    split_ifs with h
    · subst h; field_simp
    · simp

