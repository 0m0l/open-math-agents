import OMAStatements.S_mo_107970
import Mathlib

open Filter OMA.S_mo_107970

private lemma hasDerivAt_ehPot {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (ehPot c) (Real.sqrt (u ^ 2 + c ^ 2) / u) u := by
  set s := Real.sqrt (u ^ 2 + c ^ 2)
  have hsum_pos : 0 < u ^ 2 + c ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hsc_pos : 0 < s + c := by linarith
  have hs2 : s ^ 2 = u ^ 2 + c ^ 2 := Real.sq_sqrt hsum_pos.le
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2 + c ^ 2) (2 * u) u :=
    (((hasDerivAt_id' u).pow 2).add_const (c ^ 2)).congr_deriv (by ring)
  have hs_d : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2 + c ^ 2)) (u / s) u :=
    (hsq.sqrt hsum_pos.ne').congr_deriv (by field_simp [hs_pos.ne']; rfl)
  have hden_d : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2 + c ^ 2) + c) (u / s) u :=
    hs_d.add_const c
  have hq_d : HasDerivAt (fun v : ℝ => v / (Real.sqrt (v ^ 2 + c ^ 2) + c))
      ((1 * (s + c) - u * (u / s)) / (s + c) ^ 2) u :=
    (hasDerivAt_id' u).div hden_d hsc_pos.ne'
  have hlog_d : HasDerivAt (fun v : ℝ => Real.log (v / (Real.sqrt (v ^ 2 + c ^ 2) + c)))
      (((1 * (s + c) - u * (u / s)) / (s + c) ^ 2) / (u / (s + c))) u :=
    hq_d.log (div_pos hu hsc_pos).ne'
  have hall := hs_d.add (hlog_d.const_mul c)
  refine hall.congr_deriv ?_
  have hstep : 1 * (s + c) - u * (u / s) = c * (s + c) / s := by
    field_simp [hs_pos.ne']; linarith [hs2]
  rw [hstep]
  field_simp [hs_pos.ne', hsc_pos.ne', hu.ne']
  linarith [hs2]

theorem OMA.solution : type_of% @OMA.S_mo_107970.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2D Eguchi-Hanson Kahler potential
    intro c u hc hu
    set s := Real.sqrt (u ^ 2 + c ^ 2)
    have hsum_pos : 0 < u ^ 2 + c ^ 2 := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
    have hs2 : s ^ 2 = u ^ 2 + c ^ 2 := Real.sq_sqrt hsum_pos.le
    have hd1 : deriv (ehPot c) u = s / u := (hasDerivAt_ehPot hc hu).deriv
    have hd2 : deriv (deriv (ehPot c)) u = -(c ^ 2) / (u ^ 2 * s) := by
      have hev : deriv (ehPot c) =ᶠ[nhds u] fun v => Real.sqrt (v ^ 2 + c ^ 2) / v :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv => (hasDerivAt_ehPot hc (Set.mem_Ioi.mp hv)).deriv
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 + c ^ 2) (2 * u) u :=
        (((hasDerivAt_id' u).pow 2).add_const (c ^ 2)).congr_deriv (by ring)
      have hs_d : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2 + c ^ 2)) (u / s) u :=
        (hsq.sqrt hsum_pos.ne').congr_deriv (by field_simp [hs_pos.ne']; rfl)
      have hq := (hs_d.div (hasDerivAt_id' u) hu.ne').congr_of_eventuallyEq hev
      rw [hq.deriv]
      field_simp [hu.ne', hs_pos.ne']; linarith [hs2]
    have hrad : deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u = u / s := by
      rw [hd1, hd2]; field_simp [hu.ne', hs_pos.ne']; linarith [hs2]
    have hdet : deriv (ehPot c) u * (deriv (ehPot c) u + u * deriv (deriv (ehPot c)) u) = 1 := by
      rw [hrad, hd1]; field_simp [hu.ne', hs_pos.ne']
    have hlim0 : ehPot 0 u = u := by
      simp [ehPot, Real.sqrt_sq hu.le]
    refine ⟨hd1, by rw [hd1]; positivity, hd2, hrad, by rw [hrad]; positivity, hdet,
      by rw [hdet, Real.log_one], hlim0⟩
  · -- (2) General n-dimensional Calabi (1979) ansatz
    intro n c u hn hc hu
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsum_pos : 0 < u ^ n + c ^ n := by positivity
    have hpsi_pos : 0 < calabiPsi n c u :=
      div_pos (Real.rpow_pos_of_pos hsum_pos _) hu
    have hrad : deriv (fun v => v * calabiPsi n c v) u =
        u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1) := by
      have hev : (fun v : ℝ => v * calabiPsi n c v) =ᶠ[nhds u]
          fun v => (v ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv => by
          unfold calabiPsi; field_simp [(Set.mem_Ioi.mp hv).ne']
      have hlin : HasDerivAt (fun v : ℝ => v ^ n + c ^ n) ((n : ℝ) * u ^ (n - 1)) u :=
        ((hasDerivAt_pow n u).add_const (c ^ n)).congr_deriv (by ring)
      have hp := (hlin.rpow_const (p := (1 : ℝ) / (n : ℝ)) (Or.inl hsum_pos.ne')).congr_of_eventuallyEq hev
      rw [hp.deriv]
      field_simp [hn_ne]
    have hrad_pos : 0 < deriv (fun v => v * calabiPsi n c v) u := by
      rw [hrad]; exact mul_pos (pow_pos hu _) (Real.rpow_pos_of_pos hsum_pos _)
    have hdet : (calabiPsi n c u) ^ (n - 1) * deriv (fun v => v * calabiPsi n c v) u = 1 := by
      rw [hrad, calabiPsi, div_pow, ← Real.rpow_natCast _ (n - 1),
        ← Real.rpow_mul hsum_pos.le]
      have hu_eq : u ^ (n - 1) ≠ 0 := (pow_pos hu _).ne'
      have hcancel : (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) * ((n - 1 : ℕ) : ℝ)) / u ^ (n - 1) *
          (u ^ (n - 1) * (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) - 1)) =
          (u ^ n + c ^ n) ^ ((1 : ℝ) / (n : ℝ) * ((n - 1 : ℕ) : ℝ) + ((1 : ℝ) / (n : ℝ) - 1)) := by
        rw [div_mul_eq_mul_div, mul_comm (u ^ (n - 1)), ← mul_assoc,
          mul_div_cancel_right₀ _ hu_eq, ← Real.rpow_add hsum_pos]
      rw [hcancel]
      have hexp : (1 : ℝ) / (n : ℝ) * ((n - 1 : ℕ) : ℝ) + ((1 : ℝ) / (n : ℝ) - 1) = 0 := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hcast]; field_simp [hn_ne]; ring
      rw [hexp, Real.rpow_zero]
    exact ⟨hpsi_pos, hrad, hrad_pos, hdet, by rw [hdet, Real.log_one]⟩
  · -- (3) Radial Eguchi-Hanson metric factor
    intro a r ha
    refine ⟨by simp [ehF, div_self ha.ne'], ?_, ?_⟩
    · intro hr
      have hpos : 0 < r := lt_trans ha hr
      have hrat_pos : 0 < a / r := div_pos ha hpos
      have hrat_lt : a / r < 1 := (div_lt_one hpos).mpr hr
      have hpow_pos : 0 < (a / r) ^ 4 := pow_pos hrat_pos 4
      have hpow_lt : (a / r) ^ 4 < 1 := pow_lt_one₀ hrat_pos.le hrat_lt (by norm_num)
      have hd : deriv (ehF a) r = 4 * a ^ 4 / r ^ 5 := by
        have hfn : ehF a = fun s => 1 - a ^ 4 * s ^ (-4 : ℤ) := by
          ext s; unfold ehF; rw [div_pow, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
          ring
        rw [hfn]
        have h := ((hasDerivAt_zpow (-4) r (Or.inl hpos.ne')).const_mul (a ^ 4)).const_sub 1
        rw [h.deriv]
        have : r ^ (-4 - 1 : ℤ) = (r ^ 5)⁻¹ := by
          rw [show (-4 - 1 : ℤ) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast]
        rw [this]; push_cast; field_simp [hpos.ne']
      refine ⟨by unfold ehF; linarith, by unfold ehF; linarith, ?_⟩
      rw [hd, ehF, div_pow]; field_simp [hpos.ne']; ring
    · have h0 : Tendsto (fun s : ℝ => a / s) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hp : Tendsto (fun s : ℝ => (a / s) ^ 4) atTop (nhds 0) := by
        simpa using h0.pow 4
      show Tendsto (fun s : ℝ => 1 - (a / s) ^ 4) atTop (nhds 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
