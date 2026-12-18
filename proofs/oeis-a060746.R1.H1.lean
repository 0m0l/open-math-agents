import OMAReductions.R_oeis_a060746_R1
import Mathlib.NumberTheory.Harmonic.GammaDeriv

open Filter Topology OMA.S_oeis_a060746

private lemma isNonEulerTerm_explicit (n : ℕ) :
    Tendsto (fun s : ℝ => (s + n) * Real.Gamma s) (𝓝[≠] (-(n : ℝ)))
      (𝓝 (((-1 : ℝ) ^ n) / (n.factorial : ℝ))) ∧
    Tendsto (fun s : ℝ => Real.Gamma s - (((-1 : ℝ) ^ n) / (n.factorial : ℝ)) / (s + n))
      (𝓝[≠] (-(n : ℝ)))
      (𝓝 ((((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) : ℚ) : ℝ) -
        (((-1 : ℝ) ^ n) / (n.factorial : ℝ)) * Real.eulerMascheroniConstant)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      harmonic_zero, mul_zero, zero_div, Rat.cast_zero, zero_sub, one_mul, neg_zero]
    have hd : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 := Real.hasDerivAt_Gamma_one
    have hcont : ContinuousAt Real.Gamma 1 := hd.continuousAt
    have hshift : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) + 1)) :=
          (tendsto_id.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        intro h; apply hs; linarith
    constructor
    · have h1 : Tendsto (fun s : ℝ => Real.Gamma (s + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have h : Tendsto (fun s : ℝ => Real.Gamma (s + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.Gamma 1)) :=
          hcont.tendsto.comp (hshift.mono_right nhdsWithin_le_nhds)
        simpa [Real.Gamma_one] using h
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.Gamma_add_one hs
    · have hslope : Tendsto (fun t : ℝ => (Real.Gamma t - Real.Gamma 1) / (t - 1))
          (𝓝[≠] (1 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hd).congr (fun t => ?_)
        rw [slope_def_field]
      have hcomp := hslope.comp hshift
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : s ≠ 0 := hs
      dsimp only [Function.comp_apply]
      rw [Real.Gamma_add_one hne, Real.Gamma_one, add_sub_cancel_right]
      field_simp [hne]
  | succ n ih =>
    rcases ih with ⟨ih_res, ih_const⟩
    set r : ℝ := (-1 : ℝ) ^ n / (n.factorial : ℝ)
    set r' : ℝ := (-1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
    set A : ℚ := (-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ)
    set A' : ℚ := (-1 : ℚ) ^ (n + 1) * harmonic (n + 1) / ((n + 1).factorial : ℚ)
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hr'_eq : r' = -r / ((n : ℝ) + 1) := by
      simp only [r', r, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hn1_ne, hfac_ne]
    have hA'_eq : (A' : ℝ) = -((A : ℝ) / ((n : ℝ) + 1)) + r' / ((n : ℝ) + 1) := by
      simp only [A', A, r', harmonic_succ, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hn1_ne, hfac_ne]
      ring
    have hshift : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℝ))) (𝓝[≠] (-(n : ℝ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℝ))) (𝓝 (-((n + 1 : ℕ) : ℝ) + 1)) :=
          (tendsto_id.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        convert h using 2
        push_cast; ring
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        push_cast at hs
        intro h; apply hs; linarith
    have hs_tend : Tendsto (fun s : ℝ => s) (𝓝[≠] (-((n + 1 : ℕ) : ℝ))) (𝓝 (-((n : ℝ) + 1))) := by
      have h : Tendsto (fun s : ℝ => s) (𝓝[≠] (-((n + 1 : ℕ) : ℝ))) (𝓝 (-((n + 1 : ℕ) : ℝ))) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      convert h using 2
      push_cast; ring
    have hs_ne_zero : ∀ᶠ s : ℝ in 𝓝[≠] (-((n + 1 : ℕ) : ℝ)), s ≠ 0 := by
      have hopen : IsOpen (({(0 : ℝ)} : Set ℝ)ᶜ) := isOpen_compl_singleton
      have hmem : (-((n + 1 : ℕ) : ℝ)) ∈ (({(0 : ℝ)} : Set ℝ)ᶜ) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      exact nhdsWithin_le_nhds (hopen.mem_nhds hmem)
    constructor
    · have h1 := (ih_res.comp hshift).div hs_tend (by linarith : -((n : ℝ) + 1) ≠ 0)
      have hlim : r / -((n : ℝ) + 1) = r' := by rw [hr'_eq, div_neg, neg_div]
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards [hs_ne_zero] with s hs0
      change ((s + 1 + ↑n) * Real.Gamma (s + 1)) / s = (s + ↑(n + 1)) * Real.Gamma s
      have hgam : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs0
      rw [hgam]
      push_cast
      field_simp [hs0]
      ring
    · have hterm1 := (ih_const.comp hshift).div hs_tend (by linarith : -((n : ℝ) + 1) ≠ 0)
      have hterm2 : Tendsto (fun s : ℝ => r / (s * ((n : ℝ) + 1)))
          (𝓝[≠] (-((n + 1 : ℕ) : ℝ))) (𝓝 (r / (-((n : ℝ) + 1) * ((n : ℝ) + 1)))) := by
        exact tendsto_const_nhds.div (hs_tend.mul tendsto_const_nhds) (by nlinarith)
      have hsum := hterm1.add hterm2
      have hlim : ((A : ℝ) - r * Real.eulerMascheroniConstant) / -((n : ℝ) + 1) +
          r / (-((n : ℝ) + 1) * ((n : ℝ) + 1)) = (A' : ℝ) - r' * Real.eulerMascheroniConstant := by
        rw [hA'_eq, hr'_eq]
        field_simp [hn1_ne]
        ring
      rw [hlim] at hsum
      refine hsum.congr' ?_
      filter_upwards [hs_ne_zero, self_mem_nhdsWithin] with s hs0 hsn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hsn
      have hsn1 : s + 1 + (n : ℝ) ≠ 0 := by
        push_cast at hsn; intro h; apply hsn; linarith
      have hsn2 : s + ((n : ℝ) + 1) ≠ 0 := by
        push_cast at hsn; intro h; apply hsn; linarith
      change (Real.Gamma (s + 1) - r / (s + 1 + ↑n)) / s + r / (s * (↑n + 1)) =
        Real.Gamma s - r' / (s + ↑(n + 1))
      have hgam : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs0
      rw [hgam, hr'_eq]
      push_cast
      field_simp [hs0, hsn1, hsn2, hn1_ne]
      ring

private lemma rat_div_nat_num_natAbs (q : ℚ) (hq : 0 ≤ q) (m : ℕ) (hm : 0 < m) :
    (q / (m : ℚ)).num.natAbs = Nat.lcm q.num.natAbs m / m := by
  have hqnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have ha_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg hqnum_nn
  have hcop_ab : Nat.Coprime a b := q.reduced
  have hb_pos : 0 < b := q.den_pos
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    have h1 := q.num_div_den
    rw [← ha_eq] at h1
    simpa using h1.symm
  have hdiv_eq : q / (m : ℚ) = Rat.divInt (a : ℤ) (b * m) := by
    rw [hq_eq, Rat.divInt_eq_div]
    push_cast
    ring
  have hbm_pos : 0 < b * m := Nat.mul_pos hb_pos hm
  have hnum_div : (q / (m : ℚ)).num.natAbs = a / Nat.gcd a (b * m) := by
    rw [hdiv_eq, Rat.num_divInt]
    have hsign : ((b : ℤ) * (m : ℤ)).sign = 1 :=
      Int.sign_eq_one_of_pos (by positivity)
    have hgcd_z : Int.gcd ((b : ℤ) * (m : ℤ)) (a : ℤ) = Nat.gcd a (b * m) := by
      rw [← Nat.cast_mul, Int.gcd_natCast_natCast, Nat.gcd_comm]
    rw [hsign, one_mul, hgcd_z]
    rw [show (a : ℤ) / (Nat.gcd a (b * m) : ℤ) = ((a / Nat.gcd a (b * m) : ℕ) : ℤ) from rfl]
    exact Int.natAbs_natCast _
  have hgcd_eq : Nat.gcd a (b * m) = Nat.gcd a m := by
    rw [Nat.gcd_comm a (b * m), Nat.gcd_comm a m]
    exact Nat.Coprime.gcd_mul_left_cancel m hcop_ab.symm
  rw [hnum_div, hgcd_eq]
  set g := Nat.gcd a m
  have hlcm : Nat.lcm a m * g = a * m := Nat.lcm_mul_gcd a m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hm
  have hg_dvd : g ∣ a := Nat.gcd_dvd_left a m
  obtain ⟨k, hk⟩ := hg_dvd
  have hlcm_eq : Nat.lcm a m = k * m := by
    have : Nat.lcm a m * g = (k * m) * g := by
      rw [hlcm, hk]; ring
    exact Nat.eq_of_mul_eq_mul_right hg_pos this
  rw [hlcm_eq, Nat.mul_div_cancel k hm, hk, Nat.mul_div_cancel_left k hg_pos]

theorem OMA.solution : OMA.R_oeis_a060746_R1.H1 := by
  intro n
  constructor
  · exact ⟨((-1 : ℝ) ^ n) / (n.factorial : ℝ), isNonEulerTerm_explicit n⟩
  · have hH : 0 ≤ harmonic n := by unfold harmonic; positivity
    exact rat_div_nat_num_natAbs (harmonic n) hH n.factorial (Nat.factorial_pos n)
