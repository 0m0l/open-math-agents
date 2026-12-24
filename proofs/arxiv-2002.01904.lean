import OMAStatements.S_arxiv_2002_01904
import Mathlib

/-!
Proof of `OMA.S_arxiv_2002_01904.main`: quantum integer identities at `q = exp(2πi/r)`,
cosine geometric sum giving Hopf-link orthogonality `H² = N · I` and total quantum dimension
`∑ Δ_i² = N`, multi-edge Barrett Fourier involution/Plancherel/bound, and `r`-admissible
`Θ`/`6j` factorial nonvanishing.
-/

namespace Arxiv200201904Aux

open OMA.S_arxiv_2002_01904

private lemma sin_theta_ne_zero {r : ℕ} (hr : 3 ≤ r) :
    Real.sin (2 * Real.pi / (r : ℝ)) ≠ 0 := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < 2 * Real.pi / (r : ℝ) := by positivity
  have hlt : 2 * Real.pi / (r : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

private lemma qRoot_pow {r : ℕ} (k : ℤ) :
    qRoot r ^ k = Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I / (r : ℂ)) := by
  unfold qRoot
  rw [← Complex.exp_int_mul]
  congr 1
  ring

private lemma qRoot_pow_nat {r : ℕ} (n : ℕ) :
    qRoot r ^ n = Complex.exp (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I / (r : ℂ)) := by
  have := qRoot_pow (r := r) (n : ℤ)
  simpa using this

private lemma qRoot_pow_r {r : ℕ} (hr : 3 ≤ r) : qRoot r ^ r = 1 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [qRoot_pow_nat r]
  rw [show 2 * (Real.pi : ℂ) * (r : ℂ) * Complex.I / (r : ℂ) = 2 * Real.pi * Complex.I by
    field_simp [hrC]]
  exact Complex.exp_two_pi_mul_I

private lemma qRoot_ne_one {r : ℕ} (hr : 3 ≤ r) : qRoot r ≠ 1 := by
  intro h
  have hsin : Real.sin (2 * Real.pi / (r : ℝ)) = 0 := by
    have him := congrArg Complex.im h
    simp only [qRoot, Complex.one_im] at him
    rw [show (2 * (Real.pi : ℂ) * Complex.I / (r : ℂ)) =
        ((2 * Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im] at him
    exact him
  exact sin_theta_ne_zero hr hsin

private lemma exp_sub_exp_neg_div (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin t : ℂ) := by
  rw [Complex.exp_mul_I, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma qIntC_eq_qInt {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    qIntC r n = (qInt r n : ℂ) := by
  have hsin : Real.sin (2 * Real.pi / (r : ℝ)) ≠ 0 := sin_theta_ne_zero hr
  have hsinC : (Real.sin (2 * Real.pi / (r : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have h1 : qRoot r ^ n - qRoot r ^ (-(n : ℤ)) =
      2 * Complex.I * (Real.sin (2 * Real.pi * (n : ℝ) / (r : ℝ)) : ℂ) := by
    rw [← zpow_natCast (qRoot r) n, qRoot_pow (n : ℤ), qRoot_pow (-(n : ℤ))]
    convert exp_sub_exp_neg_div (2 * Real.pi * (n : ℝ) / (r : ℝ)) using 2
    · push_cast; ring
    · push_cast; ring
  have h2 : qRoot r - (qRoot r)⁻¹ =
      2 * Complex.I * (Real.sin (2 * Real.pi / (r : ℝ)) : ℂ) := by
    have hinv : (qRoot r)⁻¹ = qRoot r ^ (-1 : ℤ) := (zpow_neg_one (qRoot r)).symm
    have hpow1 : qRoot r = Complex.exp (2 * (Real.pi : ℂ) * ((1 : ℤ) : ℂ) * Complex.I / (r : ℂ)) := by
      simpa only [zpow_one] using qRoot_pow (r := r) 1
    rw [hinv, qRoot_pow (r := r) (-1), hpow1]
    convert exp_sub_exp_neg_div (2 * Real.pi / (r : ℝ)) using 2
    · push_cast; ring
    · push_cast; ring
  unfold qIntC qInt
  dsimp only
  rw [h1, h2]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [mul_div_mul_left _ _ h2I]
  push_cast; rfl

private lemma qInt_ne_zero {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ r - 1) :
    qInt r n ≠ 0 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < 2 * Real.pi * (n : ℝ) / (r : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hlt : 2 * Real.pi * (n : ℝ) / (r : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hrR]
    have : (n : ℝ) < r := by exact_mod_cast (by omega : n < r)
    nlinarith [Real.pi_pos]
  have hne_pi : 2 * Real.pi * (n : ℝ) / (r : ℝ) ≠ Real.pi := by
    intro h
    have hmul : 2 * (n : ℝ) = (r : ℝ) := by
      have : 2 * Real.pi * (n : ℝ) = Real.pi * (r : ℝ) := by
        rwa [div_eq_iff hrR.ne'] at h
      nlinarith [Real.pi_pos]
    have : 2 * n = r := by exact_mod_cast hmul
    rcases hodd with ⟨kr, hkr⟩; omega
  unfold qInt
  refine div_ne_zero ?_ (sin_theta_ne_zero hr)
  intro hs
  rcases lt_or_gt_of_ne hne_pi with hlt_pi | hgt_pi
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' hs
  · have hpos' : 0 < 2 * Real.pi - 2 * Real.pi * (n : ℝ) / (r : ℝ) := by linarith
    have hlt' : 2 * Real.pi - 2 * Real.pi * (n : ℝ) / (r : ℝ) < Real.pi := by linarith
    have hneg : Real.sin (2 * Real.pi - 2 * Real.pi * (n : ℝ) / (r : ℝ)) = 0 := by
      rw [Real.sin_two_pi_sub, hs, neg_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').ne' hneg

private lemma qFact_ne_zero {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) (n : ℕ) (hn : n ≤ r - 1) :
    qFact r n ≠ 0 := by
  unfold qFact
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  exact qInt_ne_zero hodd hr i hi.1 (le_trans hi.2 hn)

private lemma sum_cos_range {r : ℕ} (hr : 3 ≤ r) (m : ℤ) :
    ∑ x ∈ Finset.range r, Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ) / (r : ℝ)) =
      if (r : ℤ) ∣ m then (r : ℝ) else 0 := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  let w : ℂ := Complex.exp (((2 * Real.pi * (m : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I)
  have hsumC : ∑ x ∈ Finset.range r, w ^ x = if (r : ℤ) ∣ m then (r : ℂ) else 0 := by
    by_cases hdvd : (r : ℤ) ∣ m
    · rw [if_pos hdvd]
      rcases hdvd with ⟨k, rfl⟩
      have hw1 : w = 1 := by
        dsimp only [w]
        have : ((2 * Real.pi * (((r : ℤ) * k : ℤ) : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hrC]
        rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      simp [hw1]
    · rw [if_neg hdvd]
      have hw_ne : w ≠ 1 := by
        intro hw1
        rw [show w = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / (r : ℂ))) by
          dsimp only [w]; congr 1; push_cast; ring] at hw1
        rw [Complex.exp_eq_one_iff] at hw1
        rcases hw1 with ⟨k, hk⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        have heq : (m : ℂ) / (r : ℂ) = (k : ℂ) := by
          have : 2 * Real.pi * Complex.I * ((m : ℂ) / (r : ℂ)) =
              2 * Real.pi * Complex.I * (k : ℂ) := by rw [hk]; ring
          exact mul_left_cancel₀ h2piI this
        have hmk : (m : ℂ) = (r : ℂ) * (k : ℂ) := by
          rwa [div_eq_iff hrC, mul_comm] at heq
        have hmkZ : m = (r : ℤ) * k := by exact_mod_cast hmk
        exact hdvd ⟨k, hmkZ⟩
      have hwr : w ^ r = 1 := by
        dsimp only [w]
        rw [← Complex.exp_nat_mul]
        have : (r : ℂ) * (((2 * Real.pi * (m : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hrC]
        rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [geom_sum_eq hw_ne, hwr, sub_self, zero_div]
  have hre := congrArg Complex.re hsumC
  rw [Complex.re_sum] at hre
  have hterm : ∀ x : ℕ, (w ^ x).re = Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ) / (r : ℝ)) := by
    intro x
    dsimp only [w]
    rw [← Complex.exp_nat_mul,
      show (x : ℂ) * (((2 * Real.pi * (m : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (m : ℝ) * (x : ℝ) / (r : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hre
  by_cases hdvd : (r : ℤ) ∣ m
  · simp [hdvd] at hre ⊢; exact hre
  · simp [hdvd] at hre ⊢; exact hre

private lemma sum_cos_odd_half {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) (m : ℤ) :
    ∑ i ∈ colorSet r, Real.cos (2 * Real.pi * (m : ℝ) * ((i + 1 : ℕ) : ℝ) / (r : ℝ)) =
      ((if (r : ℤ) ∣ m then (r : ℝ) else 0) - 1) / 2 := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  let O : Finset ℕ := (Finset.range r).filter Odd
  let E : Finset ℕ := (Finset.range r).filter (fun x => x ≠ 0 ∧ Even x)
  have hO_eq : ∑ i ∈ colorSet r,
      Real.cos (2 * Real.pi * (m : ℝ) * ((i + 1 : ℕ) : ℝ) / (r : ℝ)) =
      ∑ c ∈ O, Real.cos (2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ)) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [colorSet, Finset.mem_filter, Finset.mem_range] at hi
      simp only [O, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rcases hi.2 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro c hc
      simp only [O, Finset.mem_filter, Finset.mem_range] at hc
      rcases hc.2 with ⟨k, hk⟩
      refine ⟨c - 1, ?_, by omega⟩
      simp only [colorSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨k, by omega⟩⟩
    · intro _ _; rfl
  have hE_eq : ∑ c ∈ E, Real.cos (2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ)) =
      ∑ c ∈ O, Real.cos (2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ)) := by
    refine Finset.sum_bij (fun c _ => r - c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [E, Finset.mem_filter, Finset.mem_range] at hc
      simp only [O, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rcases hodd with ⟨kr, hkr⟩
      rcases hc.2.2 with ⟨kc, hkc⟩
      exact ⟨kr - kc, by omega⟩
    · intro c₁ hc₁ c₂ hc₂ h
      simp only [E, Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
      omega
    · intro c hc
      simp only [O, Finset.mem_filter, Finset.mem_range] at hc
      rcases hodd with ⟨kr, hkr⟩
      rcases hc.2 with ⟨kc, hkc⟩
      refine ⟨r - c, ?_, by omega⟩
      simp only [E, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, ⟨kr - kc, by omega⟩⟩
    · intro c hc
      simp only [E, Finset.mem_filter, Finset.mem_range] at hc
      have hcast : ((r - c : ℕ) : ℝ) = (r : ℝ) - (c : ℝ) := Nat.cast_sub hc.1.le
      rw [hcast, show 2 * Real.pi * (m : ℝ) * ((r : ℝ) - (c : ℝ)) / (r : ℝ) =
        (m : ℝ) * (2 * Real.pi) - 2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ) by
          field_simp [hrR]]
      rw [Real.cos_sub, show Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 by
        simpa [mul_comm] using Real.cos_int_mul_two_pi m,
        show Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 by
        rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi (2 * m)]
      ring
  have hpart : ∑ x ∈ Finset.range r,
      Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ) / (r : ℝ)) =
      1 + (∑ c ∈ O, Real.cos (2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ))) +
          (∑ c ∈ E, Real.cos (2 * Real.pi * (m : ℝ) * (c : ℝ) / (r : ℝ))) := by
    have hdisj : Disjoint O E := by
      rw [Finset.disjoint_left]
      intro x hxO hxE
      simp only [O, E, Finset.mem_filter] at hxO hxE
      rcases hxO.2 with ⟨a, ha⟩
      rcases hxE.2.2 with ⟨b, hb⟩
      omega
    have h0n : (0 : ℕ) ∉ O ∪ E := by
      simp only [O, E, Finset.mem_union, Finset.mem_filter, Finset.mem_range, not_or]
      constructor
      · intro h; rcases h.2 with ⟨a, ha⟩; omega
      · intro h; exact h.2.1 rfl
    have hunion : Finset.range r = insert 0 (O ∪ E) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, O, E, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          rcases Nat.even_or_odd x with he | ho
          · exact Or.inr ⟨hx, hx0, he⟩
          · exact Or.inl ⟨hx, ho⟩
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> omega
    rw [hunion, Finset.sum_insert h0n, Finset.sum_union hdisj]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    ring
  rw [sum_cos_range hr m, hE_eq] at hpart
  rw [hO_eq]
  linarith

private lemma hopfMat_orth {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (i : ℕ) (hi : i ∈ colorSet r) (j : ℕ) (hj : j ∈ colorSet r) :
    ∑ k ∈ colorSet r, hopfMat r i k * hopfMat r k j =
      if i = j then totalDim r else 0 := by
  have hsin := sin_theta_ne_zero hr
  let md : ℤ := (i : ℤ) - (j : ℤ)
  let ms : ℤ := (i : ℤ) + (j : ℤ) + 2
  have hterm : ∀ k ∈ colorSet r,
      hopfMat r i k * hopfMat r k j =
        (Real.cos (2 * Real.pi * (md : ℝ) * ((k + 1 : ℕ) : ℝ) / (r : ℝ)) -
         Real.cos (2 * Real.pi * (ms : ℝ) * ((k + 1 : ℕ) : ℝ) / (r : ℝ))) /
        (2 * Real.sin (2 * Real.pi / (r : ℝ)) ^ 2) := by
    intro k hk
    simp only [colorSet, Finset.mem_filter] at hi hj hk
    have hev1 : Even (i + k) := hi.2.add hk.2
    have hev2 : Even (k + j) := hk.2.add hj.2
    simp only [hopfMat, qInt, hev1.neg_one_pow, hev2.neg_one_pow, one_mul]
    have htrig : ∀ A B : ℝ, Real.sin A * Real.sin B = (Real.cos (A - B) - Real.cos (A + B)) / 2 := by
      intro A B; rw [Real.cos_sub, Real.cos_add]; ring
    have hmul :
        (Real.sin (2 * Real.pi * (((i + 1) * (k + 1) : ℕ) : ℝ) / (r : ℝ)) /
          Real.sin (2 * Real.pi / (r : ℝ))) *
        (Real.sin (2 * Real.pi * (((k + 1) * (j + 1) : ℕ) : ℝ) / (r : ℝ)) /
          Real.sin (2 * Real.pi / (r : ℝ))) =
        (Real.sin (2 * Real.pi * (((i + 1) * (k + 1) : ℕ) : ℝ) / (r : ℝ)) *
          Real.sin (2 * Real.pi * (((k + 1) * (j + 1) : ℕ) : ℝ) / (r : ℝ))) /
          Real.sin (2 * Real.pi / (r : ℝ)) ^ 2 := by ring
    rw [hmul, htrig]
    have hA : 2 * Real.pi * (((i + 1) * (k + 1) : ℕ) : ℝ) / (r : ℝ) -
        2 * Real.pi * (((k + 1) * (j + 1) : ℕ) : ℝ) / (r : ℝ) =
        2 * Real.pi * (md : ℝ) * ((k + 1 : ℕ) : ℝ) / (r : ℝ) := by
      dsimp only [md]; push_cast; ring
    have hB : 2 * Real.pi * (((i + 1) * (k + 1) : ℕ) : ℝ) / (r : ℝ) +
        2 * Real.pi * (((k + 1) * (j + 1) : ℕ) : ℝ) / (r : ℝ) =
        2 * Real.pi * (ms : ℝ) * ((k + 1 : ℕ) : ℝ) / (r : ℝ) := by
      dsimp only [ms]; push_cast; ring
    rw [hA, hB]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_cos_odd_half hodd hr md, sum_cos_odd_half hodd hr ms]
  simp only [colorSet, Finset.mem_filter, Finset.mem_range] at hi hj
  have hdvd_diff : (r : ℤ) ∣ md ↔ i = j := by
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [md] at ht
      have ht0 : t = 0 := by
        have hlt : -((r : ℤ)) < (r : ℤ) * t := by omega
        have hgt : (r : ℤ) * t < (r : ℤ) := by omega
        nlinarith
      rw [ht0, mul_zero] at ht; omega
    · rintro rfl; exact ⟨0, by dsimp only [md]; ring⟩
  have hndvd_sum : ¬ (r : ℤ) ∣ ms := by
    rintro ⟨t, ht⟩
    dsimp only [ms] at ht
    rcases hi.2 with ⟨ai, hai⟩
    rcases hj.2 with ⟨aj, haj⟩
    rcases hodd with ⟨kr, hkr⟩
    have ht_val : t = 1 := by
      have hgt : 0 < (r : ℤ) * t := by omega
      have hlt : (r : ℤ) * t < 2 * (r : ℤ) := by omega
      nlinarith
    rw [ht_val, mul_one] at ht; omega
  simp only [hdvd_diff, hndvd_sum]
  by_cases hij : i = j
  · simp [hij, totalDim]; ring
  · simp [hij]

private lemma fourier_prod_orth {r m : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (c₁ : Fin m → ℕ) (hc₁ : c₁ ∈ colorings r m) (c₂ : Fin m → ℕ) (hc₂ : c₂ ∈ colorings r m) :
    ∑ k ∈ colorings r m, (∏ e : Fin m, hopfMat r (c₁ e) (k e) * hopfMat r (k e) (c₂ e)) =
      if c₁ = c₂ then totalDim r ^ m else 0 := by
  have hc₁' : ∀ e, c₁ e ∈ colorSet r := by simpa [colorings, Fintype.mem_piFinset] using hc₁
  have hc₂' : ∀ e, c₂ e ∈ colorSet r := by simpa [colorings, Fintype.mem_piFinset] using hc₂
  have hprod' :
      ∏ e : Fin m, ∑ j ∈ colorSet r, hopfMat r (c₁ e) j * hopfMat r j (c₂ e) =
        ∑ k ∈ colorings r m, ∏ e : Fin m, hopfMat r (c₁ e) (k e) * hopfMat r (k e) (c₂ e) := by
    have := Finset.prod_univ_sum (t := fun _ : Fin m => colorSet r)
      (f := fun (e : Fin m) (j : ℕ) => hopfMat r (c₁ e) j * hopfMat r j (c₂ e))
    simpa [colorings] using this
  rw [← hprod']
  have hstep : ∀ e : Fin m,
      ∑ j ∈ colorSet r, hopfMat r (c₁ e) j * hopfMat r j (c₂ e) =
        if c₁ e = c₂ e then totalDim r else 0 :=
    fun e => hopfMat_orth hodd hr (c₁ e) (hc₁' e) (c₂ e) (hc₂' e)
  simp_rw [hstep]
  by_cases heq : c₁ = c₂
  · subst heq; simp
  · rw [if_neg heq]
    have hex : ∃ e : Fin m, c₁ e ≠ c₂ e := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex with ⟨e₀, he₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])

private lemma admissible_triple_facts {r a b c : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (h : isAdmissibleTriple r a b c) :
    qFact r ((a + b - c) / 2) ≠ 0 ∧
    qFact r ((a - b + c) / 2) ≠ 0 ∧
    qFact r ((b + c - a) / 2) ≠ 0 ∧
    qTheta r a b c ≠ 0 := by
  rcases h with ⟨ha, hb, hc, _, hsum, h1, h2, h3⟩
  simp only [colorSet, Finset.mem_filter, Finset.mem_range] at ha hb hc
  have hd1 : qFact r ((a + b - c) / 2) ≠ 0 := qFact_ne_zero hodd hr _ (by omega)
  have hd2 : qFact r ((a - b + c) / 2) ≠ 0 := qFact_ne_zero hodd hr _ (by omega)
  have hd3 : qFact r ((b + c - a) / 2) ≠ 0 := qFact_ne_zero hodd hr _ (by omega)
  have hnum : qFact r ((a + b + c) / 2 + 1) ≠ 0 := qFact_ne_zero hodd hr _ (by omega)
  refine ⟨hd1, hd2, hd3, ?_⟩
  unfold qTheta
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hnum)
    (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)

private lemma admissible_six_facts {r n₁ n₂ n₃ n₄ n₅ n₆ : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (h : isAdmissibleSix r n₁ n₂ n₃ n₄ n₅ n₆) :
    let T₁ := (n₁ + n₂ + n₃) / 2
    let T₂ := (n₁ + n₅ + n₆) / 2
    let T₃ := (n₂ + n₄ + n₆) / 2
    let T₄ := (n₃ + n₄ + n₅) / 2
    let Q₁ := (n₁ + n₂ + n₄ + n₅) / 2
    let Q₂ := (n₁ + n₃ + n₄ + n₆) / 2
    let Q₃ := (n₂ + n₃ + n₅ + n₆) / 2
    let Tmax := max (max T₁ T₂) (max T₃ T₄)
    let Qmin := min (min Q₁ Q₂) Q₃
    Tmax ≤ Qmin ∧
    (∀ z : ℕ, Tmax ≤ z → z ≤ Qmin →
      qFact r (z - T₁) ≠ 0 ∧ qFact r (z - T₂) ≠ 0 ∧
      qFact r (z - T₃) ≠ 0 ∧ qFact r (z - T₄) ≠ 0 ∧
      qFact r (Q₁ - z) ≠ 0 ∧ qFact r (Q₂ - z) ≠ 0 ∧ qFact r (Q₃ - z) ≠ 0) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases h1 with ⟨hn1, hn2, hn3, he1, hs1, h1a, h1b, h1c⟩
  rcases h2 with ⟨_, hn5, hn6, he2, hs2, h2a, h2b, h2c⟩
  rcases h3 with ⟨_, hn4, _, he3, hs3, h3a, h3b, h3c⟩
  rcases h4 with ⟨_, _, _, he4, hs4, h4a, h4b, h4c⟩
  simp only [colorSet, Finset.mem_filter, Finset.mem_range] at hn1 hn2 hn3 hn4 hn5 hn6
  rcases he1 with ⟨a1, ha1⟩
  rcases he2 with ⟨a2, ha2⟩
  rcases he3 with ⟨a3, ha3⟩
  rcases he4 with ⟨a4, ha4⟩
  dsimp only
  have hTQ : max (max ((n₁ + n₂ + n₃) / 2) ((n₁ + n₅ + n₆) / 2))
      (max ((n₂ + n₄ + n₆) / 2) ((n₃ + n₄ + n₅) / 2)) ≤
      min (min ((n₁ + n₂ + n₄ + n₅) / 2) ((n₁ + n₃ + n₄ + n₆) / 2))
      ((n₂ + n₃ + n₅ + n₆) / 2) := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      refine le_min (le_min ?_ ?_) ?_ <;> omega
  refine ⟨hTQ, ?_⟩
  intro z hz1 hz2
  have hzT1 : (n₁ + n₂ + n₃) / 2 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz1
  have hzT2 : (n₁ + n₅ + n₆) / 2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz1
  have hzT3 : (n₂ + n₄ + n₆) / 2 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz1
  have hzT4 : (n₃ + n₄ + n₅) / 2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz1
  have hzQ1 : z ≤ (n₁ + n₂ + n₄ + n₅) / 2 := le_trans hz2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hzQ2 : z ≤ (n₁ + n₃ + n₄ + n₆) / 2 := le_trans hz2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hzQ3 : z ≤ (n₂ + n₃ + n₅ + n₆) / 2 := le_trans hz2 (min_le_right _ _)
  have hb1 : z - (n₁ + n₂ + n₃) / 2 ≤ r - 1 := by omega
  have hb2 : z - (n₁ + n₅ + n₆) / 2 ≤ r - 1 := by omega
  have hb3 : z - (n₂ + n₄ + n₆) / 2 ≤ r - 1 := by omega
  have hb4 : z - (n₃ + n₄ + n₅) / 2 ≤ r - 1 := by omega
  have hb5 : (n₁ + n₂ + n₄ + n₅) / 2 - z ≤ r - 1 := by omega
  have hb6 : (n₁ + n₃ + n₄ + n₆) / 2 - z ≤ r - 1 := by omega
  have hb7 : (n₂ + n₃ + n₅ + n₆) / 2 - z ≤ r - 1 := by omega
  exact ⟨qFact_ne_zero hodd hr _ hb1, qFact_ne_zero hodd hr _ hb2,
    qFact_ne_zero hodd hr _ hb3, qFact_ne_zero hodd hr _ hb4,
    qFact_ne_zero hodd hr _ hb5, qFact_ne_zero hodd hr _ hb6,
    qFact_ne_zero hodd hr _ hb7⟩

private lemma main_for (r : ℕ) (hodd : Odd r) (hr : 3 ≤ r) :
    qRoot r ≠ 1 ∧
    qRoot r ^ r = 1 ∧
    Real.sin (2 * Real.pi / (r : ℝ)) ≠ 0 ∧
    0 < totalDim r ∧
    (∀ n : ℕ, qIntC r n = (qInt r n : ℂ)) ∧
    qInt r 1 = 1 ∧
    qInt r r = 0 ∧
    (∀ n : ℕ, n ≤ r → qInt r (r - n) = -qInt r n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ r - 1 → qInt r n ≠ 0) ∧
    (∑ i ∈ colorSet r, qDelta r i ^ 2 = totalDim r) ∧
    (∀ i j : ℕ, hopfMat r i j = hopfMat r j i) ∧
    (∀ i : ℕ, hopfMat r i 0 = qDelta r i) ∧
    (∀ i ∈ colorSet r, ∀ j ∈ colorSet r,
      ∑ k ∈ colorSet r, hopfMat r i k * hopfMat r k j =
        if i = j then totalDim r else 0) ∧
    (∀ (m : ℕ) (f : (Fin m → ℕ) → ℝ),
      (∀ c ∈ colorings r m,
        barrettFourier r m (barrettFourier r m f) c = totalDim r ^ m * f c) ∧
      (∑ c ∈ colorings r m, barrettFourier r m f c ^ 2 =
        totalDim r ^ m * ∑ c ∈ colorings r m, f c ^ 2) ∧
      (∀ (g₀ : ℤ) (M : ℝ), 0 ≤ M →
        (∀ c' ∈ colorings r m,
          |totalDim r ^ (-g₀) * barrettFourier r m f c'| ≤ M) →
        ∀ c ∈ colorings r m,
          f c ^ 2 ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) * ((colorSet r).card : ℝ) ^ m * M ^ 2)) ∧
    (∀ a b c : ℕ, isAdmissibleTriple r a b c →
      qFact r ((a + b - c) / 2) ≠ 0 ∧
      qFact r ((a - b + c) / 2) ≠ 0 ∧
      qFact r ((b + c - a) / 2) ≠ 0 ∧
      qTheta r a b c ≠ 0) ∧
    (∀ n₁ n₂ n₃ n₄ n₅ n₆ : ℕ, isAdmissibleSix r n₁ n₂ n₃ n₄ n₅ n₆ →
      let T₁ := (n₁ + n₂ + n₃) / 2
      let T₂ := (n₁ + n₅ + n₆) / 2
      let T₃ := (n₂ + n₄ + n₆) / 2
      let T₄ := (n₃ + n₄ + n₅) / 2
      let Q₁ := (n₁ + n₂ + n₄ + n₅) / 2
      let Q₂ := (n₁ + n₃ + n₄ + n₆) / 2
      let Q₃ := (n₂ + n₃ + n₅ + n₆) / 2
      let Tmax := max (max T₁ T₂) (max T₃ T₄)
      let Qmin := min (min Q₁ Q₂) Q₃
      Tmax ≤ Qmin ∧
      (∀ z : ℕ, Tmax ≤ z → z ≤ Qmin →
        qFact r (z - T₁) ≠ 0 ∧ qFact r (z - T₂) ≠ 0 ∧
        qFact r (z - T₃) ≠ 0 ∧ qFact r (z - T₄) ≠ 0 ∧
        qFact r (Q₁ - z) ≠ 0 ∧ qFact r (Q₂ - z) ≠ 0 ∧ qFact r (Q₃ - z) ≠ 0)) := by
  have hsin := sin_theta_ne_zero hr
  have hN_pos : 0 < totalDim r := by
    unfold totalDim
    have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hsq : 0 < Real.sin (2 * Real.pi / (r : ℝ)) ^ 2 := sq_pos_of_ne_zero hsin
    positivity
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hsym : ∀ i j : ℕ, hopfMat r i j = hopfMat r j i := fun i j => by
    simp only [hopfMat, add_comm, mul_comm]
  have h0 : ∀ i : ℕ, hopfMat r i 0 = qDelta r i := fun i => by
    simp only [hopfMat, qDelta, add_zero, zero_add, mul_one]
  have htot : ∑ i ∈ colorSet r, qDelta r i ^ 2 = totalDim r := by
    have h0mem : (0 : ℕ) ∈ colorSet r := by
      simp only [colorSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨0, rfl⟩⟩
    have horth := hopfMat_orth hodd hr 0 h0mem 0 h0mem
    simp only [↓reduceIte] at horth
    rw [← horth]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsym 0 k, h0 k, sq]
  refine ⟨qRoot_ne_one hr, qRoot_pow_r hr, hsin, hN_pos, qIntC_eq_qInt hr, ?_, ?_, ?_,
    qInt_ne_zero hodd hr, htot, hsym, h0, hopfMat_orth hodd hr, ?_,
    fun _ _ _ h => admissible_triple_facts hodd hr h,
    fun _ _ _ _ _ _ h => admissible_six_facts hodd hr h⟩
  · simp [qInt, hsin]
  · simp only [qInt]
    rw [show 2 * Real.pi * (r : ℝ) / (r : ℝ) = 2 * Real.pi by field_simp [hrR],
      Real.sin_two_pi, zero_div]
  · intro n hn
    unfold qInt
    rw [Nat.cast_sub hn, show 2 * Real.pi * ((r : ℝ) - (n : ℝ)) / (r : ℝ) =
      2 * Real.pi - 2 * Real.pi * (n : ℝ) / (r : ℝ) by field_simp [hrR],
      Real.sin_two_pi_sub, neg_div]
  · intro m f
    have hinv : ∀ c ∈ colorings r m,
        barrettFourier r m (barrettFourier r m f) c = totalDim r ^ m * f c := by
      intro c hc
      calc barrettFourier r m (barrettFourier r m f) c
          = ∑ c' ∈ colorings r m,
              (∑ c₁ ∈ colorings r m, f c₁ * ∏ e : Fin m, hopfMat r (c₁ e) (c' e)) *
              (∏ e : Fin m, hopfMat r (c' e) (c e)) := rfl
        _ = ∑ c' ∈ colorings r m, ∑ c₁ ∈ colorings r m,
              f c₁ * (∏ e : Fin m, hopfMat r (c₁ e) (c' e) * hopfMat r (c' e) (c e)) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [mul_assoc, Finset.prod_mul_distrib]
        _ = ∑ c₁ ∈ colorings r m, f c₁ *
              ∑ c' ∈ colorings r m,
                (∏ e : Fin m, hopfMat r (c₁ e) (c' e) * hopfMat r (c' e) (c e)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ => (Finset.mul_sum ..).symm
        _ = ∑ c₁ ∈ colorings r m, f c₁ * (if c₁ = c then totalDim r ^ m else 0) := by
            refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
            rw [fourier_prod_orth hodd hr c₁ hc₁ c hc]
        _ = totalDim r ^ m * f c := by
            simp [hc, mul_comm]
    have hplanch : ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2 =
        totalDim r ^ m * ∑ c ∈ colorings r m, f c ^ 2 := by
      calc ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2
          = ∑ c' ∈ colorings r m,
              (∑ c₁ ∈ colorings r m, f c₁ * ∏ e, hopfMat r (c₁ e) (c' e)) *
              (∑ c₂ ∈ colorings r m, f c₂ * ∏ e, hopfMat r (c' e) (c₂ e)) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [sq]
            congr 1
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            congr 1
            exact Finset.prod_congr rfl fun e _ => hsym _ _
        _ = ∑ c₁ ∈ colorings r m, ∑ c₂ ∈ colorings r m, f c₁ * f c₂ *
              ∑ c' ∈ colorings r m, ∏ e, hopfMat r (c₁ e) (c' e) * hopfMat r (c' e) (c₂ e) := by
            have h1 : ∀ c' ∈ colorings r m,
                (∑ c₁ ∈ colorings r m, f c₁ * ∏ e, hopfMat r (c₁ e) (c' e)) *
                (∑ c₂ ∈ colorings r m, f c₂ * ∏ e, hopfMat r (c' e) (c₂ e)) =
                ∑ c₁ ∈ colorings r m, ∑ c₂ ∈ colorings r m, f c₁ * f c₂ *
                  ∏ e, hopfMat r (c₁ e) (c' e) * hopfMat r (c' e) (c₂ e) := by
              intro c' _
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c₂ _ => ?_
              rw [Finset.prod_mul_distrib]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c₂ _ => (Finset.mul_sum ..).symm
        _ = ∑ c₁ ∈ colorings r m, ∑ c₂ ∈ colorings r m, f c₁ * f c₂ *
              (if c₁ = c₂ then totalDim r ^ m else 0) := by
            refine Finset.sum_congr rfl fun c₁ hc₁ =>
              Finset.sum_congr rfl fun c₂ hc₂ => ?_
            rw [fourier_prod_orth hodd hr c₁ hc₁ c₂ hc₂]
        _ = totalDim r ^ m * ∑ c₁ ∈ colorings r m, f c₁ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
            simp [hc₁]; ring
    refine ⟨hinv, hplanch, ?_⟩
    intro g₀ M hM hbd c hc
    have hcard : (colorings r m).card = (colorSet r).card ^ m := by
      simp [colorings, Fintype.card_fin]
    have hsum_bd :
        totalDim r ^ (-2 * g₀) * ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2 ≤
          ((colorSet r).card : ℝ) ^ m * M ^ 2 := by
      calc totalDim r ^ (-2 * g₀) * ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2
          = ∑ c' ∈ colorings r m, (totalDim r ^ (-g₀) * barrettFourier r m f c') ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [mul_pow, ← zpow_natCast (totalDim r ^ (-g₀)) 2, ← zpow_mul]
            ring_nf
        _ ≤ ∑ _c' ∈ colorings r m, M ^ 2 := by
            refine Finset.sum_le_sum fun c' hc' => ?_
            have hle := hbd c' hc'
            rw [← sq_abs (totalDim r ^ (-g₀) * barrettFourier r m f c')]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = ((colorSet r).card : ℝ) ^ m * M ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; rfl
    have hsingle : f c ^ 2 ≤ ∑ c₁ ∈ colorings r m, f c₁ ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hc
    have hpos_pow : 0 < totalDim r ^ (2 * g₀ - (m : ℤ)) := zpow_pos hN_pos _
    have hsum_f : f c ^ 2 ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) *
        (totalDim r ^ (-2 * g₀) * ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2) := by
      rw [hplanch]
      have hfac : totalDim r ^ (2 * g₀ - (m : ℤ)) *
          (totalDim r ^ (-2 * g₀) * totalDim r ^ m) = 1 := by
        rw [← zpow_natCast (totalDim r) m, ← mul_assoc, ← zpow_add₀ hN_pos.ne',
          ← zpow_add₀ hN_pos.ne',
          show (2 * g₀ - (m : ℤ)) + (-2 * g₀) + (m : ℤ) = 0 by ring, zpow_zero]
      calc f c ^ 2 = 1 * f c ^ 2 := (one_mul _).symm
        _ ≤ 1 * ∑ c₁ ∈ colorings r m, f c₁ ^ 2 := by linarith
        _ = totalDim r ^ (2 * g₀ - (m : ℤ)) *
            (totalDim r ^ (-2 * g₀) * (totalDim r ^ m * ∑ c₁ ∈ colorings r m, f c₁ ^ 2)) := by
              rw [← hfac]; ring
    calc f c ^ 2
        ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) *
          (totalDim r ^ (-2 * g₀) * ∑ c' ∈ colorings r m, barrettFourier r m f c' ^ 2) := hsum_f
      _ ≤ totalDim r ^ (2 * g₀ - (m : ℤ)) * (((colorSet r).card : ℝ) ^ m * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd hpos_pow.le
      _ = totalDim r ^ (2 * g₀ - (m : ℤ)) * ((colorSet r).card : ℝ) ^ m * M ^ 2 := by ring

end Arxiv200201904Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01904.main :=
  fun r hodd hr => Arxiv200201904Aux.main_for r hodd hr
