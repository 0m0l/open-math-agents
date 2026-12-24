import OMAStatements.S_mo_468032
-- Problem: Uniform bound |J_ν(x)| ≤ 1 for Bessel functions (MathOverflow 468032)
-- Upstream: lefttosolve statements/mo-468032.lean (declaration OMA.S_mo_468032.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Proof: Hansen's identity J_0² + 2 Σ_{k≥1} J_k² = 1 gives |J_n| ≤ 1 for integer n (coefficient
-- identity of the Cauchy square of the series, Chu–Vandermonde). Neumann's product formula
-- J_ν(x)² = (1/π) ∫_0^1 J_{2ν}(2x√t) t^(-1/2) (1-t)^(-1/2) dt (C. Neumann; Watson, Treatise §5.43)
-- transfers the bound from order 2ν to order ν, hence to all dyadic orders n/2^k, and continuity of
-- ν ↦ J_ν(x) gives all ν ≥ 0. (The classical proof, Lommel 1886 / Watson §13.42 eq. (10), uses
-- Lommel's sum J_ν² + 2 Σ J_{ν+k}² and the Weber–Schafheitlin integral instead.)

namespace OMA.P_mo_468032
open OMA.S_mo_468032 Real Finset Filter Topology

/-- `m! ≤ 2 Γ(m + ν + 1)` for `ν ≥ 0`. -/
theorem gamma_lower (m : ℕ) (ν : ℝ) (hν : 0 ≤ ν) :
    (m.factorial : ℝ) ≤ 2 * Real.Gamma ((m : ℝ) + ν + 1) := by
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
    have h3 : 1 ≤ Real.Gamma (ν + 1 + 1) := by
      have := mono (a := 2) (b := ν + 1 + 1) (by simp) (by simp; linarith) (by linarith)
      rwa [Real.Gamma_two] at this
    rcases le_or_gt 1 ν with h1 | h1
    · have := mono (a := 2) (b := ν + 1) (by simp) (by simp; linarith) (by linarith)
      rw [Real.Gamma_two] at this
      linarith
    rw [Real.Gamma_add_one (by linarith)] at h3
    nlinarith [Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mono (a := (m : ℝ) + 1) (b := (m : ℝ) + ν + 1) (by simp; linarith)
      (by simp; linarith) (by linarith)
    rw [Real.Gamma_nat_eq_factorial] at this
    have := Real.Gamma_pos_of_pos (show 0 < (m : ℝ) + ν + 1 by linarith)
    linarith

/-- The series coefficient `(-1)^m / (m! Γ(m+ν+1))`. -/
theorem abs_coeff_le (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    |(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))| ≤
      2 / (m.factorial : ℝ) := by
  have hf : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  have hg := gamma_lower m ν hν
  have hG := Real.Gamma_pos_of_pos (show 0 < (m : ℝ) + ν + 1 by positivity)
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem rpow_split {y : ℝ} (hy : 0 ≤ y) (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    y ^ (2 * (m : ℝ) + ν) = (y ^ 2) ^ m * y ^ ν := by
  rw [Real.rpow_add_of_nonneg hy (by positivity) hν]
  congr 1
  rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]

theorem abs_term_le (m : ℕ) {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) :
    |(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (x / 2) ^ (2 * (m : ℝ) + ν)|
      ≤ 2 * (x / 2) ^ ν * (((x / 2) ^ 2) ^ m / m.factorial) := by
  rw [abs_mul, rpow_split (by positivity) m hν,
    abs_of_nonneg (a := ((x / 2) ^ 2) ^ m * (x / 2) ^ ν) (by positivity)]
  have := abs_coeff_le m hν
  calc _ ≤ 2 / (m.factorial : ℝ) * (((x / 2) ^ 2) ^ m * (x / 2) ^ ν) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

theorem summable_term {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) :
    Summable (fun m : ℕ => ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
      (x / 2) ^ (2 * (m : ℝ) + ν)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => abs_term_le m hν hx)
    ((Real.summable_pow_div_factorial _).mul_left _)

theorem abs_besselJ_zero {ν : ℝ} (hν : 0 ≤ ν) : |besselJ ν 0| ≤ 1 := by
  unfold besselJ
  rw [tsum_eq_single 0 (fun m hm => by
    rw [zero_div, Real.zero_rpow (by positivity : (2 * (m : ℝ) + ν) ≠ 0), mul_zero])]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
    zero_add, zero_div]
  rcases hν.eq_or_lt with rfl | h
  · simp
  · rw [Real.zero_rpow h.ne', mul_zero, abs_zero]; norm_num

/-- Continuity of `ν ↦ J_ν(x)` along sequences, for fixed `x > 0`. -/
theorem tendsto_besselJ_order {x : ℝ} (hx : 0 < x) {ν : ℝ} (hν : 0 ≤ ν) {s : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hs : Tendsto s atTop (𝓝 ν)) :
    Tendsto (fun k => besselJ (s k) x) atTop (𝓝 (besselJ ν x)) := by
  unfold besselJ
  set C : ℝ := max 1 ((x / 2) ^ (ν + 1))
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m => 2 * C * (((x / 2) ^ 2) ^ m / m.factorial))
    ((Real.summable_pow_div_factorial _).mul_left _) (fun m => ?_) ?_
  · have hG : ContinuousAt Real.Gamma ((m : ℝ) + ν + 1) :=
      (Real.differentiableAt_Gamma (fun k => by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        intro h; linarith)).continuousAt
    have hGpos := Real.Gamma_pos_of_pos (show 0 < (m : ℝ) + ν + 1 by positivity)
    have h1 : Tendsto (fun k => Real.Gamma ((m : ℝ) + s k + 1)) atTop
        (𝓝 (Real.Gamma ((m : ℝ) + ν + 1))) :=
      hG.tendsto.comp ((hs.const_add _).add_const _)
    have h2 : Tendsto (fun k => (x / 2) ^ (2 * (m : ℝ) + s k)) atTop
        (𝓝 ((x / 2) ^ (2 * (m : ℝ) + ν))) :=
      ((Real.continuousAt_const_rpow (by positivity : (x / 2) ≠ 0)).tendsto).comp
        (hs.const_add _)
    exact ((tendsto_const_nhds.div (tendsto_const_nhds.mul h1)
      (mul_ne_zero (by positivity) hGpos.ne'))).mul h2
  · filter_upwards [hs.eventually (gt_mem_nhds (show ν < ν + 1 by linarith))] with k hk m
    refine (abs_term_le m (hs0 k) hx.le).trans ?_
    have hxs : (x / 2) ^ s k ≤ C := by
      rcases le_or_gt 1 (x / 2) with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h hk.le).trans (le_max_right _ _)
      · exact (Real.rpow_le_one (by positivity) h.le (hs0 k)).trans (le_max_left _ _)
    gcongr

end OMA.P_mo_468032

namespace OMA.P_mo_468032
open OMA.S_mo_468032 Real Finset Filter Topology Polynomial

/-- `Γ(y + n) = (y+n-1)(y+n-2)⋯y · Γ(y)` (falling factorial as a `descPochhammer` value). -/
theorem gamma_add_nat_desc (n : ℕ) : ∀ y : ℝ, 0 < y →
    Real.Gamma (y + n) = (descPochhammer ℤ n).smeval (y + n - 1) * Real.Gamma y := by
  induction n with
  | zero => intro y _; simp [descPochhammer_zero, smeval_one]
  | succ n ih =>
    intro y hy
    have h := ih (y + 1) (by linarith)
    rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast]
    rw [show y + ((n + 1 : ℕ) : ℝ) = (y + 1) + n by push_cast; ring, h,
      Real.Gamma_add_one hy.ne']
    simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
    push_cast
    ring_nf

/-- The Cauchy-product coefficient of `J_ν²` (Chu–Vandermonde for falling factorials). -/
theorem cauchy_coeff (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) :
    ∑ ij ∈ antidiagonal N, 1 / ((ij.1.factorial : ℝ) * Real.Gamma ((ij.1 : ℝ) + ν + 1) *
      ((ij.2.factorial : ℝ) * Real.Gamma ((ij.2 : ℝ) + ν + 1))) =
    Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1) *
      Real.Gamma ((N : ℝ) + ν + 1) ^ 2) := by
  set a : ℝ := (N : ℝ) + ν with ha
  have hG2 := gamma_add_nat_desc N ((N : ℝ) + 2 * ν + 1) (by positivity)
  rw [show (N : ℝ) + 2 * ν + 1 + N = 2 * (N : ℝ) + 2 * ν + 1 by ring,
    show 2 * (N : ℝ) + 2 * ν + 1 - 1 = a + a by rw [ha]; ring] at hG2
  have hGa := Real.Gamma_pos_of_pos (show 0 < a + 1 by positivity)
  have hGN := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) + 2 * ν + 1 by positivity)
  rw [hG2, Ring.descPochhammer_smeval_add N (Commute.refl a), sum_mul, sum_div]
  refine sum_congr rfl (fun ij hij => ?_)
  obtain ⟨i, j⟩ := ij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  simp only at hij ⊢
  have hGi := Real.Gamma_pos_of_pos (show 0 < (i : ℝ) + ν + 1 by positivity)
  have hGj := Real.Gamma_pos_of_pos (show 0 < (j : ℝ) + ν + 1 by positivity)
  have e1 := gamma_add_nat_desc j ((i : ℝ) + ν + 1) (by positivity)
  have e2 := gamma_add_nat_desc i ((j : ℝ) + ν + 1) (by positivity)
  have hN : (N : ℝ) = i + j := by rw [← hij]; push_cast; ring
  rw [show (i : ℝ) + ν + 1 + j = a + 1 by rw [ha, hN]; ring,
    show a + 1 - 1 = a by ring] at e1
  rw [show (j : ℝ) + ν + 1 + i = a + 1 by rw [ha, hN]; ring,
    show a + 1 - 1 = a by ring] at e2
  have hc : ((N.choose i : ℕ) : ℝ) * i.factorial * j.factorial = N.factorial := by
    rw [← hij, Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hdj : 0 < (descPochhammer ℤ j).smeval a := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hGi.le]
  have hdi : 0 < (descPochhammer ℤ i).smeval a := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hGj.le]
  rw [sq, ← hc]
  nth_rewrite 1 [e1]
  rw [e2]
  have : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have : (0 : ℝ) < N.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp
  try rw [nsmul_eq_mul]
  try ring

/-- Cauchy square: `J_ν(x)² = Σ_N (-1)^N K_N(ν) (x/2)^(2N+2ν)`. -/
theorem hasSum_sq_besselJ (ν x : ℝ) (hν : 0 ≤ ν) (hx : 0 < x) :
    HasSum (fun N : ℕ => (-1 : ℝ) ^ N *
      (Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1) *
        Real.Gamma ((N : ℝ) + ν + 1) ^ 2)) * (x / 2) ^ (2 * (N : ℝ) + 2 * ν)) (besselJ ν x ^ 2) := by
  set f : ℕ → ℝ := fun m => (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
    (x / 2) ^ (2 * (m : ℝ) + ν) with hf
  have hs : Summable (fun m => ‖f m‖) := summable_term hν hx.le
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
  have h2 := summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs
  have hx2 : 0 < x / 2 := by positivity
  have key : ∀ N : ℕ, ∑ ij ∈ antidiagonal N, f ij.1 * f ij.2 = (-1 : ℝ) ^ N *
      (Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) *
        Real.Gamma ((N : ℝ) + 2 * ν + 1) * Real.Gamma ((N : ℝ) + ν + 1) ^ 2)) *
      (x / 2) ^ (2 * (N : ℝ) + 2 * ν) := by
    intro N
    rw [← cauchy_coeff ν hν N, mul_sum, sum_mul]
    refine sum_congr rfl (fun ij hij => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij]
    simp only [hf]
    push_cast
    rw [show 2 * ((ij.1 : ℝ) + ij.2) + 2 * ν = (2 * ij.1 + ν) + (2 * ij.2 + ν) by ring,
      Real.rpow_add hx2 (2 * (ij.1 : ℝ) + ν) (2 * ij.2 + ν), pow_add]
    ring
  have h3 : HasSum (fun N => ∑ ij ∈ antidiagonal N, f ij.1 * f ij.2) (besselJ ν x ^ 2) := by
    rw [sq, show besselJ ν x = ∑' m, f m from rfl, h1]
    exact h2.of_norm.hasSum
  simpa only [key] using h3

end OMA.P_mo_468032


/-! ## Module C: Hansen's identity `J_0² + 2 Σ_{k ≥ 1} J_k² = 1` and `|J_n(x)| ≤ 1` for `n ∈ ℕ`. -/

namespace OMA.P_mo_468032
open OMA.S_mo_468032 Real Finset Filter Topology

/-- Hansen weights: `w 0 = 1`, `w k = 2` for `k ≥ 1`. -/
noncomputable def hansen_w (k : ℕ) : ℝ := if k = 0 then 1 else 2

lemma hansen_w_one_le (k : ℕ) : 1 ≤ hansen_w k := by
  unfold hansen_w; split_ifs <;> norm_num

lemma hansen_w_le_two (k : ℕ) : hansen_w k ≤ 2 := by
  unfold hansen_w; split_ifs <;> norm_num

/-- The double-indexed Hansen summand at `(k, N)`, with `z = (x/2)²`. -/
noncomputable def hansen_F (z : ℝ) (p : ℕ × ℕ) : ℝ :=
  hansen_w p.1 * (-1 : ℝ) ^ p.2 *
    (((2 * (p.2 + p.1)).choose p.2 : ℝ) / ((p.2 + p.1).factorial : ℝ) ^ 2 * z ^ (p.2 + p.1))

/-- The Gamma coefficient of `J_k²` at a natural order `k` in binomial form. -/
lemma hansen_term (N k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ N * (Real.Gamma (2 * (N : ℝ) + 2 * (k : ℝ) + 1) /
        ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * (k : ℝ) + 1) *
          Real.Gamma ((N : ℝ) + (k : ℝ) + 1) ^ 2)) * (x / 2) ^ (2 * (N : ℝ) + 2 * (k : ℝ))
      = (-1 : ℝ) ^ N * (((2 * (N + k)).choose N : ℝ) / ((N + k).factorial : ℝ) ^ 2 *
          ((x / 2) ^ 2) ^ (N + k)) := by
  have h1 : (2 * (N : ℝ) + 2 * (k : ℝ) + 1) = ((2 * (N + k) : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((N : ℝ) + 2 * (k : ℝ) + 1) = ((N + 2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : ((N : ℝ) + (k : ℝ) + 1) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h4 : (2 * (N : ℝ) + 2 * (k : ℝ)) = ((2 * (N + k) : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, h3, h4]
  simp only [Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  have hc := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * (N + k) by omega)
  rw [show 2 * (N + k) - N = N + 2 * k by omega] at hc
  rw [← hc, pow_mul]
  have e1 : ((N + 2 * k).factorial : ℝ) ≠ 0 := by positivity
  have e2 : ((N + k).factorial : ℝ) ≠ 0 := by positivity
  have e3 : (N.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The alternating binomial identity behind Hansen's formula. -/
lemma hansen_comb (m : ℕ) :
    ∑ p ∈ antidiagonal (m + 1), hansen_w p.1 * (-1 : ℝ) ^ p.2 * ((2 * (m + 1)).choose p.2 : ℝ)
      = 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Prod.fst_swap, Prod.snd_swap, Nat.sub_self]
  have h2 : ∀ N ∈ range (m + 1), hansen_w (m + 1 - N) * (-1 : ℝ) ^ N *
      ((2 * (m + 1)).choose N : ℝ) = 2 * ((-1 : ℝ) ^ N * ((2 * m + 1 + 1).choose N : ℝ)) := by
    intro N hN
    rw [mem_range] at hN
    rw [hansen_w, if_neg (by omega), show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    ring
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 := congrArg (Int.cast : ℤ → ℝ)
    (Int.alternating_sum_range_choose_eq_choose (n := 2 * m + 1) (m := m))
  push_cast at h3
  rw [h3, hansen_w, if_pos rfl, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ,
    Nat.choose_symm_half]
  push_cast
  ring

lemma hansen_antidiag (z : ℝ) (M : ℕ) :
    ∑ p ∈ antidiagonal M, hansen_F z p = if M = 0 then 1 else 0 := by
  have h : ∀ p ∈ antidiagonal M, hansen_F z p = hansen_w p.1 * (-1 : ℝ) ^ p.2 *
      ((2 * M).choose p.2 : ℝ) * (z ^ M / (M.factorial : ℝ) ^ 2) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hM : p.2 + p.1 = M := by omega
    simp only [hansen_F, hM]
    ring
  rw [sum_congr rfl h, ← sum_mul]
  rcases M with _ | m
  · simp [hansen_w]
  · rw [hansen_comb]
    simp

lemma hansen_F_summable {z : ℝ} (hz : 0 ≤ z) : Summable (hansen_F z) := by
  have hs : Summable fun p : ℕ × ℕ =>
      (2 * ((4 * z) ^ p.1 / (p.1.factorial : ℝ))) * ((4 * z) ^ p.2 / (p.2.factorial : ℝ)) :=
    ((Real.summable_pow_div_factorial (4 * z)).mul_left 2).mul_of_nonneg
      (Real.summable_pow_div_factorial (4 * z)) (fun k => by positivity) (fun k => by positivity)
  refine hs.of_norm_bounded (fun p => ?_)
  obtain ⟨k, N⟩ := p
  simp only [hansen_F, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_div, Nat.abs_cast, abs_of_nonneg hz,
    abs_of_nonneg (show (0 : ℝ) ≤ hansen_w k by linarith [hansen_w_one_le k])]
  have hC : ((2 * (N + k)).choose N : ℝ) ≤ 4 ^ (N + k) := by
    have := Nat.choose_le_two_pow (2 * (N + k)) N
    rw [pow_mul] at this
    exact_mod_cast this
  have hF : (k.factorial : ℝ) * (N.factorial : ℝ) ≤ ((N + k).factorial : ℝ) ^ 2 := by
    have h1 := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k N)
    rw [add_comm k N] at h1
    have h2 : (N + k).factorial ≤ (N + k).factorial ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    exact_mod_cast h1.trans h2
  have hkN : (0 : ℝ) < (k.factorial : ℝ) * (N.factorial : ℝ) := by positivity
  calc hansen_w k * (((2 * (N + k)).choose N : ℝ) / ((N + k).factorial : ℝ) ^ 2 * z ^ (N + k))
      ≤ 2 * (4 ^ (N + k) / ((k.factorial : ℝ) * (N.factorial : ℝ)) * z ^ (N + k)) := by
        gcongr
        exact hansen_w_le_two k
    _ = 2 * ((4 * z) ^ k / (k.factorial : ℝ)) * ((4 * z) ^ N / (N.factorial : ℝ)) := by
        rw [mul_pow, mul_pow, pow_add, pow_add]
        field_simp

theorem abs_besselJ_nat_le_one
    (hΓ : ∀ (m : ℕ) (ν : ℝ), 0 ≤ ν → (m.factorial : ℝ) ≤ 2 * Real.Gamma ((m : ℝ) + ν + 1))
    (hsq : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → HasSum (fun N : ℕ => (-1 : ℝ) ^ N *
        (Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1) *
          Real.Gamma ((N : ℝ) + ν + 1) ^ 2)) * (x / 2) ^ (2 * (N : ℝ) + 2 * ν)) (besselJ ν x ^ 2))
    (h0 : ∀ ν : ℝ, 0 ≤ ν → |besselJ ν 0| ≤ 1)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : |besselJ (n : ℝ) x| ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx'
  · exact h0 _ (Nat.cast_nonneg n)
  have hz : (0 : ℝ) ≤ (x / 2) ^ 2 := sq_nonneg _
  have hsum := hansen_F_summable hz
  have hfib : ∀ k : ℕ, HasSum (fun N => hansen_F ((x / 2) ^ 2) (k, N))
      (hansen_w k * besselJ (k : ℝ) x ^ 2) := by
    intro k
    have := (hsq k x (Nat.cast_nonneg k) hx').mul_left (hansen_w k)
    refine this.congr_fun (fun N => ?_)
    simp only [hansen_F]
    rw [hansen_term]
    ring
  have htot : HasSum (hansen_F ((x / 2) ^ 2)) 1 := by
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hsum.hasSum).sigma
      (fun M => hasSum_fintype _)
    have h2 : HasSum (fun M : ℕ => ∑ c : antidiagonal M, hansen_F ((x / 2) ^ 2) c) 1 := by
      have := hasSum_ite_eq 0 (1 : ℝ)
      refine this.congr_fun (fun M => ?_)
      rw [Finset.sum_coe_sort, hansen_antidiag]
    rw [← h1.unique h2]
    exact hsum.hasSum
  have hle := le_hasSum (htot.prod_fiberwise hfib) n
    (fun j _ => mul_nonneg (by linarith [hansen_w_one_le j]) (sq_nonneg _))
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [hansen_w_one_le n, sq_nonneg (besselJ (n : ℝ) x)]

end OMA.P_mo_468032


/-! ## D. Neumann's product formula in Beta form, and the order-doubling bound

For `ν ≥ 0`, `x > 0`: `π · J_ν(x)² = ∫₀¹ J_{2ν}(2x√t) t^{-1/2} (1-t)^{-1/2} dt`, proved termwise
(dominated convergence), with the Beta integral and Legendre duplication. Since the weight
integrates to `π`, a uniform bound `|J_{2ν}| ≤ 1` gives `J_ν(x)² ≤ 1`. -/

namespace OMA.P_mo_468032
open OMA.S_mo_468032 Real Finset Filter Topology

/-- The arcsine weight `t^{-1/2} (1-t)^{-1/2}`. -/
noncomputable def neumann_w (t : ℝ) : ℝ := t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)

/-- Real Beta integral against `(1-t)^{-1/2}`. -/
theorem neumann_beta {c : ℝ} (hc : 0 < c) :
    Real.Gamma c * Real.Gamma (1 / 2) = Real.Gamma (c + 1 / 2) *
      ∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (c : ℂ)) (t := ((1 / 2 : ℝ) : ℂ))
    (by simpa using hc) (by norm_num)
  have hB : Complex.betaIntegral (c : ℂ) ((1 / 2 : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (c - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht.1,
      Complex.ofReal_cpow (sub_nonneg.2 ht.2), Complex.ofReal_sub, Complex.ofReal_one]
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  exact_mod_cast h

theorem neumann_w_integral : ∫ t in (0 : ℝ)..1, neumann_w t = π := by
  have h := neumann_beta (c := 1 / 2) (by norm_num)
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at h
  simp only [neumann_w]
  exact h.symm

theorem neumann_w_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ neumann_w t :=
  mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.2 ht.2) _)

theorem neumann_xpow {x : ℝ} (hx : 0 < x) (N : ℕ) (ν : ℝ) :
    x ^ (2 * (N : ℝ) + 2 * ν) = x ^ (2 * ν) * (x ^ 2) ^ N := by
  rw [Real.rpow_add hx, mul_comm, show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]

theorem neumann_pow {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (N : ℕ) (ν : ℝ) :
    (2 * x * √t / 2) ^ (2 * (N : ℝ) + 2 * ν) = x ^ (2 * (N : ℝ) + 2 * ν) * t ^ ((N : ℝ) + ν) := by
  rw [show 2 * x * √t / 2 = x * √t by ring, Real.mul_rpow hx (Real.sqrt_nonneg t),
    Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  congr 2; ring

/-- The `N`-th term of the integrand. -/
noncomputable def neumann_F (ν x : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ N / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1)) *
    x ^ (2 * (N : ℝ) + 2 * ν) * (t ^ ((N : ℝ) + ν + 1 / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1))

theorem neumann_F_eq {ν x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (N : ℕ) :
    neumann_F ν x N t = (-1 : ℝ) ^ N / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1)) *
      (2 * x * √t / 2) ^ (2 * (N : ℝ) + 2 * ν) * neumann_w t := by
  rw [neumann_pow hx ht.le, neumann_F, neumann_w, show (N : ℝ) + ν + 1 / 2 - 1 =
    ((N : ℝ) + ν) + ((1 : ℝ) / 2 - 1) by ring, Real.rpow_add ht]
  ring

/-- Coefficient bound from `m! ≤ 2 Γ(m+ν+1)`. -/
theorem neumann_coef_bound {N : ℕ} {G X : ℝ} (hG : (N.factorial : ℝ) ≤ 2 * G) (hX : 0 ≤ X) :
    |(-1 : ℝ) ^ N / ((N.factorial : ℝ) * G) * X| ≤ 2 * (X / N.factorial) := by
  have hf : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 N.factorial_ne_zero
  have hG0 : 0 < G := by linarith
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    abs_of_nonneg hX, div_mul_eq_mul_div, one_mul, ← div_div, div_le_iff₀ hG0]
  have hq : 0 ≤ X / N.factorial := div_nonneg hX (by positivity)
  nlinarith [mul_nonneg hq (by linarith : 0 ≤ 2 * G - 1)]

theorem neumann_F_bound {ν x t : ℝ} (hΓ : ∀ (m : ℕ) (ν : ℝ), 0 ≤ ν →
      (m.factorial : ℝ) ≤ 2 * Real.Gamma ((m : ℝ) + ν + 1))
    (hν : 0 ≤ ν) (hx : 0 < x) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ) :
    ‖neumann_F ν x N t‖ ≤ 2 * x ^ (2 * ν) * ((x ^ 2) ^ N / N.factorial) * neumann_w t := by
  rw [neumann_F_eq hx.le ht.1, neumann_pow hx.le ht.1.le, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (neumann_w_nonneg (Set.Ioc_subset_Icc_self ht)), ← mul_assoc, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  refine mul_le_mul_of_nonneg_right ?_ (neumann_w_nonneg (Set.Ioc_subset_Icc_self ht))
  have h1 := neumann_coef_bound (X := x ^ (2 * (N : ℝ) + 2 * ν)) (hΓ N (2 * ν) (by positivity))
    (by positivity)
  have h2 : t ^ ((N : ℝ) + ν) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
  rw [neumann_xpow hx] at h1 ⊢
  calc _ ≤ 2 * (x ^ (2 * ν) * (x ^ 2) ^ N / N.factorial) * 1 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg ht.1.le _) (le_trans (abs_nonneg _) h1)
    _ = 2 * x ^ (2 * ν) * ((x ^ 2) ^ N / N.factorial) := by ring

theorem neumann_alg {s f G G1 G2 G3 P Q X B : ℝ} (hf : 0 < f) (hG : 0 < G) (hG2 : 0 < G2)
    (hQ : 0 < Q) (hB : G1 * √π = G2 * B) (hD : G1 * G2 = G3 * P * √π) (hP : P * Q = 1) :
    s / (f * G) * X * B = π * (s * (G3 / (f * G * G2 ^ 2)) * (X / Q)) := by
  have hπ := Real.mul_self_sqrt Real.pi_pos.le
  have h : B * (G2 ^ 2 * Q) = G3 * π := by
    linear_combination (-(G2 * Q)) * hB + (√π * Q) * hD + (G3 * √π * √π) * hP + G3 * hπ
  rw [eq_div_of_mul_eq (by positivity) h]
  field_simp

/-- Termwise integral: Beta integral plus Legendre duplication give `π` times the coefficient of
the Cauchy-square series. -/
theorem neumann_int_F {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (N : ℕ) :
    ∫ t in (0 : ℝ)..1, neumann_F ν x N t = π * ((-1 : ℝ) ^ N *
      (Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) *
        Real.Gamma ((N : ℝ) + 2 * ν + 1) * Real.Gamma ((N : ℝ) + ν + 1) ^ 2)) *
      (x / 2) ^ (2 * (N : ℝ) + 2 * ν)) := by
  have hB := neumann_beta (c := (N : ℝ) + ν + 1 / 2) (by positivity)
  have hD := Real.Gamma_mul_Gamma_add_half ((N : ℝ) + ν + 1 / 2)
  rw [Real.Gamma_one_half_eq, show (N : ℝ) + ν + 1 / 2 + 1 / 2 = (N : ℝ) + ν + 1 by ring] at hB
  rw [show (N : ℝ) + ν + 1 / 2 + 1 / 2 = (N : ℝ) + ν + 1 by ring,
    show 2 * ((N : ℝ) + ν + 1 / 2) = 2 * (N : ℝ) + 2 * ν + 1 by ring] at hD
  have hP : (2 : ℝ) ^ (1 - (2 * (N : ℝ) + 2 * ν + 1)) * 2 ^ (2 * (N : ℝ) + 2 * ν) = 1 := by
    rw [← Real.rpow_add two_pos, show 1 - (2 * (N : ℝ) + 2 * ν + 1) + (2 * (N : ℝ) + 2 * ν) = 0 by
      ring, Real.rpow_zero]
  simp only [neumann_F, intervalIntegral.integral_const_mul]
  rw [Real.div_rpow hx.le two_pos.le]
  exact neumann_alg (by positivity) (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity)) (by positivity) hB hD hP

theorem sq_besselJ_le_one_of_double
    (hΓ : ∀ (m : ℕ) (ν : ℝ), 0 ≤ ν → (m.factorial : ℝ) ≤ 2 * Real.Gamma ((m : ℝ) + ν + 1))
    (hsq : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → HasSum (fun N : ℕ => (-1 : ℝ) ^ N *
        (Real.Gamma (2 * (N : ℝ) + 2 * ν + 1) / ((N.factorial : ℝ) * Real.Gamma ((N : ℝ) + 2 * ν + 1) *
          Real.Gamma ((N : ℝ) + ν + 1) ^ 2)) * (x / 2) ^ (2 * (N : ℝ) + 2 * ν)) (besselJ ν x ^ 2))
    {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x)
    (H : ∀ y : ℝ, 0 ≤ y → |besselJ (2 * ν) y| ≤ 1) : besselJ ν x ^ 2 ≤ 1 := by
  have hwi : IntervalIntegrable neumann_w MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (by rw [neumann_w_integral]; exact Real.pi_ne_zero)
  have hIoc : ∀ t, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Ioc (0 : ℝ) 1 := fun t ht => by
    rwa [Set.uIoc_of_le zero_le_one] at ht
  have hint : HasSum (fun N => ∫ t in (0 : ℝ)..1, neumann_F ν x N t)
      (∫ t in (0 : ℝ)..1, besselJ (2 * ν) (2 * x * √t) * neumann_w t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun N t => 2 * x ^ (2 * ν) * ((x ^ 2) ^ N / N.factorial) * neumann_w t)
      (fun N => (by unfold neumann_F; fun_prop : Measurable (neumann_F ν x N)).aestronglyMeasurable)
      (fun N => MeasureTheory.ae_of_all _ fun t ht => neumann_F_bound hΓ hν hx (hIoc t ht) N)
      (MeasureTheory.ae_of_all _ fun t _ =>
        ((Real.summable_pow_div_factorial _).mul_left _).mul_right _)
      (by simp_rw [tsum_mul_right]; exact hwi.const_mul _)
      (MeasureTheory.ae_of_all _ fun t ht => ?_)
    have hS : Summable (fun N => neumann_F ν x N t) :=
      (((Real.summable_pow_div_factorial _).mul_left (2 * x ^ (2 * ν))).mul_right
        (neumann_w t)).of_norm_bounded fun N => neumann_F_bound hΓ hν hx (hIoc t ht) N
    have hT : ∑' N, neumann_F ν x N t = besselJ (2 * ν) (2 * x * √t) * neumann_w t := by
      rw [tsum_congr fun N => neumann_F_eq hx.le (hIoc t ht).1 N, tsum_mul_right]
      rfl
    rw [← hT]
    exact hS.hasSum
  have hsq' : HasSum (fun N => ∫ t in (0 : ℝ)..1, neumann_F ν x N t) (π * besselJ ν x ^ 2) := by
    rw [funext fun N => neumann_int_F hν hx N]
    exact (hsq ν x hν hx).mul_left π
  have heq := hint.unique hsq'
  by_cases h0 : ∫ t in (0 : ℝ)..1, besselJ (2 * ν) (2 * x * √t) * neumann_w t = 0
  · rw [heq] at h0
    rw [(mul_eq_zero.1 h0).resolve_left Real.pi_ne_zero]
    exact zero_le_one
  · have hle := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegral.intervalIntegrable_of_integral_ne_zero h0) hwi fun t ht =>
        mul_le_of_le_one_left (neumann_w_nonneg ht) (abs_le.1 (H _ (by positivity))).2
    rw [neumann_w_integral, heq] at hle
    exact le_of_mul_le_mul_left (by rwa [mul_one]) Real.pi_pos

end OMA.P_mo_468032

namespace OMA.P_mo_468032
open OMA.S_mo_468032 Real Finset Filter Topology

/-- Dyadic orders: `|J_{n/2^k}(y)| ≤ 1`, by induction on `k` (Hansen at `k = 0`, Neumann's
squaring formula for the step `n/2^k ↦ n/2^(k+1)`). -/
theorem abs_besselJ_dyadic (k : ℕ) :
    ∀ (n : ℕ) (y : ℝ), 0 ≤ y → |besselJ ((n : ℝ) / 2 ^ k) y| ≤ 1 := by
  induction k with
  | zero =>
    intro n y hy
    rw [pow_zero, div_one]
    exact abs_besselJ_nat_le_one gamma_lower hasSum_sq_besselJ
      (fun ν hν => abs_besselJ_zero hν) n hy
  | succ k ih =>
    intro n y hy
    rcases hy.eq_or_lt with rfl | hy
    · exact abs_besselJ_zero (by positivity)
    · refine (sq_le_one_iff_abs_le_one _).mp
        (sq_besselJ_le_one_of_double gamma_lower hasSum_sq_besselJ (by positivity) hy ?_)
      intro z hz
      rw [show 2 * ((n : ℝ) / 2 ^ (k + 1)) = (n : ℝ) / 2 ^ k by rw [pow_succ]; field_simp]
      exact ih n z hz

theorem abs_besselJ_le_one (ν x : ℝ) (hν : 0 ≤ ν) (hx : 0 ≤ x) : |besselJ ν x| ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact abs_besselJ_zero hν
  set s : ℕ → ℝ := fun k => (⌊2 ^ k * ν⌋₊ : ℝ) / 2 ^ k with hs_def
  have hs0 : ∀ k, 0 ≤ s k := fun k => by positivity
  have hpow : Tendsto (fun k : ℕ => ν - (1 / 2 : ℝ) ^ k) atTop (𝓝 ν) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hs : Tendsto s atTop (𝓝 ν) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds (fun k => ?_)
      (fun k => ?_)
    · have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have := Nat.lt_floor_add_one (2 ^ k * ν)
      simp only [hs_def]
      rw [le_div_iff₀ h2, one_div_pow, sub_mul, one_div, inv_mul_cancel₀ h2.ne']
      nlinarith
    · have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * ν by positivity)
      simp only [hs_def]
      rw [div_le_iff₀ h2]
      linarith
  exact le_of_tendsto' (tendsto_besselJ_order hx hν hs0 hs).abs
    (fun k => abs_besselJ_dyadic k _ x hx.le)

end OMA.P_mo_468032

theorem OMA.solution : type_of% @OMA.S_mo_468032.main :=
  fun ν x hν hx => OMA.P_mo_468032.abs_besselJ_le_one ν x hν hx
