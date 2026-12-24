import OMAReductions.R_wpc_entropy_influence_conjecture_R8

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R8.H1`
(Constructive Lorentz-Dual Gradient Witness — Zero Hahn–Banach)

We prove `OMA.R_wpc_entropy_influence_conjecture_R8.H1` completely constructively and without
Hahn–Banach:

For every balanced Boolean function `F : (Fin n → Bool) → Bool` (`fourier F ∅ = 0`), define the
explicit gradient witness `ψ` by its Fourier synthesis
`ψ(x) := ∑_T (f̂(T) · (2 + ln(1 / f̂(T)²))) · χ_T(x)`.

1. **Zero Mean & Exact Inner Product (`fourier_inversion_coeff`, `inner_prod_fourier_synth`)**:
   Since `f̂(∅) = 0`, `ψ̂(∅) = 0`, and
   `⟨sgn ∘ F, ψ⟩_{L²} = ∑_S f̂(S)² (2 + ln(1 / f̂(S)²)) = 2 + ln 2 · H(F) =: E ≥ 2`.
2. **Universal Lorentz-Dual Norm Bound (`pointwise_lorentz_bound`, `sum_inv_sq_fin_le`)**:
   For every bijection `τ : Finset (Fin n) ≃ Fin (2 ^ n)` and every `S` with rank `k = τ(S) + 1`,
   comparing `p = f̂(S)²` against the threshold `1 / (e⁴ k³)` using monotonicity of
   `u ↦ u (2 - ln u)²` on `(0, 1]` yields
   `p (2 + ln(1/p))² / (2 + ln k) ≤ 3 · p (2 + ln(1/p)) + 18 / (e⁴ k²)`.
   Summing over `S` with `∑_{k=1}^{2^n} 1/k² ≤ 2` and `36 / e⁴ < 1 ≤ E / 2` gives
   `∑_S ψ̂(S)² / (2 + ln(τ(S) + 1)) ≤ 3 E + 1 ≤ 4 E`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR8H1

open OMA.S_wpc_entropy_influence_conjecture

private lemma prod_sgn_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) = ∏ i ∈ symmDiff S T, sgn (x i) := by
  have hd1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (T ∩ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union hd2, Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => OMA.R_wpc_entropy_influence_conjecture_R8.sgn_sq (x i)
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.symmDiff_def S T, Finset.prod_union hdisj]
  calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
        ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) := by rw [hsq, mul_one]

private lemma fourier_inversion_coeff {n : ℕ} (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool,
      (∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n =
    c S := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin n),
      ∑ x : Fin n → Bool, (c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i) =
      if T = S then c T * (2 : ℝ) ^ n else 0 := by
    intro T
    have hmul : ∀ x : Fin n → Bool,
        (c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i) =
        c T * ∏ i ∈ symmDiff T S, sgn (x i) := fun x => by
      rw [mul_assoc, prod_sgn_mul]
    simp_rw [hmul, ← Finset.mul_sum, OMA.R_wpc_entropy_influence_conjecture_R8.sum_prod_sgn]
    have hiff : symmDiff T S = ∅ ↔ T = S := by
      constructor
      · intro h
        ext i
        have hi := Finset.ext_iff.mp h i
        simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hi
        tauto
      · rintro rfl; simp
    by_cases hTS : T = S
    · rw [if_pos (hiff.mpr hTS), if_pos hTS]
    · rw [if_neg (fun h => hTS (hiff.mp h)), if_neg hTS, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ S)]
  exact mul_div_cancel_right₀ (c S) (by positivity)

private lemma inner_prod_fourier_synth {n : ℕ} (F : (Fin n → Bool) → Bool)
    (c : Finset (Fin n) → ℝ) :
    (∑ x : Fin n → Bool,
      sgn (F x) * ∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)) / (2 : ℝ) ^ n =
    ∑ T : Finset (Fin n), fourier F T * c T := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [OMA.R_wpc_entropy_influence_conjecture_R8.fourier_eq_div, div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma u_sq_log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (2 + Real.log (1 / a)) ^ 2 ≤ b * (2 + Real.log (1 / b)) ^ 2 := by
  let f : ℝ → ℝ := fun x => x * (2 - Real.log x) ^ 2
  have hderiv : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (-(2 - Real.log x) * Real.log x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have hd_sub : HasDerivAt (fun x : ℝ => 2 - Real.log x) (-x⁻¹) x := by
      have h := (hasDerivAt_const x (2 : ℝ)).sub (Real.hasDerivAt_log hx_ne)
      rwa [zero_sub] at h
    have hd_sq : HasDerivAt (fun x : ℝ => (2 - Real.log x) ^ 2)
        (2 * (2 - Real.log x) * (-x⁻¹)) x := by
      have h := hd_sub.pow 2
      rwa [show ((2 : ℕ) : ℝ) * (2 - Real.log x) ^ (2 - 1) * (-x⁻¹) =
        2 * (2 - Real.log x) * (-x⁻¹) by norm_num] at h
    have hd_f := (hasDerivAt_id' x).mul hd_sq
    have heq : 1 * (2 - Real.log x) ^ 2 + x * (2 * (2 - Real.log x) * (-x⁻¹)) =
        -(2 - Real.log x) * Real.log x := by
      field_simp [hx_ne]
      ring
    rwa [heq] at hd_f
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx'.1.le hx'.2
      nlinarith
  have hle := hmono ⟨ha, hab.trans hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab
  have ha_eq : 2 + Real.log (1 / a) = 2 - Real.log a := by
    rw [one_div, Real.log_inv]; ring
  have hb_eq : 2 + Real.log (1 / b) = 2 - Real.log b := by
    rw [one_div, Real.log_inv]; ring
  rw [ha_eq, hb_eq]
  exact hle

private lemma sum_inv_sq_range_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
      have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) =
          1 / (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) := by
        field_simp [ne_of_gt hm1, ne_of_gt hm2]
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    linarith

private lemma sum_inv_sq_fin_le (N : ℕ) :
    ∑ k : Fin N, (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)]
    have h := sum_inv_sq_range_le m
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

private lemma pointwise_lorentz_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
      3 * (p * (2 + Real.log (1 / p))) + 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
  have hden_pos : 0 < 2 + Real.log (k : ℝ) := by linarith
  by_cases hp : p = 0
  · subst hp
    simp only [zero_mul, zero_div, mul_zero, zero_add]
    positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hlogp_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp_pos).mpr hp1)
  have hp_term_nn : 0 ≤ p * (2 + Real.log (1 / p)) := by positivity
  set t := 1 / (Real.exp 4 * (k : ℝ) ^ 3)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    have hexp : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
    nlinarith
  have hlog_t : 2 + Real.log (1 / t) = 3 * (2 + Real.log (k : ℝ)) := by
    have hinv : 1 / t = Real.exp 4 * (k : ℝ) ^ 3 := by
      dsimp [t]; rw [one_div_one_div]
    rw [hinv, Real.log_mul (ne_of_gt (Real.exp_pos 4)) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  by_cases htp : t ≤ p
  · have hlog_le : 2 + Real.log (1 / p) ≤ 3 * (2 + Real.log (k : ℝ)) := by
      have hdiv_le : 1 / p ≤ 1 / t := one_div_le_one_div_of_le ht_pos htp
      have hl := Real.log_le_log (one_div_pos.mpr hp_pos) hdiv_le
      linarith
    have hcase1 : p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
        3 * (p * (2 + Real.log (1 / p))) := by
      rw [div_le_iff₀ hden_pos]
      have hsq : p * (2 + Real.log (1 / p)) ^ 2 =
          (p * (2 + Real.log (1 / p))) * (2 + Real.log (1 / p)) := by ring
      rw [hsq]
      calc (p * (2 + Real.log (1 / p))) * (2 + Real.log (1 / p))
          ≤ (p * (2 + Real.log (1 / p))) * (3 * (2 + Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le hp_term_nn
        _ = 3 * (p * (2 + Real.log (1 / p))) * (2 + Real.log (k : ℝ)) := by ring
    have hrem : 0 ≤ 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by positivity
    linarith
  · push Not at htp
    have hmono := u_sq_log_mono hp_pos htp.le ht_le1
    rw [hlog_t] at hmono
    have hlogk_le : 2 + Real.log (k : ℝ) ≤ 2 * (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hk_pos
      linarith
    have hcase2 : p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
        18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
      calc p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ))
          ≤ t * (3 * (2 + Real.log (k : ℝ))) ^ 2 / (2 + Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_right hmono hden_pos.le
        _ = 9 * (2 + Real.log (k : ℝ)) / (Real.exp 4 * (k : ℝ) ^ 3) := by
            dsimp [t]
            field_simp [ne_of_gt hden_pos, ne_of_gt (Real.exp_pos 4), ne_of_gt hk_pos]
            ring
        _ ≤ 9 * (2 * (k : ℝ)) / (Real.exp 4 * (k : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
            field_simp [ne_of_gt (Real.exp_pos 4), ne_of_gt hk_pos]
            ring
    linarith

/-- Main theorem proving `OMA.R_wpc_entropy_influence_conjecture_R8.H1` with exact constant `4`. -/
theorem r8_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R8.H1 := by
  intro n F hF0
  let c : Finset (Fin n) → ℝ := fun S =>
    fourier F S * (2 + Real.log (1 / fourier F S ^ 2))
  let ψ : (Fin n → Bool) → ℝ := fun x =>
    ∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have hinv := fourier_inversion_coeff c ∅
    have hc0 : c ∅ = 0 := by dsimp [c]; rw [hF0, zero_mul]
    simp only [Finset.prod_empty, mul_one] at hinv
    rw [hc0, div_eq_zero_iff] at hinv
    exact hinv.resolve_right (by positivity)
  · have hpair := inner_prod_fourier_synth F c
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hE : ∑ T : Finset (Fin n), fourier F T * c T =
        2 + Real.log 2 * spectralEntropy F := by
      have hterm : ∀ T : Finset (Fin n),
          fourier F T * c T =
          2 * fourier F T ^ 2 + Real.log 2 * (fourier F T ^ 2 * Real.logb 2 (1 / fourier F T ^ 2)) := by
        intro T
        dsimp only [c]
        rw [Real.logb]
        field_simp [hlog2]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [OMA.R_wpc_entropy_influence_conjecture_R8.parseval F]
      unfold spectralEntropy
      ring
    change 2 + Real.log 2 * spectralEntropy F ≤
      (∑ x : Fin n → Bool, sgn (F x) * ψ x) / (2 : ℝ) ^ n
    rw [hpair, hE]
  · intro τ
    have hcoeff : ∀ S : Finset (Fin n),
        (∑ x : Fin n → Bool, ψ x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n = c S :=
      fun S => fourier_inversion_coeff c S
    simp_rw [hcoeff]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hE_sum : ∑ S : Finset (Fin n),
        fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) =
        2 + Real.log 2 * spectralEntropy F := by
      have hterm : ∀ S : Finset (Fin n),
          fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) =
          2 * fourier F S ^ 2 + Real.log 2 * (fourier F S ^ 2 * Real.logb 2 (1 / fourier F S ^ 2)) := by
        intro S
        rw [Real.logb]
        field_simp [hlog2]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [OMA.R_wpc_entropy_influence_conjecture_R8.parseval F]
      unfold spectralEntropy
      ring
    have hpt : ∀ S : Finset (Fin n),
        c S ^ 2 / (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤
        3 * (fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
        18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
      intro S
      have hcsq : c S ^ 2 = fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) ^ 2 := by
        dsimp only [c]; ring
      rw [hcsq]
      have hnat : (((τ S : ℕ) + 1 : ℕ) : ℝ) = ((τ S : ℕ) : ℝ) + 1 := by push_cast; rfl
      rw [← hnat]
      exact pointwise_lorentz_bound (sq_nonneg _)
        (OMA.R_wpc_entropy_influence_conjecture_R8.fourier_sq_le_one F S) (Nat.succ_pos _)
    have hsum_le : ∑ S : Finset (Fin n), c S ^ 2 / (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤
        3 * (2 + Real.log 2 * spectralEntropy F) +
        ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
      calc _ ≤ ∑ S : Finset (Fin n),
            (3 * (fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
             18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum fun S _ => hpt S
        _ = 3 * (∑ S : Finset (Fin n), fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
            ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * (2 + Real.log 2 * spectralEntropy F) +
            ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
            rw [hE_sum]
    have htail : ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
      have hrew : ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) =
          (18 / Real.exp 4) * ∑ k : Fin (2 ^ n), (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← Equiv.sum_comp τ (fun k : Fin (2 ^ n) => (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by rw [div_mul_div_comm, mul_one]
      rw [hrew]
      have hinv := sum_inv_sq_fin_le (2 ^ n)
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he4_gt : (36 : ℝ) < Real.exp 4 := by
        rw [he4_eq]
        have h2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
        have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith
        linarith
      have h18_nn : 0 ≤ 18 / Real.exp 4 := by positivity
      calc (18 / Real.exp 4) * ∑ k : Fin (2 ^ n), (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2
          ≤ (18 / Real.exp 4) * 2 := mul_le_mul_of_nonneg_left hinv h18_nn
        _ = 36 / Real.exp 4 := by ring
        _ ≤ 1 := (div_le_one (Real.exp_pos 4)).mpr he4_gt.le
    have hH_nn : 0 ≤ spectralEntropy F :=
      OMA.R_wpc_entropy_influence_conjecture_R8.spectralEntropy_nonneg F
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith

end OMA.FEIR8H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R8.H1 :=
  OMA.FEIR8H1.r8_h1_proof
