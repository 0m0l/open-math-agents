import OMAReductions.R_oeis_a003185_R2
import Mathlib

/-!
# Proof of `oeis-a003185.R2.H1`: `dim S_4(Gamma_0(96)) = 40`

We establish `Module.finrank ℂ (CuspForm (Gamma0 96) 4) = 40` by showing that evaluation of the
`q`-expansion at the 40 pivot exponents
`1..31, 33..39, 41, 43` is a linear isomorphism `CuspForm (Gamma0 96) 4 ≃ₗ[ℂ] (Fin 40 → ℂ)`:

1. **Surjectivity (`≥ 40`)**: 35 single even-exponent eta quotients and 5 two-term differences of
   even-exponent eta quotients on `Gamma0 96` realize triangular `q`-expansions with leading
   monomials at those 40 exponents.
2. **Injectivity (`≤ 40`)**: On the 24 complementary exponents `32, 40, 42, 44..64`, 21 single
   weight-`(-2)` even-exponent eta quotients and 3 two-term differences (all holomorphic on `ℍ`
   and bounded at every cusp other than `∞`) pair with any cusp form vanishing below that exponent
   to produce a holomorphic weight-`2` modular form on `Gamma0 96` vanishing at all non-`∞` cusps.
   Tracing down to `SL(2, ℤ)` via `ModularForm.trace` and applying
   `ModularForm.levelOne_weight_two_rank_zero` forces its limit at `∞` to vanish. Once the first
   64 Fourier coefficients vanish, dividing twice by the level-96 weight-`2` eta quotient `D` of
   order 32 at `∞` lands in `CuspForm (Gamma0 96) 0 = 0`.
-/

namespace A003185H1

noncomputable def euler (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

lemma euler_analytic : AnalyticAt ℂ euler 0 :=
  ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ one_pos)

lemma euler_zero : euler 0 = 1 := by simp [euler]

section TraceAndZero
open Complex UpperHalfPlane CongruenceSubgroup ModularForm Function Filter SlashInvariantForm Matrix
open scoped Topology ModularForm MatrixGroups Manifold

lemma cusp_weight_zero_eq_zero (g : CuspForm (Gamma0 96) 0) : g = 0 := by
  let gm : ModularForm (Gamma0 96) 0 :=
    { toSlashInvariantForm := g.toSlashInvariantForm
      holo' := g.holo'
      bdd_at_cusps' := fun hc γ hγ => (g.zero_at_cusps' hc γ hγ).isBoundedAtImInfty }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero gm
  have hz : Tendsto (⇑g : ℍ → ℂ) atImInfty (𝓝 0) := by
    have h1 : Tendsto ((⇑g : ℍ → ℂ) ∣[(0 : ℤ)] (1 : SL(2, ℤ))) atImInfty (𝓝 0) :=
      CuspFormClass.zero_at_infty_slash g 1
    simpa using h1
  have hconst : Tendsto (⇑g : ℍ → ℂ) atImInfty (𝓝 c) := by
    have heq : (⇑g : ℍ → ℂ) = Function.const ℍ c := hc
    rw [heq]
    exact tendsto_const_nhds
  have hc0 : c = 0 := tendsto_nhds_unique hconst hz
  ext z
  have hz' : g z = c := congrFun hc z
  simpa [hc0] using hz'

lemma trace_limit_zero (ω : ModularForm (Gamma0 96) 2) {c : ℂ}
    (hinf : Tendsto (⇑ω : ℍ → ℂ) atImInfty (𝓝 c))
    (hother : ∀ γ : SL(2, ℤ),
      ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
      Tendsto ((⇑ω : ℍ → ℂ) ∣[(2 : ℤ)] γ) atImInfty (𝓝 0)) :
    c = 0 := by
  let G : Subgroup (GL (Fin 2) ℝ) := Gamma0 96
  let tr : ModularForm 𝒮ℒ 2 := ModularForm.trace 𝒮ℒ ω
  have htr0 : tr = 0 :=
    (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) tr
  let _ : Fintype (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  let _ : DecidableEq (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) := Classical.decEq _
  let q0 : 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ := ⟦1⟧
  have hterm0 : SlashInvariantForm.quotientFunc ω q0 = (⇑ω : ℍ → ℂ) := by
    change (⇑ω : ℍ → ℂ) ∣[(2 : ℤ)] ((1 : 𝒮ℒ).val)⁻¹ = _
    simp
  have hrest : ∀ q ∈ (Finset.univ.erase q0 : Finset (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ)),
      Tendsto (fun z : ℍ => SlashInvariantForm.quotientFunc ω q z) atImInfty (𝓝 0) := by
    intro q hq
    have hne : q ≠ q0 := (Finset.mem_erase.mp hq).1
    refine Quotient.inductionOn q (fun h hne' => ?_) hne
    rcases h with ⟨g, ⟨γ, rfl⟩⟩
    have hnot : ((γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ∉ G := by
      intro hmem
      apply hne'
      change ⟦(⟨(γ : GL (Fin 2) ℝ), ⟨γ, rfl⟩⟩ : 𝒮ℒ)⟧ = ⟦1⟧
      rw [Quotient.eq, QuotientGroup.leftRel_apply]
      rw [mul_one, Subgroup.mem_subgroupOf]
      simpa using hmem
    change Tendsto (fun z : ℍ => ((⇑ω : ℍ → ℂ) ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ))⁻¹) z) atImInfty (𝓝 0)
    have hinv : ((γ : GL (Fin 2) ℝ))⁻¹ = ((γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by simp
    rw [hinv]
    exact hother γ⁻¹ hnot
  have hsum_tendsto : Tendsto (fun z : ℍ => (tr : ℍ → ℂ) z) atImInfty (𝓝 c) := by
    have hsplit : ∀ z : ℍ, (tr : ℍ → ℂ) z =
        SlashInvariantForm.quotientFunc ω q0 z +
        ∑ q ∈ Finset.univ.erase q0, SlashInvariantForm.quotientFunc ω q z := by
      intro z
      change (∑ q : 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ, SlashInvariantForm.quotientFunc ω q) z = _
      rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ q0)]
    simp_rw [hsplit, hterm0]
    simpa using hinf.add (tendsto_finsetSum (Finset.univ.erase q0) hrest)
  have hzero_tendsto : Tendsto (fun z : ℍ => (tr : ℍ → ℂ) z) atImInfty (𝓝 0) := by
    rw [htr0]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hsum_tendsto hzero_tendsto

end TraceAndZero

section Approx9
open Filter
open scoped Topology

lemma analyticAt_factor_pow {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∀ {N : ℕ} {C : ℝ}, 0 ≤ C → (∀ᶠ x in 𝓝 0, ‖F x‖ ≤ C * ‖x‖ ^ N) →
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ F =ᶠ[𝓝 0] fun x => x ^ N * R x
  | 0, _, _, _ => ⟨F, hF, by simp⟩
  | N + 1, C, hC, hb => by
    have h0 : F 0 = 0 := by
      have h0le := hb.self_of_nhds
      simpa using h0le
    let G := dslope F 0
    have hG_an : AnalyticAt ℂ G 0 := by
      obtain ⟨r, hr, hdr⟩ := hF.exists_ball_analyticOnNhd
      have hd : DifferentiableOn ℂ F (Metric.ball 0 r) :=
        fun z hz => (hdr z hz).differentiableAt.differentiableWithinAt
      have hdG : DifferentiableOn ℂ G (Metric.ball 0 r) :=
        (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).mpr hd
      exact hdG.analyticAt (Metric.ball_mem_nhds 0 hr)
    have hG_bd : ∀ᶠ x in 𝓝 (0 : ℂ), ‖G x‖ ≤ C * ‖x‖ ^ N := by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0
        have hne : ∀ᶠ y in 𝓝[≠] (0 : ℂ), ‖G y‖ ≤ C * ‖y‖ ^ N := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with y hy hyb
          have hFy := hball hyb
          dsimp only [G]
          rw [dslope_of_ne F hy, slope_def_field, h0, sub_zero, sub_zero, norm_div]
          have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
          rw [div_le_iff₀ hyn]
          rw [pow_succ, ← mul_assoc] at hFy
          exact hFy
        have hc : Continuous (fun y : ℂ => C * ‖y‖ ^ N) := by fun_prop
        have hlim : Tendsto (fun y : ℂ => C * ‖y‖ ^ N) (𝓝[≠] (0 : ℂ)) (𝓝 (C * ‖(0 : ℂ)‖ ^ N)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto
          (hG_an.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) hlim hne
      · have hxb : dist x 0 < δ := lt_trans hx (half_lt_self hδ)
        have hFx := hball hxb
        dsimp only [G]
        rw [dslope_of_ne F hx0, slope_def_field, h0, sub_zero, sub_zero, norm_div]
        have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [div_le_iff₀ hxn]
        rw [pow_succ, ← mul_assoc] at hFx
        exact hFx
    obtain ⟨R, hR_an, hR_eq⟩ := analyticAt_factor_pow hG_an hC hG_bd
    refine ⟨R, hR_an, ?_⟩
    filter_upwards [hR_eq] with x hx
    have hds := sub_smul_dslope F 0 x
    simp only [h0, sub_zero, smul_eq_mul] at hds
    change x * G x = F x at hds
    rw [← hds, hx, pow_succ']
    ring

private lemma half_geom_sum_le (m : ℕ) : ∑ n ∈ Finset.range m, ((1 / 2 : ℝ)) ^ n ≤ 2 := by
  have h : ∑ n ∈ Finset.range m, ((1 / 2 : ℝ)) ^ n = 2 - 2 * ((1 / 2 : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hp : 0 ≤ ((1 / 2 : ℝ)) ^ m := pow_nonneg (by norm_num) m
  linarith

lemma euler_approx9 :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      euler =ᶠ[𝓝 0] fun x => (∏ n ∈ Finset.range 8, (1 - x ^ (n + 1))) + x ^ 9 * R x := by
  let P : ℂ → ℂ := fun x => ∏ n ∈ Finset.range 8, (1 - x ^ (n + 1))
  have heu : AnalyticAt ℂ euler 0 := euler_analytic
  have hP : AnalyticAt ℂ P 0 := by unfold P; fun_prop
  have hbound : ∀ x : ℂ, ‖x‖ ≤ (1 / 2 : ℝ) → ‖euler x - P x‖ ≤ 4 * Real.exp 2 * ‖x‖ ^ 9 := by
    intro x hx
    let Q : ℕ → ℂ := fun K => ∏ n ∈ Finset.range (K + 8), (1 - x ^ (n + 1))
    have hQ_norm : ∀ m : ℕ, ‖∏ n ∈ Finset.range m, (1 - x ^ (n + 1))‖ ≤ Real.exp 2 := by
      intro m
      calc ‖∏ n ∈ Finset.range m, (1 - x ^ (n + 1))‖
          = ∏ n ∈ Finset.range m, ‖1 - x ^ (n + 1)‖ := norm_prod _ _
        _ ≤ ∏ n ∈ Finset.range m, Real.exp (‖x‖ ^ (n + 1)) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun n _ => ?_)
            have h1 : ‖1 - x ^ (n + 1)‖ ≤ 1 + ‖x‖ ^ (n + 1) := by
              calc ‖1 - x ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (n + 1)‖ := norm_sub_le _ _
                _ = 1 + ‖x‖ ^ (n + 1) := by simp
            exact h1.trans (by linarith [Real.add_one_le_exp (‖x‖ ^ (n + 1))])
        _ = Real.exp (∑ n ∈ Finset.range m, ‖x‖ ^ (n + 1)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 2 := by
            apply Real.exp_le_exp.mpr
            calc ∑ n ∈ Finset.range m, ‖x‖ ^ (n + 1)
                ≤ ∑ n ∈ Finset.range m, ((1 / 2 : ℝ)) ^ n := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  calc ‖x‖ ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
                        pow_le_pow_left₀ (norm_nonneg _) hx _
                    _ ≤ (1 / 2 : ℝ) ^ n := by
                        rw [pow_succ]
                        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
              _ ≤ 2 := half_geom_sum_le m
    have hQ_diff : ∀ K : ℕ, ‖Q K - P x‖ ≤ 2 * Real.exp 2 * ‖x‖ ^ 9 := by
      intro K
      have hstep : ∀ k : ℕ, ‖Q k - P x‖ ≤ (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (Real.exp 2 * ‖x‖ ^ 9) := by
        intro k
        induction k with
        | zero => simp [Q, P]
        | succ k ih =>
          have hQk : Q (k + 1) - P x = (Q k - P x) - Q k * x ^ (k + 8 + 1) := by
            dsimp [Q]
            rw [show k + 1 + 8 = (k + 8) + 1 by omega, Finset.prod_range_succ]
            ring
          rw [hQk, Finset.sum_range_succ, add_mul]
          calc ‖(Q k - P x) - Q k * x ^ (k + 8 + 1)‖
              ≤ ‖Q k - P x‖ + ‖Q k * x ^ (k + 8 + 1)‖ := norm_sub_le _ _
            _ ≤ (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (Real.exp 2 * ‖x‖ ^ 9) +
                (1 / 2 : ℝ) ^ k * (Real.exp 2 * ‖x‖ ^ 9) := by
                  apply add_le_add ih
                  rw [norm_mul, norm_pow, show k + 8 + 1 = 9 + k by omega, pow_add]
                  have h1 := hQ_norm (k + 8)
                  have h2 : ‖x‖ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
                  have h3 : 0 ≤ ‖x‖ ^ 9 := pow_nonneg (norm_nonneg _) 9
                  calc ‖Q k‖ * (‖x‖ ^ 9 * ‖x‖ ^ k)
                      = (‖Q k‖ * ‖x‖ ^ k) * ‖x‖ ^ 9 := by ring
                    _ ≤ (Real.exp 2 * (1 / 2 : ℝ) ^ k) * ‖x‖ ^ 9 :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) k) (Real.exp_pos 2).le) h3
                    _ = (1 / 2 : ℝ) ^ k * (Real.exp 2 * ‖x‖ ^ 9) := by ring
      calc ‖Q K - P x‖ ≤ (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) * (Real.exp 2 * ‖x‖ ^ 9) := hstep K
        _ ≤ 2 * (Real.exp 2 * ‖x‖ ^ 9) :=
            mul_le_mul_of_nonneg_right (half_geom_sum_le K)
              (mul_nonneg (Real.exp_pos 2).le (pow_nonneg (norm_nonneg _) 9))
        _ = 2 * Real.exp 2 * ‖x‖ ^ 9 := by ring
    have hlim : Tendsto Q atTop (𝓝 (euler x)) := by
      have hm := ModularForm.multipliable_one_sub_pow (lt_of_le_of_lt hx (by norm_num))
      exact hm.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 8)
    have hnorm_lim : Tendsto (fun K => ‖Q K - P x‖) atTop (𝓝 ‖euler x - P x‖) :=
      (hlim.sub_const (P x)).norm
    have hle := le_of_tendsto hnorm_lim (Eventually.of_forall hQ_diff)
    have hexp_pos : 0 ≤ Real.exp 2 * ‖x‖ ^ 9 := mul_nonneg (Real.exp_pos 2).le (pow_nonneg (norm_nonneg _) 9)
    linarith
  have hev : ∀ᶠ x : ℂ in 𝓝 0, ‖euler x - P x‖ ≤ (4 * Real.exp 2) * ‖x‖ ^ 9 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact hbound x (by simpa using hx)
  obtain ⟨R, hR_an, hR_eq⟩ := analyticAt_factor_pow (heu.sub hP) (by positivity) hev
  refine ⟨R, hR_an, ?_⟩
  filter_upwards [hR_eq] with x hx
  have hx' : euler x - P x = x ^ 9 * R x := hx
  dsimp only [P] at hx'
  linear_combination hx'

structure Poly9 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  deriving DecidableEq

def coeff9 (p : Poly9) : ℕ → ℤ
  | 0 => p.c0
  | 1 => p.c1
  | 2 => p.c2
  | 3 => p.c3
  | 4 => p.c4
  | 5 => p.c5
  | 6 => p.c6
  | 7 => p.c7
  | 8 => p.c8
  | _ => 0

def one9 : Poly9 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩

def mul9 : Poly9 → Poly9 → Poly9
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
    ⟨a0 * b0,
     a0 * b1 + a1 * b0,
     a0 * b2 + a1 * b1 + a2 * b0,
     a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
     a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
     a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0,
     a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0,
     a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0,
     a0 * b8 + a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 + a8 * b0⟩

def factor9 (m : ℕ) : Poly9 :=
  ⟨if m = 0 then 0 else 1,
   if m = 1 then -1 else 0,
   if m = 2 then -1 else 0,
   if m = 3 then -1 else 0,
   if m = 4 then -1 else 0,
   if m = 5 then -1 else 0,
   if m = 6 then -1 else 0,
   if m = 7 then -1 else 0,
   if m = 8 then -1 else 0⟩

def eulerPoly9FromProd (d : ℕ) : Poly9 :=
  (List.range 8).foldl (fun acc n => mul9 acc (factor9 (d * (n + 1)))) one9

def eulerPoly9 : ℕ → Poly9
  | 1 => ⟨1, -1, -1, 0, 0, 1, 0, 1, 0⟩
  | 2 => ⟨1, 0, -1, 0, -1, 0, 0, 0, 0⟩
  | 3 => ⟨1, 0, 0, -1, 0, 0, -1, 0, 0⟩
  | 4 => ⟨1, 0, 0, 0, -1, 0, 0, 0, -1⟩
  | 6 => ⟨1, 0, 0, 0, 0, 0, -1, 0, 0⟩
  | 8 => ⟨1, 0, 0, 0, 0, 0, 0, 0, -1⟩
  | _ => one9

def invEulerPoly9 : ℕ → Poly9
  | 1 => ⟨1, 1, 2, 3, 5, 7, 11, 15, 22⟩
  | 2 => ⟨1, 0, 1, 0, 2, 0, 3, 0, 5⟩
  | 3 => ⟨1, 0, 0, 1, 0, 0, 2, 0, 0⟩
  | 4 => ⟨1, 0, 0, 0, 1, 0, 0, 0, 2⟩
  | 6 => ⟨1, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 8 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 1⟩
  | _ => one9

def pow9 (p : Poly9) : ℕ → Poly9
  | 0 => one9
  | n + 1 => mul9 (pow9 p n) p

def zpowEulerPoly9 (d : ℕ) (r : ℤ) : Poly9 :=
  if 9 ≤ d then one9
  else match r with
    | Int.ofNat n => pow9 (eulerPoly9 d) n
    | Int.negSucc n => pow9 (invEulerPoly9 d) (n + 1)

def unitPoly9 (v : List (ℕ × ℤ)) : Poly9 :=
  v.foldr (fun e acc => if 9 ≤ e.1 then acc else mul9 (zpowEulerPoly9 e.1 e.2) acc) one9

noncomputable def eval9 (p : Poly9) (q : ℂ) : ℂ :=
  ∑ k : Fin 9, (coeff9 p k.val : ℂ) * q ^ k.val

def Approx9 (g : ℂ → ℂ) (p : Poly9) : Prop :=
  AnalyticAt ℂ g 0 ∧ ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
    g =ᶠ[𝓝 0] fun q => eval9 p q + q ^ 9 * R q

private lemma mul9_one_left (p : Poly9) : mul9 one9 p = p := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  simp [mul9, one9]

private lemma pow9_one (n : ℕ) : pow9 one9 n = one9 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow9, ih, mul9_one_left]

private lemma coeff9_mul9 (p s : Poly9) (k : Fin 9) :
    coeff9 (mul9 p s) k.val =
      ∑ i : Fin 9, ∑ j : Fin 9, if i.val + j.val = k.val then coeff9 p i.val * coeff9 s j.val else 0 := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  rcases s with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩
  fin_cases k <;> simp [mul9, coeff9, Fin.sum_univ_succ] <;> ring

private lemma coeff9_factor9 (m : ℕ) (k : Fin 9) :
    coeff9 (factor9 m) k.val = (if k.val = 0 then (1 : ℤ) else 0) - (if k.val = m then 1 else 0) := by
  fin_cases k <;> simp [factor9, coeff9] <;> split_ifs <;> omega

lemma eval9_one (q : ℂ) : eval9 one9 q = 1 := by
  unfold eval9
  rw [Finset.sum_eq_single ⟨0, by decide⟩]
  · simp [coeff9, one9]
  · intro b _ hb
    have h0 : coeff9 one9 b.val = 0 := by
      fin_cases b <;> first | exact absurd rfl hb | rfl
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma approx9_one : Approx9 (fun _ => 1) one9 :=
  ⟨analyticAt_const, fun _ => 0, analyticAt_const,
   Eventually.of_forall fun q => by simp [eval9_one]⟩

lemma eval9_mul (p s : Poly9) (q : ℂ) :
    eval9 p q * eval9 s q =
      eval9 (mul9 p s) q + q ^ 9 *
        (∑ i : Fin 9, ∑ j : Fin 9,
          if 9 ≤ i.val + j.val then (coeff9 p i.val : ℂ) * (coeff9 s j.val : ℂ) * q ^ (i.val + j.val - 9) else 0) := by
  unfold eval9
  simp_rw [coeff9_mul9]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ (i j : Fin 9),
      ((coeff9 p i.val : ℂ) * q ^ i.val) * ((coeff9 s j.val : ℂ) * q ^ j.val) =
        (∑ k : Fin 9, ((if i.val + j.val = k.val then coeff9 p i.val * coeff9 s j.val else 0 : ℤ) : ℂ) * q ^ k.val) +
        q ^ 9 * (if 9 ≤ i.val + j.val then (coeff9 p i.val : ℂ) * (coeff9 s j.val : ℂ) * q ^ (i.val + j.val - 9) else 0) := by
    intro i j
    by_cases hlt : i.val + j.val < 9
    · rw [if_neg (by omega), mul_zero, add_zero]
      rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
      · simp; ring
      · intro k _ hk
        have hne : i.val + j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hge : 9 ≤ i.val + j.val := by omega
      have hsum0 : (∑ k : Fin 9, ((if i.val + j.val = k.val then coeff9 p i.val * coeff9 s j.val else 0 : ℤ) : ℂ) * q ^ k.val) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hne : i.val + j.val ≠ k.val := by have := k.isLt; omega
        simp [hne]
      rw [hsum0, zero_add, if_pos hge]
      have hpow : q ^ 9 * ((coeff9 p i.val : ℂ) * (coeff9 s j.val : ℂ) * q ^ (i.val + j.val - 9)) =
          (coeff9 p i.val : ℂ) * (coeff9 s j.val : ℂ) * (q ^ 9 * q ^ (i.val + j.val - 9)) := by ring
      rw [hpow, ← pow_add, Nat.add_sub_of_le hge, pow_add]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp_rw [Int.cast_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma approx9_mul {g h : ℂ → ℂ} {p s : Poly9} (hg : Approx9 g p) (hh : Approx9 h s) :
    Approx9 (fun q => g q * h q) (mul9 p s) := by
  rcases hg with ⟨ag, Rg, aRg, eqg⟩
  rcases hh with ⟨ah, Rh, aRh, eqh⟩
  let tailPoly : ℂ → ℂ := fun q =>
    ∑ i : Fin 9, ∑ j : Fin 9,
      if 9 ≤ i.val + j.val then (coeff9 p i.val : ℂ) * (coeff9 s j.val : ℂ) * q ^ (i.val + j.val - 9) else 0
  have atail : AnalyticAt ℂ tailPoly 0 := by
    unfold tailPoly
    apply Finset.analyticAt_fun_sum; intro i _
    apply Finset.analyticAt_fun_sum; intro j _
    by_cases hij : 9 ≤ i.val + j.val
    · simp only [if_pos hij]; fun_prop
    · simp only [if_neg hij]; exact analyticAt_const
  have ae1 : AnalyticAt ℂ (eval9 p) 0 := by
    unfold eval9; apply Finset.analyticAt_fun_sum; intro k _; fun_prop
  have ae2 : AnalyticAt ℂ (eval9 s) 0 := by
    unfold eval9; apply Finset.analyticAt_fun_sum; intro k _; fun_prop
  refine ⟨ag.mul ah,
    fun q => tailPoly q + eval9 p q * Rh q + eval9 s q * Rg q + q ^ 9 * Rg q * Rh q,
    ((atail.add (ae1.mul aRh)).add (ae2.mul aRg)).add (((by fun_prop : AnalyticAt ℂ (fun q : ℂ => q ^ 9) 0).mul aRg).mul aRh),
    ?_⟩
  filter_upwards [eqg, eqh] with q hq1 hq2
  rw [hq1, hq2]
  have em := eval9_mul p s q
  dsimp only [tailPoly]
  linear_combination em

lemma approx9_factor (m : ℕ) : Approx9 (fun q => 1 - q ^ m) (factor9 m) := by
  have han : AnalyticAt ℂ (fun q : ℂ => 1 - q ^ m) 0 := by fun_prop
  by_cases hm : m < 9
  · refine ⟨han, fun _ => 0, analyticAt_const, Eventually.of_forall fun q => ?_⟩
    change 1 - q ^ m = eval9 (factor9 m) q + q ^ 9 * 0
    unfold eval9
    simp_rw [coeff9_factor9, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have s1 : (∑ k : Fin 9, ((if k.val = 0 then (1 : ℤ) else 0 : ℤ) : ℂ) * q ^ k.val) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · simp
      · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : (∑ k : Fin 9, ((if k.val = m then (1 : ℤ) else 0 : ℤ) : ℂ) * q ^ k.val) = q ^ m := by
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb; have : b.val ≠ m := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2]; ring
  · have hge : 9 ≤ m := by omega
    refine ⟨han, fun q => -(q ^ (m - 9)), by fun_prop, Eventually.of_forall fun q => ?_⟩
    change 1 - q ^ m = eval9 (factor9 m) q + q ^ 9 * -(q ^ (m - 9))
    have s0 : eval9 (factor9 m) q = 1 := by
      unfold eval9
      simp_rw [coeff9_factor9]
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · have hm0 : (0 : ℕ) ≠ m := by omega
        simp [hm0]
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
        have hbm : b.val ≠ m := by have := b.isLt; omega
        simp [hb0, hbm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s0]
    have hp : q ^ 9 * -(q ^ (m - 9)) = -(q ^ m) := by
      rw [mul_neg, ← pow_add, Nat.add_sub_of_le hge]
    rw [hp]; ring

lemma approx9_euler_comp {d : ℕ} (hd : 0 < d) :
    Approx9 (fun q => euler (q ^ d)) (eulerPoly9FromProd d) := by
  have hprod : ∀ k : ℕ, Approx9
      (fun q => ∏ n ∈ Finset.range k, (1 - q ^ (d * (n + 1))))
      ((List.range k).foldl (fun acc n => mul9 acc (factor9 (d * (n + 1)))) one9) := by
    intro k
    induction k with
    | zero => simpa using approx9_one
    | succ k ih =>
      simp only [Finset.prod_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact approx9_mul ih (approx9_factor (d * (k + 1)))
  rcases hprod 8 with ⟨_, R1, aR1, eq1⟩
  obtain ⟨R2, aR2, eq2⟩ := euler_approx9
  have heu : AnalyticAt ℂ (fun q : ℂ => euler (q ^ d)) 0 := by
    have heu0 : AnalyticAt ℂ euler ((0 : ℂ) ^ d) := by simpa [zero_pow hd.ne'] using euler_analytic
    exact heu0.comp (f := fun q : ℂ => q ^ d) (by fun_prop)
  have htend : Tendsto (fun q : ℂ => q ^ d) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℂ => q ^ d) 0 := (by fun_prop : Continuous (fun q : ℂ => q ^ d)).continuousAt
    simpa [zero_pow hd.ne'] using hc.tendsto
  have eq2' := htend.eventually eq2
  have aR2d : AnalyticAt ℂ (fun q : ℂ => R2 (q ^ d)) 0 := by
    have a0 : AnalyticAt ℂ R2 ((0 : ℂ) ^ d) := by simpa [zero_pow hd.ne'] using aR2
    exact a0.comp (f := fun q : ℂ => q ^ d) (by fun_prop)
  have hd9 : 9 ≤ 9 * d := by omega
  refine ⟨heu, fun q => R1 q + q ^ (9 * d - 9) * R2 (q ^ d),
    aR1.add ((by fun_prop : AnalyticAt ℂ (fun q : ℂ => q ^ (9 * d - 9)) 0).mul aR2d), ?_⟩
  filter_upwards [eq1, eq2'] with q hq1 hq2
  change euler (q ^ d) = _ at hq2 ⊢
  have hprod_eq : (∏ n ∈ Finset.range 8, (1 - (q ^ d) ^ (n + 1))) =
      ∏ n ∈ Finset.range 8, (1 - q ^ (d * (n + 1))) := by
    apply Finset.prod_congr rfl; intro n _; rw [← pow_mul]
  have hpow_eq : (q ^ d) ^ 9 = q ^ 9 * q ^ (9 * d - 9) := by
    rw [← pow_mul, mul_comm d 9, ← pow_add, Nat.add_sub_of_le hd9]
  rw [hq2, hprod_eq, hq1, hpow_eq]
  unfold eulerPoly9FromProd
  ring

lemma approx9_pow {g : ℂ → ℂ} {p : Poly9} (hg : Approx9 g p) :
    ∀ n : ℕ, Approx9 (fun q => g q ^ n) (pow9 p n)
  | 0 => by simpa [pow9] using approx9_one
  | n + 1 => by
    simp only [pow_succ, pow9]
    exact approx9_mul (approx9_pow hg n) hg

lemma approx9_inv {g : ℂ → ℂ} {p s : Poly9} (hg : Approx9 g p)
    (hg0 : g 0 ≠ 0) (hinv : mul9 p s = one9) :
    Approx9 (fun q => (g q)⁻¹) s := by
  have han_inv : AnalyticAt ℂ (fun q => (g q)⁻¹) 0 := hg.1.inv hg0
  have hs_approx : Approx9 (eval9 s) s :=
    ⟨by unfold eval9; apply Finset.analyticAt_fun_sum; intro k _; fun_prop,
     fun _ => 0, analyticAt_const, Eventually.of_forall fun q => by simp⟩
  rcases approx9_mul hg hs_approx with ⟨_, Rt, aRt, eqt⟩
  rw [hinv] at eqt
  have hne : ∀ᶠ q in 𝓝 (0 : ℂ), g q ≠ 0 := hg.1.continuousAt.eventually_ne hg0
  refine ⟨han_inv, fun q => -(Rt q) / g q, (aRt.neg).div hg.1 hg0, ?_⟩
  filter_upwards [eqt, hne] with q hq hnz
  change g q * eval9 s q = eval9 one9 q + q ^ 9 * Rt q at hq
  rw [eval9_one q] at hq
  field_simp [hnz]
  linear_combination -hq

def levelDivisors : List ℕ := [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96]

theorem eulerPoly9_inv_ok :
    ∀ d ∈ levelDivisors, 0 < d ∧ eulerPoly9FromProd d = eulerPoly9 d ∧
      mul9 (eulerPoly9 d) (invEulerPoly9 d) = one9 ∧
      (9 ≤ d → eulerPoly9 d = one9 ∧ invEulerPoly9 d = one9) := by
  decide +kernel

noncomputable def unitPart (v : List (ℕ × ℤ)) (q : ℂ) : ℂ :=
  (v.map fun e => euler (q ^ e.1) ^ e.2).prod

lemma approx9_zpow_euler {d : ℕ} (hd : d ∈ levelDivisors) (r : ℤ) :
    Approx9 (fun q => euler (q ^ d) ^ r) (zpowEulerPoly9 d r) := by
  obtain ⟨hpos, hfrom, hinv, hge9⟩ := eulerPoly9_inv_ok d hd
  have hcomp : Approx9 (fun q => euler (q ^ d)) (eulerPoly9 d) := by
    rw [← hfrom]; exact approx9_euler_comp hpos
  have hz0 : euler ((0 : ℂ) ^ d) ≠ 0 := by simp [zero_pow hpos.ne', euler_zero]
  have hbase : Approx9 (fun q => euler (q ^ d) ^ r)
      (match r with | Int.ofNat n => pow9 (eulerPoly9 d) n | Int.negSucc n => pow9 (invEulerPoly9 d) (n + 1)) := by
    cases r with
    | ofNat n =>
      simpa using approx9_pow hcomp n
    | negSucc n =>
      have hinv_app := approx9_inv hcomp hz0 hinv
      have hp := approx9_pow hinv_app (n + 1)
      refine ⟨hp.1.congr ?_, ?_⟩
      · exact Eventually.of_forall fun q => by dsimp only; rw [zpow_negSucc, inv_pow]
      · rcases hp with ⟨_, R, aR, eqR⟩
        refine ⟨R, aR, eqR.mono fun q hq => ?_⟩
        change (euler (q ^ d)) ^ Int.negSucc n = _
        rw [zpow_negSucc, ← inv_pow]
        exact hq
  unfold zpowEulerPoly9
  split_ifs with h9
  · obtain ⟨he1, hi1⟩ := hge9 h9
    cases r with
    | ofNat n => simpa [he1, pow9_one] using hbase
    | negSucc n => simpa [hi1, pow9_one] using hbase
  · exact hbase

lemma approx9_unitPart (v : List (ℕ × ℤ)) (hv : ∀ e ∈ v, e.1 ∈ levelDivisors) :
    Approx9 (unitPart v) (unitPoly9 v) := by
  induction v with
  | nil =>
    exact approx9_one
  | cons e v ih =>
    simp only [unitPoly9, List.foldr_cons]
    have h1 := approx9_zpow_euler (hv e List.mem_cons_self) e.2
    have h2 := ih fun t ht => hv t (List.mem_cons_of_mem _ ht)
    change Approx9 (fun q => euler (q ^ e.1) ^ e.2 * unitPart v q) _
    split_ifs with h9
    · have hz1 : zpowEulerPoly9 e.1 e.2 = one9 := by simp [zpowEulerPoly9, h9]
      rw [hz1] at h1
      simpa [mul9_one_left, unitPoly9] using approx9_mul h1 h2
    · exact approx9_mul h1 h2

lemma unitPart_diff_germ {v1 v2 : List (ℕ × ℤ)}
    (hv1 : ∀ e ∈ v1, e.1 ∈ levelDivisors) (hv2 : ∀ e ∈ v2, e.1 ∈ levelDivisors)
    {deg : ℕ} (hdeg : deg < 9)
    (hlow : ∀ k : ℕ, k < deg → coeff9 (unitPoly9 v1) k = coeff9 (unitPoly9 v2) k) :
    let L : ℤ := coeff9 (unitPoly9 v1) deg - coeff9 (unitPoly9 v2) deg
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧
      (fun q => unitPart v1 q - unitPart v2 q) =ᶠ[𝓝 0]
        fun q => q ^ deg * ((L : ℂ) + q * B q) := by
  intro L
  rcases approx9_unitPart v1 hv1 with ⟨_, R1, aR1, eq1⟩
  rcases approx9_unitPart v2 hv2 with ⟨_, R2, aR2, eq2⟩
  let mid : ℂ → ℂ := fun q =>
    ∑ k : Fin 9,
      if deg < k.val then
        ((coeff9 (unitPoly9 v1) k.val - coeff9 (unitPoly9 v2) k.val : ℤ) : ℂ) * q ^ (k.val - deg - 1)
      else 0
  have amid : AnalyticAt ℂ mid 0 := by
    unfold mid
    apply Finset.analyticAt_fun_sum; intro k _
    by_cases hk : deg < k.val
    · simp only [if_pos hk]; fun_prop
    · simp only [if_neg hk]; exact analyticAt_const
  let B : ℂ → ℂ := fun q => mid q + q ^ (8 - deg) * (R1 q - R2 q)
  have aB : AnalyticAt ℂ B 0 :=
    amid.add ((by fun_prop : AnalyticAt ℂ (fun q : ℂ => q ^ (8 - deg)) 0).mul (aR1.sub aR2))
  refine ⟨B, aB, ?_⟩
  filter_upwards [eq1, eq2] with q hq1 hq2
  rw [hq1, hq2]
  have hpoly : eval9 (unitPoly9 v1) q - eval9 (unitPoly9 v2) q =
      q ^ deg * ((L : ℂ) + q * mid q) := by
    unfold eval9 mid
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hterm : ∀ k : Fin 9,
        ((coeff9 (unitPoly9 v1) k.val : ℂ) * q ^ k.val - (coeff9 (unitPoly9 v2) k.val : ℂ) * q ^ k.val) =
        (if k.val = deg then q ^ deg * (L : ℂ) else 0) +
        q ^ deg * (q * if deg < k.val then ((coeff9 (unitPoly9 v1) k.val - coeff9 (unitPoly9 v2) k.val : ℤ) : ℂ) * q ^ (k.val - deg - 1) else 0) := by
      intro k
      rcases lt_trichotomy k.val deg with hlt | heq | hgt
      · rw [hlow k.val hlt, if_neg hlt.ne, if_neg (by omega)]
        ring
      · subst heq
        rw [if_pos rfl, if_neg (by omega)]
        dsimp [L]; push_cast; ring
      · rw [if_neg hgt.ne', if_pos hgt]
        have hexp : q ^ deg * (q * (((coeff9 (unitPoly9 v1) k.val - coeff9 (unitPoly9 v2) k.val : ℤ) : ℂ) * q ^ (k.val - deg - 1))) =
            ((coeff9 (unitPoly9 v1) k.val - coeff9 (unitPoly9 v2) k.val : ℤ) : ℂ) * (q ^ (deg + 1) * q ^ (k.val - deg - 1)) := by
          rw [pow_succ]; ring
        rw [hexp, ← pow_add, show deg + 1 + (k.val - deg - 1) = k.val by omega]
        push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsingle : (∑ k : Fin 9, if k.val = deg then q ^ deg * (L : ℂ) else 0) = q ^ deg * (L : ℂ) := by
      rw [Finset.sum_eq_single ⟨deg, hdeg⟩]
      · simp
      · intro b _ hb; have : b.val ≠ deg := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]; ring
  have hrem : q ^ 9 * R1 q - q ^ 9 * R2 q = q ^ deg * (q * (q ^ (8 - deg) * (R1 q - R2 q))) := by
    have hp : q ^ deg * (q * q ^ (8 - deg)) = q ^ 9 := by
      rw [← mul_assoc, ← pow_succ, ← pow_add, show deg + 1 + (8 - deg) = 9 by omega]
    linear_combination (R1 q - R2 q) * hp.symm
  dsimp only [B]
  linear_combination hpoly + hrem

end Approx9

section EtaFramework
open Complex UpperHalfPlane ModularForm Function Filter Matrix Matrix.SpecialLinearGroup
  ModularGroup CongruenceSubgroup SlashInvariantForm
open OMA.R_oeis_a003185_R2
open scoped Topology MatrixGroups ModularForm Manifold

def weighted (v : List (ℕ × ℤ)) (f : ℕ → ℕ) : ℤ :=
  (v.map (fun e => (f e.1 : ℤ) * e.2)).sum

def sumExp {A : Type*} [AddCommGroup A] (v : List (ℕ × ℤ)) (f : ℕ → A) : A :=
  (v.map (fun e => e.2 • f e.1)).sum

def twiceRow (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  v.map (fun e => (e.1, 2 * e.2))

noncomputable def etaProduct (v : List (ℕ × ℤ)) (z : ℍ) : ℂ :=
  (v.map fun (e : ℕ × ℤ) => ModularForm.eta (e.1 * (z : ℂ)) ^ e.2).prod

private lemma scaledQ (h : ℝ) (d : ℕ) (z : ℂ) :
    Periodic.qParam h (d * z) = Periodic.qParam h z ^ d := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma q24 (z : ℂ) : Periodic.qParam 24 z ^ 24 = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma eta_factor (v : List (ℕ × ℤ)) (z : ℍ) :
    etaProduct v z = Periodic.qParam 24 z ^ weighted v id * unitPart v (Periodic.qParam 1 z) := by
  induction v with
  | nil => simp [etaProduct, weighted, unitPart]
  | cons e v ih =>
    rcases e with ⟨d, r⟩
    simp only [etaProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    simp only [ModularForm.eta, eta_q, scaledQ, weighted, List.map_cons, List.sum_cons, id_eq,
      unitPart, List.prod_cons, mul_zpow, zpow_add₀ (Periodic.qParam_ne_zero _), euler]
    rw [← zpow_natCast (Periodic.qParam 24 (z : ℂ)) d, ← _root_.zpow_mul]
    ring

lemma eta_zvalue {v : List (ℕ × ℤ)} {m : ℤ} (hw : weighted v id = 24 * m) (z : ℍ) :
    etaProduct v z = (Periodic.qParam 1 z) ^ m * unitPart v (Periodic.qParam 1 z) := by
  rw [eta_factor, hw, _root_.zpow_mul]
  have hq : Periodic.qParam 24 (z : ℂ) ^ (24 : ℤ) = Periodic.qParam 1 (z : ℂ) := by
    exact_mod_cast q24 z
  rw [hq]

lemma unit_analytic (v : List (ℕ × ℤ)) (hv : ∀ e ∈ v, 0 < e.1) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 := by
  induction v with
  | nil => exact ⟨rfl, analyticAt_const⟩
  | cons e v ih =>
    obtain ⟨val, an⟩ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
    have hd := hv e List.mem_cons_self
    have z0 : euler ((0 : ℂ) ^ e.1) = 1 := by simp [zero_pow hd.ne', euler_zero]
    have comp : AnalyticAt ℂ (fun q : ℂ => euler (q ^ e.1)) 0 := by
      have atPow : AnalyticAt ℂ euler ((0 : ℂ) ^ e.1) := by simpa [zero_pow hd.ne'] using euler_analytic
      exact atPow.comp (f := fun q : ℂ => q ^ e.1) (by fun_prop)
    change euler ((0 : ℂ) ^ e.1) ^ e.2 * unitPart v 0 = 1 ∧
      AnalyticAt ℂ (fun q => euler (q ^ e.1) ^ e.2 * unitPart v q) 0
    exact ⟨by simp [z0, val], (comp.zpow (by simp [z0])).mul an⟩

lemma cusp_germ (f : ℍ → ℂ) (g : ℂ → ℂ) (hg : ContinuousAt g 0)
    (rep : ∀ z : ℍ, f z = g (Periodic.qParam 1 z)) : cuspFunction 1 f =ᶠ[𝓝 0] g := by
  have punct : cuspFunction 1 f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hne hball
    have hq : q ≠ 0 := hne
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hball) hq
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq, Function.comp_apply,
      ofComplex_apply_of_im_pos him, rep ⟨_, him⟩, Periodic.qParam_right_inv one_ne_zero hq]
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE punct
  change Periodic.cuspFunction 1 _ 0 = _
  rw [Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' punct.symm).limUnder_eq

lemma eta_germ {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
    {m : ℕ} (hw : weighted v id = 24 * (m : ℤ)) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 ∧
      cuspFunction 1 (etaProduct v) =ᶠ[𝓝 0] fun q => q ^ m * unitPart v q := by
  obtain ⟨z0, an⟩ := unit_analytic v hv
  refine ⟨z0, an, cusp_germ _ _ ((show AnalyticAt ℂ (fun q : ℂ => q ^ m) 0 by fun_prop).mul an).continuousAt ?_⟩
  intro z
  simpa using eta_zvalue hw z

lemma coeff_of_monic_germ {g : ℍ → ℂ} {A : ℂ → ℂ} {p n : ℕ}
    (hA0 : A 0 = 1) (hAan : AnalyticAt ℂ A 0)
    (hgerm : cuspFunction 1 g =ᶠ[𝓝 0] fun q => q ^ p * A q) (hn : n ≤ p) :
    (qExpansion 1 g).coeff n = if n = p then 1 else 0 := by
  have hp : AnalyticAt ℂ (fun q : ℂ => q ^ p) 0 := by fun_prop
  rw [qExpansion_coeff, hgerm.iteratedDeriv_eq n, iteratedDeriv_fun_mul hp.contDiffAt hAan.contDiffAt]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases eq : n = p
  · subst n
    simp [hA0, Nat.factorial_ne_zero]
  · have each : ∀ i ∈ Finset.range (n + 1), i ≠ p := by
      intro i hi; have := Finset.mem_range.mp hi; omega
    rw [Finset.sum_eq_zero (fun i hi => by simp [each i hi])]
    simp [eq]

lemma eta_holo {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1) : MDiff (etaProduct v) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have all : ∀ (w : List (ℕ × ℤ)), (∀ e ∈ w, 0 < e.1) → ∀ (z : ℂ), 0 < z.im →
      DifferentiableAt ℂ (fun y : ℂ => (w.map (fun (d, r) => ModularForm.eta (d * y) ^ r)).prod) z := by
    intro w pos z hz
    induction w with
    | nil => exact differentiableAt_const _
    | cons e w ih =>
      have hpos := pos e List.mem_cons_self
      have him : 0 < ((e.1 : ℂ) * z).im := by simp; positivity
      have he := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet him).comp z
        (show DifferentiableAt ℂ (fun y : ℂ => (e.1 : ℂ) * y) z by fun_prop)
      exact (he.zpow (m := e.2) (Or.inl (ModularForm.eta_ne_zero him))).mul
        (ih (fun t ht => pos t (List.mem_cons_of_mem _ ht)))
  apply DifferentiableOn.congr
    (f := fun y : ℂ => (v.map (fun (d, r) => ModularForm.eta (d * y) ^ r)).prod)
    (fun z hz => (all v hv z hz).differentiableWithinAt)
  intro z hz
  simp [etaProduct, Function.comp_apply, ofComplex_apply_of_im_pos hz]

lemma eta_nonzero {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1) (z : ℍ) :
    etaProduct v z ≠ 0 := by
  induction v with
  | nil => exact one_ne_zero
  | cons e v ih =>
    have hz : 0 < ((e.1 : ℂ) * (z : ℂ)).im := by
      have := hv e List.mem_cons_self; have := z.im_pos; simp; positivity
    exact mul_ne_zero (zpow_ne_zero _ (ModularForm.eta_ne_zero hz))
      (ih fun t ht => hv t (List.mem_cons_of_mem _ ht))

theorem triangular_scale (m : ℕ) (hm : 0 < m) (a b c t : ℤ) (det : a * t - b * c = 1) :
    let g := Int.gcd m c
    ∃ h : ℕ, 0 < h ∧ m = g * h ∧ ∃ A B C E s : ℤ,
      A * E - B * C = 1 ∧ A * g = m * a ∧ C * g = c ∧ A * s + B * h = m * b ∧ C * s + E * h = t := by
  dsimp only
  let g := Int.gcd m c
  have gp : 0 < g := by
    by_contra! hz
    have dz := Int.gcd_dvd_left (m : ℤ) c
    change (g : ℤ) ∣ m at dz
    rw [show g = 0 by omega] at dz
    simp_all
  have gm : g ∣ m := by exact_mod_cast Int.gcd_dvd_left (m : ℤ) c
  obtain ⟨h, eh⟩ := gm
  have ehz : (m : ℤ) = g * (h : ℤ) := by exact_mod_cast eh
  have hp : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  obtain ⟨C, ec⟩ := Int.gcd_dvd_right (m : ℤ) c
  change c = (g : ℤ) * C at ec
  let u := Int.gcdA m c
  let v := Int.gcdB m c
  have bez : (g : ℤ) = m * u + c * v := Int.gcd_eq_gcd_ab _ _
  let A : ℤ := h * a
  let E : ℤ := u * t
  let B : ℤ := u * m * b - v
  have ea : A * (g : ℤ) = m * a := by dsimp [A]; rw [ehz]; ring
  have eC : C * (g : ℤ) = c := by rw [ec, mul_comm]
  have det' : A * E - B * C = 1 := by
    apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by positivity)
    calc (A * E - B * C) * (g : ℤ) = (m * a) * E - B * c := by rw [← ea, ← eC]; ring
         _ = (1 : ℤ) * g := by dsimp [B, E]; linear_combination (m : ℤ) * u * det - bez
  have hbot : A * t - C * (m * b) = (h : ℤ) := by
    apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by positivity)
    calc (A * t - C * (m * b)) * (g : ℤ) = (m * a) * t - c * (m * b) := by rw [← ea, ← eC]; ring
         _ = (h : ℤ) * g := by linear_combination (m : ℤ) * det + ehz
  refine ⟨h, hp, eh, A, B, C, E, E * (m * b) - B * t, det', ea, eC, ?_, ?_⟩
  · linear_combination (m * b) * det' - B * hbot
  · linear_combination t * det' - E * hbot

noncomputable def autom (γ : SL(2, ℤ)) (z : ℍ) : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)

lemma autom_ne (γ : SL(2, ℤ)) (z : ℍ) : autom γ z ≠ 0 := by
  simpa [autom, denom] using denom_ne_zero (γ : GL (Fin 2) ℝ) z

lemma eta_norm_action (γ : SL(2, ℤ)) (w : ℍ) :
    ‖ModularForm.eta ((γ • w : ℍ) : ℂ)‖ ^ 2 = ‖autom γ w‖ * ‖ModularForm.eta w‖ ^ 2 := by
  have inv : (ModularForm.discriminant ∣[(12 : ℤ)] γ) = ModularForm.discriminant := by
    rw [SL_slash]
    exact slash_action_eqn CuspForm.discriminant _ ⟨γ, rfl⟩
  have tr := (slash_action_eq'_iff 12 _ γ w).mp (congrFun inv w)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
  have H := congrArg norm tr
  simpa only [discriminant, norm_pow, norm_mul, zpow_ofNat, mul_pow, ← pow_mul, autom] using H

noncomputable def upperTri (g h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h) (z : ℍ) : ℍ :=
  ⟨((g : ℂ) * z + s) / h, by have := z.im_pos; simp [Complex.div_natCast_im]; positivity⟩

lemma upperTri_im (g h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h) (z : ℍ) :
    (upperTri g h s hg hh z).im = g * z.im / h := by simp [upperTri, Complex.div_natCast_im]

lemma scale_action (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    let g := Int.gcd m (γ 1 0)
    ∃ (h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h), m = g * h ∧
      ∀ z : ℍ, ‖ModularForm.eta ((m : ℂ) * ((γ • z : ℍ) : ℂ))‖ ^ 2 =
        ‖autom γ z‖ / h * ‖ModularForm.eta (upperTri g h s hg hh z)‖ ^ 2 := by
  let g := Int.gcd m (γ 1 0)
  have det := γ.property
  rw [Matrix.det_fin_two] at det
  obtain ⟨h, hh, hmul, A, B, C, E, s, det', u, v, w, y⟩ :=
    triangular_scale m hm _ _ _ _ det
  change A * (g : ℤ) = _ at u
  change C * (g : ℤ) = _ at v
  have hg : 0 < g := by by_contra! hn; change m = g * h at hmul; simp_all
  let M : SL(2, ℤ) := ⟨!![A, B; C, E], by simpa [Matrix.det_fin_two] using det'⟩
  refine ⟨h, s, hg, hh, hmul, fun z => ?_⟩
  let x := upperTri g h s hg hh z
  have hx : (x : ℂ) = ((g : ℂ) * z + s) / h := rfl
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have uc : (A : ℂ) * g = m * (γ 0 0 : ℂ) := by exact_mod_cast u
  have vc : (C : ℂ) * g = (γ 1 0 : ℂ) := by exact_mod_cast v
  have wc : (A : ℂ) * s + B * (h : ℂ) = m * (γ 0 1 : ℂ) := by exact_mod_cast w
  have yc : (C : ℂ) * s + E * (h : ℂ) = (γ 1 1 : ℂ) := by exact_mod_cast y
  have den : autom M x = autom γ z / h := by
    change (C : ℂ) * x + E = _; rw [hx, autom]
    field_simp
    linear_combination (z : ℂ) * vc + yc
  have num : (A : ℂ) * x + B = m * ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / h := by
    rw [hx]; field_simp
    linear_combination (z : ℂ) * uc + wc
  have mob (P : SL(2, ℤ)) (t : ℍ) :
      ((P • t : ℍ) : ℂ) = ((P 0 0 : ℂ) * t + (P 0 1 : ℂ)) / autom P t := by
    rw [coe_specialLinearGroup_apply]; simp [autom]
  have arg : ((M • x : ℍ) : ℂ) = (m : ℂ) * ((γ • z : ℍ) : ℂ) := by
    rw [mob, mob]
    change ((A : ℂ) * x + B) / autom M x = _
    rw [num, den]; field_simp [autom_ne γ z]
  rw [← arg, eta_norm_action, den, norm_div]
  simp only [Complex.norm_natCast]; rfl

noncomputable def radial (z : ℍ) : ℝ := Real.exp (-Real.pi * z.im / (6 * 96))
def widthTerm (γ : SL(2, ℤ)) (m : ℕ) : ℕ := (96 / m) * (Int.gcd m (γ 1 0)) ^ 2
noncomputable def residual (γ : SL(2, ℤ)) (m : ℕ) (z : ℍ) : ℝ :=
  ‖ModularForm.eta ((m : ℂ) * ((γ • z : ℍ) : ℂ))‖ ^ 2 /
    (‖autom γ z‖ * radial z ^ widthTerm γ m)

lemma radial_pos (z : ℍ) : 0 < radial z := Real.exp_pos _

theorem residual_limit (γ : SL(2, ℤ)) {m : ℕ} (hm : 0 < m) (hdiv : m ∣ 96) :
    Tendsto (residual γ m) atImInfty (𝓝 ((Int.gcd m (γ 1 0) : ℝ) / m)) := by
  let g := Int.gcd m (γ 1 0)
  obtain ⟨h, s, hg, hh, mm, ev⟩ := scale_action m hm γ
  change m = g * h at mm
  let w := upperTri g h s hg hh
  have toInf : Tendsto w atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    change Tendsto (fun z => (w z).im) atImInfty atTop
    have base : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    simpa only [w, upperTri_im, div_eq_mul_inv] using
      ((base.const_mul_atTop (by exact_mod_cast hg : (0 : ℝ) < g)).atTop_mul_const
       (inv_pos.mpr (by exact_mod_cast hh : (0 : ℝ) < h)))
  have eu : ContinuousAt euler (0 : ℂ) := euler_analytic.continuousAt
  have ht := (eu.tendsto.comp ((qParam_tendsto_atImInfty one_pos).comp toInf)).norm.pow 2
  have ht' : Tendsto (fun z => ‖euler (Periodic.qParam 1 (w z))‖ ^ 2) atImInfty (𝓝 1) := by
    simpa [Function.comp_def, euler_zero] using ht
  have gn : (g : ℝ) ≠ 0 := by exact_mod_cast (show 0 < g from hg).ne'
  have limval : (g : ℝ) / m = 1 / h := by rw [mm]; push_cast; field_simp [gn]
  change Tendsto _ _ (𝓝 ((g : ℝ) / m))
  rw [limval]
  apply (ht'.div_const (h : ℝ)).congr'
  filter_upwards with z
  have ord : ((96 / m : ℕ) : ℝ) * m = 96 := by exact_mod_cast Nat.div_mul_cancel hdiv
  have mreal : (m : ℝ) = g * (h : ℝ) := by exact_mod_cast mm
  have mult : ((widthTerm γ m : ℕ) : ℝ) * h = 96 * g := by
    change (((96 / m) * g ^ 2 : ℕ) : ℝ) * h = _
    push_cast
    calc ((96 / m : ℕ) : ℝ) * (g : ℝ) ^ 2 * h = (((96 / m : ℕ) : ℝ) * m) * g := by rw [mreal]; ring
         _ = 96 * g := by rw [ord]
  have expo : ‖Periodic.qParam 24 (w z)‖ ^ 2 = radial z ^ widthTerm γ m := by
    have him : ((w z) : ℂ).im = g * z.im / h := upperTri_im _ _ _ _ _ _
    rw [Periodic.norm_qParam, radial, ← Real.exp_nat_mul, ← Real.exp_nat_mul, him,
      (eq_div_iff (by exact_mod_cast hh.ne' : (h : ℝ) ≠ 0)).mpr mult]
    congr 1; push_cast; ring
  have eta : ‖ModularForm.eta (w z)‖ ^ 2 = radial z ^ widthTerm γ m *
      ‖euler (Periodic.qParam 1 (w z))‖ ^ 2 := by
    rw [← expo, ModularForm.eta, norm_mul, mul_pow]; rfl
  unfold residual
  rw [ev, show upperTri ((m : ℤ).gcd (γ 1 0)) h s hg hh z = w z from rfl, eta]
  field_simp [(norm_pos_iff.mpr (autom_ne γ z)).ne', (radial_pos z).ne']

private def tab3 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  2,1,0,0,0,0,1,2,0,0,0,0,0,0,0,2,
  0,0,1,0,0,1,0,0,0,0,2,0,0,0,2,0,
  1,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,
  0,2,0,0,0,1,0,0,0,0,1,2,0,0,0,0,
  0]

def phi3 (a b c d : ZMod 3) : ZMod 3 :=
  (tab3[((a.val * 3 + b.val) * 3 + c.val) * 3 + d.val]! : ℕ)

theorem step3 : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phi3 b (-a) d (-c) = phi3 a b c d - 3 ∧
    phi3 a (a + b) c (c + d) = phi3 a b c d + 1 := by decide +kernel

def lift3 : ZMod 3 →+ ZMod 12 where
  toFun x := 4 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide +kernel

private def tab4 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,3,2,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,3,0,0,0,2,0,0,0,1,0,0,
  0,1,0,0,0,0,0,0,0,0,0,3,2,0,0,0,
  0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,3,
  0,3,0,0,2,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2,0,0,0,0,1,0,3,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,2,
  0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,1,
  0,0,0,1,0,0,2,0,0,3,0,0,0,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,2,0,3,0,0,
  0,0,0,3,0,0,0,0,0,1,0,0,0,0,2,0]

def phi4 (a b c d : ZMod 4) : ZMod 4 :=
  (tab4[((a.val * 4 + b.val) * 4 + c.val) * 4 + d.val]! : ℕ)

theorem step4 : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phi4 b (-a) d (-c) = phi4 a b c d - 3 ∧
    phi4 a (a + b) c (c + d) = phi4 a b c d + 1 := by decide +kernel

def lift4 : ZMod 4 →+ ZMod 12 where
  toFun x := 9 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide +kernel

def phase (a b c d : ℤ) : ZMod 12 :=
  lift3 (phi3 a b c d) + lift4 (phi4 a b c d)

theorem phase_steps (a b c d : ℤ) (det : a * d - b * c = 1) :
    phase b (-a) d (-c) = phase a b c d - 3 ∧
    phase a (a + b) c (c + d) = phase a b c d + 1 := by
  have h3 := step3 a b c d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) det)
  have h4 := step4 a b c d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) det)
  have hS : lift3 3 + lift4 3 = (3 : ZMod 12) := by decide
  have hT : lift3 1 + lift4 1 = (1 : ZMod 12) := by decide
  unfold phase; push_cast
  exact ⟨by rw [h3.1, h4.1, map_sub, map_sub, ← hS]; abel,
         by rw [h3.2, h4.2, map_add, map_add, ← hT]; abel⟩

-- Universal closed formulas on the 12 divisors of 96
theorem phi3_divisors : ∀ d ∈ levelDivisors, ∀ a b w : ZMod 3, a * a = 1 →
    phi3 a ((d : ZMod 3) * b) (((96 / d : ℕ) : ZMod 3) * w) a =
      a * b * (d : ZMod 3) - a * w * ((96 / d : ℕ) : ZMod 3) := by decide +kernel

theorem phi4_divisors : ∀ d ∈ levelDivisors, ∀ a b w : ZMod 4, a * a = 1 →
    phi4 a ((d : ZMod 4) * b) (((96 / d : ℕ) : ZMod 4) * w) a =
      (a - 1) + a * b * (d : ZMod 4) - a * w * ((96 / d : ℕ) : ZMod 4) := by decide +kernel

private lemma sumExp_cast_zmod {n : ℕ} (v : List (ℕ × ℤ)) (f : ℕ → ℤ) :
    sumExp v (fun d => ((f d : ℤ) : ZMod n)) = ((sumExp v f : ℤ) : ZMod n) := by
  induction v with
  | nil => simp [sumExp]
  | cons e v ih =>
    simp only [sumExp, List.map_cons, List.sum_cons, zsmul_eq_mul] at ih ⊢
    rw [ih]; push_cast; ring

theorem universal_phase_zero (u : List (ℕ × ℤ))
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors)
    (heven : sumExp u (fun _ => (1 : ℤ)) % 2 = 0)
    (hd1 : sumExp u (fun d => (d : ℤ)) % 12 = 0)
    (hd2 : sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0)
    (a b w t : ℤ) (hd : a * t - b * (96 * w) = 1) :
    sumExp u (fun m => phase a (m * b) ((96 / m : ℕ) * w) t) = 0 := by
  have det3 : (a : ZMod 3) * t = 1 := by
    have h : (a : ZMod 3) * t - b * (96 * w) = 1 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) hd
    simpa only [show (96 : ZMod 3) = 0 by decide, zero_mul, mul_zero, sub_zero] using h
  have det4 : (a : ZMod 4) * t = 1 := by
    have h : (a : ZMod 4) * t - b * (96 * w) = 1 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) hd
    simpa only [show (96 : ZMod 4) = 0 by decide, zero_mul, mul_zero, sub_zero] using h
  have diag3 : ∀ x y : ZMod 3, x * y = 1 → y = x := by decide
  have diag4 : ∀ x y : ZMod 4, x * y = 1 → y = x := by decide
  have ht3 : (t : ZMod 3) = (a : ZMod 3) := diag3 _ _ det3
  have ht4 : (t : ZMod 4) = (a : ZMod 4) := diag4 _ _ det4
  have ha3 : (a : ZMod 3) * (a : ZMod 3) = 1 := by
    calc (a : ZMod 3) * (a : ZMod 3) = (a : ZMod 3) * t := by rw [ht3]
      _ = 1 := det3
  have ha4 : (a : ZMod 4) * (a : ZMod 4) = 1 := by
    calc (a : ZMod 4) * (a : ZMod 4) = (a : ZMod 4) * t := by rw [ht4]
      _ = 1 := det4
  have hsum3 : sumExp u (fun m => phi3 a (m * b) ((96 / m : ℕ) * w) t) = 0 := by
    have hcongr : sumExp u (fun m => phi3 a (m * b) ((96 / m : ℕ) * w) t) =
        sumExp u (fun m => (a : ZMod 3) * (b : ZMod 3) * ((m : ℤ) : ZMod 3) -
          (a : ZMod 3) * (w : ZMod 3) * (((96 / m : ℕ) : ℤ) : ZMod 3)) := by
      unfold sumExp
      apply congrArg List.sum
      apply List.map_congr_left; intro e he
      apply congrArg (e.2 • ·)
      simp only [Int.cast_natCast, ht3]
      exact phi3_divisors e.1 (hdiv e he) a b w ha3
    have hlin : ∀ (v : List (ℕ × ℤ)),
        sumExp v (fun m => (a : ZMod 3) * (b : ZMod 3) * ((m : ℤ) : ZMod 3) -
          (a : ZMod 3) * (w : ZMod 3) * (((96 / m : ℕ) : ℤ) : ZMod 3)) =
        (a : ZMod 3) * (b : ZMod 3) * sumExp v (fun m => ((m : ℤ) : ZMod 3)) -
        (a : ZMod 3) * (w : ZMod 3) * sumExp v (fun m => (((96 / m : ℕ) : ℤ) : ZMod 3)) := by
      intro v; induction v with
      | nil => simp [sumExp]
      | cons e v ih =>
        simp only [sumExp, List.map_cons, List.sum_cons, zsmul_eq_mul] at ih ⊢
        rw [ih]; ring
    have hz1 : ((sumExp u (fun m => (m : ℤ)) : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by omega)
    have hz2 : ((sumExp u (fun m => ((96 / m : ℕ) : ℤ)) : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by omega)
    rw [hcongr, hlin, sumExp_cast_zmod, sumExp_cast_zmod, hz1, hz2]
    ring
  have hsum4 : sumExp u (fun m => phi4 a (m * b) ((96 / m : ℕ) * w) t) = 0 := by
    have hcongr : sumExp u (fun m => phi4 a (m * b) ((96 / m : ℕ) * w) t) =
        sumExp u (fun m => ((a : ZMod 4) - 1) * ((1 : ℤ) : ZMod 4) +
          (a : ZMod 4) * (b : ZMod 4) * ((m : ℤ) : ZMod 4) -
          (a : ZMod 4) * (w : ZMod 4) * (((96 / m : ℕ) : ℤ) : ZMod 4)) := by
      unfold sumExp
      apply congrArg List.sum
      apply List.map_congr_left; intro e he
      apply congrArg (e.2 • ·)
      simp only [Int.cast_natCast, Int.cast_one, mul_one, ht4]
      exact phi4_divisors e.1 (hdiv e he) a b w ha4
    have hlin : ∀ (v : List (ℕ × ℤ)),
        sumExp v (fun m => ((a : ZMod 4) - 1) * ((1 : ℤ) : ZMod 4) +
          (a : ZMod 4) * (b : ZMod 4) * ((m : ℤ) : ZMod 4) -
          (a : ZMod 4) * (w : ZMod 4) * (((96 / m : ℕ) : ℤ) : ZMod 4)) =
        ((a : ZMod 4) - 1) * sumExp v (fun _ => ((1 : ℤ) : ZMod 4)) +
        (a : ZMod 4) * (b : ZMod 4) * sumExp v (fun m => ((m : ℤ) : ZMod 4)) -
        (a : ZMod 4) * (w : ZMod 4) * sumExp v (fun m => (((96 / m : ℕ) : ℤ) : ZMod 4)) := by
      intro v; induction v with
      | nil => simp [sumExp]
      | cons e v ih =>
        simp only [sumExp, List.map_cons, List.sum_cons, zsmul_eq_mul] at ih ⊢
        rw [ih]; ring
    have ha_even : ∀ x : ZMod 4, x * x = 1 → (x - 1) * 2 = 0 := by decide
    obtain ⟨q, hq⟩ : (2 : ℤ) ∣ sumExp u (fun _ => (1 : ℤ)) := by omega
    have hz0 : ((a : ZMod 4) - 1) * ((sumExp u (fun _ => (1 : ℤ)) : ℤ) : ZMod 4) = 0 := by
      rw [hq, Int.cast_mul, ← mul_assoc]
      have h2 : ((2 : ℤ) : ZMod 4) = 2 := rfl
      rw [h2, ha_even _ ha4, zero_mul]
    have hz1 : ((sumExp u (fun m => (m : ℤ)) : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
    have hz2 : ((sumExp u (fun m => ((96 / m : ℕ) : ℤ)) : ℤ) : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
    rw [hcongr, hlin, sumExp_cast_zmod, sumExp_cast_zmod, sumExp_cast_zmod, hz0, hz1, hz2]
    ring
  have hcomb : ∀ (v : List (ℕ × ℤ)),
      sumExp v (fun m => phase a (m * b) ((96 / m : ℕ) * w) t) =
      lift3 (sumExp v (fun m => phi3 a (m * b) ((96 / m : ℕ) * w) t)) +
      lift4 (sumExp v (fun m => phi4 a (m * b) ((96 / m : ℕ) * w) t)) := by
    intro v; induction v with
    | nil => simp [sumExp]
    | cons e v ih =>
      simp only [sumExp, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; simp only [phase, zsmul_add, map_add, map_zsmul, Int.cast_mul, Int.cast_natCast]; abel
  rw [hcomb, hsum3, hsum4, map_zero, map_zero, add_zero]

noncomputable def etaSq (z : ℍ) : ℂ := ModularForm.eta z ^ 2
noncomputable def character (e : ZMod 12) : ℂ := ZMod.stdAddChar e

lemma etaSq_S : etaSq ∣[(1 : ℤ)] S = character (-3) • etaSq := by
  have ch : character (-3) = -Complex.I := by
    change ZMod.stdAddChar (((-3 : ℤ) : ZMod 12)) = _
    rw [ZMod.stdAddChar_coe, ← Complex.exp_neg_pi_div_two_mul_I]
    congr 1; push_cast; ring
  ext z
  have he : ModularForm.eta (-(z : ℂ)⁻¹) = (Complex.sqrt Complex.I)⁻¹ *
      (Complex.sqrt z * ModularForm.eta z) := by
    simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  rw [ch, SL_slash_apply, denom_S, etaSq, modular_S_smul]
  change ModularForm.eta ((-(z : ℂ))⁻¹) ^ 2 * _ = -Complex.I * ModularForm.eta z ^ 2
  have sqr (u : ℂ) (hu : u ≠ 0) : Complex.sqrt u ^ 2 = u := by
    rw [sqrt_eq_exp hu, ← Complex.exp_nat_mul]
    convert Complex.exp_log hu using 2; push_cast; ring
  rw [inv_neg, he, mul_pow, mul_pow, inv_pow, sqr _ Complex.I_ne_zero, sqr _ z.ne_zero, Complex.inv_I]
  simp only [_root_.zpow_neg_one]; field_simp [z.ne_zero]

lemma etaSq_T : etaSq ∣[(1 : ℤ)] T = character 1 • etaSq := by
  have qp (z : ℂ) : Periodic.qParam 1 (1 + z) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add]
    rw [Complex.exp_two_pi_mul_I, one_mul]
  have pref (z : ℂ) : Periodic.qParam 24 (1 + z) =
      Complex.exp (2 * Real.pi * Complex.I / 24) * Periodic.qParam 24 z := by
    simp only [Periodic.qParam, ← Complex.exp_add]
    congr 1; push_cast; ring
  have ch : character 1 = Complex.exp (2 * Real.pi * Complex.I / 24) ^ 2 := by
    change ZMod.stdAddChar ((1 : ℤ) : ZMod 12) = _
    rw [ZMod.stdAddChar_coe, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  ext z
  rw [SL_slash_apply, show denom (T : GL (Fin 2) ℝ) z = 1 by change ((0 : ℤ) : ℂ) * z + ((1 : ℤ) : ℂ) = 1; simp, modular_T_smul]
  change ModularForm.eta (↑((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 * _ = character 1 * ModularForm.eta z ^ 2
  simp only [coe_vadd, Complex.ofReal_one, ModularForm.eta, eta_q, qp, pref, ch, _root_.one_zpow, mul_one]
  ring

def matPhase (A : SL(2, ℤ)) : ZMod 12 := phase (A 0 0) (A 0 1) (A 1 0) (A 1 1)

theorem eta_character (γ : SL(2, ℤ)) : etaSq ∣[(1 : ℤ)] γ = character (matPhase γ) • etaSq := by
  let P (M : SL(2, ℤ)) := etaSq ∣[(1 : ℤ)] M = character (matPhase M) • etaSq
  have edge (M G : SL(2, ℤ)) (v : ZMod 12) (hG : etaSq ∣[(1 : ℤ)] G = character v • etaSq)
      (step : matPhase (M * G) = matPhase M + v) : P (M * G) ↔ P M := by
    have charAdd (a b : ZMod 12) : character (a + b) = character a * character b :=
      ZMod.stdAddChar.map_add_eq_mul _ _
    have rhs : (character (matPhase M) • etaSq) ∣[(1 : ℤ)] G = character (matPhase (M * G)) • etaSq := by
      rw [SL_smul_slash, hG, smul_smul, step, charAdd]
    dsimp [P]; rw [SlashAction.slash_mul, ← rhs]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] G⁻¹) eq
    simpa only [← SlashAction.slash_mul, mul_assoc, mul_inv_cancel, mul_one, SlashAction.slash_one] using this
  have entry (M G : SL(2, ℤ)) (i j : Fin 2) : (M * G) i j = M i 0 * G 0 j + M i 1 * G 1 j := by
    change (M.val * G.val) i j = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
  have both (M G : SL(2, ℤ)) (hG : G ∈ ({S, T} : Set (SL(2, ℤ)))) : P (M * G) ↔ P M := by
    obtain ⟨hs, ht⟩ := phase_steps (M 0 0) (M 0 1) (M 1 0) (M 1 1)
      (by have hd := M.property; rwa [Matrix.det_fin_two] at hd)
    rcases hG with rfl | hG
    · apply edge _ _ (-3) etaSq_S
      have m0 (i : Fin 2) : (M * S) i 0 = M i 1 := by rw [entry]; change M i 0 * 0 + M i 1 * 1 = _; ring
      have m1 (i : Fin 2) : (M * S) i 1 = -M i 0 := by rw [entry]; change M i 0 * (-1) + M i 1 * 0 = _; ring
      simp only [matPhase, m0, m1]; simpa only [sub_eq_add_neg] using hs
    · have : G = T := hG; subst G
      apply edge _ _ 1 etaSq_T
      have m0 (i : Fin 2) : (M * T) i 0 = M i 0 := by rw [entry]; change M i 0 * 1 + M i 1 * 0 = _; ring
      have m1 (i : Fin 2) : (M * T) i 1 = M i 0 + M i 1 := by rw [entry]; change M i 0 * 1 + M i 1 * 1 = _; ring
      simp only [matPhase, m0, m1]; exact ht
  have mem : γ ∈ Subgroup.closure ({S, T} : Set (SL(2, ℤ))) := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  apply Subgroup.closure_induction_right (p := fun M _ => P M) _ _ _ mem
  · have : matPhase 1 = 0 := by decide +kernel
    simp [P, this, character, SlashAction.slash_one]
  · intro M _ G hG old; exact (both M G hG).mpr old
  · intro M _ G hG old; apply (both (M * G⁻¹) G hG).mp; simpa using old

theorem eta_square_transform (M : SL(2, ℤ)) (w : ℍ) :
    etaSq (M • w) = character (matPhase M) * autom M w * etaSq w := by
  have h := congrFun (eta_character M) w
  rw [SL_slash_apply] at h
  have den : denom M w = autom M w := by simp [denom, autom]
  change etaSq (M • w) * denom M w ^ (-(1 : ℤ)) = character (matPhase M) * etaSq w at h
  rw [den, _root_.zpow_neg_one] at h
  field_simp [autom_ne M w] at h
  linear_combination h

noncomputable def scaledSquare (m : ℕ) (z : ℍ) : ℂ := ModularForm.eta ((m : ℂ) * z) ^ 2

lemma scaled_character (γ : SL(2, ℤ)) (w : ℤ) (hc : γ 1 0 = 96 * w)
    (m v : ℕ) (hm : 0 < m) (hmv : m * v = 96) (z : ℍ) :
    scaledSquare m (γ • z) =
      character (phase (γ 0 0) (m * γ 0 1) (v * w) (γ 1 1)) * autom γ z * scaledSquare m z := by
  have d : γ 0 0 * γ 1 1 - γ 0 1 * (96 * w) = 1 := by
    rw [← hc]; have hd := γ.property; rwa [Matrix.det_fin_two] at hd
  have hmv' : (m : ℤ) * v = 96 := by exact_mod_cast hmv
  let M : SL(2, ℤ) := ⟨!![γ 0 0, (m : ℤ) * γ 0 1; (v : ℤ) * w, γ 1 1], by
    rw [Matrix.det_fin_two_of]; linear_combination d - (γ 0 1 * w) * hmv'⟩
  let x : ℍ := ⟨(m : ℂ) * z, by have := z.im_pos; simp; positivity⟩
  have cv : ((v : ℂ) * w) * m = (γ 1 0 : ℂ) := by
    exact_mod_cast (show ((v : ℤ) * w) * m = γ 1 0 by rw [hc, ← hmv']; ring)
  have de : autom M x = autom γ z := by
    change (((v : ℤ) * w : ℤ) : ℂ) * ((m : ℂ) * z) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)
    push_cast; linear_combination (z : ℂ) * cv
  have mob (P : SL(2, ℤ)) (t : ℍ) :
      ((P • t : ℍ) : ℂ) = ((P 0 0 : ℂ) * t + (P 0 1 : ℂ)) / autom P t := by
    rw [coe_specialLinearGroup_apply]; simp [autom]
  have arg : ((M • x : ℍ) : ℂ) = (m : ℂ) * ((γ • z : ℍ) : ℂ) := by
    rw [mob, mob, de]
    change ((γ 0 0 : ℂ) * ((m : ℂ) * z) + (((m : ℤ) * γ 0 1 : ℤ) : ℂ)) / _ = _
    push_cast; ring
  have tr := eta_square_transform M x
  change ModularForm.eta ((M • x : ℍ) : ℂ) ^ 2 = _ at tr
  rw [arg, de] at tr; exact tr

def productExp {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f : ℕ → K) : K :=
  (v.map (fun e => (f e.1) ^ e.2)).prod

lemma productExp_mul {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f g : ℕ → K) :
    productExp v (fun m => f m * g m) = productExp v f * productExp v g := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih =>
    simp only [productExp, List.map_cons, List.prod_cons, mul_zpow] at ih ⊢
    rw [ih]; ac_rfl

lemma productExp_power {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x ≠ 0) (f : ℕ → ℤ) :
    productExp v (fun m => x ^ f m) = x ^ (sumExp v f) := by
  induction v with
  | nil => simp [productExp, sumExp]
  | cons e v ih =>
    simp only [productExp, sumExp, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih, zpow_add₀ hx, ← _root_.zpow_mul, zsmul_eq_mul, mul_comm (f e.1) e.2]; simp

lemma productExp_const {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x ≠ 0) :
    productExp v (fun _ => x) = x ^ (sumExp v (fun _ => (1 : ℤ))) := by
  simpa only [zpow_one] using productExp_power v x hx (fun _ => (1 : ℤ))

lemma productExp_congr {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f g : ℕ → K)
    (h : ∀ e ∈ v, f e.1 = g e.1) : productExp v f = productExp v g := by
  unfold productExp; congr 1
  exact List.map_congr_left fun e he => congrArg (fun t : K => t ^ e.2) (h e he)

lemma even_value (v : List (ℕ × ℤ)) (z : ℍ) :
    etaProduct (twiceRow v) z = productExp v (fun m => scaledSquare m z) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    simp only [twiceRow, etaProduct, productExp, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]; congr 1; simp [scaledSquare, _root_.zpow_mul]

lemma productExp_character (v : List (ℕ × ℤ)) (f : ℕ → ZMod 12) :
    productExp v (fun m => character (f m)) = character (sumExp v f) := by
  induction v with
  | nil => simp [productExp, sumExp, character]
  | cons e v ih =>
    simp only [productExp, sumExp, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp only [character, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow]

lemma productExp_norm (v : List (ℕ × ℤ)) (f : ℕ → ℂ) :
    ‖productExp v f‖ = productExp v (fun m => ‖f m‖) := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih =>
    simpa only [productExp, List.map_cons, List.prod_cons, norm_mul, norm_zpow] using
      congrArg (‖f e.1‖ ^ e.2 * ·) ih

theorem levelDivisors_props : ∀ d ∈ levelDivisors, 0 < d ∧ d ∣ 96 := by decide +kernel
theorem covers97 : ∀ j : Fin 97, j.val ∣ 96 → j.val ∈ levelDivisors := by decide +kernel

theorem even_slash_invariant (u : List (ℕ × ℤ)) (k : ℤ)
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors)
    (hwt : sumExp u (fun _ => (1 : ℤ)) = k)
    (heven : k % 2 = 0)
    (hd1 : sumExp u (fun d => (d : ℤ)) % 12 = 0)
    (hd2 : sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0)
    (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 96) :
    etaProduct (twiceRow u) ∣[k] γ = etaProduct (twiceRow u) := by
  obtain ⟨w, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  change γ 1 0 = 96 * w at hc
  have det : γ 0 0 * γ 1 1 - γ 0 1 * (96 * w) = 1 := by
    rw [← hc]; have d := γ.property; rwa [Matrix.det_fin_two] at d
  let ph (m : ℕ) := phase (γ 0 0) (m * γ 0 1) ((96 / m : ℕ) * w) (γ 1 1)
  funext z
  apply (slash_action_eq'_iff _ _ γ z).mpr
  change etaProduct _ (γ • z) = autom γ z ^ k * etaProduct _ z
  rw [even_value, even_value]
  have transform := productExp_congr u (fun m => scaledSquare m (γ • z))
    (fun m => (character (ph m) * autom γ z) * scaledSquare m z) (by
      intro e he
      obtain ⟨hp, hdv⟩ := levelDivisors_props e.1 (hdiv e he)
      exact scaled_character γ w hc _ _ hp (Nat.mul_div_cancel' hdv) z)
  rw [transform, productExp_mul, productExp_mul, productExp_character,
      productExp_const _ _ (autom_ne _ _), hwt]
  change character (sumExp u (fun m => phase _ _ _ _)) * _ * _ = _
  rw [universal_phase_zero u hdiv (by rwa [hwt]) hd1 hd2 _ _ _ _ det]
  simp [character]

lemma radial_zero : Tendsto radial atImInfty (𝓝 0) := by
  have im : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (im.const_mul_atTop (show (0 : ℝ) < Real.pi / (6 * 96) by positivity))
  apply h.congr; intro z
  change Real.exp (-(Real.pi / (6 * 96) * z.im)) = Real.exp (-Real.pi * z.im / (6 * 96))
  congr 1; ring

lemma residual_product (γ : SL(2, ℤ)) (u : List (ℕ × ℤ))
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors) :
    Tendsto (fun z => productExp u (fun m => residual γ m z)) atImInfty
      (𝓝 (productExp u (fun m => (Int.gcd m (γ 1 0) : ℝ) / m))) := by
  induction u with
  | nil => exact tendsto_const_nhds
  | cons e u ih =>
    obtain ⟨hm, dv⟩ := levelDivisors_props e.1 (hdiv e List.mem_cons_self)
    have nz : (Int.gcd e.1 (γ 1 0) : ℝ) / e.1 ≠ 0 := by
      have hh := Nat.gcd_pos_of_pos_left (γ 1 0).natAbs hm
      change (Nat.gcd e.1 (γ 1 0).natAbs : ℝ) / e.1 ≠ 0; positivity
    exact ((residual_limit γ hm dv).zpow₀ e.2 (Or.inl nz)).mul
      (ih (fun t ht => hdiv t (List.mem_cons_of_mem _ ht)))

lemma slash_norm_factor (u : List (ℕ × ℤ)) (k : ℤ) (hwt : sumExp u (fun _ => (1 : ℤ)) = k)
    (γ : SL(2, ℤ)) (z : ℍ) :
    ‖(etaProduct (twiceRow u) ∣[k] γ) z‖ =
      productExp u (fun m => residual γ m z) * radial z ^ sumExp u (fun m => (widthTerm γ m : ℤ)) := by
  let J := ‖autom γ z‖
  let X := radial z
  let W := sumExp u (fun m => (widthTerm γ m : ℤ))
  have hj : J ≠ 0 := (norm_pos_iff.mpr (autom_ne _ _)).ne'
  have hx : X ≠ 0 := (radial_pos z).ne'
  have den : denom γ z = autom γ z := by simp [autom, denom]
  rw [SL_slash_apply, den, even_value, norm_mul, productExp_norm, norm_zpow]
  have each (m : ℕ) : ‖scaledSquare m (γ • z)‖ = (residual γ m z * J) * X ^ (widthTerm γ m : ℤ) := by
    simp only [scaledSquare, norm_pow, zpow_natCast, residual, J, X]
    field_simp [(radial_pos z).ne', autom_ne]
  simp_rw [each]
  rw [productExp_mul, productExp_mul, productExp_const _ _ hj, productExp_power _ _ hx]
  change (productExp u _ * J ^ (sumExp u (fun _ => (1 : ℤ))) * X ^ W) * J ^ (-k) = _
  rw [hwt]
  have hcancel : J ^ k * J ^ (-k) = 1 := by rw [← zpow_add₀ hj, add_neg_cancel, zpow_zero]
  calc (productExp u (fun m => residual γ m z) * J ^ k * X ^ W) * J ^ (-k)
      = (productExp u (fun m => residual γ m z) * X ^ W) * (J ^ k * J ^ (-k)) := by ring
    _ = productExp u (fun m => residual γ m z) * X ^ W := by rw [hcancel, mul_one]

lemma width_eq_gcd96 (u : List (ℕ × ℤ)) (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors) (γ : SL(2, ℤ)) :
    sumExp u (fun m => (widthTerm γ m : ℤ)) =
      sumExp u (fun m => (((96 / m) * (Nat.gcd (Nat.gcd 96 (γ 1 0).natAbs) m) ^ 2 : ℕ) : ℤ)) := by
  unfold sumExp; congr 1
  apply List.map_congr_left; intro e he
  have hd := (levelDivisors_props e.1 (hdiv e he)).2
  have eq : Nat.gcd (Nat.gcd 96 (γ 1 0).natAbs) e.1 = Nat.gcd e.1 (γ 1 0).natAbs := by
    rw [Nat.gcd_comm (Nat.gcd 96 _), ← Nat.gcd_assoc, Nat.gcd_eq_left hd]
  apply congrArg (e.2 • ·)
  dsimp only [widthTerm]
  exact_mod_cast congrArg (fun x => (96 / e.1) * x ^ 2) eq.symm

theorem even_cuspidal (u : List (ℕ × ℤ)) (k : ℤ)
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors)
    (hwt : sumExp u (fun _ => (1 : ℤ)) = k)
    (hpos : ∀ j ∈ levelDivisors, 0 < sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ)))
    (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (etaProduct (twiceRow u) ∣[k] γ) := by
  let j := Nat.gcd 96 (γ 1 0).natAbs
  have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
  have jle : j ≤ 96 := Nat.le_of_dvd (by decide) jd
  have hjmem : j ∈ levelDivisors := covers97 ⟨j, by omega⟩ jd
  let W := sumExp u (fun m => (widthTerm γ m : ℤ))
  have hw : 0 < W := by dsimp only [W]; rw [width_eq_gcd96 u hdiv γ]; exact hpos j hjmem
  have order : W = (W.toNat : ℤ) := (Int.toNat_of_nonneg hw.le).symm
  have wz : W.toNat ≠ 0 := by omega
  have vanish : Tendsto (fun z => radial z ^ W) atImInfty (𝓝 0) := by
    have h := radial_zero.pow W.toNat
    rw [zero_pow wz] at h
    convert h using 1; funext z; exact congrArg (fun e : ℤ => radial z ^ e) order
  change Tendsto _ atImInfty (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [slash_norm_factor u k hwt γ]
  simpa only [mul_zero] using (residual_product γ u hdiv).mul vanish

private lemma mem_Gamma0_of_mem_mapGL (γ : SL(2, ℤ))
    (h : ((γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)))) : γ ∈ Gamma0 96 := by
  rcases h with ⟨γ', hγ', heq⟩
  have hval : ((γ' : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) :=
    congrArg (fun g : GL (Fin 2) ℝ => g.val) heq
  have hinj : γ' = γ := by
    ext i j
    have h1 : ((γ' i j : ℤ) : ℝ) = ((γ i j : ℤ) : ℝ) := congrFun (congrFun hval i) j
    exact Int.cast_injective h1
  subst hinj; exact hγ'

theorem even_noninf_bounded (u : List (ℕ × ℤ)) (k : ℤ)
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors)
    (hwt : sumExp u (fun _ => (1 : ℤ)) = k)
    (hnonneg : ∀ j ∈ levelDivisors, j ≠ 96 →
      0 ≤ sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ)))
    (γ : SL(2, ℤ))
    (hnot : ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)))) :
    IsBoundedAtImInfty (etaProduct (twiceRow u) ∣[k] γ) := by
  let j := Nat.gcd 96 (γ 1 0).natAbs
  have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
  have jle : j ≤ 96 := Nat.le_of_dvd (by decide) jd
  have hjmem : j ∈ levelDivisors := covers97 ⟨j, by omega⟩ jd
  have hjne : j ≠ 96 := by
    intro hj96
    apply hnot
    refine ⟨γ, ?_, rfl⟩
    change γ ∈ Gamma0 96
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdvd_nat : 96 ∣ (γ 1 0).natAbs := by
      have h : j ∣ (γ 1 0).natAbs := Nat.gcd_dvd_right 96 (γ 1 0).natAbs
      rwa [hj96] at h
    exact Int.ofNat_dvd_left.mpr hdvd_nat
  let W := sumExp u (fun m => (widthTerm γ m : ℤ))
  have hw : 0 ≤ W := by dsimp only [W]; rw [width_eq_gcd96 u hdiv γ]; exact hnonneg j hjmem hjne
  have order : W = (W.toNat : ℤ) := (Int.toNat_of_nonneg hw).symm
  have hrad_bdd : Tendsto (fun z => radial z ^ W.toNat) atImInfty (𝓝 (0 ^ W.toNat)) :=
    radial_zero.pow W.toNat
  let L := productExp u (fun m => (Int.gcd m (γ 1 0) : ℝ) / m) * (0 : ℝ) ^ W.toNat
  have hlim : Tendsto (fun z => ‖(etaProduct (twiceRow u) ∣[k] γ) z‖) atImInfty (𝓝 L) := by
    have hprod := (residual_product γ u hdiv).mul hrad_bdd
    apply hprod.congr; intro z
    rw [slash_norm_factor u k hwt γ z]
    change _ = (productExp u fun m => residual γ m z) * radial z ^ W
    rw [order, zpow_natCast, Int.toNat_natCast]
  have hub := hlim.eventually (gt_mem_nhds (show L < |L| + 1 by linarith [ le_abs_self L ]))
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hub
  exact isBoundedAtImInfty_iff.mpr ⟨|L| + 1, A, fun z hz => (hA z hz).le⟩

lemma twiceRow_pos {u : List (ℕ × ℤ)} (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors) :
    ∀ e ∈ twiceRow u, 0 < e.1 := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact (levelDivisors_props t.1 (hdiv t ht)).1

lemma twiceRow_divisors {u : List (ℕ × ℤ)} (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors) :
    ∀ e ∈ twiceRow u, e.1 ∈ levelDivisors := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact hdiv t ht

lemma weighted_twiceRow_eq (u : List (ℕ × ℤ)) :
    weighted (twiceRow u) id = 2 * sumExp u (fun d => (d : ℤ)) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    simp only [twiceRow, weighted, sumExp, List.map_cons, List.sum_cons, id_eq, zsmul_eq_mul, Int.cast_id] at ih ⊢
    rw [ih]; ring

noncomputable def mkCusp4 (u : List (ℕ × ℤ))
    (hdiv : ∀ e ∈ u, e.1 ∈ levelDivisors)
    (hwt : sumExp u (fun _ => (1 : ℤ)) = 4)
    (hd1 : sumExp u (fun d => (d : ℤ)) % 12 = 0)
    (hd2 : sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0)
    (hpos : ∀ j ∈ levelDivisors, 0 < sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ))) :
    CuspForm (Gamma0 96) 4 :=
  { toFun := etaProduct (twiceRow u)
    slash_action_eq' := by
      rintro A ⟨γ, hγ, rfl⟩
      exact even_slash_invariant u 4 hdiv hwt (by decide) hd1 hd2 γ hγ
    holo' := eta_holo (twiceRow_pos hdiv)
    zero_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
      intro γ _
      exact even_cuspidal u 4 hdiv hwt hpos γ }

-- Division by D (weight 2, order 32 at infinity, nonzero at all other cusps)
def divisorHalf : List (ℕ × ℤ) := [(16, 1), (32, -2), (48, -3), (96, 6)]

theorem divisorHalf_ok :
    (∀ e ∈ divisorHalf, e.1 ∈ levelDivisors) ∧
    sumExp divisorHalf (fun _ => (1 : ℤ)) = 2 ∧
    sumExp divisorHalf (fun d => (d : ℤ)) = 12 * 32 ∧
    sumExp divisorHalf (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0 ∧
    ∀ j ∈ levelDivisors,
      sumExp divisorHalf (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ)) =
        if j = 96 then 36864 else 0 := by decide +kernel

lemma divisor_other_lower (γ : SL(2, ℤ))
    (hnot : ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in atImInfty, ε ≤ ‖(etaProduct (twiceRow divisorHalf) ∣[(2 : ℤ)] γ) z‖ := by
  let j := Nat.gcd 96 (γ 1 0).natAbs
  have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
  have jle : j ≤ 96 := Nat.le_of_dvd (by decide) jd
  have hjmem : j ∈ levelDivisors := covers97 ⟨j, by omega⟩ jd
  have hjne : j ≠ 96 := by
    intro hj96; apply hnot
    refine ⟨γ, ?_, rfl⟩
    change γ ∈ Gamma0 96
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdvd_nat : 96 ∣ (γ 1 0).natAbs := by
      have h : j ∣ (γ 1 0).natAbs := Nat.gcd_dvd_right 96 (γ 1 0).natAbs; rwa [hj96] at h
    exact Int.ofNat_dvd_left.mpr hdvd_nat
  have hW0 : sumExp divisorHalf (fun m => (widthTerm γ m : ℤ)) = 0 := by
    rw [width_eq_gcd96 divisorHalf divisorHalf_ok.1 γ, divisorHalf_ok.2.2.2.2 j hjmem, if_neg hjne]
  let C := productExp divisorHalf (fun m => (Int.gcd m (γ 1 0) : ℝ) / m)
  have hCpos : 0 < C := by
    have aux : ∀ (w : List (ℕ × ℤ)), (∀ e ∈ w, e.1 ∈ levelDivisors) →
        0 < productExp w (fun m => (Int.gcd m (γ 1 0) : ℝ) / m) := by
      intro w hw; induction w with
      | nil => simp [productExp]
      | cons e w ih =>
        obtain ⟨hm, _⟩ := levelDivisors_props e.1 (hw e List.mem_cons_self)
        have hg : 0 < Nat.gcd e.1 (γ 1 0).natAbs := Nat.gcd_pos_of_pos_left _ hm
        have hpos_fac : 0 < (Int.gcd e.1 (γ 1 0) : ℝ) / e.1 := by
          change 0 < (Nat.gcd e.1 (γ 1 0).natAbs : ℝ) / e.1; positivity
        simp only [productExp, List.map_cons, List.prod_cons]
        exact mul_pos (zpow_pos hpos_fac e.2) (ih fun t ht => hw t (List.mem_cons_of_mem _ ht))
    exact aux divisorHalf divisorHalf_ok.1
  have hlim : Tendsto (fun z => ‖(etaProduct (twiceRow divisorHalf) ∣[(2 : ℤ)] γ) z‖) atImInfty (𝓝 C) := by
    have hprod := residual_product γ divisorHalf divisorHalf_ok.1
    apply hprod.congr; intro z
    rw [slash_norm_factor divisorHalf 2 divisorHalf_ok.2.1 γ z, hW0, zpow_zero, mul_one]
  refine ⟨C / 2, half_pos hCpos, ?_⟩
  exact (hlim.eventually (lt_mem_nhds (half_lt_self hCpos))).mono fun _ hz => hz.le

-- Direct injectivity of first 64 coefficients using the concrete divisorHalf!
lemma eq_zero_of_coeff64_zero (f : CuspForm (Gamma0 96) 4)
    (h64 : ∀ n : ℕ, n ≤ 64 → (qExpansion 1 f).coeff n = 0) : f = 0 := by
  have hd_pos := twiceRow_pos divisorHalf_ok.1
  have hwt24 : weighted (twiceRow divisorHalf) id = 24 * (32 : ℤ) := by
    rw [weighted_twiceRow_eq, divisorHalf_ok.2.2.1]; ring
  obtain ⟨u0, au, germD⟩ := eta_germ hd_pos hwt24
  -- Construct D directly so we also know its q-expansion coefficients <= 32!
  have hzero : IsZeroAtImInfty (etaProduct (twiceRow divisorHalf)) := by
    have tt := ((continuousAt_id.pow 32).mul au.continuousAt).tendsto.comp
      (qParam_tendsto_atImInfty (h := 1) one_pos)
    change Tendsto (etaProduct (twiceRow divisorHalf)) atImInfty (𝓝 0)
    have hval : etaProduct (twiceRow divisorHalf) =
        fun z : ℍ => (Periodic.qParam 1 (z : ℂ)) ^ (32 : ℕ) * unitPart (twiceRow divisorHalf) (Periodic.qParam 1 (z : ℂ)) := by
      funext z; simpa using eta_zvalue hwt24 z
    rw [hval]
    simpa only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, id_eq, zero_pow (by decide : 32 ≠ 0), zero_mul] using tt
  let D : ModularForm (Gamma0 96) 2 :=
    { toFun := etaProduct (twiceRow divisorHalf)
      slash_action_eq' := by
        rintro A ⟨γ, hγ, rfl⟩
        exact even_slash_invariant divisorHalf 2 divisorHalf_ok.1 divisorHalf_ok.2.1
          (by decide) (by rw [divisorHalf_ok.2.2.1]; decide) divisorHalf_ok.2.2.2.1 γ hγ
      holo' := eta_holo hd_pos
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2
        intro γ _
        by_cases hg : γ ∈ Gamma0 96
        · rw [even_slash_invariant divisorHalf 2 divisorHalf_ok.1 divisorHalf_ok.2.1
            (by decide) (by rw [divisorHalf_ok.2.2.1]; decide) divisorHalf_ok.2.2.2.1 γ hg]
          exact hzero.isBoundedAtImInfty
        · exact even_noninf_bounded divisorHalf 2 divisorHalf_ok.1 divisorHalf_ok.2.1
            (fun j hj hjne => by rw [divisorHalf_ok.2.2.2.2 j hj, if_neg hjne]) γ
            (fun h => hg (mem_Gamma0_of_mem_mapGL γ h)) }
  have hD_coe : (⇑D : ℍ → ℂ) = etaProduct (twiceRow divisorHalf) := rfl
  have hD_nz : ∀ z : ℍ, D z ≠ 0 := fun z => eta_nonzero hd_pos z
  -- Helper: divide any cusp form whose first 32 coefficients vanish by THIS D
  have divD : ∀ (k : ℤ) (h : CuspForm (Gamma0 96) (k + 2)),
      (∀ i : Fin 32, (qExpansion 1 h).coeff (i.val + 1) = 0) →
      ∃ g : CuspForm (Gamma0 96) k, g.mulModularForm D = h := by
    intro k h vanish
    let quot : ℍ → ℂ := ⇑h / ⇑D
    have equiv (γ : SL(2, ℤ)) : quot ∣[k] γ = (⇑h ∣[k + 2] γ) / (⇑D ∣[(2 : ℤ)] γ) := by
      simpa only [add_sub_cancel_right] using div_slash_SL2 (k + 2) 2 γ (⇑h) (⇑D)
    have fixed (γ : SL(2, ℤ)) (hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) :
        quot ∣[k] γ = quot := by
      rw [equiv, SL_slash, SL_slash, slash_action_eqn h _ hg, slash_action_eqn D _ hg]
    have ah := ModularFormClass.analyticAt_cuspFunction_zero h one_pos level_period
    have hord : (33 : ℕ) ≤ analyticOrderAt (cuspFunction 1 h) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ah]
      intro n hn
      cases n with
      | zero => simpa using CuspFormClass.cuspFunction_apply_zero h one_pos level_period
      | succ n =>
        have hv := vanish ⟨n, by omega⟩
        simpa [qExpansion_coeff, Nat.factorial_ne_zero] using hv
    obtain ⟨a, ha, ha_eq⟩ := (natCast_le_analyticOrderAt ah).mp hord
    have unitNear := au.continuousAt.eventually_ne (show unitPart (twiceRow divisorHalf) 0 ≠ 0 by simp [u0])
    let b : ℂ → ℂ := fun q => a q / unitPart (twiceRow divisorHalf) q
    have hb : AnalyticAt ℂ b 0 := ha.div au (by simp [u0])
    have heq_germ : cuspFunction 1 h =ᶠ[𝓝 0] fun q => q * b q * cuspFunction 1 (etaProduct (twiceRow divisorHalf)) q := by
      filter_upwards [ha_eq, germD, unitNear] with q hf hd hu
      rw [hf, hd]; dsimp only [b]; simp only [sub_zero, smul_eq_mul]; field_simp
    have qi : IsZeroAtImInfty quot := by
      change Tendsto (fun z => h z / D z) atImInfty (𝓝 0)
      rw [hD_coe]
      let Q : ℍ → ℂ := fun z => Periodic.qParam 1 z
      have lim : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
      have res_lim : Tendsto (fun z => Q z * b (Q z)) atImInfty (𝓝 0) := by
        simpa only [zero_mul, Function.comp_apply] using lim.mul (hb.continuousAt.tendsto.comp lim)
      apply res_lim.congr'
      filter_upwards [lim.eventually heq_germ, lim.eventually germD] with z he hd
      rw [SlashInvariantFormClass.eq_cuspFunction h z level_period one_ne_zero] at he
      change cuspFunction 1 (etaProduct (twiceRow divisorHalf)) (Q z) = _ at hd
      have fac : etaProduct (twiceRow divisorHalf) z = (Q z) ^ (32 : ℕ) * unitPart (twiceRow divisorHalf) (Q z) := by
        simpa using eta_zvalue hwt24 z
      rw [hd, ← fac] at he
      rw [he, mul_div_cancel_right₀ _ (eta_nonzero hd_pos z)]
    let g : CuspForm (Gamma0 96) k :=
      { toFun := quot
        slash_action_eq' := by rintro A ⟨γ, hγ, rfl⟩; exact fixed γ ⟨_, hγ, rfl⟩
        holo' := h.holo'.div D.holo' hD_nz
        zero_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
          intro γ _
          by_cases hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))
          · simpa only [fixed γ hg] using qi
          · obtain ⟨ε, hε, lower⟩ := divisor_other_lower γ hg
            rw [equiv]
            have z0 : Tendsto ((⇑h : ℍ → ℂ) ∣[k + 2] γ) atImInfty (𝓝 0) :=
              CuspFormClass.zero_at_infty_slash h γ
            have ub : Tendsto (fun t => ‖((⇑h : ℍ → ℂ) ∣[k + 2] γ) t‖ / ε) atImInfty (𝓝 0) := by
              simpa only [norm_zero, zero_div] using z0.norm.div_const ε
            apply squeeze_zero_norm' ?_ ub
            filter_upwards [lower] with t ht
            rw [Pi.div_apply, norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg _) hε (by simpa [hD_coe] using ht) }
    exact ⟨g, by ext z; exact div_mul_cancel₀ (h z) (hD_nz z)⟩
  -- Step 1: f = g1 * D for g1 : CuspForm (Gamma0 96) 2
  obtain ⟨g1, hg1⟩ := divD 2 f (fun i => h64 (i.val + 1) (by have := i.isLt; omega))
  -- Step 2: first 32 coefficients of g1 vanish by strong induction
  have hg1_zero : ∀ m : ℕ, m ≤ 32 → (qExpansion 1 g1).coeff m = 0 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => exact CuspFormClass.qExpansion_coeff_zero g1 one_pos level_period
      | succ m =>
        have hprod : (qExpansion 1 (g1.mulModularForm D)).coeff (m + 1 + 32) = 0 := by
          rw [hg1]; exact h64 (m + 1 + 32) (by omega)
        change (qExpansion 1 (⇑g1 * ⇑D)).coeff (m + 1 + 32) = 0 at hprod
        rw [ModularForm.qExpansion_mul_coe one_pos level_period g1 D, PowerSeries.coeff_mul] at hprod
        rw [Finset.sum_eq_single (m + 1, 32)] at hprod
        · have hcD : (qExpansion 1 D).coeff 32 = 1 := by
            rw [hD_coe, coeff_of_monic_germ u0 au germD le_rfl, if_pos rfl]
          simpa [hcD] using hprod
        · intro p hp hne
          have hsum : p.1 + p.2 = m + 1 + 32 := by simpa using hp
          by_cases hlt : p.1 < m + 1
          · rw [ih p.1 hlt (by omega), zero_mul]
          · have hp2 : p.2 < 32 := by
              by_cases heq1 : p.1 = m + 1
              · exfalso; apply hne; ext; exact heq1; omega
              · omega
            have hc0 : (qExpansion 1 D).coeff p.2 = 0 := by
              rw [hD_coe, coeff_of_monic_germ u0 au germD hp2.le, if_neg hp2.ne]
            rw [hc0, mul_zero]
        · intro habs
          exfalso; apply habs
          simp
  obtain ⟨g0, hg0⟩ := divD 0 g1 (fun i => hg1_zero (i.val + 1) (by have := i.isLt; omega))
  have hg0_zero : g0 = 0 := cusp_weight_zero_eq_zero g0
  rw [← hg1, ← hg0, hg0_zero]
  ext z
  change ((0 : CuspForm (Gamma0 96) 0) z * D z) * D z = 0
  simp

-- Vanishing of m-th Fourier coefficient of f from a dual weight-(-2) function ψ
lemma cusp_vanishing_germ (f : CuspForm (Gamma0 96) 4) {m : ℕ}
    (hlow : ∀ k : ℕ, k < m → (qExpansion 1 f).coeff k = 0) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0 = (qExpansion 1 f).coeff m ∧
      cuspFunction 1 f =ᶠ[𝓝 0] fun q => q ^ m * a q := by
  have af := ModularFormClass.analyticAt_cuspFunction_zero f one_pos level_period
  have hord : (m : ℕ) ≤ analyticOrderAt (cuspFunction 1 f) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero af]
    intro k hk
    have hc := hlow k hk
    simpa [qExpansion_coeff, Nat.factorial_ne_zero] using hc
  obtain ⟨a, ha, heq⟩ := (natCast_le_analyticOrderAt af).mp hord
  have heq' : cuspFunction 1 f =ᶠ[𝓝 0] fun q => q ^ m * a q := by
    filter_upwards [heq] with q hq
    simpa [sub_zero, smul_eq_mul] using hq
  have ha0 : a 0 = (qExpansion 1 f).coeff m := by
    have hp : AnalyticAt ℂ (fun q : ℂ => q ^ m) 0 := by fun_prop
    rw [qExpansion_coeff, heq'.iteratedDeriv_eq m, iteratedDeriv_fun_mul hp.contDiffAt ha.contDiffAt]
    simp_rw [iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single m]
    · simp [Nat.factorial_ne_zero]
    · intro b hb hbm
      simp [hbm]
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) habs
  exact ⟨a, ha, ha0, heq'⟩

lemma kill_coeff_of_dual (f : CuspForm (Gamma0 96) 4) {m : ℕ}
    (hlow : ∀ k : ℕ, k < m → (qExpansion 1 f).coeff k = 0)
    (ψ : ℍ → ℂ) (B : ℂ → ℂ)
    (hψ_holo : MDiff ψ)
    (hψ_inv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 96 → ψ ∣[(-2 : ℤ)] γ = ψ)
    (hψ_bdd : ∀ γ : SL(2, ℤ),
      ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
      IsBoundedAtImInfty (ψ ∣[(-2 : ℤ)] γ))
    (hB_cont : ContinuousAt B 0) (hB0 : B 0 = 1)
    (hψ_inf : ∀ᶠ z : ℍ in atImInfty, ψ z = (Periodic.qParam 1 z) ^ (-(m : ℤ)) * B (Periodic.qParam 1 z)) :
    (qExpansion 1 f).coeff m = 0 := by
  obtain ⟨a, ha, ha0, f_germ⟩ := cusp_vanishing_germ f hlow
  let ω_fn : ℍ → ℂ := ⇑f * ψ
  have hslash_mul : ∀ γ : SL(2, ℤ), ω_fn ∣[(2 : ℤ)] γ = (⇑f ∣[(4 : ℤ)] γ) * (ψ ∣[(-2 : ℤ)] γ) := by
    intro γ
    simpa [ω_fn] using mul_slash_SL2 (4 : ℤ) (-2 : ℤ) γ (⇑f) ψ
  have hω_inv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 96 → ω_fn ∣[(2 : ℤ)] γ = ω_fn := by
    intro γ hγ
    have hf_inv : (⇑f : ℍ → ℂ) ∣[(4 : ℤ)] γ = ⇑f := by
      rw [SL_slash]
      exact slash_action_eqn f _ (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
    rw [hslash_mul γ, hψ_inv γ hγ, hf_inv]
  let Q : ℍ → ℂ := fun z => Periodic.qParam 1 z
  have hQ_lim : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hω_inf : Tendsto ω_fn atImInfty (𝓝 ((qExpansion 1 f).coeff m)) := by
    have hlim_prod : Tendsto (fun z : ℍ => a (Q z) * B (Q z)) atImInfty (𝓝 (a 0 * B 0)) :=
      (ha.continuousAt.tendsto.comp hQ_lim).mul (hB_cont.tendsto.comp hQ_lim)
    rw [ha0, hB0, mul_one] at hlim_prod
    apply hlim_prod.congr'
    filter_upwards [hQ_lim.eventually f_germ, hψ_inf] with z hfz hψz
    rw [SlashInvariantFormClass.eq_cuspFunction f z level_period one_ne_zero] at hfz
    change a (Q z) * B (Q z) = f z * ψ z
    rw [hfz, hψz]
    have hqnz : Q z ≠ 0 := Periodic.qParam_ne_zero z
    symm
    calc (Q z ^ m * a (Q z)) * (Q z ^ (-(m : ℤ)) * B (Q z))
        = (Q z ^ (m : ℤ) * Q z ^ (-(m : ℤ))) * (a (Q z) * B (Q z)) := by
            rw [zpow_natCast]; ring
      _ = a (Q z) * B (Q z) := by rw [← zpow_add₀ hqnz, add_neg_cancel, zpow_zero, one_mul]
  have hω_other : ∀ γ : SL(2, ℤ),
      ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
      IsZeroAtImInfty (ω_fn ∣[(2 : ℤ)] γ) := by
    intro γ hnot
    rw [hslash_mul γ]
    have hf0 : Tendsto ((⇑f : ℍ → ℂ) ∣[(4 : ℤ)] γ) atImInfty (𝓝 0) :=
      CuspFormClass.zero_at_infty_slash f γ
    obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp (hψ_bdd γ hnot)
    let M' : ℝ := max M 0
    have hub : Tendsto (fun z : ℍ => ‖((⇑f : ℍ → ℂ) ∣[(4 : ℤ)] γ) z‖ * M') atImInfty (𝓝 0) := by
      simpa only [norm_zero, zero_mul] using hf0.norm.mul_const M'
    apply squeeze_zero_norm' ?_ hub
    rw [Filter.Eventually, atImInfty_mem]
    refine ⟨A, fun z hz => ?_⟩
    change ‖((⇑f : ℍ → ℂ) ∣[(4 : ℤ)] γ * ψ ∣[(-2 : ℤ)] γ) z‖ ≤ ‖((⇑f : ℍ → ℂ) ∣[(4 : ℤ)] γ) z‖ * M'
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMA z hz).trans (le_max_left M 0)) (norm_nonneg _)
  have hω_bdd_inf : IsBoundedAtImInfty ω_fn := by
    let M : ℝ := ‖(qExpansion 1 f).coeff m‖ + 1
    have hub := hω_inf.norm.eventually (gt_mem_nhds (show ‖(qExpansion 1 f).coeff m‖ < M by dsimp [M]; linarith))
    obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hub
    exact isBoundedAtImInfty_iff.mpr ⟨M, A, fun z hz => (hA z hz).le⟩
  let ω : ModularForm (Gamma0 96) 2 :=
    { toFun := ω_fn
      slash_action_eq' := by rintro A ⟨γ, hγ, rfl⟩; exact hω_inv γ hγ
      holo' := f.holo'.mul hψ_holo
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2
        intro γ _
        by_cases hg : γ ∈ Gamma0 96
        · rw [hω_inv γ hg]; exact hω_bdd_inf
        · have hnot : ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) :=
            fun h => hg (mem_Gamma0_of_mem_mapGL γ h)
          exact (hω_other γ hnot).isBoundedAtImInfty }
  exact trace_limit_zero ω hω_inf hω_other

-- Explicit Basis & Dual Specifications
inductive Spec where
  | single (ord : ℕ) (u : List (ℕ × ℤ))
  | pair (ord base deg : ℕ) (lead : ℤ) (u1 u2 : List (ℕ × ℤ))

def Spec.ord : Spec → ℕ
  | Spec.single o _ => o
  | Spec.pair o _ _ _ _ _ => o

def validW4Row (u : List (ℕ × ℤ)) (ord : ℕ) : Bool :=
  u.all (fun e => decide (e.1 ∈ levelDivisors)) &&
  decide (sumExp u (fun _ => (1 : ℤ)) = 4) &&
  decide (sumExp u (fun d => (d : ℤ)) = 12 * (ord : ℤ)) &&
  decide (sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0) &&
  levelDivisors.all (fun j => decide (0 < sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ))))

def validM2Row (u : List (ℕ × ℤ)) (pole : ℕ) : Bool :=
  u.all (fun e => decide (e.1 ∈ levelDivisors)) &&
  decide (sumExp u (fun _ => (1 : ℤ)) = -2) &&
  decide (sumExp u (fun d => (d : ℤ)) = -12 * (pole : ℤ)) &&
  decide (sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0) &&
  levelDivisors.all (fun j => decide (j = 96 ∨ 0 ≤ sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ))))

def checkW4Spec (s : Spec) : Bool :=
  match s with
  | Spec.single ord u => validW4Row u ord
  | Spec.pair ord base deg lead u1 u2 =>
      decide (base + deg = ord) && decide (deg < 9) && decide (lead ≠ 0) &&
      validW4Row u1 base && validW4Row u2 base &&
      (List.range deg).all (fun k => decide (coeff9 (unitPoly9 (twiceRow u1)) k = coeff9 (unitPoly9 (twiceRow u2)) k)) &&
      decide (coeff9 (unitPoly9 (twiceRow u1)) deg - coeff9 (unitPoly9 (twiceRow u2)) deg = lead)

def checkM2Spec (s : Spec) : Bool :=
  match s with
  | Spec.single ord u => validM2Row u ord
  | Spec.pair ord base deg lead u1 u2 =>
      decide (ord + deg = base) && decide (deg < 9) && decide (lead ≠ 0) &&
      validM2Row u1 base && validM2Row u2 base &&
      (List.range deg).all (fun k => decide (coeff9 (unitPoly9 (twiceRow u1)) k = coeff9 (unitPoly9 (twiceRow u2)) k)) &&
      decide (coeff9 (unitPoly9 (twiceRow u1)) deg - coeff9 (unitPoly9 (twiceRow u2)) deg = lead)

def w4PivotsArr : Array ℕ := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 43]
def m2PivotsArr : Array ℕ := #[32, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]

def w4Pivot (i : Fin 40) : ℕ := w4PivotsArr.getD i.val 0
def m2Pivot (k : Fin 24) : ℕ := m2PivotsArr.getD k.val 0

def w4SpecsArr : Array Spec := #[
  Spec.single 1 [(2, 2), (4, 2)],
  Spec.single 2 [(4, 2), (8, 2)],
  Spec.single 3 [(2, 2), (16, 2)],
  Spec.single 4 [(8, 2), (16, 2)],
  Spec.single 5 [(8, 3), (12, -1), (24, 2)],
  Spec.single 6 [(12, 2), (24, 2)],
  Spec.single 7 [(4, 1), (16, 1), (32, 2)],
  Spec.single 8 [(2, 3), (6, -1), (48, 2)],
  Spec.single 9 [(6, 2), (48, 2)],
  Spec.single 10 [(16, -1), (24, 3), (32, 2)],
  Spec.single 11 [(2, 2), (16, -1), (48, 3)],
  Spec.single 12 [(24, 2), (48, 2)],
  Spec.single 13 [(4, 3), (48, -1), (96, 2)],
  Spec.single 14 [(8, 3), (48, -1), (96, 2)],
  Spec.single 15 [(12, 1), (24, -1), (48, 4)],
  Spec.single 16 [(16, 1), (32, 1), (48, 1), (96, 1)],
  Spec.single 17 [(4, 1), (16, -1), (24, -1), (48, 5)],
  Spec.single 18 [(24, 3), (48, -1), (96, 2)],
  Spec.single 19 [(4, 1), (8, 1), (24, -1), (48, 1), (96, 2)],
  Spec.single 20 [(8, 1), (16, -1), (24, -1), (32, 1), (48, 3), (96, 1)],
  Spec.single 21 [(12, 1), (48, 1), (96, 2)],
  Spec.single 22 [(4, 2), (32, -1), (96, 3)],
  Spec.single 23 [(4, 1), (16, -1), (48, 2), (96, 2)],
  Spec.single 24 [(16, 2), (32, -1), (96, 3)],
  Spec.single 25 [(4, 1), (8, 1), (48, -2), (96, 4)],
  Spec.single 26 [(8, 1), (16, -1), (32, 1), (96, 3)],
  Spec.single 27 [(12, 1), (24, 1), (48, -2), (96, 4)],
  Spec.single 28 [(8, 1), (24, -1), (32, -1), (48, 2), (96, 3)],
  Spec.single 29 [(4, -1), (8, 3), (24, 1), (32, -1), (48, -3), (96, 5)],
  Spec.single 30 [(16, 2), (24, 1), (32, -1), (48, -3), (96, 5)],
  Spec.single 31 [(8, 1), (12, -1), (24, 3), (32, -1), (48, -3), (96, 5)],
  Spec.single 33 [(4, 1), (8, 1), (16, 1), (32, -2), (48, -3), (96, 6)],
  Spec.single 34 [(8, 1), (32, -1), (48, -1), (96, 5)],
  Spec.single 35 [(8, 2), (12, 1), (24, -1), (32, -2), (48, -2), (96, 6)],
  Spec.pair 36 34 2 (2) [(8, 1), (32, -1), (48, -1), (96, 5)] [(2, 1), (4, -1), (6, -1), (8, 1), (12, 2), (16, 1), (32, -2), (48, -3), (96, 6)],
  Spec.pair 37 33 4 (-4) [(4, 1), (8, 1), (16, 1), (32, -2), (48, -3), (96, 6)] [(4, -1), (8, 2), (12, 2), (16, 1), (24, -1), (32, -2), (48, -3), (96, 6)],
  Spec.single 38 [(16, 3), (24, 1), (32, -3), (48, -4), (96, 7)],
  Spec.pair 39 35 4 (4) [(8, 2), (12, 1), (24, -1), (32, -2), (48, -2), (96, 6)] [(4, 2), (8, -1), (12, -1), (16, 1), (24, 2), (32, -2), (48, -3), (96, 6)],
  Spec.pair 41 33 8 (-4) [(4, 1), (8, 1), (16, 1), (32, -2), (48, -3), (96, 6)] [(4, 1), (8, -1), (16, 2), (24, 2), (32, -2), (48, -4), (96, 6)],
  Spec.pair 43 35 8 (-4) [(8, 2), (12, 1), (24, -1), (32, -2), (48, -2), (96, 6)] [(12, 1), (16, 1), (24, 1), (32, -2), (48, -3), (96, 6)]
]
def m2SpecsArr : Array Spec := #[
  Spec.single 32 [(16, -1), (32, 2), (48, 3), (96, -6)],
  Spec.single 40 [(16, -2), (32, 4), (48, 4), (96, -8)],
  Spec.single 42 [(8, -1), (16, 1), (32, 2), (48, 4), (96, -8)],
  Spec.pair 44 46 2 (2) [(16, -2), (24, -1), (32, 4), (48, 7), (96, -10)] [(2, 1), (4, -1), (6, -1), (12, 2), (16, -1), (24, -1), (32, 3), (48, 5), (96, -9)],
  Spec.pair 45 53 8 (4) [(4, -1), (8, 1), (16, 1), (32, 2), (48, 5), (96, -10)] [(4, -1), (8, 3), (16, -4), (24, -2), (32, 4), (48, 10), (96, -12)],
  Spec.single 46 [(16, -2), (24, -1), (32, 4), (48, 7), (96, -10)],
  Spec.pair 47 55 8 (-4) [(12, -1), (16, -2), (24, 1), (32, 4), (48, 8), (96, -12)] [(8, -2), (12, -1), (16, 3), (24, 3), (32, 2), (48, 3), (96, -10)],
  Spec.single 48 [(16, -3), (32, 6), (48, 5), (96, -10)],
  Spec.single 49 [(12, -1), (16, -2), (24, 2), (32, 4), (48, 5), (96, -10)],
  Spec.single 50 [(8, -1), (32, 4), (48, 5), (96, -10)],
  Spec.single 51 [(4, -1), (8, 2), (16, -2), (32, 4), (48, 5), (96, -10)],
  Spec.single 52 [(8, -2), (16, 3), (32, 2), (48, 5), (96, -10)],
  Spec.single 53 [(4, -1), (8, 1), (16, 1), (32, 2), (48, 5), (96, -10)],
  Spec.single 54 [(16, -3), (24, -1), (32, 6), (48, 8), (96, -12)],
  Spec.single 55 [(12, -1), (16, -2), (24, 1), (32, 4), (48, 8), (96, -12)],
  Spec.single 56 [(16, -4), (32, 8), (48, 6), (96, -12)],
  Spec.single 57 [(12, -1), (16, -3), (24, 2), (32, 6), (48, 6), (96, -12)],
  Spec.single 58 [(24, 1), (32, 3), (48, 5), (96, -11)],
  Spec.single 59 [(8, -1), (12, -1), (24, 2), (32, 4), (48, 6), (96, -12)],
  Spec.single 60 [(8, -2), (16, 2), (32, 4), (48, 6), (96, -12)],
  Spec.single 61 [(4, -1), (8, 1), (32, 4), (48, 6), (96, -12)],
  Spec.single 62 [(4, 2), (8, -2), (32, 4), (48, 6), (96, -12)],
  Spec.single 63 [(4, -1), (16, 3), (32, 2), (48, 6), (96, -12)],
  Spec.single 64 [(32, 3), (48, 8), (96, -13)]
]

def w4Spec (i : Fin 40) : Spec := w4SpecsArr.getD i.val (Spec.single 0 [])
def m2Spec (k : Fin 24) : Spec := m2SpecsArr.getD k.val (Spec.single 0 [])

theorem w4Specs_ok : ∀ i : Fin 40,
    (w4Spec i).ord = w4Pivot i ∧ checkW4Spec (w4Spec i) = true := by decide +kernel

theorem m2Specs_ok : ∀ k : Fin 24,
    (m2Spec k).ord = m2Pivot k ∧ checkM2Spec (m2Spec k) = true := by decide +kernel

theorem w4Pivots_strictMono : ∀ i j : Fin 40, i < j → w4Pivot i < w4Pivot j := by decide +kernel

theorem pivots_cover64 : ∀ n : Fin 65,
    n.val = 0 ∨ (∃ i : Fin 40, w4Pivot i = n.val) ∨ (∃ k : Fin 24, m2Pivot k = n.val) := by
  decide +kernel

private lemma unpack_validW4 {u : List (ℕ × ℤ)} {ord : ℕ} (h : validW4Row u ord = true) :
    (∀ e ∈ u, e.1 ∈ levelDivisors) ∧
    sumExp u (fun _ => (1 : ℤ)) = 4 ∧
    sumExp u (fun d => (d : ℤ)) = 12 * (ord : ℤ) ∧
    sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0 ∧
    ∀ j ∈ levelDivisors, 0 < sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ)) := by
  unfold validW4Row at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma unpack_validM2 {u : List (ℕ × ℤ)} {pole : ℕ} (h : validM2Row u pole = true) :
    (∀ e ∈ u, e.1 ∈ levelDivisors) ∧
    sumExp u (fun _ => (1 : ℤ)) = -2 ∧
    sumExp u (fun d => (d : ℤ)) = -12 * (pole : ℤ) ∧
    sumExp u (fun d => ((96 / d : ℕ) : ℤ)) % 12 = 0 ∧
    ∀ j ∈ levelDivisors, j ≠ 96 →
      0 ≤ sumExp u (fun m => (((96 / m) * (Nat.gcd j m) ^ 2 : ℕ) : ℤ)) := by
  unfold validM2Row at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun j hj hjne => ?_⟩
  rcases h.2 j hj with rfl | hge
  · exact absurd rfl hjne
  · exact hge

lemma realize_w4 (i : Fin 40) :
    ∃ f : CuspForm (Gamma0 96) 4,
      ∀ n : ℕ, n ≤ w4Pivot i → (qExpansion 1 f).coeff n = if n = w4Pivot i then 1 else 0 := by
  obtain ⟨hord, hchk⟩ := w4Specs_ok i
  rw [← hord]
  cases hs : w4Spec i with
  | single ord u =>
    rw [hs] at hchk
    obtain ⟨hdiv, hwt, hd1_eq, hd2, hpos⟩ := unpack_validW4 hchk
    have hd1 : sumExp u (fun d => (d : ℤ)) % 12 = 0 := by rw [hd1_eq]; omega
    let f := mkCusp4 u hdiv hwt hd1 hd2 hpos
    have hwt24 : weighted (twiceRow u) id = 24 * (ord : ℤ) := by
      rw [weighted_twiceRow_eq, hd1_eq]; ring
    obtain ⟨u0, au, germ⟩ := eta_germ (twiceRow_pos hdiv) hwt24
    refine ⟨f, fun n hn => ?_⟩
    exact coeff_of_monic_germ u0 au germ hn
  | pair ord base deg lead u1 u2 =>
    rw [hs] at hchk
    unfold checkW4Spec at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hsum, hdeg⟩, hlead⟩, hv1⟩, hv2⟩, hlow⟩, hlead_eq⟩
    obtain ⟨hdiv1, hwt1, hd1_1, hd2_1, hpos1⟩ := unpack_validW4 hv1
    obtain ⟨hdiv2, hwt2, hd1_2, hd2_2, hpos2⟩ := unpack_validW4 hv2
    let f1 := mkCusp4 u1 hdiv1 hwt1 (by rw [hd1_1]; omega) hd2_1 hpos1
    let f2 := mkCusp4 u2 hdiv2 hwt2 (by rw [hd1_2]; omega) hd2_2 hpos2
    have hleadC : (lead : ℂ) ≠ 0 := by exact_mod_cast hlead
    let f : CuspForm (Gamma0 96) 4 := ((lead : ℂ)⁻¹) • (f1 - f2)
    have hwt24_1 : weighted (twiceRow u1) id = 24 * (base : ℤ) := by rw [weighted_twiceRow_eq, hd1_1]; ring
    have hwt24_2 : weighted (twiceRow u2) id = 24 * (base : ℤ) := by rw [weighted_twiceRow_eq, hd1_2]; ring
    obtain ⟨B, aB, hdiff⟩ := unitPart_diff_germ (twiceRow_divisors hdiv1) (twiceRow_divisors hdiv2) hdeg hlow
    rw [hlead_eq] at hdiff
    let A : ℂ → ℂ := fun q => 1 + (lead : ℂ)⁻¹ * q * B q
    have hAan : AnalyticAt ℂ A 0 :=
      analyticAt_const.add (((by fun_prop : AnalyticAt ℂ (fun q : ℂ => (lead : ℂ)⁻¹ * q) 0)).mul aB)
    have hA0 : A 0 = 1 := by simp [A]
    obtain ⟨_, au1, germ1⟩ := eta_germ (twiceRow_pos hdiv1) hwt24_1
    obtain ⟨_, au2, germ2⟩ := eta_germ (twiceRow_pos hdiv2) hwt24_2
    have hfgerm : cuspFunction 1 (⇑f : ℍ → ℂ) =ᶠ[𝓝 0] fun q => q ^ ord * A q := by
      have hrep : ∀ z : ℍ, (f : ℍ → ℂ) z = (lead : ℂ)⁻¹ * ((Periodic.qParam 1 z) ^ base *
          (unitPart (twiceRow u1) (Periodic.qParam 1 z) - unitPart (twiceRow u2) (Periodic.qParam 1 z))) := by
        intro z
        change (lead : ℂ)⁻¹ * (etaProduct (twiceRow u1) z - etaProduct (twiceRow u2) z) = _
        have v1 : etaProduct (twiceRow u1) z = (Periodic.qParam 1 z) ^ base * unitPart (twiceRow u1) (Periodic.qParam 1 z) := by
          simpa using eta_zvalue hwt24_1 z
        have v2 : etaProduct (twiceRow u2) z = (Periodic.qParam 1 z) ^ base * unitPart (twiceRow u2) (Periodic.qParam 1 z) := by
          simpa using eta_zvalue hwt24_2 z
        rw [v1, v2]; ring
      have hg_cont : ContinuousAt (fun q : ℂ => (lead : ℂ)⁻¹ * (q ^ base * (unitPart (twiceRow u1) q - unitPart (twiceRow u2) q))) 0 := by
        exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun q : ℂ => q ^ base) 0).mul (au1.sub au2))).continuousAt
      have cg := cusp_germ (⇑f) _ hg_cont hrep
      filter_upwards [cg, hdiff] with q hq hd
      rw [hq]
      rw [hd, ← hsum, pow_add]; dsimp [A]; field_simp [hleadC]
    refine ⟨f, fun n hn => ?_⟩
    exact coeff_of_monic_germ hA0 hAan hfgerm hn

lemma kill_m2 (k : Fin 24) (f : CuspForm (Gamma0 96) 4)
    (hlow : ∀ j : ℕ, j < m2Pivot k → (qExpansion 1 f).coeff j = 0) :
    (qExpansion 1 f).coeff (m2Pivot k) = 0 := by
  obtain ⟨hord, hchk⟩ := m2Specs_ok k
  rw [← hord] at hlow ⊢
  cases hs : m2Spec k with
  | single ord u =>
    rw [hs] at hchk hlow
    obtain ⟨hdiv, hwt, hd1_eq, hd2, hnonneg⟩ := unpack_validM2 hchk
    have hd1 : sumExp u (fun d => (d : ℤ)) % 12 = 0 := by rw [hd1_eq]; omega
    have hwt24 : weighted (twiceRow u) id = 24 * (-(ord : ℤ)) := by
      rw [weighted_twiceRow_eq, hd1_eq]; ring
    obtain ⟨u0, au⟩ := unit_analytic (twiceRow u) (twiceRow_pos hdiv)
    exact kill_coeff_of_dual f hlow (etaProduct (twiceRow u)) (unitPart (twiceRow u))
      (eta_holo (twiceRow_pos hdiv))
      (fun γ hγ => even_slash_invariant u (-2) hdiv hwt (by decide) hd1 hd2 γ hγ)
      (fun γ hnot => even_noninf_bounded u (-2) hdiv hwt hnonneg γ hnot)
      au.continuousAt u0
      (Eventually.of_forall fun z => eta_zvalue hwt24 z)
  | pair ord base deg lead u1 u2 =>
    rw [hs] at hchk hlow
    unfold checkM2Spec at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hsum, hdeg⟩, hlead⟩, hv1⟩, hv2⟩, hlow_u⟩, hlead_eq⟩
    obtain ⟨hdiv1, hwt1, hd1_1, hd2_1, hnn1⟩ := unpack_validM2 hv1
    obtain ⟨hdiv2, hwt2, hd1_2, hd2_2, hnn2⟩ := unpack_validM2 hv2
    have hleadC : (lead : ℂ) ≠ 0 := by exact_mod_cast hlead
    have hwt24_1 : weighted (twiceRow u1) id = 24 * (-(base : ℤ)) := by rw [weighted_twiceRow_eq, hd1_1]; ring
    have hwt24_2 : weighted (twiceRow u2) id = 24 * (-(base : ℤ)) := by rw [weighted_twiceRow_eq, hd1_2]; ring
    obtain ⟨B0, aB0, hdiff⟩ := unitPart_diff_germ (twiceRow_divisors hdiv1) (twiceRow_divisors hdiv2) hdeg hlow_u
    rw [hlead_eq] at hdiff
    let ψ : ℍ → ℂ := fun z => (lead : ℂ)⁻¹ * (etaProduct (twiceRow u1) z - etaProduct (twiceRow u2) z)
    let B : ℂ → ℂ := fun q => 1 + (lead : ℂ)⁻¹ * q * B0 q
    have aB : AnalyticAt ℂ B 0 :=
      analyticAt_const.add (((by fun_prop : AnalyticAt ℂ (fun q : ℂ => (lead : ℂ)⁻¹ * q) 0)).mul aB0)
    have hψ_holo : MDiff ψ :=
      mdifferentiable_const.mul ((eta_holo (twiceRow_pos hdiv1)).sub (eta_holo (twiceRow_pos hdiv2)))
    have hsub_slash : ∀ (γ : SL(2, ℤ)),
        ψ ∣[(-2 : ℤ)] γ = ((lead : ℂ)⁻¹) • (etaProduct (twiceRow u1) ∣[(-2 : ℤ)] γ - etaProduct (twiceRow u2) ∣[(-2 : ℤ)] γ) := by
      intro γ; ext z; simp [ψ, SL_slash_apply]; ring
    have hψ_inv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 96 → ψ ∣[(-2 : ℤ)] γ = ψ := by
      intro γ hγ
      have i1 := even_slash_invariant u1 (-2) hdiv1 hwt1 (by decide) (by rw [hd1_1]; omega) hd2_1 γ hγ
      have i2 := even_slash_invariant u2 (-2) hdiv2 hwt2 (by decide) (by rw [hd1_2]; omega) hd2_2 γ hγ
      rw [hsub_slash γ, i1, i2]; rfl
    have hψ_bdd : ∀ γ : SL(2, ℤ),
        ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
        IsBoundedAtImInfty (ψ ∣[(-2 : ℤ)] γ) := by
      intro γ hnot
      have b1 := even_noninf_bounded u1 (-2) hdiv1 hwt1 hnn1 γ hnot
      have b2 := even_noninf_bounded u2 (-2) hdiv2 hwt2 hnn2 γ hnot
      rw [hsub_slash γ]
      exact (b1.sub b2).const_smul_left ((lead : ℂ)⁻¹)
    have hQ_lim : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
    have hψ_inf : ∀ᶠ z : ℍ in atImInfty, ψ z = (Periodic.qParam 1 z) ^ (-(ord : ℤ)) * B (Periodic.qParam 1 z) := by
      filter_upwards [hQ_lim.eventually hdiff] with z hd
      let q := Periodic.qParam 1 z
      have hqnz : q ≠ 0 := Periodic.qParam_ne_zero z
      change (lead : ℂ)⁻¹ * (etaProduct (twiceRow u1) z - etaProduct (twiceRow u2) z) = q ^ (-(ord : ℤ)) * B q
      rw [eta_zvalue hwt24_1 z, eta_zvalue hwt24_2 z]
      change (lead : ℂ)⁻¹ * (q ^ (-(base : ℤ)) * unitPart (twiceRow u1) q - q ^ (-(base : ℤ)) * unitPart (twiceRow u2) q) = _
      have hd' : unitPart (twiceRow u1) q - unitPart (twiceRow u2) q = q ^ deg * ((lead : ℂ) + q * B0 q) := hd
      have hsub : q ^ (-(base : ℤ)) * unitPart (twiceRow u1) q - q ^ (-(base : ℤ)) * unitPart (twiceRow u2) q =
          q ^ (-(base : ℤ)) * (unitPart (twiceRow u1) q - unitPart (twiceRow u2) q) := by ring
      rw [hsub, hd']
      have hzpow : q ^ (-(base : ℤ)) * q ^ deg = q ^ (-(ord : ℤ)) := by
        rw [← zpow_natCast q deg, ← zpow_add₀ hqnz, ← hsum]; push_cast; ring_nf
      calc (lead : ℂ)⁻¹ * (q ^ (-(base : ℤ)) * (q ^ deg * ((lead : ℂ) + q * B0 q)))
          = (q ^ (-(base : ℤ)) * q ^ deg) * ((lead : ℂ)⁻¹ * ((lead : ℂ) + q * B0 q)) := by ring
        _ = q ^ (-(ord : ℤ)) * B q := by rw [hzpow]; dsimp [B]; field_simp [hleadC]
    exact kill_coeff_of_dual f hlow ψ B hψ_holo hψ_inv hψ_bdd aB.continuousAt (by simp [B]) hψ_inf

theorem triangular {V : Type*} [AddCommMonoid V] [Module ℂ V] {N : ℕ}
    (J : V →ₗ[ℂ] (Fin N → ℂ))
    (basis : ∀ i : Fin N, ∃ v : V, J v i = 1 ∧ ∀ j < i, J v j = 0) :
    Function.Surjective J := by
  intro y
  have build (m : ℕ) (hm : m ≤ N) : ∃ x : V, ∀ j : Fin N, j.val < m → J x j = y j := by
    induction m with
    | zero => exact ⟨0, fun j hj => by omega⟩
    | succ m ih =>
      let i : Fin N := ⟨m, by omega⟩
      obtain ⟨x, hx⟩ := ih (by omega)
      obtain ⟨v, one, z0⟩ := basis i
      refine ⟨x + (y i - J x i) • v, fun j hj => ?_⟩
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases earlier : j.val < m
      · rw [z0 j earlier, hx j earlier]; ring
      · have he : j = i := Fin.ext (by dsimp [i]; omega)
        subst j; rw [one]; ring
  obtain ⟨x, hx⟩ := build N le_rfl
  exact ⟨x, funext fun j => hx j j.isLt⟩

theorem finrank_eq_40 : OMA.R_oeis_a003185_R2.H1 := by
  let J40 : CuspForm (Gamma0 96) 4 →ₗ[ℂ] (Fin 40 → ℂ) :=
    { toFun := fun f i => (qExpansion 1 f).coeff (w4Pivot i)
      map_add' := by
        intro f g; funext i
        change (qExpansion 1 (⇑f + ⇑g)).coeff _ = _
        rw [ModularForm.qExpansion_add one_pos level_period f g, map_add]; rfl
      map_smul' := by
        intro a f; funext i
        change (qExpansion 1 (a • ⇑f)).coeff _ = _
        rw [ModularForm.qExpansion_smul one_pos level_period a f, map_smul]; rfl }
  have hsurj : Function.Surjective J40 := by
    apply triangular J40
    intro i
    obtain ⟨f, hf⟩ := realize_w4 i
    refine ⟨f, ?_, fun j hj => ?_⟩
    · exact (hf (w4Pivot i) le_rfl).trans (if_pos rfl)
    · have hlt := w4Pivots_strictMono j i hj
      exact (hf (w4Pivot j) hlt.le).trans (if_neg hlt.ne)
  have hinj : Function.Injective J40 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    apply eq_zero_of_coeff64_zero f
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases pivots_cover64 ⟨n, by omega⟩ with hn0 | ⟨i, hi⟩ | ⟨k, hk⟩
      · simp only at hn0; subst hn0
        exact CuspFormClass.qExpansion_coeff_zero f one_pos level_period
      · simp only at hi; rw [← hi]
        exact congrFun hf i
      · simp only at hk; rw [← hk]
        exact kill_m2 k f (fun j hj => ih j (by omega) (by omega))
  let e : CuspForm (Gamma0 96) 4 ≃ₗ[ℂ] (Fin 40 → ℂ) :=
    LinearEquiv.ofBijective J40 ⟨hinj, hsurj⟩
  unfold OMA.R_oeis_a003185_R2.H1
  rw [e.finrank_eq, Module.finrank_fin_fun]

end EtaFramework
end A003185H1

theorem OMA.solution : OMA.R_oeis_a003185_R2.H1 :=
  A003185H1.finrank_eq_40
