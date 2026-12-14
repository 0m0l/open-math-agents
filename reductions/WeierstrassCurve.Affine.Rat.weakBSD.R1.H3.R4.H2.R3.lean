import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4

/-! Compare the dyadic descent count X(n) to the reciprocal magnitude of the
continued L-function at 1 + 2⁻ⁿ. A fixed positive lower bound and a fixed
upper bound on their product along a cofinal sequence suffice. No order of
vanishing or rank occurs in that comparison. -/
-- Credit: @Jerry1-cell

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3

open Filter Topology

theorem dyadic_approach :
    Tendsto (fun n : ℕ => 1 + (((1/2 : ℝ)^n : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℂ))).add h
  · filter_upwards with n
    simp

/-- Global continuation. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- A local analytic lemma about sampling a finite-order meromorphic germ. -/
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (m : ℤ), MeromorphicAt L 1 → meromorphicOrderAt L 1 = m →
    Tendsto (fun n : ℕ => Real.log ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖ / n)
      atTop (𝓝 (-(m:ℝ) * Real.log 2))

/-- The arithmetic estimate. Bounded multiplicative error permits
fluctuations along the selected levels. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let X := fun n : ℕ =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    ∃ (u : ℕ → ℕ) (c C : ℝ), Tendsto u atTop atTop ∧ 0 < c ∧
      ∀ᶠ k in atTop, let n := u k
        let product := (X n : ℝ) * ‖L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖
        c ≤ product ∧ product ≤ C

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H2 := by
  intro hcont hslope hcmp E _
  obtain ⟨L, hL⟩ := hcont E
  obtain ⟨u,c,C,hu,hc,hs⟩ := hcmp E L hL
  let X := fun n : ℕ =>
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  let z := fun n : ℕ => 1 + (((1/2 : ℝ)^n : ℝ) : ℂ)
  let P := fun k : ℕ => (X (u k) : ℝ) * ‖L (z (u k))‖
  change ∀ᶠ k in atTop, c ≤ P k ∧ P k ≤ C at hs
  have hp : ∀ᶠ k in atTop, 0 < P k := hs.mono fun k h => hc.trans_le h.1
  have hfinite : meromorphicOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hz := (dyadic_approach.comp hu).eventually (meromorphicOrderAt_eq_top_iff.mp htop)
    obtain ⟨k, hk, he⟩ := (hp.and hz).exists
    change L (z (u k)) = 0 at he
    simp [P, he] at hk
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hme : meromorphicOrderAt L 1 = m := hm.symm
  have ha := (hslope L m (hL.1 1) hme).comp hu
  have hden : Tendsto (fun k => (u k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  have hprod : Tendsto (fun k => Real.log (P k) / u k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := Real.log c)).div_atTop hden)
      ((tendsto_const_nhds (x := Real.log C)).div_atTop hden)
    · filter_upwards [hs] with k hk
      exact div_le_div_of_nonneg_right (Real.log_le_log hc hk.1) (by positivity)
    · filter_upwards [hs, hp] with k hk hk'
      exact div_le_div_of_nonneg_right (Real.log_le_log hk' hk.2) (by positivity)
  have rate : Tendsto (fun k => Real.log (X (u k) : ℝ) / u k) atTop (𝓝 ((m : ℝ) * Real.log 2)) := by
    have hh := hprod.sub ha
    rw [show 0 - -(m:ℝ)*Real.log 2 = (m:ℝ)*Real.log 2 by ring] at hh
    apply hh.congr'
    filter_upwards [hp] with k hk
    have hn := ne_of_gt hk
    change (X (u k) : ℝ) * ‖L (z (u k))‖ ≠ 0 at hn
    change Real.log ((X (u k):ℝ)*‖L (z (u k))‖) / u k - Real.log ‖L (z (u k))‖ / u k = _
    rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    ring
  have hnn : 0 ≤ (m:ℝ) * Real.log 2 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds rate
    intro k
    have hn : 0 ≤ Real.log (X (u k) : ℝ) := by
      rcases Nat.eq_zero_or_pos (X (u k)) with h | h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    exact div_nonneg hn (by positivity)
  have hm0 : 0 ≤ m := by
    exact_mod_cast (nonneg_of_mul_nonneg_left hnn (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  refine ⟨L,m.toNat,u,hL,?_,hu,?_⟩
  · rw [hme]; exact_mod_cast (Int.toNat_of_nonneg hm0).symm
  · have heq : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    change Tendsto (fun k => Real.log (X (u k) : ℝ) / u k) atTop (𝓝 ((m.toNat : ℝ) * Real.log 2))
    rwa [heq]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3
