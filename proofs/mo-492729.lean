import OMAStatements.S_mo_492729

open OMA.S_mo_492729
open scoped Topology ContDiff Matrix
open Matrix Filter

namespace OMA.P_mo_492729

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma shear (u w : ι → ℝ) (hu : u ≠ 0) (hw : w ≠ 0)
    (U : Set (ι → ℝ)) (hU : IsOpen U) (p : ι → ℝ) (hp : p ∈ U) :
    ∃ f : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, ∃ d : ℝ, jac f x = 1 + d • vecMulVec u w ∧ 0 ≤ d * (w ⬝ᵥ u)) ∧
      f =ᶠ[𝓝 p] id ∧ (∀ k : ℕ, iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k id p) ∧
      ∃ x ∈ U, f x ≠ x := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i
  have hL (x : ι → ℝ) : L x = w ⬝ᵥ x := by simp [L, dotProduct]
  have hLj (j : ι) : L (Pi.single j 1) = w j := by
    rw [hL]
    simp [dotProduct, Pi.single_apply, mul_ite]
  have hW : 0 < L w := by
    rw [hL]
    have hn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hn (Ne.symm (dotProduct_self_eq_zero.not.mpr hw))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let δ := ε / (2 * (‖w‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let q := p + δ • w
  have hq : q ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have he : q - p = δ • w := by dsimp [q]; abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    calc
      ε / (2 * (‖w‖ + 1)) * ‖w‖ < ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hqp : L p < L q := by
    simp [q, map_add, map_smul, smul_eq_mul, mul_pos hδ hW]
  let a := (L p + L q) / 2
  let b : ℝ := if 0 ≤ w ⬝ᵥ u then 1 else -1
  have hb : b ≠ 0 := by dsimp [b]; split <;> norm_num
  let v := b • u
  let f : (ι → ℝ) → ι → ℝ := fun x => x + expNegInvGlue (L x - a) • v
  have hs : ContDiff ℝ ∞ f :=
    contDiff_id.add ((expNegInvGlue.contDiff.comp (L.contDiff.sub contDiff_const)).smul contDiff_const)
  have he : f =ᶠ[𝓝 p] id := by
    have hn : ∀ᶠ x in 𝓝 p, L x < a :=
      (isOpen_lt L.continuous continuous_const).mem_nhds (by dsimp [a]; linarith)
    filter_upwards [hn] with x hx
    simp [f, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx.le)]
  refine ⟨f, hs, ?_, he, fun k => (he.iteratedFDeriv ℝ k).eq_of_nhds, q, hq, ?_⟩
  · intro x
    let s := deriv expNegInvGlue (L x - a)
    have hd : HasDerivAt expNegInvGlue s (L x - a) :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hh := hd.comp_hasFDerivAt x (L.hasFDerivAt.sub_const a)
    have hfd0 := (hasFDerivAt_id x).add (hh.smul_const v)
    have hfd : HasFDerivAt f (ContinuousLinearMap.id ℝ (ι → ℝ) + (s • L).smulRight v) x := by
      simpa only [f, Function.comp_def, Pi.add_def, id_eq] using hfd0
    refine ⟨s * b, ?_, ?_⟩
    · ext i j
      change fderiv ℝ f x (Pi.single j 1) i = _
      rw [hfd.fderiv]
      simp [hLj, v, Matrix.one_apply, Pi.single_apply, Matrix.vecMulVec_apply]
      ring
    · have hn : 0 ≤ s := expNegInvGlue.monotone.deriv_nonneg
      dsimp [b]
      split <;> rename_i h <;> nlinarith
  · have hpos : 0 < expNegInvGlue (L q - a) := expNegInvGlue.pos_of_pos (by dsimp [a]; linarith)
    have hv : v ≠ 0 := smul_ne_zero hb hu
    intro hf
    exact (smul_ne_zero hpos.ne' hv) (add_left_cancel (hf.trans (add_zero q).symm))

set_option maxHeartbeats 1200000 in
lemma exp_rank (u w : ι → ℝ) (d : ℝ) (hd : 0 ≤ d * (w ⬝ᵥ u)) :
    ∃ t : ℝ, NormedSpace.exp (t • vecMulVec u w) = 1 + d • vecMulVec u w := by
  let A := vecMulVec u w
  let c := w ⬝ᵥ u
  have hA : A * A = c • A := by
    simp [A, c, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hp (t : ℝ) (n : ℕ) : (t • A) ^ (n + 1) = ((t * c) ^ n * t) • A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, smul_smul, pow_succ]
      congr 1
      ring
  have hf (t : ℝ) : NormedSpace.exp (t • A) =
      1 + (∑' n : ℕ, ((↑(n+1).factorial : ℝ)⁻¹ * ((t*c)^n*t))) • A := by
    have hcoef : Summable (fun n : ℕ => (↑(n+1).factorial : ℝ)⁻¹ * ((t*c)^n*t)) := by
      by_cases hc : c = 0
      · apply summable_of_ne_finset_zero (s := {0})
        intro n hn
        have hn' : n ≠ 0 := by simpa using hn
        simp [hc, zero_pow hn']
      · have h := (summable_nat_add_iff 1).2 (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t*c))
        refine (h.mul_right c⁻¹).congr (fun n => ?_)
        simp only [smul_eq_mul, pow_succ]
        field_simp
        <;> ring
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hs : HasSum (fun n : ℕ => (↑(n+1).factorial : ℝ)⁻¹ • (t • A)^(n+1))
        ((∑' n : ℕ, (↑(n+1).factorial : ℝ)⁻¹ * ((t*c)^n*t)) • A) := by
      simpa only [hp, smul_smul] using hcoef.hasSum.smul_const A
    have hs0 := HasSum.zero_add (f := fun n : ℕ => (↑n.factorial : ℝ)⁻¹ • (t • A)^n) hs
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] using hs0.tsum_eq
  by_cases hc : c = 0
  · refine ⟨d, ?_⟩
    change NormedSpace.exp (d • A) = 1 + d • A
    rw [hf, hc]
    simp only [mul_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · let t := Real.log (1 + d*c) / c
    have hz : 0 < 1 + d*c := by change 0 ≤ d*c at hd; linarith
    have ht : t*c = Real.log (1+d*c) := by dsimp [t]; field_simp
    have hex : NormedSpace.exp (t*c) = 1+d*c := by
      rw [← Real.exp_eq_exp_ℝ, ht, Real.exp_log hz]
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t*c)
    have he := congrArg (fun z : ℝ => z - 1) hex
    rw [NormedSpace.exp_eq_tsum ℝ] at he
    dsimp only at he
    rw [hsum.tsum_eq_zero_add] at he
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, smul_eq_mul] at he
    have htail : (∑' n : ℕ, (↑(n+1).factorial : ℝ)⁻¹ * ((t*c)^n*t)) = d := by
      apply (mul_right_cancel₀ hc)
      rw [← tsum_mul_right]
      convert (by linarith : (∑' n : ℕ, (↑(n+1).factorial : ℝ)⁻¹ * (t*c)^(n+1)) = d*c) using 1
      apply tsum_congr
      intro n
      rw [pow_succ]
      ring
    exact ⟨t, by rw [hf, htail]⟩

lemma basis_rank (i j : ι) (d : ℝ) :
    d • vecMulVec (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ)) = single i j d := by
  ext a b
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [vecMulVec_apply, Pi.single_apply, single_apply, hi, hj]

end OMA.P_mo_492729

open OMA.P_mo_492729

theorem OMA.solution : type_of% @OMA.S_mo_492729.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ G u w hu hw hG U hU p hp
    obtain ⟨f, hs, hj, he, hk, hx⟩ := shear u w hu hw U hU p hp
    refine ⟨f, hs, ?_, he, hk, hx⟩
    intro x
    obtain ⟨d, hjx, hd⟩ := hj x
    obtain ⟨t, ht⟩ := exp_rank u w d hd
    rw [hjx, ← ht]
    exact hG t
  · intro ι _ _ hι U hU p hp
    haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    obtain ⟨f, hs, hj, he, hk, hx⟩ := shear (Pi.single i 1) (Pi.single j 1)
      (by simp) (by simp) U hU p hp
    refine ⟨f, hs, ?_, he, hk, hx⟩
    intro x
    obtain ⟨d, hjx, hd⟩ := hj x
    rw [hjx, basis_rank]
    exact det_transvection_of_ne i j hij d
  · intro l _ _ _ U hU p hp
    let i : l := Classical.choice ‹Nonempty l›
    obtain ⟨f, hs, hj, he, hk, hx⟩ := shear (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1)
      (by simp) (by simp) U hU p hp
    refine ⟨f, hs, ?_, he, hk, hx⟩
    intro x
    obtain ⟨d, hjx, hd⟩ := hj x
    rw [hjx, basis_rank]
    have hm : (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) + single (Sum.inl i) (Sum.inr i) d =
        fromBlocks 1 (single i i d) 0 1 := by
      ext a b
      cases a <;> cases b <;> simp [fromBlocks, single_apply, Matrix.one_apply]
    rw [hm, SymplecticGroup.fromBlocks_mem_iff]
    simp [transpose_single]
