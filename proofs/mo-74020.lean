import OMAStatements.S_mo_74020
import Mathlib

namespace OMA.P74020

open OMA.S_mo_74020

theorem fd_snd (p : P) : fderiv ℝ (fun q : P => q.2) p = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  hasFDerivAt_snd.fderiv

theorem dx_snd (p : P) : dx (fun q : P => q.2) p = 0 := by
  unfold dx; rw [fd_snd]; simp

theorem dy_snd (p : P) : dy (fun q : P => q.2) p = 1 := by
  unfold dy; rw [fd_snd]; simp

theorem fd_sum (K : ℝ) (p : P) : fderiv ℝ (fun q : P => q.1 + q.2 + K) p =
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ :=
  ((hasFDerivAt_fst.add hasFDerivAt_snd).add_const K).fderiv

theorem fd_W (η : ℝ) (p : P) : fderiv ℝ (fun q : P => q.2 + 1 + η * Real.exp q.1) p =
    ContinuousLinearMap.snd ℝ ℝ ℝ + η • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  have h1 := (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const 1
  have h2 := ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p
    (hasFDerivAt_fst (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_mul η
  exact (h1.add h2).fderiv

theorem part1 : ∀ (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P),
      IsOpen U → Differentiable ℝ g → (∀ q ∈ U, DifferentiableAt ℝ L (X q)) →
      (∀ q ∈ U, L (X q) = q.1) →
      (∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) →
      ∃ z : P → ℝ, (∀ s : ℝ, (s,0) ∈ U → z (X (s,0)) = g s) ∧
        ∀ q ∈ U, let p := X q; DifferentiableAt ℝ z p ∧ z p = g q.1 ∧
          (c p * z p + d p ≠ 0 → dy z p ≠ 0 → SolvesAt a b c d z p) := by
  intro a b c d g X L U hU hg hL hLX hX
  refine ⟨fun p => g (L p), fun s hs => by simp only [hLX _ hs], fun q hq => ?_⟩
  intro p
  have hdiff : DifferentiableAt ℝ (fun p => g (L p)) (X q) :=
    (hg (L (X q))).comp (X q) (hL q hq)
  have hzp : g (L (X q)) = g q.1 := by rw [hLX q hq]
  refine ⟨hdiff, hzp, fun hcd hdy => ⟨hdiff, hcd, hdy, ?_⟩⟩
  -- the solution is constant along the characteristic
  set D := fderiv ℝ (fun p => g (L p)) (X q) with hD
  set v : P := (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) with hv
  have hγ : HasDerivAt (fun t => X (q.1, t)) v q.2 := hX q hq
  have hpt : X (q.1, q.2) = X q := rfl
  have hcomp : HasDerivAt (fun t => g (L (X (q.1, t)))) (D v) q.2 := by
    have h1 : HasFDerivAt (fun p => g (L p)) D (X (q.1, q.2)) := hdiff.hasFDerivAt
    exact h1.comp_hasDerivAt q.2 hγ
  have hconst : HasDerivAt (fun t => g (L (X (q.1, t)))) 0 q.2 := by
    have hev : ∀ᶠ t in nhds q.2, (q.1, t) ∈ U := by
      have hc : Continuous (fun t : ℝ => ((q.1, t) : P)) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)
    refine (hasDerivAt_const q.2 (g q.1)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    simp only [hLX _ ht]
  have hzero : D v = 0 := hcomp.unique hconst
  have hlin : D v = v.1 * D (1, 0) + v.2 * D (0, 1) := by
    have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin] at hzero
  simp only [hv] at hzero
  unfold ratio dx dy
  rw [← hD]
  show (a (X q) * g (L (X q)) + b (X q)) / (c (X q) * g (L (X q)) + d (X q)) = D (1, 0) / D (0, 1)
  rw [hzp]
  have hcd' : c (X q) * g q.1 + d (X q) ≠ 0 := by rw [← hzp]; exact hcd
  have hdy' : D (0, 1) ≠ 0 := hdy
  rw [div_eq_div_iff hcd' hdy']
  linarith

end OMA.P74020

open OMA.S_mo_74020 OMA.P74020 in
theorem OMA.solution : type_of% @OMA.S_mo_74020.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const,
      contDiff_const, contDiff_const, fun K => ⟨fun q => q.1 + q.2 + 0, fun q => q.1 + q.2 + K,
      by fun_prop, by fun_prop, fun p => ?_⟩⟩
    have r0 : ratio (fun q : P => q.1 + q.2 + 0) p = 1 := by
      unfold ratio dx dy; rw [fd_sum]; simp
    have rK : ratio (fun q : P => q.1 + q.2 + K) p = 1 := by
      unfold ratio dx dy; rw [fd_sum]; simp
    have dy0 : dy (fun q : P => q.1 + q.2 + 0) p = 1 := by unfold dy; rw [fd_sum]; simp
    have dyK : dy (fun q : P => q.1 + q.2 + K) p = 1 := by unfold dy; rw [fd_sum]; simp
    refine ⟨⟨by fun_prop, by norm_num, by rw [dy0]; norm_num, by rw [r0]; norm_num⟩,
      ⟨by fun_prop, by norm_num, by rw [dyK]; norm_num, by rw [rK]; norm_num⟩, by rw [r0, rK], ?_⟩
    ring
  · intro ε hε
    set η : ℝ := ε / 3 / Real.exp 1 with hη
    have hηpos : 0 < η := by positivity
    let α : P → ℝ := fun p => η * Real.exp p.1 / (1 + η * Real.exp p.1)
    have hden : ∀ p : P, 1 + η * Real.exp p.1 ≠ 0 := fun p => by positivity
    have hαc : ContDiff ℝ ⊤ α := by
      apply ContDiff.div (by fun_prop) (by fun_prop) hden
    refine ⟨α, fun p => -(α p * p.2), fun _ => 0, fun _ => 1, (fun q : P => q.2),
      (fun q : P => q.2 + 1 + η * Real.exp q.1), hαc, by fun_prop, contDiff_const,
      contDiff_const, by fun_prop, by fun_prop, fun p hp => ?_⟩
    have hrz : ratio (fun q : P => q.2) p = 0 := by unfold ratio; rw [dx_snd, dy_snd]; simp
    have hdyw : dy (fun q : P => q.2 + 1 + η * Real.exp q.1) p = 1 := by
      unfold dy; rw [fd_W]; simp
    have hdxw : dx (fun q : P => q.2 + 1 + η * Real.exp q.1) p = η * Real.exp p.1 := by
      unfold dx; rw [fd_W]; simp
    have hrw : ratio (fun q : P => q.2 + 1 + η * Real.exp q.1) p = η * Real.exp p.1 := by
      unfold ratio; rw [hdxw, hdyw, div_one]
    have hαpos : 0 < α p := by positivity
    have hexp : Real.exp p.1 ≤ Real.exp 1 := Real.exp_le_exp.2 hp.1.2
    refine ⟨?_, ⟨by fun_prop, by norm_num, by rw [dy_snd]; norm_num, ?_⟩,
      ⟨by fun_prop, by norm_num, by rw [hdyw]; norm_num, ?_⟩, ?_, ?_⟩
    · simp only [mul_one, mul_zero, sub_zero]; exact hαpos.ne'
    · rw [hrz]; simp
    · rw [hrw]
      simp only [zero_mul, zero_add, div_one, α]
      field_simp
      ring
    · rw [hrz, hrw, zero_sub, abs_neg, abs_of_pos (by positivity)]
      have : η * Real.exp p.1 ≤ η * Real.exp 1 := mul_le_mul_of_nonneg_left hexp hηpos.le
      have e1 : η * Real.exp 1 = ε / 3 := by rw [hη]; field_simp
      linarith
    · have : p.2 - (p.2 + 1 + η * Real.exp p.1) = -(1 + η * Real.exp p.1) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
      have : 0 < η * Real.exp p.1 := by positivity
      linarith
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun p => p.1 ^ 2 + p.2 ^ 2, fun q => q.2,
      contDiff_const, contDiff_const, contDiff_const, by fun_prop, by fun_prop, fun p hp => ?_,
      fun w hw => ?_⟩
    · have hne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
        intro h
        apply hp
        have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        exact Prod.ext h1 h2
      refine ⟨by fun_prop, by simpa using hne, by rw [dy_snd]; norm_num, ?_⟩
      unfold ratio; rw [dx_snd, dy_snd]; simp
    · exact hw.2.1 (by simp)
