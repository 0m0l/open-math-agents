import OMAStatements.S_mo_166080
import Mathlib

/-!
Both `supE` and `var` are suprema of `‖L f‖ₑ` over families of linear functionals `L`
(point evaluations, and `f ↦ S_n f x - S_n f y`), hence subadditive and absolutely homogeneous;
this gives the subspace and norm properties (`supE f < ⊤` for continuous `f` by compactness of
`X`, and `bowNorm f = 0` forces `supE f = 0`). For completeness, a `bowNorm`-Cauchy sequence is
uniformly Cauchy, so it has a pointwise limit `f`; passing to the limit `m → ∞` in the bounds
`|u_k x - u_m x| < ε` and `|S_n (u_k - u_m) x - S_n (u_k - u_m) y| < ε` gives the same bounds
for `u_k - f`, which shows that the convergence is uniform (so `f` is continuous), that
`var f ≤ var u_K + 1 < ⊤`, and that `bowNorm (u_k - f) → 0`.
-/

open OMA.S_mo_166080 in
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_166080.main := by
  have mem_iff : ∀ f : X → ℝ, f ∈ Bow ↔ Continuous f ∧ var f < ⊤ := fun f => Iff.rfl
  have hSadd : ∀ n (f g : X → ℝ) x, S n (f + g) x = S n f x + S n g x := by
    intro n f g x
    simp [S, Finset.sum_add_distrib]
  have hSsub : ∀ n (f g : X → ℝ) x, S n (f - g) x = S n f x - S n g x := by
    intro n f g x
    simp [S, Finset.sum_sub_distrib]
  have hSsmul : ∀ n (c : ℝ) (f : X → ℝ) x, S n (c • f) x = c * S n f x := by
    intro n c f x
    simp [S, Finset.mul_sum]
  have hle_var : ∀ (g : X → ℝ) n x y, close n x y → ‖S n g x - S n g y‖ₑ ≤ var g := by
    intro g n x y h
    unfold var
    exact le_iSup₂_of_le n x (le_iSup₂_of_le y h le_rfl)
  have hle_sup : ∀ (g : X → ℝ) x, ‖g x‖ₑ ≤ supE g := by
    intro g x
    unfold supE
    exact le_iSup (fun x => ‖g x‖ₑ) x
  have supE_add : ∀ f g : X → ℝ, supE (f + g) ≤ supE f + supE g := by
    intro f g
    unfold supE
    exact iSup_le fun x => (enorm_add_le (f x) (g x)).trans
      (add_le_add (hle_sup f x) (hle_sup g x))
  have var_add : ∀ f g : X → ℝ, var (f + g) ≤ var f + var g := by
    intro f g
    unfold var
    refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
    rw [hSadd, hSadd, show S n f x + S n g x - (S n f y + S n g y) =
      (S n f x - S n f y) + (S n g x - S n g y) by ring]
    exact (enorm_add_le _ _).trans (add_le_add (hle_var f n x y h) (hle_var g n x y h))
  have supE_smul : ∀ (c : ℝ) (f : X → ℝ), supE (c • f) = ‖c‖ₑ * supE f := by
    intro c f
    simp only [supE, ENNReal.mul_iSup, Pi.smul_apply, smul_eq_mul, enorm_mul]
  have var_smul : ∀ (c : ℝ) (f : X → ℝ), var (c • f) = ‖c‖ₑ * var f := by
    intro c f
    simp only [var, ENNReal.mul_iSup, hSsmul, ← mul_sub, enorm_mul]
  have henorm : ∀ r s δ : ℝ, 0 ≤ δ → |r| ≤ |s| + δ → ‖r‖ₑ ≤ ‖s‖ₑ + ENNReal.ofReal δ := by
    intro r s δ hδ h
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) hδ]
    exact ENNReal.ofReal_le_ofReal h
  have hre : ∀ r ε : ℝ, 0 < ε → ‖r‖ₑ < ENNReal.ofReal ε → |r| < ε := by
    intro r ε hε h
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at h
  have hsup_le : ∀ g : X → ℝ, supE g ≤ bowNorm g := by
    intro g
    unfold bowNorm
    calc supE g ≤ supE g + supE g := le_add_self
      _ = 2 * supE g := (two_mul _).symm
      _ ≤ 2 * supE g + var g := le_self_add
  have hvar_le : ∀ g : X → ℝ, var g ≤ bowNorm g := fun g => le_add_self
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h0 : var 0 = 0 := by
      have := var_smul 0 0
      rwa [zero_smul, enorm_zero, zero_mul] at this
    exact (mem_iff 0).2 ⟨continuous_const, by rw [h0]; exact ENNReal.zero_lt_top⟩
  · intro f hf g hg
    obtain ⟨hf1, hf2⟩ := (mem_iff f).1 hf
    obtain ⟨hg1, hg2⟩ := (mem_iff g).1 hg
    exact (mem_iff _).2 ⟨hf1.add hg1,
      lt_of_le_of_lt (var_add f g) (ENNReal.add_lt_top.2 ⟨hf2, hg2⟩)⟩
  · intro c f hf
    obtain ⟨hf1, hf2⟩ := (mem_iff f).1 hf
    exact (mem_iff _).2 ⟨hf1.const_smul c, by rw [var_smul]; exact ENNReal.mul_lt_top enorm_lt_top hf2⟩
  · intro f hf
    obtain ⟨hf1, hf2⟩ := (mem_iff f).1 hf
    obtain ⟨C, hC⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hf1.continuousOn
    have hs : supE f < ⊤ := by
      refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := C))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC x (Set.mem_univ x))
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hs, hf2⟩
  · intro f g
    have h1 := supE_add f g
    have h2 := var_add f g
    calc bowNorm (f + g) = 2 * supE (f + g) + var (f + g) := rfl
      _ ≤ 2 * (supE f + supE g) + (var f + var g) := by gcongr
      _ = bowNorm f + bowNorm g := by
        unfold bowNorm
        ring
  · intro c f
    unfold bowNorm
    rw [supE_smul, var_smul]
    ring
  · intro f hf
    unfold bowNorm at hf
    rw [add_eq_zero] at hf
    have h2 := hf.1
    rw [mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 two_ne_zero
    · funext x
      have : ‖f x‖ₑ = 0 := le_antisymm ((hle_sup f x).trans_eq h2) zero_le
      exact enorm_eq_zero.1 this
  · intro u hu hC
    have hcs : ∀ k m x, ‖u k x - u m x‖ₑ ≤ bowNorm (u k - u m) :=
      fun k m x => (hle_sup (u k - u m) x).trans (hsup_le _)
    have hcv : ∀ k m n x y, close n x y →
        ‖S n (u k) x - S n (u m) x - (S n (u k) y - S n (u m) y)‖ₑ ≤ bowNorm (u k - u m) := by
      intro k m n x y h
      have := hle_var (u k - u m) n x y h
      rw [hSsub, hSsub] at this
      exact this.trans (hvar_le _)
    have hcx : ∀ x, CauchySeq (fun k => u k x) := by
      intro x
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hC ε hε
      refine ⟨K, fun k hk m hm => ?_⟩
      rw [Real.dist_eq]
      exact hre _ ε hε (lt_of_le_of_lt (hcs k m x) (hK k hk m hm))
    choose f hf using fun x => cauchySeq_tendsto_of_complete (hcx x)
    have hS : ∀ n x, Tendsto (fun m => S n (u m) x) atTop (𝓝 (S n f x)) := by
      intro n x
      show Tendsto (fun m => ∑ j ∈ Finset.range n, u m (T^[j] x)) atTop
        (𝓝 (∑ j ∈ Finset.range n, f (T^[j] x)))
      exact tendsto_finsetSum _ fun j _ => hf _
    have hbound : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, (∀ x, |u k x - f x| ≤ ε) ∧
        (∀ n x y, close n x y → |S n (u k) x - S n f x - (S n (u k) y - S n f y)| ≤ ε) := by
      intro ε hε
      obtain ⟨K, hK⟩ := hC ε hε
      refine ⟨K, fun k hk => ⟨fun x => ?_, fun n x y h => ?_⟩⟩
      · refine le_of_tendsto ((tendsto_const_nhds.sub (hf x)).abs)
          (eventually_atTop.2 ⟨K, fun m hm => ?_⟩)
        exact (hre _ ε hε (lt_of_le_of_lt (hcs k m x) (hK k hk m hm))).le
      · refine le_of_tendsto (((tendsto_const_nhds.sub (hS n x)).sub
          (tendsto_const_nhds.sub (hS n y))).abs) (eventually_atTop.2 ⟨K, fun m hm => ?_⟩)
        exact (hre _ ε hε (lt_of_le_of_lt (hcv k m n x y h) (hK k hk m hm))).le
    have hfc : Continuous f := by
      have hU : TendstoUniformly u f atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        obtain ⟨K, hK⟩ := hbound (ε / 2) (by linarith)
        refine eventually_atTop.2 ⟨K, fun k hk x => ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        linarith [(hK k hk).1 x]
      exact hU.continuous (Frequently.of_forall fun k => ((mem_iff _).1 (hu k)).1)
    have hfv : var f < ⊤ := by
      obtain ⟨K, hK⟩ := hbound 1 one_pos
      have hv : var f ≤ var (u K) + ENNReal.ofReal 1 := by
        unfold var
        refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
        refine (henorm _ (S n (u K) x - S n (u K) y) 1 zero_le_one ?_).trans
          (add_le_add (hle_var (u K) n x y h) le_rfl)
        have h1 := abs_le.1 ((hK K le_rfl).2 n x y h)
        rw [abs_le]
        constructor <;> linarith [le_abs_self (S n (u K) x - S n (u K) y),
          neg_abs_le (S n (u K) x - S n (u K) y)]
      exact lt_of_le_of_lt hv (ENNReal.add_lt_top.2 ⟨((mem_iff _).1 (hu K)).2,
        ENNReal.ofReal_lt_top⟩)
    refine ⟨f, (mem_iff f).2 ⟨hfc, hfv⟩, fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := hbound (ε / 4) (by linarith)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : supE (u k - f) ≤ ENNReal.ofReal (ε / 4) := by
      unfold supE
      refine iSup_le fun x => ?_
      rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK k hk).1 x)
    have h2 : var (u k - f) ≤ ENNReal.ofReal (ε / 4) := by
      unfold var
      refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
      rw [hSsub, hSsub, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK k hk).2 n x y h)
    calc bowNorm (u k - f) = 2 * supE (u k - f) + var (u k - f) := rfl
      _ ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by gcongr
      _ = ENNReal.ofReal (3 * (ε / 4)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
