import OMAStatements.S_mo_266161
import Mathlib

open OMA.S_mo_266161

theorem OMA.solution : type_of% @OMA.S_mo_266161.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Conformal modulus bijection, strict monotonicity, inverse, and limits
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hinv : ∀ M : ℝ, cylMod (Real.exp (2 * Real.pi * M)) = M := fun M => by
      unfold cylMod; rw [Real.log_exp, mul_div_cancel_left₀ M h2pi.ne']
    have hbij : Set.BijOn cylMod (Set.Ioi 1) (Set.Ioi 0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        unfold cylMod; exact div_pos (Real.log_pos hr) h2pi
      · intro r₁ hr₁ r₂ hr₂ heq
        unfold cylMod at heq
        have hlog : Real.log r₁ = Real.log r₂ := by field_simp [h2pi.ne'] at heq; exact heq
        exact Real.log_injOn_pos (Set.mem_Ioi.mpr (lt_trans zero_lt_one hr₁))
          (Set.mem_Ioi.mpr (lt_trans zero_lt_one hr₂)) hlog
      · intro M hM
        exact ⟨Real.exp (2 * Real.pi * M), Real.one_lt_exp_iff.mpr (mul_pos h2pi hM), hinv M⟩
    have hmono : StrictMonoOn cylMod (Set.Ioi 1) := by
      intro r₁ hr₁ r₂ hr₂ hlt
      unfold cylMod
      exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith [hr₁.out]) hlt) h2pi
    have hlim1 : Filter.Tendsto cylMod (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have hc : ContinuousAt cylMod 1 := by
        unfold cylMod
        exact (Real.continuousAt_log one_ne_zero).div_const (2 * Real.pi)
      have h0 : cylMod 1 = 0 := by simp [cylMod]
      rw [← h0]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have hlimTop : Filter.Tendsto cylMod Filter.atTop Filter.atTop := by
      have hpos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr h2pi
      have h := Real.tendsto_log_atTop.atTop_mul_const hpos
      have hfn : (fun x => Real.log x * (2 * Real.pi)⁻¹) = cylMod := funext fun x => by
        unfold cylMod; rw [div_eq_mul_inv]
      rwa [hfn] at h
    exact ⟨hbij, hmono, hinv, hlim1, hlimTop⟩
  · -- (2) J-holomorphic energy-area identity and positivity
    intro n ux uy huy
    subst huy
    have hnorm : ip2n (j2n ux) (j2n ux) = ip2n ux ux := by
      unfold ip2n j2n; simp only [Pi.neg_apply, neg_mul_neg]; exact add_comm _ _
    have hid : (ip2n ux ux + ip2n (j2n ux) (j2n ux)) / 2 = om2n ux (j2n ux) := by
      unfold om2n; rw [hnorm]; ring
    have hnn : 0 ≤ om2n ux (j2n ux) := by
      unfold om2n; rw [hnorm]; unfold ip2n
      exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hpos : ux ≠ 0 → 0 < om2n ux (j2n ux) := fun hne => by
      unfold om2n; rw [hnorm]; unfold ip2n
      by_cases h1 : ∃ i : Fin n, ux.1 i ≠ 0
      · obtain ⟨i₀, hi₀⟩ := h1
        have hp1 : 0 < ∑ i : Fin n, ux.1 i * ux.1 i :=
          Finset.sum_pos' (fun i _ => mul_self_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        have hnn2 : 0 ≤ ∑ i : Fin n, ux.2 i * ux.2 i :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        linarith
      · push Not at h1
        have h2 : ∃ i : Fin n, ux.2 i ≠ 0 := by
          by_contra hc; push Not at hc; apply hne
          exact Prod.ext (funext h1) (funext hc)
        obtain ⟨i₀, hi₀⟩ := h2
        have hnn1 : 0 ≤ ∑ i : Fin n, ux.1 i * ux.1 i :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hp2 : 0 < ∑ i : Fin n, ux.2 i * ux.2 i :=
          Finset.sum_pos' (fun i _ => mul_self_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        linarith
    exact ⟨hid, hnn, hpos⟩
  · -- (3) Bubble energy quantization finiteness bound
    intro k ε₀ E₀ hε hk
    have hle : (k : ℝ) ≤ E₀ / ε₀ := (le_div_iff₀ hε).mpr hk
    have hfl : k ≤ Nat.floor (E₀ / ε₀) := Nat.le_floor hle
    have h1 : E₀ < 2 * ε₀ → k ≤ 1 := fun hlt => by
      have hk2 : (k : ℝ) < 2 := by nlinarith
      have hkz : k < 2 := by exact_mod_cast hk2
      omega
    exact ⟨hfl, h1⟩
