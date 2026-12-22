import OMAStatements.S_mo_382643
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  let g : ℕ × ℕ → ℝ := fun p => (1 / ((p.1 : ℝ) + 2)) ^ (p.2 + 2)
  have hg0 : ∀ p, 0 ≤ g p := fun p => by positivity
  have hin : ∀ m : ℕ, HasSum (fun j : ℕ => g (m, j)) (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
    intro m
    have hr0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
    have hr1 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 / ((m : ℝ) + 2)) ^ 2)
    have e : (fun j : ℕ => g (m, j)) =
        fun j => (1 / ((m : ℝ) + 2)) ^ 2 * (1 / ((m : ℝ) + 2)) ^ j := by
      funext j
      simp only [g, pow_add]
      ring
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 1 - 1 / ((m : ℝ) + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
      field_simp; ring
    have v : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        (1 / ((m : ℝ) + 2)) ^ 2 * (1 - 1 / ((m : ℝ) + 2))⁻¹ := by
      rw [h3]
      field_simp
    rw [e, v]
    exact this
  have hout : HasSum (fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
    have hnn : ∀ m : ℕ, 0 ≤ 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := fun m => by positivity
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hps : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
        have h3 : (N : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
    simp_rw [hps]
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
  have hsum : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun m => (hin m).summable, ?_⟩
    have : (fun m : ℕ => ∑' j : ℕ, g (m, j)) =
        fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      funext m
      exact (hin m).tsum_eq
    rw [this]
    exact hout.summable
  have htot : HasSum g 1 := by
    have h := hsum.hasSum
    rw [hsum.tsum_prod' (fun m => (hin m).summable)] at h
    have : (fun m : ℕ => ∑' j : ℕ, g (m, j)) =
        fun m : ℕ => 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      funext m
      exact (hin m).tsum_eq
    rw [this, hout.tsum_eq] at h
    exact h
  have hswap : HasSum (g ∘ Prod.swap) 1 := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot
  have hsum' : Summable (g ∘ Prod.swap) := hswap.summable
  have hfib : HasSum (fun j : ℕ => ∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (j + 2)) 1 :=
    hswap.prod_fiberwise (fun j => (hsum'.prod_factor j).hasSum)
  have hz : ∀ j : ℕ, riemannZeta ((j : ℂ) + 2) - 1 =
      ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (j + 2) : ℝ) : ℂ) := by
    intro j
    have hk : 1 < j + 2 := by omega
    have e1 : ((j : ℂ) + 2) = ((j + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [e1, zeta_nat_eq_tsum_of_gt_one hk]
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (j + 2)) :=
      Real.summable_one_div_nat_pow.mpr hk
    have e2 : (∑' n : ℕ, 1 / (n : ℂ) ^ (j + 2)) =
        ((∑' n : ℕ, 1 / (n : ℝ) ^ (j + 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      push_cast
      rfl
    rw [e2, ← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    simp only [one_div_pow, zero_add]
    ring_nf
  have hc := (Complex.hasSum_ofReal).mpr hfib
  have e3 : (fun n : ℕ => riemannZeta ((n : ℂ) + 2) - 1) =
      fun j : ℕ => ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ (j + 2) : ℝ) : ℂ) := funext hz
  rw [e3, ← Complex.ofReal_one]
  exact hc
