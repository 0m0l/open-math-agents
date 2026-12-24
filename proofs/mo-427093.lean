import OMAStatements.S_mo_427093
import Mathlib

open Classical MeasureTheory Set Filter Topology in
theorem OMA.mo427093_ae_aux (s : ℝ) :
    (fun t : ℝ => Real.exp (-(s * t)) *
        (if t ∈ Set.range (Nat.cast : ℕ → ℝ) then (0 : ℝ) else 1))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => Real.exp (-s * t)) := by
  refine ae_restrict_of_ae ?_
  filter_upwards [(Set.countable_range (Nat.cast : ℕ → ℝ)).ae_notMem volume] with t ht
  rw [if_neg ht, mul_one, neg_mul]

open Classical MeasureTheory Set Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  intro h
  set f : ℝ → ℝ := fun t => if t ∈ Set.range (Nat.cast : ℕ → ℝ) then (0 : ℝ) else 1 with hf
  have hL : ∀ s : ℝ, 0 < s → OMA.S_mo_427093.laplace f s = 1 / s := by
    intro s hs
    unfold OMA.S_mo_427093.laplace
    rw [integral_congr_ae (OMA.mo427093_ae_aux s),
      integral_exp_mul_Ioi (by linarith : -s < 0) 0]
    simp
  have key := h 1 f one_pos (by
      intro t _
      simp only [hf]
      split_ifs <;> norm_num) (by
      intro s hs
      exact (integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).congr
        (OMA.mo427093_ae_aux s).symm) (by
      intro lam hlam
      have : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          OMA.S_mo_427093.laplace f (τ * lam) / OMA.S_mo_427093.laplace f τ = lam ^ (-(1 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        rw [hL _ (mul_pos hτ hlam), hL _ hτ, Real.rpow_neg_one]
        have : τ ≠ 0 := ne_of_gt hτ
        field_simp
      exact tendsto_const_nhds.congr' (EventuallyEq.symm this))
  have hb := key.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.eventually_atTop] at hb
  obtain ⟨N, hN⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_ge (max N 1)
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hfn : f n = 0 := by simp [hf]
  simp only [Pi.sub_apply, one_div] at h1
  rw [hL _ (by positivity), hfn] at h1
  simp at h1
  subst h1
  norm_num at hn1
