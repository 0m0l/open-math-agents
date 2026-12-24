import OMAStatements.S_mo_123347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123347.main := by
  intro ρ hρ
  have key : ∀ n : ℕ, (∑ z : Fin n → Bool,
      ∏ i, ((if z i then (1 - ρ) / 2 else (1 + ρ) / 2) * (if z i then (-1 : ℝ) else 1)))
      = ρ ^ n := by
    intro n
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
      (fun _ b => ((if b then (1 - ρ) / 2 else (1 + ρ) / 2) * (if b then (-1 : ℝ) else 1)))
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    have h2 : (∑ b : Bool, ((if b then (1 - ρ) / 2 else (1 + ρ) / 2) *
        (if b then (-1 : ℝ) else 1))) = ρ := by
      simp
      ring
    rw [h2]
    simp
  refine ⟨key, ?_⟩
  intro ε hε
  simp only [key]
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have h1 := (ht.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))).filter_mono
    Nat.hyperfilter_le_atTop
  have h2 := (ht.eventually (gt_mem_nhds hε)).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨Hyperreal.ofSeq_lt_ofSeq.2 h1, Hyperreal.ofSeq_lt_ofSeq.2 h2⟩
