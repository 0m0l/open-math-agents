import OMAStatements.S_mo_123347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123347.main := by
  intro ρ hρ
  have key : ∀ n : ℕ, (∑ z : Fin n → Bool,
      ∏ i, ((if z i then (1 - ρ) / 2 else (1 + ρ) / 2) * (if z i then (-1 : ℝ) else 1))) = ρ ^ n := by
    intro n
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      (if b then (1 - ρ) / 2 else (1 + ρ) / 2) * (if b then (-1 : ℝ) else 1))]
    have : (∑ b : Bool, (if b then (1 - ρ) / 2 else (1 + ρ) / 2) * (if b then (-1 : ℝ) else 1)) = ρ := by
      rw [Fintype.sum_bool]; simp; ring
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨key, fun ε hε => ?_⟩
  simp only [key]
  have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have h : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), -ε < ρ ^ n ∧ ρ ^ n < ε := by
    apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    exact ht.eventually (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  constructor
  · exact Filter.Germ.coe_lt.2 (h.mono fun n hn => hn.1)
  · exact Filter.Germ.coe_lt.2 (h.mono fun n hn => hn.2)
