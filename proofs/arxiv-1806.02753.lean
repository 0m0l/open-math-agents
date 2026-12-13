import OMAStatements.S_arxiv_1806_02753
import Mathlib

open OMA.S_arxiv_1806_02753
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  have hcard : ∀ n, (shiftedPairs a gap n ∩ shiftedPairs b gap n).card =
      (Finset.Ioc a (a + n) ∩ Finset.Ioc b (b + n)).card := by
    intro n; simp only [shiftedPairs]; rw [← Finset.map_inter, Finset.card_map]
  set D := max a b - min a b with hD
  have key : ∀ n ≥ D + 1, ((shiftedPairs a gap n ∩ shiftedPairs b gap n).card : ℝ) / n =
      1 - (D : ℝ) / n := by
    intro n hn
    rw [hcard n, Finset.Ioc_inter_Ioc, Nat.card_Ioc]
    have : min (a + n) (b + n) - max a b = n - D := by omega
    have hn0 : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                                 exact_mod_cast this.ne'
    rw [show (a + n) ⊓ (b + n) - a ⊔ b = n - D from this, Nat.cast_sub (by omega)]
    field_simp
  have h2 : Tendsto (fun n : ℕ => 1 - (D : ℝ) / n) atTop (𝓝 1) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  apply h2.congr'
  filter_upwards [eventually_ge_atTop (D + 1)] with n hn
  exact (key n hn).symm
