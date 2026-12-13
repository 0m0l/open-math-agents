import OMAStatements.S_mo_418348
import Mathlib

open Filter OMA.S_mo_418348
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_418348.main := by
  intro V E w p hw hp L
  let S := weightSum w p
  have smono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => (hw _ _ (hp i)).le
  have spos n : 0 ≤ S n := by simpa [S, weightSum] using smono n.zero_le
  refine ⟨fun h => by simpa [Function.comp_def, S] using h.comp (tendsto_pow_atTop (α := ℕ) two_ne_zero), fun h => ?_⟩
  have r := (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  have lo : Tendsto (fun k : ℕ => S (k^2) / ((k : ℝ) + 1)^2) atTop (𝓝 L) := by
    refine Tendsto.congr' ?_ (by simpa using h.mul r)
    filter_upwards [eventually_ge_atTop 1] with k hk
    field_simp
    rfl
  have hi : Tendsto (fun k : ℕ => S ((k+1)^2) / (k : ℝ)^2) atTop (𝓝 L) := by
    have hh := (h.comp (tendsto_add_atTop_nat 1)).div r (by norm_num)
    rw [one_pow, div_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [Function.comp_def]
    field_simp
    rfl
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun k => ⟨k^2, fun n hn => Nat.le_sqrt'.2 hn⟩
  refine (lo.comp hsqrt).squeeze' (hi.comp hsqrt) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div₀ (spos n) (smono (Nat.sqrt_le' n)) (by positivity) (by exact_mod_cast (Nat.lt_succ_sqrt' n).le)
  · filter_upwards [hsqrt.eventually_ge_atTop 1] with n hn
    exact div_le_div₀ (spos _) (smono (Nat.lt_succ_sqrt' n).le) (by positivity) (by exact_mod_cast Nat.sqrt_le' n)
