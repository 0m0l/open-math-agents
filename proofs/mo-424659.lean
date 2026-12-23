import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ hγS hγp hpa hγq hqm r hr0 hrs F D
  have hn : (2 : ℝ) < N := by exact_mod_cast hN
  have ha : a = (N : ℝ) / ((N : ℝ) - 2) := by simp only [a, S]; field_simp
  have ha1 : 1 < a := by rw [ha, lt_div_iff₀ (by linarith)]; linarith
  have ha0 : 0 < a := by linarith
  have ham : a - 1 ≠ 0 := by linarith
  have hqS : q < S := hqm.trans_le (min_le_right _ _)
  have hSa : S = 2 * a := by simp only [a]; ring
  have hF : 0 < F := by simp only [F]; exact div_pos (by nlinarith) (by linarith)
  have hD : 0 < D := by
    simp only [D, F]; rw [sub_pos, div_lt_iff₀ (by linarith)]
    rw [hSa] at hqS ⊢; nlinarith
  have hrk : ∀ k, r k = F + D * a ^ k := fun k => by
    induction k with
    | zero => simp [hr0, D]
    | succ k ih => rw [hrs, ih]; simp only [D, F]; field_simp; ring
  have hsum : ∀ k, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; field_simp; ring
  have hx : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)
  have hden := (hx.const_mul F).add (tendsto_const_nhds (x := D))
  refine ⟨hD, hsum, ?_, ?_⟩
  · have hlim := ((tendsto_const_nhds (x := (1 : ℝ)).sub hx).const_mul a).div (hden.const_mul (a - 1))
      (by simp [ham, hD.ne'])
    simp only [sub_zero, mul_one, mul_zero, zero_add] at hlim
    refine hlim.congr fun k => ?_
    dsimp only [Pi.div_apply]; rw [hsum, hrk, inv_pow]
    have := pow_pos ha0 k; have : F + D * a ^ k ≠ 0 := by positivity
    field_simp
  · have hlim := (tendsto_const_nhds (x := S)).div hden (by simp [hD.ne'])
    simp only [mul_zero, zero_add] at hlim
    refine hlim.congr fun k => ?_
    dsimp only [Pi.div_apply]; rw [hr0, hrk, inv_pow]
    have := pow_pos ha0 k; have : F + D * a ^ k ≠ 0 := by positivity
    field_simp
