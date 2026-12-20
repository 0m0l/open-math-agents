import OMAStatements.S_mo_54478
import Mathlib

/- Uses the geometric convergence lemmas of Mathlib in the epsilon argument.
   Refines https://github.com/lefttosolve2/open-math-agents/blob/9b6b5ecac9dccc8ad16f7650b39ee656e42e9672/proofs/mo-54478.lean -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_54478.main := by
  intro r hr O
  let ρ : ℝ≥0∞ := 2⁻¹
  have hhalf : ENNReal.ofReal (1 / 2) = ρ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp [ρ]
  have hscale (n : ℕ) : ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) = 2 * ρ ^ n := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf]
    norm_num
  have hsum : (∑' k : ℕ+, ρ ^ (k : ℕ)) = 1 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k => ρ ^ k)]
    simp only [ρ, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hvol (n : ℕ+) : volume (O n) ≤ 2 * ρ ^ (n : ℕ) := by
    refine (measure_iUnion_le _).trans ?_
    calc
      _ = ∑' k : ℕ+, (2 * ρ ^ (n : ℕ)) * ρ ^ (k : ℕ) := by
        apply tsum_congr
        intro k
        rw [Real.volume_Ioo, mul_assoc, ← pow_add, add_comm (n : ℕ) (k : ℕ), ← hscale]
        congr 1
        ring
      _ ≤ _ := by rw [ENNReal.tsum_mul_left, hsum, mul_one]
  have hopen (n : ℕ+) : IsOpen (O n) := isOpen_iUnion fun _ => isOpen_Ioo
  refine ⟨fun n => ⟨hopen n, (hscale _).symm ▸ hvol n⟩, IsGδ.iInter_of_isOpen hopen, ?_, ?_⟩
  · apply bot_unique
    refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show ρ < 1 by simp [ρ])) ?_
    intro n
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have h := (measure_mono (iInter_subset O N)).trans (hvol N)
    change volume (⋂ n, O n) ≤ 2 * ρ ^ (n + 1) at h
    simpa only [ρ, pow_succ', ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] using h
  · intro x
    obtain ⟨k, rfl⟩ := hr x
    refine mem_iInter.mpr fun n => mem_iUnion.mpr ⟨k, ?_⟩
    exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩
