import OMAStatements.S_oeis_a258020

-- Credit: @zebramaster
-- Source: https://oeis.org/A258020
namespace OMA.R_oeis_a258020_R1
open Real

private theorem phase (x : ℝ) (h : 0 < tan x) :
    ∃ k : ℤ, arctan (tan x) = x - k*π := by
  let k : ℤ := ⌊(x + π/2)/π⌋
  have a := (le_div_iff₀ pi_pos).mp (Int.floor_le ((x + π/2)/π))
  have b := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one ((x + π/2)/π))
  refine ⟨k, ?_⟩
  have l : -(π/2) ≤ x - k*π := by unfold k; linarith
  have u : x - k*π < π/2 := by unfold k; linarith
  have ne : -(π/2) ≠ x - k*π := by
    intro he
    rw [← tan_sub_int_mul_pi x k, ← he, tan_neg, tan_pi_div_two] at h
    linarith
  exact (congrArg arctan (tan_sub_int_mul_pi x k)).symm.trans (arctan_tan (lt_of_le_of_ne l ne) u)

-- One-sided approximation of pi by even numerators over odd denominators.
def H1 : Prop := ∀ m k : ℤ, 2 ≤ m →
  (2*(k:ℝ)+1)*π - 2*m ∉ Set.Ioc (2*arctan ((m:ℝ)+1)⁻¹) (2*arctan (m:ℝ)⁻¹)

def H2 : Prop := ∀ m k : ℤ, 2 ≤ m →
  (2*(k:ℝ)+1)*π - 2*m ∉ Set.Ico (2*arctan (m:ℝ)⁻¹) (2*arctan ((m:ℝ)-1)⁻¹)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258020.main := by
  intro hp hn n h
  obtain ⟨a,b⟩ := Int.floor_eq_iff.mp h
  by_cases pos : 2 ≤ n
  · have t : (1:ℝ) < n := by exact_mod_cast (show (1:ℤ) < n by omega)
    obtain ⟨k,e⟩ := phase n (by linarith)
    apply False.elim
    apply hp n k pos
    rw [arctan_inv_of_pos (by linarith : 0 < (n:ℝ)+1), arctan_inv_of_pos (by linarith : 0 < (n:ℝ))]
    constructor <;> linarith [arctan_le_arctan_iff.mpr a, arctan_lt_arctan_iff.mpr b]
  by_cases neg : n ≤ -2
  · let m := -n
    have hm : 2 ≤ m := by unfold m; omega
    have t : (1:ℝ) < m := by exact_mod_cast (show (1:ℤ) < m by omega)
    have v : (m:ℝ)-1 < tan m ∧ tan m ≤ m := by
      unfold m
      rw [Int.cast_neg, tan_neg]
      constructor <;> linarith
    obtain ⟨k,e⟩ := phase m (by linarith [v.1])
    apply False.elim
    apply hn m k hm
    rw [arctan_inv_of_pos (by linarith : 0 < (m:ℝ)), arctan_inv_of_pos (by linarith : 0 < (m:ℝ)-1)]
    constructor <;> linarith [arctan_lt_arctan_iff.mpr v.1, arctan_le_arctan_iff.mpr v.2]
  by_cases z : n = -1
  · subst n
    norm_num [tan_neg] at a
    have q := arctan_le_arctan_iff.mpr (show tan 1 ≤ 1 by linarith)
    rw [arctan_tan (by linarith [pi_pos]) (by linarith [pi_gt_three]), arctan_one] at q
    linarith [pi_lt_four]
  omega

end OMA.R_oeis_a258020_R1
