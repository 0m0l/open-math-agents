import OMAReductions.R_oeis_a087707_R1_H2_R2_H4_R1

-- Step oeis-a087707.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R2.H4.R1
-- Credit: @Stewasev (adapted from the sibling proof of oeis-a087707.R1.H2.R2.H2.R1.H1 by @MatEE404)
-- Proof: f^[m] commutes with translation by multiples of 3^m (it turns 3^m q into 5^m q). For each of
-- the 152 residues r modulo 19683 the kernel finds m at most 9 with f^[m] r an integer above r;
-- writing n = r + 3^m (3^(9-m) q) transfers this to n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a087707.R1.H1.R2.H1.lean (via LTS Wiki)

namespace OMA.Proof_oeis_a087707_R1_H2_R2_H4_R1_H1
open OMA.S_oeis_a087707

theorem iterate_translate_pow (j : ℕ) (x : ℚ) (q : ℕ) :
    f^[j] (x + ((3^j*q : ℕ) : ℚ)) = f^[j] x + ((5^j*q : ℕ) : ℚ) := by
  induction j generalizing x q with
  | zero => simp
  | succ j ih =>
    have step : f (x + ((3^(j+1)*q : ℕ) : ℚ)) = f x + ((3^j*(5*q) : ℕ) : ℚ) := by
      unfold f
      rw [Int.ceil_add_natCast]
      push_cast
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
    push_cast
    ring

def classes : List ℕ := [557, 593, 632, 647, 719, 728, 1286, 1322, 1361, 1433, 1442, 1448, 2015, 2051, 2090, 2105, 2177, 2780, 2834, 2891, 2900, 2906, 2915, 3473, 3509, 3548, 3563, 3620, 3629, 3635, 4292, 4349, 4358, 4373, 4967, 5006, 5021, 5087, 5093, 5102, 5660, 5735, 5750, 5807, 5816, 5831, 6464, 6545, 6560, 7118, 7154, 7208, 7265, 7280, 7289, 7847, 7922, 7994, 8003, 8018, 8576, 8612, 8723, 8738, 9305, 9341, 9380, 9395, 9452, 9467, 9476, 10034, 10070, 10109, 10181, 10190, 10196, 10763, 10799, 10838, 10853, 10910, 10925, 10934, 11528, 11567, 11582, 11648, 11654, 11663, 12221, 12257, 12296, 12311, 12368, 12377, 12383, 12392, 13025, 13040, 13106, 13679, 13715, 13769, 13835, 13841, 13850, 14408, 14483, 14498, 14555, 14564, 15137, 15173, 15293, 15299, 15308, 15902, 15956, 16013, 16028, 16037, 16595, 16631, 16670, 16742, 16751, 16757, 16766, 17414, 17471, 17495, 18053, 18089, 18128, 18143, 18200, 18209, 18215, 18224, 18782, 18857, 18872, 18929, 18938, 18953, 19511, 19547, 19586, 19658, 19667, 19673]

def good (r m : ℕ) : Bool := decide ((f^[m] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[m] (r : ℚ))

theorem table : classes.all (fun r => (List.range 10).any (fun m => good r m)) = true := by
  decide +kernel

theorem settle (n : ℕ) (hm : n % 19683 ∈ classes) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have hr := (List.all_eq_true.mp table) (n % 19683) hm
  obtain ⟨m, hmr, hg⟩ := List.any_eq_true.mp hr
  have hm9 : m ≤ 9 := by
    have := List.mem_range.mp hmr
    omega
  have hgood := of_decide_eq_true hg
  set r := n % 19683 with hrdef
  set q := n / 19683 with hqdef
  set K := 3 ^ (9 - m) * q with hK
  have h19683 : 3 ^ m * K = 19683 * q := by
    rw [hK, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm9]
    norm_num
  have decomp : n = r + 3 ^ m * K := by
    rw [h19683, hrdef, hqdef]
    exact (Nat.mod_add_div n 19683).symm
  have shifted : f^[m] (n : ℚ) = f^[m] (r : ℚ) + ((5 ^ m * K : ℕ) : ℚ) := by
    calc
      _ = f^[m] ((r : ℚ) + ((3 ^ m * K : ℕ) : ℚ)) := congrArg (f^[m]) (by exact_mod_cast decomp)
      _ = _ := iterate_translate_pow m r K
  refine ⟨m, ?_, ?_⟩
  · rw [shifted, Rat.add_natCast_den]
    exact hgood.1
  · have hle : 3 ^ m * K ≤ 5 ^ m * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left (by norm_num) m)
    have hleQ : ((3 ^ m * K : ℕ) : ℚ) ≤ ((5 ^ m * K : ℕ) : ℚ) := by exact_mod_cast hle
    have hn : (n : ℚ) = (r : ℚ) + ((3 ^ m * K : ℕ) : ℚ) := by exact_mod_cast decomp
    rw [shifted, hn]
    linarith [hgood.2]

end OMA.Proof_oeis_a087707_R1_H2_R2_H4_R1_H1

set_option maxRecDepth 100000 in
open OMA.Proof_oeis_a087707_R1_H2_R2_H4_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H4_R1.H1 := by
  intro n _ _ member
  apply settle n
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]
  exact member
