import OMAStatements.S_mo_473419
import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Basic

open OMA.S_mo_473419

namespace OMA.P_mo_473419

theorem parity (m : ℤ) : m % 2 = 0 ∨ m % 2 = 1 := by
  omega

theorem sign_prod (m n : ℤ) :
    koszulSign (m * n) = if m % 2 = 0 ∨ n % 2 = 0 then 1 else -1 := by
  unfold koszulSign
  rw [Int.mul_emod]
  rcases parity m with hm | hm <;> rcases parity n with hn | hn <;> simp [hm, hn]

end OMA.P_mo_473419

open OMA.P_mo_473419

theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a b
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      simp [gradedComm, sign_prod, hm, hn] <;> abel
  · intro m n p a b c
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      rcases parity p with hp | hp <;>
      simp [gradedComm, sign_prod, Int.add_emod, hm, hn, hp] <;> noncomm_ring
  · intro m n a b ha hb
    simp only [gradedComm, sign_prod]
    rcases parity m with hm | hm <;> rcases parity n with hn | hn <;>
      simp [koszulSign, Int.add_emod, hm, hn, hL m a b ha, hL n b a hb] <;>
      (first | noncomm_ring <;> done | abel)
  · intro ξ
    have hcomm : gradedComm 1 1 ξ ξ = (2 : A) * (ξ * ξ) := by
      rw [two_mul]
      simp [gradedComm, koszulSign]
    refine ⟨hcomm, ?_⟩
    have hsmul : (2 : k) • (ξ * ξ) = (2 : A) * (ξ * ξ) := by
      rw [Algebra.smul_def, show (2 : k) = 1 + 1 by norm_num, map_add, map_one]
      norm_num
    rw [hcomm, ← hsmul, smul_smul, inv_mul_cancel₀ h2, one_smul]
