import OMAReductions.R_oeis_a069748_R1_H1_R1
import Mathlib

/-!
Closes the finite band of palindromic bases ending in 7 from 10 through 999.
Credits @AaronChapman for the finite-band reduction, @Dugongue for the statement,
and @i-kacba and @perturbedmuffin for the parent reduction and its source audit.
The unbounded palindrome classification remains open.
-/

namespace PalindromeSevenSmall
open OMA.S_oeis_a069748

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private def checked : ∀ k : Fin 1000, 10 ≤ k.val → k.val % 10 = 7 →
    IsPalindrome10 k.val → ¬ IsPalindrome10 (k.val ^ 3) := by
  unfold IsPalindrome10
  decide +kernel

end PalindromeSevenSmall

open PalindromeSevenSmall in
theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1.H1 := by
  intro k d hk hkhi hend _hlen _hcube hpal
  exact checked ⟨k, hkhi⟩ hk hend hpal
