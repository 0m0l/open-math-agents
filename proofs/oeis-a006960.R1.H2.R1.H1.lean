import OMAReductions.R_oeis_a006960_R1_H2_R1

-- Credit: @TheBeems
-- Decimal reverse-and-add from 196, at odd steps 81 through 119.

namespace OMA.A006960Odd81To119

open OMA.S_oeis_a006960

set_option maxRecDepth 10000 in
private theorem value_at_eighty :
    revAdd^[80] 196 = 71233793175007298122189281057030833206 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem odd_offsets (j : Fin 20) :
    ¬ IsPalindrome (revAdd^[2 * j.val + 1] 71233793175007298122189281057030833206) := by
  unfold IsPalindrome
  revert j
  decide +kernel

theorem odd_interval (k : ℕ) (hlo : 80 ≤ k) (hhi : k ≤ 120) (ho : k % 2 = 1) :
    ¬ IsPalindrome (revAdd^[k] 196) := by
  let j : Fin 20 := ⟨(k - 81) / 2, by omega⟩
  have hk : k = (2 * j.val + 1) + 80 := by
    change k = (2 * ((k - 81) / 2) + 1) + 80
    omega
  rw [hk, Function.iterate_add_apply, value_at_eighty]
  exact odd_offsets j

end OMA.A006960Odd81To119

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1.H1 :=
  OMA.A006960Odd81To119.odd_interval
