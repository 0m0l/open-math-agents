import OMAReductions.R_oeis_a253647_R1
import Mathlib

/-!
# oeis-a253647.R1.H1: fourth powers of multiples of five modulo `10^4`

`n^4 % 10000` depends only on `n % 10000`; the kernel checks the `2000` residues divisible by five.
-/

namespace OMA.A253647H1

set_option maxRecDepth 100000 in
lemma res : ∀ r, r < 10000 → r % 5 = 0 → r ^ 4 % 10000 = 0 ∨ r ^ 4 % 10000 = 625 := by
  decide +kernel

end OMA.A253647H1

open OMA.A253647H1 in
theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  intro n hn
  rw [Nat.pow_mod]
  exact res (n % 10000) (Nat.mod_lt _ (by norm_num)) (by omega)
