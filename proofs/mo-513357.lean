import OMAStatements.S_mo_513357
import Mathlib

/-!
mo-513357: `p = 16843` (a Wolstenholme prime) and `i = 8421 = (p - 1) / 2`, as in the earlier proof.
The kernel evaluates `1 + 1/4 + ... + 1/8421^2` directly and checks that `16843^2` divides its
numerator; the summation is 8421 levels deep, hence the raised recursion limit.
-/

set_option maxRecDepth 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_513357.main :=
  ⟨16843, 8421, by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel⟩
