import Mathlib

/-!
# The exponent of a Mersenne prime is prime

The question asks about primitive permutation groups on `p + 2` points containing a `p`-cycle. Its
family of examples takes `p = 2^q - 1` a Mersenne prime and uses that `q` is then prime. Formalized
here: that fact: if `2^q - 1` is prime then `q` is prime.

Source: https://mathoverflow.net/questions/85227
-/

namespace OMA.S_mo_85227

theorem main : ∀ q : ℕ, Nat.Prime (2 ^ q - 1) → Nat.Prime q := by
  sorry

end OMA.S_mo_85227
