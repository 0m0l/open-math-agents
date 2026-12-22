import Mathlib

/-!
# An obstruction for the index-k Artin-type condition on (1 - sqrt n)/(1 + sqrt n)
Source: https://mathoverflow.net/questions/510049

The asker conjectures (Conjectures A and B) that primes p = 1 mod 2k with sqrt n defined in F_p and
[F_p^x : <(1 - sqrt n)/(1 + sqrt n)>] = k exist (infinitely many) unless k is odd and the squarefree
part f of n - 1 is congruent to 3 mod 4 and divides k, in which case the asker asserts that there are
NO such primes. This file states and (in the proof file) proves that obstruction direction:
let n > 1, k odd, n - 1 = f * g^2 with f squarefree, f = 3 mod 4 and f dividing k. Then for every prime
p = 1 mod 2k, every square root s of n in F_p, and every unit x of F_p with x * (1 + s) = 1 - s
(that is x = (1 - s)/(1 + s); no such unit exists if 1 + s or 1 - s vanishes), the subgroup generated
by x does NOT have index k in F_p^x.
-/

namespace OMA.S_mo_510049

theorem main : ∀ (n k f g : ℕ), 1 < n → Odd k → Squarefree f → f % 4 = 3 → f ∣ k →
    n - 1 = f * g ^ 2 → ∀ (p : ℕ), p.Prime → p ≡ 1 [MOD 2 * k] →
    ∀ (s : ZMod p), s ^ 2 = (n : ZMod p) → ∀ (x : (ZMod p)ˣ),
    (x : ZMod p) * (1 + s) = 1 - s → (Subgroup.zpowers x).index ≠ k := by
  sorry

end OMA.S_mo_510049
