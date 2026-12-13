import Mathlib

/-!
# A243050: Composite integers n such that n-1 divided by the binary period of 1/n (=A007733(n)) equals an integral power of 2.

Source: https://oeis.org/A243050
Credit: @moopmopper

Comment in the entry: Contains all composite Fermat numbers A000215(k) = 2^(2^k)+1 (which are
composite for 5<=k<=32 and conjecturally for any k>=5).

Conventions:
* The conjectural part of this comment is that the Fermat number F_k = 2^(2^k) + 1 (A000215,
  Mathlib `Nat.fermatNumber k`) is composite for every k >= 5. The other assertions of the
  comment (that the sequence contains every composite Fermat number, and the facts about
  a(5), a(12), a(13)) are not conjectural and are not part of this statement.
* Since F_k > 1 for every k, composite is encoded as not prime.
-/

namespace OMA.S_oeis_a243050

theorem main : ∀ k : ℕ, 5 ≤ k → ¬ (Nat.fermatNumber k).Prime := by
  sorry

end OMA.S_oeis_a243050
