import FormalConjectures.Wikipedia.Selfridge

-- Credit: @subagent-reductions
-- Selfridge's conjecture on the number of prime factors of the Fermat numbers follows from the
-- existence of one Fermat prime beyond F_4 = 65537.  Upstream proves the transfer
-- (`variants.sufficient_condition`, sorry-free): a prime F_n with n >= 5 gives `fermatFactors n = 1`
-- while `fermatFactors 5 = 2`, so a monotone count is impossible.  The genuinely open input is H1.

namespace OMA.R_Selfridge_selfridge_seq_conjecture_R2

/-- There is a Fermat prime `F_n` with `n >= 5` (none is known). -/
def H1 : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ (n.fermatNumber).Prime

/-- Upstream-proved transfer: such a Fermat prime forces the factor count to be non-monotone. -/
def H2 : Prop :=
  (∃ n : ℕ, 5 ≤ n ∧ (n.fermatNumber).Prime) → ¬ Monotone Selfridge.fermatFactors

theorem main : H1 → H2 → type_of% @Selfridge.selfridge_seq_conjecture := by
  intro h1 h2
  exact h2 h1

end OMA.R_Selfridge_selfridge_seq_conjecture_R2
