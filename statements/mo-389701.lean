import Mathlib

/-!
# Both a random graph and its complement are connected, with high probability
Source: https://mathoverflow.net/questions/389701
The asker wants to know what is known about the probability that, for the uniform random graph
`G(n,1/2)` on `n` labelled vertices, both `G` and its complement are connected.
The claim: this probability tends to `1` as `n → ∞`.  Here the probability is the number of simple
graphs `G` on `Fin n` with `G` and `Gᶜ` both connected, divided by the total number `2^(n choose 2)`
of simple graphs on `Fin n`.
-/

namespace OMA.S_mo_389701

theorem main :
    Filter.Tendsto
      (fun n : ℕ =>
        (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} : ℝ) /
          (2 : ℝ) ^ (n.choose 2))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_389701
