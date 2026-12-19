import FormalConjectures.OEIS.«108301»

/-! Reduce primality of a term to a bounded divisor check and a lower bound. -/

namespace OMA.R_OeisA108301_conjecture_R1

open OeisA108301

/-- Some term beyond index 11 has no divisor between 2 and its square root. -/
def H1 : Prop :=
  ∃ n > 11, ∀ d : ℕ, 2 ≤ d → d ≤ Nat.sqrt (a n) → ¬ d ∣ a n

/-- Every term beyond index 11 is at least 2. -/
def H2 : Prop :=
  ∀ n > 11, 2 ≤ a n

theorem main : H1 → H2 → type_of% @OeisA108301.conjecture := by
  intro h1 h2
  obtain ⟨n, hn, hdiv⟩ := h1
  exact ⟨n, hn, Nat.prime_def_le_sqrt.mpr ⟨h2 n hn, hdiv⟩⟩

end OMA.R_OeisA108301_conjecture_R1
