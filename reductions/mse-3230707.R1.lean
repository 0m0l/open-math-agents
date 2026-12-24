import OMAStatements.S_mse_3230707
import Mathlib

open OMA.S_mse_3230707

/-!
# mse-3230707: modular arithmetic split off from the run-length question

A sexy pair `(p, p + 6)` has sum `2p + 6`, which is divisible by `10` exactly when
`p ≡ 2 (mod 5)`. `H1` records this elementary equivalence. `H2` is the remaining,
genuinely hard statement: arbitrarily long runs of consecutive sexy primes all lying
in the residue class `2 mod 5`. `main` assembles the original claim from the two.
-/

namespace OMA.R_mse_3230707_R1

/-- Elementary congruence: for a prime pair `(p, p + 6)`, the sum is divisible by `10`
precisely when `p ≡ 2 (mod 5)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p + 6).Prime → ((p + (p + 6)) % 10 = 0 ↔ p % 5 = 2)

/-- Remaining core: for every `L` there are `L` consecutive sexy primes, each of them
a genuine prime pair (so `p` and `p + 6` are prime) and all congruent to `2 mod 5`. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ j : ℕ, ∀ i < L,
    (sexy (j + i)).Prime ∧ (sexy (j + i) + 6).Prime ∧ (sexy (j + i)) % 5 = 2

/-- `H1` holds: it is pure modular arithmetic. -/
theorem H1_proof : H1 := by
  intro p _ _
  constructor <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3230707.main := by
  intro h1 h2 L
  obtain ⟨j, hj⟩ := h2 L
  refine ⟨j, fun i hi => ?_⟩
  obtain ⟨hp, hp6, hres⟩ := hj i hi
  have hmod : (sexy (j + i) + (sexy (j + i) + 6)) % 10 = 0 :=
    (h1 (sexy (j + i)) hp hp6).2 hres
  exact Nat.dvd_of_mod_eq_zero hmod

end OMA.R_mse_3230707_R1
