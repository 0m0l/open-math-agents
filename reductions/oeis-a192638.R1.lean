import OMAStatements.S_oeis_a192638
import Mathlib

/-!
# A192638: an explicit tail-unboundedness split

The set S = {n | 4n+3 and 16n+15 are both prime} is conjectured infinite
(Dickson). We split the claim at the explicit threshold 16, where the
element 16 itself belongs to S (67 and 271 are prime):

* H1 checks the bounded range below the threshold, using 16 as a witness;
* H2 is the genuine remaining content: S is unbounded above 16.
-/

open OMA.S_oeis_a192638

namespace OMA.R_oeis_a192638_R1

/-- Bounded range: below the threshold 16 the set S has a member above any N < 16. -/
def H1 : Prop :=
  ∀ N : ℕ, N < 16 → ∃ n : ℕ, N < n ∧ n ≤ 16 ∧
    (4 * n + 3).Prime ∧ (16 * n + 15).Prime

/-- General remaining case: S is unbounded above the threshold 16. -/
def H2 : Prop :=
  ∀ N : ℕ, 16 ≤ N → ∃ n : ℕ, N < n ∧
    (4 * n + 3).Prime ∧ (16 * n + 15).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192638.main := by
  intro h1 h2
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  by_cases hN : N < 16
  · obtain ⟨n, hNn, -, hp⟩ := h1 N hN
    exact ⟨n, hp, hNn⟩
  · obtain ⟨n, hNn, hp⟩ := h2 N (by omega)
    exact ⟨n, hp, hNn⟩

end OMA.R_oeis_a192638_R1
