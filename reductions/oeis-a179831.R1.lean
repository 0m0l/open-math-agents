import OMAStatements.S_oeis_a179831

/-!
# Reduction of OEIS A179831

The target describes a sequence that is `false` on a finite initial segment and `true` afterwards, in three parts:

1. `entry 164 = false` — a **specific value** at the last exceptional index.
2. `((Finset.range 164).filter (fun i => entry (i + 1) = false)).card = 119` — a **count** of the false entries in the
   prefix `1..164`.
3. `∀ n, 164 < n → entry n = true` — the **universal tail** claim.

These are independent: the value at `164` says nothing about how many false entries precede it, and neither finite-prefix
claim says anything about the infinite tail. In particular (3) alone does not pin down behaviour at `n ≤ 164`, while
(1)–(2) alone say nothing beyond it. So the conjunction splits into a point value, a finite counting computation, and a
universal statement — three separately checkable obligations; `main` regroups them.
-/

namespace OMA.R_oeis_a179831_R1

open OMA.S_oeis_a179831

/-- The value at index `164` is `false`. -/
def H1 : Prop := entry 164 = false

/-- Exactly `119` of the indices `1..164` are `false`. -/
def H2 : Prop := ((Finset.range 164).filter fun i => entry (i + 1) = false).card = 119

/-- Every index beyond `164` is `true`. -/
def H3 : Prop := ∀ n : ℕ, 164 < n → entry n = true

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a179831.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a179831_R1
