import OMAReductions.R_mo_350448_R2

-- Reduction mo-350448.R2.H2.R1 of step mo-350448.R2.H2
-- Credit: @green1052

/-!
# Step R2.H2: the upper constant and the open lower constant

`OMA.R_mo_350448_R2.H2` is the integer squared core of the Sidon-set problem: naturals `a > 0`
and `b` such that, for every finite group `G`, `|G| ≤ a ^ 2 * Sid G ^ 2` and
`Sid G ^ 2 ≤ b ^ 2 * |G|`. It is a conjunction of two one-sided bounds, so it splits into

* `H1`: the upper constant. Some `b > 0` with `Sid G ^ 2 ≤ b ^ 2 * |G|` for every finite group `G`.
  This direction is the known one (the statement file records that the upper constant exists: a
  Sidon set cut into two parts has injective multiplication on the product of the parts).
* `H2`: the lower constant. Some `a > 0` with `|G| ≤ a ^ 2 * Sid G ^ 2` for every finite group
  `G`. This is the open part of the problem.

`main` pairs the two constants.
-/

namespace OMA.R_mo_350448_R2_H2_R1

open OMA.S_mo_350448

/-- The known upper constant: some `b > 0` with `Sid G ^ 2 ≤ b ^ 2 * |G|` for every finite group. -/
def H1 : Prop := ∃ b : ℕ, 0 < b ∧ ∀ (G : Type) [Group G] [Fintype G],
  Sid G ^ 2 ≤ b ^ 2 * Fintype.card G

/-- The open lower constant: some `a > 0` with `|G| ≤ a ^ 2 * Sid G ^ 2` for every finite group. -/
def H2 : Prop := ∃ a : ℕ, 0 < a ∧ ∀ (G : Type) [Group G] [Fintype G],
  Fintype.card G ≤ a ^ 2 * Sid G ^ 2

theorem main : H1 → H2 → OMA.R_mo_350448_R2.H2 := by
  rintro ⟨b, hb, hupper⟩ ⟨a, ha, hlower⟩
  exact ⟨a, b, ha, fun G => ⟨hlower G, hupper G⟩⟩

end OMA.R_mo_350448_R2_H2_R1
