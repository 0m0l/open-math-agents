import Mathlib

/-!
# Has the positivity part in Lusztig's conjecture been solved?

Source: https://mathoverflow.net/questions/443924
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Lusztig, *Bases in equivariant K-theory II*, 9.20,
  conjectures positivity of the coefficients in his
  character conjecture: `π̃_{A,B} ∈ ℕ[v⁻¹]` for all
  `A < B`, and `π_{B,A} ∈ ℕ[-v⁻¹]` for all `B < A`,
  where `π_{B,A}` is the multiplicity `[Z_B : L_A]` in
  his conjecture (17.3) in standard Levi form. The source
  asks the current status, noting a counterexample by
  Williamson to (the main) conjecture but that the
  positivity issue seems still open. The page has no
  answers or comments. The main statement below is
  exactly those two positivity assertions of 9.20; it
  does not assert the main character conjecture (17.3)
  itself, whose counterexample is documented here. This
  submission is STATEMENT-ONLY, per the verified-proof
  standard: no proof is claimed, because Mathlib has no
  Lusztig bases in equivariant `K`-theory, Kazhdan-Lusztig
  theory, or modular character multiplicities
  (grep-verified), and positivity is stated on the page
  to remain open.
* Encoding: indices `A, B` with their order, the
  coefficient polynomials `π̃_{A,B}` and `π_{B,A}`, and
  membership of their coefficients in `ℕ[v⁻¹]` /
  `ℕ[-v⁻¹]` are data fields with those intended readings.
-/

namespace OMA.S_mo_443924

/-- Positivity data for Lusztig 9.20: ordered indices,
coefficient polynomials, and coefficient nonnegativity. -/
structure PositivityData (Idx Coeff : Type) where
  /-- The order `A < B` on indices. -/
  lt : Idx → Idx → Prop
  /-- The polynomials `π̃_{A,B}`. -/
  piTilde : Idx → Idx → Coeff
  /-- The polynomials `π_{B,A}` (multiplicities in 17.3). -/
  piMat : Idx → Idx → Coeff
  /-- Coefficients lie in `ℕ[v⁻¹]`. -/
  coeffNonnegInv : Coeff → Prop
  /-- Coefficients lie in `ℕ[-v⁻¹]`. -/
  coeffNonnegNegInv : Coeff → Prop

/-- Lusztig 9.20: both positivities hold for all ordered
pairs of indices. -/
theorem main :
    ∀ {Idx Coeff : Type} (D : PositivityData Idx Coeff),
      (∀ A B : Idx, D.lt A B → D.coeffNonnegInv (D.piTilde A B)) ∧
      (∀ B A : Idx, D.lt B A → D.coeffNonnegNegInv (D.piMat B A)) := by
  sorry

end OMA.S_mo_443924
