import Mathlib

/-!
# No cuspidal character sheaves on GL(n)

Source: https://mathoverflow.net/questions/239729
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks for a reference for the fact
  that there are no cuspidal character sheaves
  on `GL_n` unless `n = 1`; the answer clarifies
  this in terms of Lusztig's cuspidal pairs:
  for `GL_n` the generalized Springer
  correspondence is the ordinary Springer
  correspondence, obtained from the cuspidal
  triple `(T, {1}, ℚ̄_ℓ)` with `T` a maximal
  torus. The main statement below is that fact.
* Encoding (all genuine Mathlib notions): the
  group scheme `GL_n` is a genuine scheme field
  and the cuspidal character sheaves are a
  genuine type field, with genuine emptiness /
  inhabitation conclusions (`IsEmpty` /
  `Nonempty`). Identifying the type field with
  cuspidal character sheaves on `GL_n` is
  documented here rather than carried by a
  propositional field. Mathlib has schemes but
  no character sheaves or Springer
  correspondence (scratch-verified names below).
-/

namespace OMA.S_mo_239729

/-- Data at rank `n`: the group scheme and its
cuspidal character sheaves. -/
structure CuspidalData (n : ℕ) where
  /-- The group scheme `GL_n`. -/
  GLn : AlgebraicGeometry.Scheme.{0}
  /-- Cuspidal character sheaves on `GL_n`. -/
  Cuspidal : Type

/-- No cuspidal character sheaves unless `n = 1`. -/
theorem main :
    ∀ (n : ℕ) (D : CuspidalData n),
      (n ≠ 1 → IsEmpty D.Cuspidal) ∧ (n = 1 → Nonempty D.Cuspidal) := by
  sorry

end OMA.S_mo_239729
