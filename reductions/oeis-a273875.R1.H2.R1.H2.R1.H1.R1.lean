import OMAReductions.R_oeis_a273875_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

-- Reduction target: https://lefttosolve.com/p/oeis-a273875.R1.H2.R1.H2.R1.H1

/-!
For the even factor-two branch, the cube-zero construction covers sums of
two squares and several binary quadratic families. Multiplication by a
sixth power transports any direct witness. The small certificates from
the parent supply the base of this descent.
-/
namespace OMA.R_oeis_a273875_R1_H2_R1_H2_R1_H1_R1

private def Direct (m : ℕ) : Prop :=
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w^2+x^2+y^2+z^2 = (m : ℤ) ∧ x*y+2*y*z+4*z*x = 2*(t : ℤ)^3

-- The certificate below is from the parent reduction, PR #231784.
private abbrev Base := ℤ × ℤ × ℤ × ℕ
private abbrev Entry := ℤ × ℤ × ℤ × ℤ × ℕ

private def bases : Array Base :=
  #[
    ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 2, 0, 1⟩, ⟨3, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩,
    ⟨2, (-1), 3, 2⟩, ⟨1, (-4), (-1), 0⟩, ⟨1, 0, 4, 2⟩, ⟨2, (-3), 3, 0⟩, ⟨5, 0, 0, 0⟩,
    ⟨3, (-4), 3, 0⟩, ⟨1, (-6), (-1), 1⟩, ⟨1, (-4), (-5), 2⟩, ⟨1, 6, 3, 3⟩, ⟨7, 0, 0, 0⟩,
    ⟨2, 0, 2, 2⟩, ⟨1, (-8), (-2), 2⟩, ⟨8, (-3), 1, 1⟩, ⟨2, 8, 0, 2⟩, ⟨2, (-7), (-5), 2⟩,
    ⟨9, 0, 0, 0⟩, ⟨2, (-9), (-2), 1⟩, ⟨4, 0, 0, 0⟩, ⟨4, 9, (-1), 1⟩, ⟨7, 6, (-1), 1⟩,
    ⟨2, (-10), (-3), 2⟩, ⟨1, (-10), (-4), 3⟩, ⟨11, 0, 0, 0⟩, ⟨10, 5, (-1), 0⟩, ⟨5, (-4), 3, 2⟩,
    ⟨2, (-3), 11, 2⟩, ⟨6, 10, (-1), 2⟩, ⟨10, 7, (-1), 2⟩, ⟨3, 12, (-1), 0⟩, ⟨6, 0, 0, 0⟩,
    ⟨3, (-12), (-3), 0⟩, ⟨4, 12, 2, 4⟩, ⟨13, 0, 0, 0⟩, ⟨5, 12, (-1), 2⟩, ⟨7, (-2), 11, 5⟩,
    ⟨2, 13, 3, 4⟩, ⟨13, 2, 4, 5⟩, ⟨1, (-12), (-7), 4⟩, ⟨2, (-5), (-13), 2⟩, ⟨3, 14, (-1), 1⟩,
    ⟨14, (-2), 3, 4⟩, ⟨12, (-8), 3, 0⟩, ⟨15, 0, 0, 0⟩, ⟨8, (-9), 9, 3⟩, ⟨15, 4, 1, 4⟩,
    ⟨4, (-2), 2, 2⟩, ⟨2, (-8), (-4), 2⟩, ⟨15, (-2), 5, 5⟩, ⟨1, 16, 0, 2⟩, ⟨4, (-7), 14, 0⟩,
    ⟨2, 0, 16, 4⟩, ⟨4, 16, (-1), 2⟩, ⟨2, (-5), (-5), 0⟩, ⟨17, 0, 0, 0⟩, ⟨4, (-7), 15, 1⟩,
    ⟨4, (-16), (-5), 2⟩, ⟨17, 2, 3, 5⟩, ⟨1, (-14), (-11), 5⟩, ⟨2, (-2), 5, 2⟩, ⟨1, 8, 6, 4⟩,
    ⟨3, 18, 0, 3⟩, ⟨2, (-16), (-2), 2⟩, ⟨12, (-5), 3, 3⟩, ⟨8, 0, 0, 0⟩, ⟨2, (-5), (-6), 1⟩,
    ⟨3, 12, 11, 6⟩, ⟨19, 0, 0, 0⟩, ⟨1, 12, 15, 6⟩, ⟨19, (-2), 4, 5⟩, ⟨19, (-4), 3, 4⟩,
    ⟨10, 0, 0, 0⟩, ⟨2, (-3), 4, 1⟩, ⟨15, (-6), 3, 3⟩, ⟨4, 4, 0, 2⟩, ⟨1, (-20), (-1), 2⟩,
    ⟨2, 7, 19, 6⟩, ⟨14, 0, 0, 0⟩, ⟨21, 0, 0, 0⟩, ⟨6, (-5), 20, 5⟩, ⟨3, 4, 21, 6⟩,
    ⟨2, (-21), (-5), 4⟩, ⟨2, 6, 21, 6⟩, ⟨22, (-3), 1, 2⟩, ⟨5, (-20), (-5), 0⟩, ⟨19, 12, (-1), 4⟩
  ]

/-- For each input, the index of its shared triple and the fourth coordinate. -/
private def codes : Array (ℕ × ℤ) :=
  #[
    ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 3⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨4, 3⟩, ⟨2, 3⟩, ⟨5, 1⟩, ⟨0, 0⟩, ⟨1, 4⟩, ⟨6, 0⟩, ⟨6, 1⟩, ⟨0, 0⟩, ⟨7, 2⟩, ⟨6, 2⟩, ⟨8, 1⟩,
    ⟨0, 0⟩, ⟨9, 0⟩, ⟨1, 5⟩, ⟨6, 3⟩, ⟨0, 0⟩, ⟨4, 5⟩, ⟨2, 5⟩, ⟨8, 3⟩, ⟨0, 0⟩, ⟨7, 4⟩, ⟨3, 5⟩, ⟨10, 1⟩,
    ⟨0, 0⟩, ⟨1, 6⟩, ⟨11, 0⟩, ⟨11, 1⟩, ⟨0, 0⟩, ⟨2, 6⟩, ⟨11, 2⟩, ⟨12, 1⟩, ⟨0, 0⟩, ⟨3, 6⟩, ⟨13, 0⟩, ⟨11, 3⟩,
    ⟨0, 0⟩, ⟨14, 0⟩, ⟨1, 7⟩, ⟨12, 3⟩, ⟨0, 0⟩, ⟨4, 7⟩, ⟨2, 7⟩, ⟨13, 3⟩, ⟨0, 0⟩, ⟨15, 7⟩, ⟨3, 7⟩, ⟨10, 5⟩,
    ⟨0, 0⟩, ⟨9, 6⟩, ⟨13, 4⟩, ⟨11, 5⟩, ⟨0, 0⟩, ⟨1, 8⟩, ⟨7, 7⟩, ⟨6, 7⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨16, 1⟩, ⟨13, 5⟩,
    ⟨0, 0⟩, ⟨3, 8⟩, ⟨9, 7⟩, ⟨17, 1⟩, ⟨0, 0⟩, ⟨18, 3⟩, ⟨16, 3⟩, ⟨19, 1⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨1, 9⟩, ⟨17, 3⟩,
    ⟨0, 0⟩, ⟨4, 9⟩, ⟨2, 9⟩, ⟨11, 7⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨3, 9⟩, ⟨12, 7⟩, ⟨0, 0⟩, ⟨21, 2⟩, ⟨16, 5⟩, ⟨5, 9⟩,
    ⟨0, 0⟩, ⟨22, 9⟩, ⟨7, 9⟩, ⟨6, 9⟩, ⟨0, 0⟩, ⟨1, 10⟩, ⟨11, 8⟩, ⟨8, 9⟩, ⟨0, 0⟩, ⟨2, 10⟩, ⟨9, 9⟩, ⟨23, 3⟩,
    ⟨0, 0⟩, ⟨3, 10⟩, ⟨13, 8⟩, ⟨24, 5⟩, ⟨0, 0⟩, ⟨25, 0⟩, ⟨25, 1⟩, ⟨10, 9⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨26, 1⟩, ⟨11, 9⟩,
    ⟨0, 0⟩, ⟨27, 0⟩, ⟨1, 11⟩, ⟨12, 9⟩, ⟨0, 0⟩, ⟨4, 11⟩, ⟨2, 11⟩, ⟨28, 1⟩, ⟨0, 0⟩, ⟨15, 11⟩, ⟨3, 11⟩, ⟨29, 9⟩,
    ⟨0, 0⟩, ⟨26, 4⟩, ⟨30, 0⟩, ⟨30, 1⟩, ⟨0, 0⟩, ⟨22, 11⟩, ⟨7, 11⟩, ⟨6, 11⟩, ⟨0, 0⟩, ⟨31, 2⟩, ⟨26, 5⟩, ⟨8, 11⟩,
    ⟨0, 0⟩, ⟨1, 12⟩, ⟨9, 11⟩, ⟨23, 7⟩, ⟨0, 0⟩, ⟨2, 12⟩, ⟨32, 0⟩, ⟨32, 1⟩, ⟨0, 0⟩, ⟨3, 12⟩, ⟨33, 0⟩, ⟨33, 1⟩,
    ⟨0, 0⟩, ⟨34, 11⟩, ⟨5, 12⟩, ⟨11, 11⟩, ⟨0, 0⟩, ⟨7, 12⟩, ⟨6, 12⟩, ⟨35, 1⟩, ⟨0, 0⟩, ⟨36, 1⟩, ⟨8, 12⟩, ⟨13, 11⟩,
    ⟨0, 0⟩, ⟨37, 0⟩, ⟨1, 13⟩, ⟨38, 1⟩, ⟨0, 0⟩, ⟨4, 13⟩, ⟨2, 13⟩, ⟨39, 1⟩, ⟨0, 0⟩, ⟨15, 13⟩, ⟨3, 13⟩, ⟨33, 5⟩,
    ⟨0, 0⟩, ⟨20, 10⟩, ⟨40, 0⟩, ⟨5, 13⟩, ⟨0, 0⟩, ⟨22, 13⟩, ⟨7, 13⟩, ⟨6, 13⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨41, 1⟩, ⟨8, 13⟩,
    ⟨0, 0⟩, ⟨14, 12⟩, ⟨9, 13⟩, ⟨42, 1⟩, ⟨0, 0⟩, ⟨1, 14⟩, ⟨43, 0⟩, ⟨43, 1⟩, ⟨0, 0⟩, ⟨2, 14⟩, ⟨20, 11⟩, ⟨42, 3⟩,
    ⟨0, 0⟩, ⟨3, 14⟩, ⟨44, 0⟩, ⟨44, 1⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨5, 14⟩, ⟨12, 13⟩, ⟨0, 0⟩, ⟨7, 14⟩, ⟨6, 14⟩, ⟨44, 3⟩,
    ⟨0, 0⟩, ⟨46, 0⟩, ⟨14, 13⟩, ⟨42, 5⟩, ⟨0, 0⟩, ⟨9, 14⟩, ⟨44, 4⟩, ⟨43, 5⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨1, 15⟩, ⟨48, 1⟩,
    ⟨0, 0⟩, ⟨4, 15⟩, ⟨2, 15⟩, ⟨44, 5⟩, ⟨0, 0⟩, ⟨15, 15⟩, ⟨3, 15⟩, ⟨33, 9⟩, ⟨0, 0⟩, ⟨18, 13⟩, ⟨16, 13⟩, ⟨5, 15⟩,
    ⟨0, 0⟩, ⟨22, 15⟩, ⟨7, 15⟩, ⟨6, 15⟩, ⟨0, 0⟩, ⟨14, 14⟩, ⟨49, 2⟩, ⟨8, 15⟩, ⟨0, 0⟩, ⟨50, 15⟩, ⟨9, 15⟩, ⟨49, 3⟩,
    ⟨0, 0⟩, ⟨51, 13⟩, ⟨52, 0⟩, ⟨52, 1⟩, ⟨0, 0⟩, ⟨1, 16⟩, ⟨53, 1⟩, ⟨10, 15⟩, ⟨0, 0⟩, ⟨2, 16⟩, ⟨54, 1⟩, ⟨11, 15⟩,
    ⟨0, 0⟩, ⟨3, 16⟩, ⟨53, 3⟩, ⟨12, 15⟩, ⟨0, 0⟩, ⟨55, 3⟩, ⟨5, 16⟩, ⟨13, 15⟩, ⟨0, 0⟩, ⟨7, 16⟩, ⟨6, 16⟩, ⟨33, 11⟩,
    ⟨0, 0⟩, ⟨56, 2⟩, ⟨8, 16⟩, ⟨57, 15⟩, ⟨0, 0⟩, ⟨9, 16⟩, ⟨53, 5⟩, ⟨35, 11⟩, ⟨0, 0⟩, ⟨55, 5⟩, ⟨26, 13⟩, ⟨44, 9⟩,
    ⟨0, 0⟩, ⟨58, 0⟩, ⟨1, 17⟩, ⟨59, 1⟩, ⟨0, 0⟩, ⟨4, 17⟩, ⟨2, 17⟩, ⟨28, 13⟩, ⟨0, 0⟩, ⟨15, 17⟩, ⟨3, 17⟩, ⟨17, 15⟩,
    ⟨0, 0⟩, ⟨60, 2⟩, ⟨61, 0⟩, ⟨5, 17⟩, ⟨0, 0⟩, ⟨22, 17⟩, ⟨7, 17⟩, ⟨6, 17⟩, ⟨0, 0⟩, ⟨55, 7⟩, ⟨57, 16⟩, ⟨8, 17⟩,
    ⟨0, 0⟩, ⟨50, 17⟩, ⟨9, 17⟩, ⟨42, 11⟩, ⟨0, 0⟩, ⟨27, 14⟩, ⟨62, 0⟩, ⟨62, 1⟩, ⟨0, 0⟩, ⟨53, 8⟩, ⟨63, 17⟩, ⟨10, 17⟩,
    ⟨0, 0⟩, ⟨1, 18⟩, ⟨64, 15⟩, ⟨11, 17⟩, ⟨0, 0⟩, ⟨2, 18⟩, ⟨17, 16⟩, ⟨12, 17⟩, ⟨0, 0⟩, ⟨3, 18⟩, ⟨65, 1⟩, ⟨13, 17⟩,
    ⟨0, 0⟩, ⟨65, 2⟩, ⟨5, 18⟩, ⟨29, 17⟩, ⟨0, 0⟩, ⟨7, 18⟩, ⟨6, 18⟩, ⟨57, 17⟩, ⟨0, 0⟩, ⟨66, 9⟩, ⟨8, 18⟩, ⟨67, 13⟩,
    ⟨0, 0⟩, ⟨9, 18⟩, ⟨33, 14⟩, ⟨61, 7⟩, ⟨0, 0⟩, ⟨68, 17⟩, ⟨69, 17⟩, ⟨70, 9⟩, ⟨0, 0⟩, ⟨53, 10⟩, ⟨65, 5⟩, ⟨30, 15⟩,
    ⟨0, 0⟩, ⟨71, 0⟩, ⟨1, 19⟩, ⟨17, 17⟩, ⟨0, 0⟩, ⟨4, 19⟩, ⟨2, 19⟩, ⟨19, 17⟩, ⟨0, 0⟩, ⟨15, 19⟩, ⟨3, 19⟩, ⟨72, 1⟩,
    ⟨0, 0⟩, ⟨14, 18⟩, ⟨72, 2⟩, ⟨5, 19⟩, ⟨0, 0⟩, ⟨22, 19⟩, ⟨7, 19⟩, ⟨6, 19⟩, ⟨0, 0⟩, ⟨73, 0⟩, ⟨73, 1⟩, ⟨8, 19⟩,
    ⟨0, 0⟩, ⟨50, 19⟩, ⟨9, 19⟩, ⟨74, 1⟩, ⟨0, 0⟩, ⟨75, 17⟩, ⟨76, 19⟩, ⟨77, 11⟩, ⟨0, 0⟩, ⟨78, 19⟩, ⟨63, 19⟩, ⟨10, 19⟩,
    ⟨0, 0⟩, ⟨34, 19⟩, ⟨17, 18⟩, ⟨11, 19⟩, ⟨0, 0⟩, ⟨1, 20⟩, ⟨79, 0⟩, ⟨79, 1⟩, ⟨0, 0⟩, ⟨2, 20⟩, ⟨79, 2⟩, ⟨13, 19⟩,
    ⟨0, 0⟩, ⟨3, 20⟩, ⟨14, 19⟩, ⟨79, 3⟩, ⟨0, 0⟩, ⟨21, 18⟩, ⟨5, 20⟩, ⟨80, 1⟩, ⟨0, 0⟩, ⟨7, 20⟩, ⟨79, 4⟩, ⟨42, 15⟩,
    ⟨0, 0⟩, ⟨81, 15⟩, ⟨8, 20⟩, ⟨80, 3⟩, ⟨0, 0⟩, ⟨9, 20⟩, ⟨53, 13⟩, ⟨79, 5⟩, ⟨0, 0⟩, ⟨76, 20⟩, ⟨16, 19⟩, ⟨44, 15⟩,
    ⟨0, 0⟩, ⟨63, 20⟩, ⟨10, 20⟩, ⟨17, 19⟩, ⟨0, 0⟩, ⟨25, 18⟩, ⟨79, 6⟩, ⟨19, 19⟩, ⟨0, 0⟩, ⟨82, 0⟩, ⟨1, 21⟩, ⟨33, 17⟩,
    ⟨0, 0⟩, ⟨4, 21⟩, ⟨2, 21⟩, ⟨24, 19⟩, ⟨0, 0⟩, ⟨15, 21⟩, ⟨3, 21⟩, ⟨79, 7⟩, ⟨0, 0⟩, ⟨53, 14⟩, ⟨57, 20⟩, ⟨5, 21⟩,
    ⟨0, 0⟩, ⟨22, 21⟩, ⟨7, 21⟩, ⟨6, 21⟩, ⟨0, 0⟩, ⟨75, 19⟩, ⟨83, 1⟩, ⟨8, 21⟩, ⟨0, 0⟩, ⟨50, 21⟩, ⟨9, 21⟩, ⟨84, 1⟩,
    ⟨0, 0⟩, ⟨16, 20⟩, ⟨85, 0⟩, ⟨85, 1⟩, ⟨0, 0⟩, ⟨78, 21⟩, ⟨85, 2⟩, ⟨10, 21⟩, ⟨0, 0⟩, ⟨34, 21⟩, ⟨26, 19⟩, ⟨11, 21⟩,
    ⟨0, 0⟩, ⟨86, 0⟩, ⟨86, 1⟩, ⟨79, 9⟩, ⟨0, 0⟩, ⟨1, 22⟩, ⟨85, 4⟩, ⟨13, 21⟩, ⟨0, 0⟩, ⟨2, 22⟩, ⟨14, 21⟩, ⟨84, 5⟩,
    ⟨0, 0⟩, ⟨3, 22⟩, ⟨87, 0⟩, ⟨87, 1⟩, ⟨0, 0⟩, ⟨86, 4⟩, ⟨5, 22⟩, ⟨88, 7⟩, ⟨0, 0⟩, ⟨7, 22⟩, ⟨6, 22⟩, ⟨87, 3⟩,
    ⟨0, 0⟩, ⟨68, 21⟩, ⟨8, 22⟩, ⟨89, 1⟩, ⟨0, 0⟩, ⟨9, 22⟩, ⟨87, 4⟩, ⟨32, 19⟩, ⟨0, 0⟩
  ]

private def entry (m : ℕ) : Entry :=
  let (i,w) := codes[m]!
  let (x,y,z,t) := bases[i]!
  (w,x,y,z,t)

private def valid (m : ℕ) : Prop :=
  let e := entry m
  0 ≤ e.1 ∧ 0 < e.2.1 ∧ e.1^2+e.2.1^2+e.2.2.1^2+e.2.2.2.1^2 = (m : ℤ) ∧
    e.2.1*e.2.2.1+2*e.2.2.1*e.2.2.2.1+4*e.2.2.2.1*e.2.1 = 2*(e.2.2.2.2 : ℤ)^3

private instance (m : ℕ) : Decidable (valid m) := by
  unfold valid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem small_certificate : ∀ i : Fin 513, 0 < i.val → ¬ 4 ∣ i.val →
    i.val ≠ 3 → i.val ≠ 7 → i.val ≠ 11 → valid i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem small_direct {m : ℕ} (hm : 0 < m) (h4 : ¬ 4 ∣ m) (h512 : m ≤ 512)
    (h3 : m ≠ 3) (h7 : m ≠ 7) (h11 : m ≠ 11) : Direct m := by
  let e := entry m
  have h : valid m := small_certificate ⟨m, by omega⟩ hm h4 h3 h7 h11
  unfold valid at h
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,h⟩

private def EvenModel (m : ℕ) : Prop :=
  ∃ (w X z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*X^2
    let y := N/(X+z)-4*X
    0 ≤ w ∧ 0 < X ∧ (X+z) ∣ N ∧ w^2+(2*X)^2+y^2+z^2 = (m : ℤ)

private def OddModel (m : ℕ) : Prop :=
  ∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*z^2
    let y := 2*(N/(x+2*z)-2*z)
    0 ≤ w ∧ 0 < x ∧ Odd x ∧ (x+2*z) ∣ N ∧ w^2+x^2+y^2+z^2 = (m : ℤ)

private theorem direct_of_even_model {m : ℕ} (h : EvenModel m) : Direct m := by
  obtain ⟨w,X,z,t,hw,hX,hDiv,hNorm⟩ := h
  let y := ((t : ℤ)^3+4*X^2)/(X+z)-4*X
  have hMul := Int.mul_ediv_cancel' hDiv
  refine ⟨w, 2*X, y, z, t, hw, by omega, hNorm, ?_⟩
  dsimp only [y]
  linear_combination 2*hMul

private theorem direct_of_odd_model {m : ℕ} (h : OddModel m) : Direct m := by
  obtain ⟨w,x,z,t,hw,hx,_,hDiv,hNorm⟩ := h
  let y := 2*(((t : ℤ)^3+4*z^2)/(x+2*z)-2*z)
  have hMul := Int.mul_ediv_cancel' hDiv
  refine ⟨w, x, y, z, t, hw, hx, hNorm, ?_⟩
  dsimp only [y]
  linear_combination 2*hMul

private theorem models_of_direct {m : ℕ} (h : Direct m) : EvenModel m ∨ OddModel m := by
  obtain ⟨w,x,y,z,t,hw,hx,hNorm,hCube⟩ := h
  rcases Int.even_or_odd x with hEven | hOdd
  · obtain ⟨X,hX⟩ := hEven
    have hXX : x = 2*X := by omega
    have hXpos : 0 < X := by omega
    let N := (t : ℤ)^3+4*X^2
    let D := X+z
    have hFac : D*(y+4*X) = N := by
      dsimp [D,N]
      rw [hXX] at hCube
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination hCube
    have hD : D ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hFac
      have hN : 0 < N := by dsimp [N]; positivity
      exact hN.ne' hFac.symm
    have hDiv : D ∣ N := ⟨y+4*X,hFac.symm⟩
    have hMul := Int.mul_ediv_cancel' hDiv
    have hy : N/D-4*X = y := by
      have he := mul_left_cancel₀ hD (hMul.trans hFac.symm)
      omega
    refine Or.inl ⟨w,X,z,t,hw,hXpos,hDiv,?_⟩
    change w^2+(2*X)^2+(N/D-4*X)^2+z^2 = (m : ℤ)
    rw [hy,← hXX]
    exact hNorm
  · have hxy : (2 : ℤ) ∣ x*y := ⟨(t : ℤ)^3-y*z-2*z*x,by linear_combination hCube⟩
    have hxmod := Int.odd_iff.mp hOdd
    have hEvenY : Even y := Int.not_odd_iff_even.mp fun hy =>
      (Int.not_even_iff_odd.mpr (Int.odd_mul.mpr ⟨hOdd,hy⟩)) (even_iff_two_dvd.mpr hxy)
    obtain ⟨Y,hYY⟩ := hEvenY
    have hY : y=2*Y := by omega
    let N := (t : ℤ)^3+4*z^2
    let D := x+2*z
    have hFac : D*(Y+2*z) = N := by
      dsimp [D,N]
      rw [hY] at hCube
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      linear_combination hCube
    have hD : D ≠ 0 := by dsimp [D]; omega
    have hDiv : D ∣ N := ⟨Y+2*z,hFac.symm⟩
    have hMul := Int.mul_ediv_cancel' hDiv
    have hy : 2*(N/D-2*z) = y := by
      have he := mul_left_cancel₀ hD (hMul.trans hFac.symm)
      omega
    refine Or.inr ⟨w,x,z,t,hw,hx,hOdd,hDiv,?_⟩
    change w^2+x^2+(2*(N/D-2*z))^2+z^2 = (m : ℤ)
    rw [hy]
    exact hNorm

private theorem scale_direct {m k : ℕ} (hk : 0 < k) (hm : Direct m) :
    Direct (m*k^6) := by
  obtain ⟨w,x,y,z,t,hw,hx,hNorm,hCube⟩ := hm
  let K : ℤ := (k : ℤ)^3
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨w*K,x*K,y*K,z*K,t*k^2,mul_nonneg hw hK.le,mul_pos hx hK,?_,?_⟩
  · dsimp [K]
    push_cast
    linear_combination (k : ℤ)^6 * hNorm
  · dsimp [K]
    push_cast
    linear_combination (k : ℤ)^6 * hCube

private theorem zero_cube_family {m w s : ℕ} {a b c : ℤ} (ha : 0 < a) (hs : 0 < s)
    (hZero : a*b+2*b*c+4*c*a = 0)
    (hNorm : (m : ℤ) = (w : ℤ)^2+(a^2+b^2+c^2)*(s : ℤ)^2) : Direct m := by
  refine ⟨(w : ℤ),a*(s : ℤ),b*(s : ℤ),c*(s : ℤ),0,by positivity,by positivity,?_,?_⟩
  · linear_combination -hNorm
  · push_cast
    linear_combination (s : ℤ)^2 * hZero

private theorem two_squares {m : ℕ} (hm : 0 < m) (h : ∃ w x : ℕ, m=w^2+x^2) : Direct m := by
  obtain ⟨w,x,he⟩ := h
  have easy (w x : ℕ) (hx : 0 < x) (h : m=w^2+x^2) : Direct m := by
    apply zero_cube_family (a := 1) (b := 0) (c := 0) (by decide) hx (by decide)
    have hZ : (m : ℤ) = (w : ℤ)^2+(x : ℤ)^2 := by exact_mod_cast h
    simpa using hZ
  by_cases hx : 0 < x
  · exact easy w x hx he
  · have hx0 : x=0 := by omega
    have hw : 0 < w := by
      by_contra! h
      have hw0 : w=0 := by omega
      simp [hw0,hx0] at he
      omega
    exact easy x w hw (by simpa [add_comm] using he)

private theorem sixth_residue (k : ℕ) : k^6%4=0 ∨ k^6%4=1 := by
  have h : ∀ i : Fin 4, i.val^6%4=0 ∨ i.val^6%4=1 := by decide
  rw [Nat.pow_mod]
  exact h ⟨k%4,Nat.mod_lt _ (by decide)⟩

private theorem factor_residue {m u k : ℕ} (hm : m%4=2) (he : m=u*k^6) : u%4=2 := by
  have hmod := congrArg (fun n : ℕ => n%4) he
  change m%4 = (u*k^6)%4 at hmod
  rw [hm,Nat.mul_mod] at hmod
  rcases sixth_residue k with hz | ho
  · simp [hz] at hmod
  · simpa only [ho,mul_one,Nat.mod_mod] using hmod.symm

private def elementaryFamily (m : ℕ) : Prop :=
  ∃ w a b : ℕ, 0 < a ∧ m=w^2+a^6+4*b^6

private def otherFamilies (m : ℕ) : Prop :=
  ∃ w s : ℕ, 0 < s ∧ (m=w^2+18*s^2 ∨ m=w^2+34*s^2 ∨ m=w^2+73*s^2)

private def sixthFree (m : ℕ) : Prop := ∀ k : ℕ, 1 < k → ¬ k^6 ∣ m

private def oddPrimeObstruction (m : ℕ) : Prop :=
  ∃ q ∈ m.primeFactors, q%4=3 ∧ Odd (padicValNat q m)

private theorem from_other_families {m : ℕ} (h : otherFamilies m) : Direct m := by
  obtain ⟨w,s,hs,h⟩ := h
  rcases h with h18 | h34 | h73
  · have he : (m : ℤ) = (w : ℤ)^2+18*(s : ℤ)^2 := by exact_mod_cast h18
    exact zero_cube_family (a := 1) (b := -4) (c := -1) (by norm_num) hs (by norm_num)
      (by simpa only [show (1 : ℤ)^2+(-4)^2+(-1)^2=18 by norm_num] using he)
  · have he : (m : ℤ) = (w : ℤ)^2+34*(s : ℤ)^2 := by exact_mod_cast h34
    exact zero_cube_family (a := 3) (b := -4) (c := 3) (by norm_num) hs (by norm_num)
      (by simpa only [show (3 : ℤ)^2+(-4)^2+3^2=34 by norm_num] using he)
  · have he : (m : ℤ) = (w : ℤ)^2+73*(s : ℤ)^2 := by exact_mod_cast h73
    exact zero_cube_family (a := 6) (b := 6) (c := -1) (by norm_num) hs (by norm_num)
      (by simpa only [show (6 : ℤ)^2+6^2+(-1)^2=73 by norm_num] using he)

private theorem obstruction {m : ℕ} (h : ¬ ∃ w x : ℕ, m=w^2+x^2) :
    oddPrimeObstruction m := by
  by_contra hn
  apply h
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hmod
  rcases Nat.even_or_odd (padicValNat q m) with hEven | hOdd
  · exact hEven
  · exact (hn ⟨q,hq,hmod,hOdd⟩).elim

/-- The sixth-power-free branch with odd three-adic valuation. -/
def H1 : Prop := ∀ m : ℕ, 512 < m → m%4=2 → ¬ elementaryFamily m → ¬ otherFamilies m →
    sixthFree m → Odd (padicValNat 3 m) → EvenModel m ∨ OddModel m

/-- Even three-adic valuation leaves an obstruction at another prime. -/
def H2 : Prop := ∀ m : ℕ, 512 < m → m%4=2 → ¬ elementaryFamily m → ¬ otherFamilies m →
    sixthFree m → Even (padicValNat 3 m) →
    (∃ q ∈ m.primeFactors, q ≠ 3 ∧ q%4=3 ∧ Odd (padicValNat q m)) → EvenModel m ∨ OddModel m

section

private theorem by_descent (hOne : H1) (hTwo : H2) (m : ℕ) :
    m%4=2 → ¬ elementaryFamily m → Direct m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hFam
    have hPos : 0 < m := by omega
    by_cases hSmall : m ≤ 512
    · have h4 : ¬ 4 ∣ m := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
      exact small_direct hPos h4 hSmall (by omega) (by omega) (by omega)
    by_cases hExtra : otherFamilies m
    · exact from_other_families hExtra
    by_cases hSum : ∃ w x : ℕ, m=w^2+x^2
    · exact two_squares hPos hSum
    by_cases hFree : sixthFree m
    · have hOb := obstruction hSum
      have hModels : EvenModel m ∨ OddModel m := by
        rcases Nat.even_or_odd (padicValNat 3 m) with hEven | hOdd
        · obtain ⟨q,hq,hmod,hqv⟩ := hOb
          have hne : q ≠ 3 := fun he => (Nat.not_even_iff_odd.mpr (he ▸ hqv)) hEven
          exact hTwo m (by omega) hm hFam hExtra hFree hEven ⟨q,hq,hne,hmod,hqv⟩
        · exact hOne m (by omega) hm hFam hExtra hFree hOdd
      exact hModels.elim direct_of_even_model direct_of_odd_model
    unfold sixthFree at hFree
    push Not at hFree
    obtain ⟨k,hk,hDvd⟩ := hFree
    obtain ⟨u,hMul⟩ := hDvd
    have hEq : m=u*k^6 := hMul.trans (mul_comm _ _)
    have hu := factor_residue hm hEq
    have hk6 : 1 < k^6 := lt_of_lt_of_le (by omega : 1 < k)
      (Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) k)
    have hlt : u < m := by
      calc
        u = u*1 := (mul_one _).symm
        _ < u*k^6 := Nat.mul_lt_mul_of_pos_left hk6 (by omega)
        _ = m := hEq.symm
    have hNo : ¬ elementaryFamily u := by
      rintro ⟨w,a,b,ha,he⟩
      apply hFam
      refine ⟨w*k^3,a*k,b*k,Nat.mul_pos ha (by omega),?_⟩
      rw [hEq,he]
      ring
    have hScaled := scale_direct (by omega : 0 < k) (ih u hlt hu hNo)
    exact hEq.symm ▸ hScaled

end

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1_H2_R1.H1 := by
  intro hOne hTwo m _ hm hFam
  exact models_of_direct (by_descent hOne hTwo m hm hFam)

end OMA.R_oeis_a273875_R1_H2_R1_H2_R1_H1_R1
