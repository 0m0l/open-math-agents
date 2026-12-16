import OMAReductions.R_oeis_a273875_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

/-!
The all-odd lift gives 136 shifted triangular families from a finite table
of cube identities. Odd sixth powers transport both the direct and
the all-odd witnesses. For the descent base, reuse the small certificates
of the parent reduction (PR #231784).
-/
namespace OMA.R_oeis_a273875_R1_H2_R1_H2_R1_H2_R1

private def Direct (m : ℕ) : Prop :=
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w^2+x^2+y^2+z^2 = (m : ℤ) ∧ x*y+2*y*z+4*z*x = 2*(t : ℤ)^3

private def Lifted (m : ℕ) : Prop :=
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w^2+x^2+y^2+z^2 = ((4*m : ℕ) : ℤ) ∧ x*y+2*y*z+4*z*x = (t : ℤ)^3 ∧
    Odd w ∧ Odd x ∧ Odd y ∧ Odd z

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

private def LiftModel (m : ℕ) : Prop :=
  ∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+8*z^2
    let y := N/(x+2*z)-4*z
    0 ≤ w ∧ 0 < x ∧ Odd w ∧ Odd x ∧ Odd y ∧ Odd z ∧ (x+2*z) ∣ N ∧
      w^2+x^2+y^2+z^2 = ((4*m : ℕ) : ℤ)

private def Models (m : ℕ) : Prop := EvenModel m ∨ OddModel m ∨ LiftModel m

private theorem lifted_of_model {m : ℕ} (h : LiftModel m) : Lifted m := by
  obtain ⟨w,x,z,t,hw,hx,hwo,hxo,hyo,hzo,hDiv,hNorm⟩ := h
  let y := ((t : ℤ)^3+8*z^2)/(x+2*z)-4*z
  refine ⟨w,x,y,z,t,hw,hx,hNorm,?_,hwo,hxo,hyo,hzo⟩
  have hMul := Int.mul_ediv_cancel' hDiv
  dsimp only [y]
  linear_combination hMul

private theorem model_of_lifted {m : ℕ} (h : Lifted m) : LiftModel m := by
  obtain ⟨w,x,y,z,t,hw,hx,hNorm,hCube,hwo,hxo,hyo,hzo⟩ := h
  let N := (t : ℤ)^3+8*z^2
  let D := x+2*z
  have hFac : D*(y+4*z)=N := by
    dsimp [D,N]
    linear_combination hCube
  have hPx := Int.odd_iff.mp hxo
  have hD : D ≠ 0 := by dsimp [D]; omega
  have hDiv : D ∣ N := ⟨y+4*z,hFac.symm⟩
  have hMul := Int.mul_ediv_cancel' hDiv
  have hy : N/D-4*z=y := by
    have he := mul_left_cancel₀ hD (hMul.trans hFac.symm)
    omega
  refine ⟨w,x,z,t,hw,hx,hwo,hxo,?_,hzo,hDiv,?_⟩
  · change Odd (N/D-4*z)
    rwa [hy]
  · change w^2+x^2+(N/D-4*z)^2+z^2 = ((4*m : ℕ) : ℤ)
    rwa [hy]

private theorem witnesses_of_models {m : ℕ} (h : Models m) : Direct m ∨ Lifted m := by
  rcases h with he | ho | hl
  · exact Or.inl (direct_of_even_model he)
  · exact Or.inl (direct_of_odd_model ho)
  · exact Or.inr (lifted_of_model hl)

private theorem models_of_witnesses {m : ℕ} (h : Direct m ∨ Lifted m) : Models m := by
  rcases h with hd | hl
  · exact (models_of_direct hd).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (model_of_lifted hl))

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

private theorem scale_lifted {m k : ℕ} (hk : 0 < k) (hko : Odd k) (hm : Lifted m) :
    Lifted (m*k^6) := by
  obtain ⟨w,x,y,z,t,hw,hx,hNorm,hCube,hwo,hxo,hyo,hzo⟩ := hm
  let K : ℤ := (k : ℤ)^3
  have hK : 0 < K := by dsimp [K]; positivity
  have hkOdd : Odd (k : ℤ) := by
    obtain ⟨j,hj⟩ := hko
    exact ⟨(j : ℤ), by exact_mod_cast hj⟩
  have hKO : Odd K := Int.odd_pow.mpr (Or.inl hkOdd)
  refine ⟨w*K,x*K,y*K,z*K,t*k^2,mul_nonneg hw hK.le,mul_pos hx hK,?_,?_,
    Int.odd_mul.mpr ⟨hwo,hKO⟩,Int.odd_mul.mpr ⟨hxo,hKO⟩,
    Int.odd_mul.mpr ⟨hyo,hKO⟩,Int.odd_mul.mpr ⟨hzo,hKO⟩⟩
  · dsimp [K]
    push_cast at hNorm ⊢
    linear_combination (k : ℤ)^6 * hNorm
  · dsimp [K]
    push_cast
    linear_combination (k : ℤ)^6 * hCube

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

private theorem direct_family {m w a b : ℕ} (ha : 0 < a) (hm : m=w^2+a^6+4*b^6) :
    Direct m := by
  refine ⟨(w : ℤ),(a : ℤ)^3,2*(b : ℤ)^3,0,a*b,by positivity,by positivity,?_,?_⟩
  · have h : (m : ℤ) = (w : ℤ)^2+(a : ℤ)^6+4*(b : ℤ)^6 := by exact_mod_cast hm
    rw [h]
    ring
  · push_cast
    ring

private abbrev Seed := ℕ × ℤ × ℤ × ℤ × ℕ

/-- Each row gives the shift and three odd coordinates with a cubic quadratic form. -/
private def seeds : Array Seed :=
  #[
    ⟨1, 1, (-1), 1, 1⟩, ⟨5, 3, (-1), 3, 3⟩, ⟨7, 1, (-5), (-1), 1⟩, ⟨11, 5, (-3), 3, 3⟩, ⟨15, 7, (-3), 1, 1⟩,
    ⟨19, 5, 7, (-1), 1⟩, ⟨37, 11, 5, (-1), 1⟩, ⟨41, 9, 9, (-1), 3⟩, ⟨43, 3, (-9), (-9), 3⟩, ⟨45, 3, (-7), (-11), 1⟩,
    ⟨53, 7, (-9), 9, 3⟩, ⟨59, 1, (-3), (-15), 3⟩, ⟨63, 5, 15, 1, 5⟩, ⟨69, 5, (-5), 15, 5⟩, ⟨71, 9, (-11), 9, 3⟩,
    ⟨73, 1, 13, 11, 7⟩, ⟨75, 15, (-7), 5, 5⟩, ⟨79, 5, (-13), (-11), 1⟩, ⟨85, 7, (-11), 13, 1⟩, ⟨97, 9, 15, 9, 9⟩,
    ⟨105, 3, (-19), (-7), 5⟩, ⟨115, 3, (-21), (-3), 3⟩, ⟨119, 3, (-5), 21, 3⟩, ⟨123, 11, (-9), 17, 7⟩, ⟨129, 7, (-5), 21, 7⟩,
    ⟨135, 5, (-17), (-15), 5⟩, ⟨141, 21, 11, (-1), 5⟩, ⟨153, 9, 23, (-1), 5⟩, ⟨159, 5, (-9), 23, 1⟩, ⟨163, 11, 23, 1, 7⟩,
    ⟨165, 7, (-23), (-9), 1⟩, ⟨167, 1, 15, 21, 9⟩, ⟨177, 25, 9, 1, 7⟩, ⟨185, 17, 21, (-3), 3⟩, ⟨189, 15, (-19), 13, 1⟩,
    ⟨191, 15, 23, (-3), 3⟩, ⟨205, 27, (-9), 3, 3⟩, ⟨241, 1, (-31), (-1), 3⟩, ⟨255, 11, (-13), 27, 7⟩, ⟨257, 15, (-21), 19, 3⟩,
    ⟨259, 9, (-27), (-15), 3⟩, ⟨261, 15, (-17), 23, 7⟩, ⟨275, 33, (-3), 1, 3⟩, ⟨283, 29, 17, (-1), 7⟩, ⟨285, 17, 3, 29, 13⟩,
    ⟨295, 17, (-23), 19, 3⟩, ⟨297, 15, 31, (-1), 7⟩, ⟨313, 27, (-21), 9, 3⟩, ⟨319, 1, (-7), (-35), 7⟩, ⟨321, 1, 29, 21, 11⟩,
    ⟨333, 9, (-25), (-25), 5⟩, ⟨349, 5, (-29), (-23), 9⟩, ⟨357, 33, (-17), 7, 5⟩, ⟨361, 11, (-31), (-19), 1⟩, ⟨369, 25, (-25), 15, 5⟩,
    ⟨375, 17, (-11), 33, 11⟩, ⟨383, 3, 39, (-1), 3⟩, ⟨385, 17, 25, 25, 15⟩, ⟨397, 29, (-25), 11, 1⟩, ⟨419, 15, 15, 35, 15⟩,
    ⟨421, 9, (-39), (-9), 3⟩, ⟨423, 27, (-11), 29, 13⟩, ⟨425, 13, 21, 33, 15⟩, ⟨427, 11, (-19), 35, 1⟩, ⟨429, 7, (-21), (-35), 7⟩,
    ⟨435, 7, 13, 39, 13⟩, ⟨439, 39, 15, (-3), 3⟩, ⟨445, 7, 37, 19, 13⟩, ⟨447, 35, (-21), 11, 7⟩, ⟨455, 17, 33, 21, 15⟩,
    ⟨457, 5, (-11), (-41), 3⟩, ⟨463, 41, 13, (-1), 7⟩, ⟨465, 13, 39, 13, 13⟩, ⟨469, 23, (-11), 35, 13⟩, ⟨477, 1, 41, 15, 11⟩,
    ⟨483, 19, (-27), 29, 5⟩, ⟨491, 21, 1, 39, 15⟩, ⟨493, 11, 43, (-1), 7⟩, ⟨501, 3, (-25), (-37), 11⟩, ⟨519, 35, (-27), 11, 1⟩,
    ⟨521, 3, (-15), (-43), 9⟩, ⟨527, 1, (-45), (-9), 9⟩, ⟨529, 11, (-37), (-25), 7⟩, ⟨539, 45, (-9), 7, 9⟩, ⟨543, 21, 19, 37, 17⟩,
    ⟨547, 27, (-27), 27, 9⟩, ⟨569, 33, (-31), 15, 3⟩, ⟨571, 7, (-47), (-5), 1⟩, ⟨583, 29, (-31), 23, 7⟩, ⟨585, 35, 33, (-5), 5⟩,
    ⟨589, 37, 31, 5, 13⟩, ⟨597, 41, (-25), 9, 1⟩, ⟨609, 23, (-15), 41, 13⟩, ⟨637, 9, (-45), (-21), 9⟩, ⟨645, 23, 45, (-5), 5⟩,
    ⟨675, 17, 49, 3, 11⟩, ⟨687, 5, 11, 51, 13⟩, ⟨737, 9, (-29), (-45), 9⟩, ⟨739, 47, (-25), 11, 7⟩, ⟨745, 13, (-31), (-43), 3⟩,
    ⟨747, 43, (-7), 33, 17⟩, ⟨759, 37, (-35), 21, 7⟩, ⟨771, 7, (-15), (-53), 1⟩, ⟨789, 55, 11, 3, 11⟩, ⟨795, 51, 17, 17, 17⟩,
    ⟨805, 11, (-17), 53, 7⟩, ⟨807, 11, (-9), 55, 11⟩, ⟨813, 1, 1, 57, 7⟩, ⟨817, 13, 53, 17, 15⟩, ⟨819, 55, (-15), 5, 5⟩,
    ⟨831, 31, (-39), 29, 5⟩, ⟨833, 37, (-39), 21, 3⟩, ⟨869, 15, 55, 15, 15⟩, ⟨891, 57, (-17), 5, 1⟩, ⟨895, 37, (-41), 23, 1⟩,
    ⟨897, 17, 33, 47, 19⟩, ⟨903, 15, (-55), (-19), 5⟩, ⟨909, 9, (-23), (-55), 7⟩, ⟨915, 47, (-35), 15, 5⟩, ⟨925, 7, (-13), 59, 3⟩,
    ⟨937, 29, (-41), 35, 1⟩, ⟨939, 5, (-61), (-3), 1⟩, ⟨947, 3, 23, 57, 15⟩, ⟨953, 21, 57, 11, 15⟩, ⟨957, 17, (-53), (-27), 5⟩,
    ⟨961, 33, 27, 45, 21⟩, ⟨969, 43, 45, 1, 13⟩, ⟨971, 9, 9, 61, 15⟩, ⟨973, 47, 41, 1, 13⟩, ⟨981, 19, (-31), 51, 5⟩,
    ⟨993, 1, (-1), 63, 5⟩, ⟨1003, 47, (-31), 29, 13⟩, ⟨1011, 5, (-7), 63, 7⟩, ⟨1013, 9, 63, 1, 9⟩, ⟨1015, 3, (-45), (-45), 15⟩,
    ⟨1019, 45, 45, 5, 15⟩
  ]

private def seedValid (s : Seed) : Prop :=
  let (k,x,y,z,t) := s
  0 < x ∧ Odd x ∧ Odd y ∧ Odd z ∧
    x^2+y^2+z^2+1 = 4*(k : ℤ) ∧ x*y+2*y*z+4*z*x = (t : ℤ)^3

private instance (s : Seed) : Decidable (seedValid s) := by
  rcases s with ⟨k,x,y,z,t⟩
  unfold seedValid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem seed_certificate : ∀ i : Fin seeds.size, seedValid seeds[i] := by
  decide +kernel

private def shiftedFamily (m : ℕ) : Prop :=
  ∃ (j : ℕ) (i : Fin seeds.size), m = j*(j+1)+(seeds[i]).1

private theorem from_shift {m : ℕ} (h : shiftedFamily m) : Lifted m := by
  obtain ⟨j,i,hm⟩ := h
  rcases hs : seeds[i] with ⟨k,x,y,z,t⟩
  have hv := seed_certificate i
  rw [hs] at hv
  obtain ⟨hx,hxo,hyo,hzo,hNorm,hCube⟩ := hv
  have he : m=j*(j+1)+k := by simpa only [hs] using hm
  have hmZ : (m : ℤ)= (j : ℤ)*((j : ℤ)+1)+(k : ℤ) := by exact_mod_cast he
  refine ⟨2*(j : ℤ)+1,x,y,z,t,by positivity,hx,?_,hCube,⟨(j : ℤ),by ring⟩,hxo,hyo,hzo⟩
  push_cast
  linear_combination hNorm-4*hmZ

/-- The remaining odd primitive inputs congruent to one modulo four. -/
def H1 : Prop := ∀ m : ℕ, 512 < m → m%4=1 → ¬ elementaryFamily m → ¬ otherFamilies m →
  ¬ shiftedFamily m → sixthFree m → oddPrimeObstruction m → Models m

/-- The remaining odd primitive inputs congruent to three modulo four. -/
def H2 : Prop := ∀ m : ℕ, 512 < m → m%4=3 → ¬ elementaryFamily m → ¬ otherFamilies m →
  ¬ shiftedFamily m → sixthFree m → oddPrimeObstruction m → Models m

section

set_option maxRecDepth 8192 in
private theorem by_descent (hOne : H1) (hTwo : H2) (m : ℕ) : Odd m → Direct m ∨ Lifted m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hOdd
    have hp := Nat.odd_iff.mp hOdd
    have hPos : 0 < m := by omega
    by_cases hShift : shiftedFamily m
    · exact Or.inr (from_shift hShift)
    by_cases hSmall : m ≤ 512
    · have h4 : ¬ 4 ∣ m := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
      have h3 : m ≠ 3 := fun e => hShift ⟨1,⟨0,by decide⟩, e.trans (by decide)⟩
      have h7 : m ≠ 7 := fun e => hShift ⟨0,⟨2,by decide⟩, e.trans (by decide)⟩
      have h11 : m ≠ 11 := fun e => hShift ⟨0,⟨3,by decide⟩, e.trans (by decide)⟩
      exact Or.inl (small_direct hPos h4 hSmall h3 h7 h11)
    by_cases hElem : elementaryFamily m
    · obtain ⟨w,a,b,ha,he⟩ := hElem
      exact Or.inl (direct_family ha he)
    by_cases hExtra : otherFamilies m
    · exact Or.inl (from_other_families hExtra)
    by_cases hSum : ∃ w x : ℕ, m=w^2+x^2
    · exact Or.inl (two_squares hPos hSum)
    by_cases hFree : sixthFree m
    · have hOb := obstruction hSum
      rcases (show m%4=1 ∨ m%4=3 by omega) with hv | hv
      · exact witnesses_of_models (hOne m (by omega) hv hElem hExtra hShift hFree hOb)
      · exact witnesses_of_models (hTwo m (by omega) hv hElem hExtra hShift hFree hOb)
    unfold sixthFree at hFree
    push Not at hFree
    obtain ⟨k,hk,hDvd⟩ := hFree
    obtain ⟨u,hMul⟩ := hDvd
    have hEq : m=u*k^6 := hMul.trans (mul_comm _ _)
    obtain ⟨hu,hkp⟩ := Nat.odd_mul.mp (show Odd (u*k^6) from hEq ▸ hOdd)
    have hko : Odd k := by
      apply Nat.odd_iff.mpr
      have h := Nat.odd_iff.mp hkp
      rw [Nat.pow_mod] at h
      by_contra hn
      have hzero : k%2=0 := by omega
      simp [hzero] at h
    have huPos : 0 < u := by have := Nat.odd_iff.mp hu; omega
    have hk6 : 1 < k^6 := lt_of_lt_of_le hk (Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) k)
    have hlt : u < m := by
      calc
        u = u*1 := (mul_one _).symm
        _ < u*k^6 := Nat.mul_lt_mul_of_pos_left hk6 huPos
        _ = m := hEq.symm
    have hkPos : 0 < k := by omega
    rcases ih u hlt hu with hd | hl
    · exact Or.inl (hEq.symm ▸ scale_direct hkPos hd)
    · exact Or.inr (hEq.symm ▸ scale_lifted hkPos hko hl)

end

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1_H2_R1.H2 := by
  intro hOne hTwo m _ hOdd _ _
  exact models_of_witnesses (by_descent hOne hTwo m hOdd)

end OMA.R_oeis_a273875_R1_H2_R1_H2_R1_H2_R1
