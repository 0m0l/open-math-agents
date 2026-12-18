import OMAReductions.R_oeis_a273875_R1_H2_R1

/-! The factor-two branch has certified witnesses through 512. The three
small inputs which require the all-odd option lie in three infinite
quadratic families. Factoring the defining quadratic after separating
the parity of `x` expresses `y` by exact integer division. -/

namespace OMA.R_oeis_a273875_R1_H2_R1_H2_R1

open OMA.S_oeis_a273875

private def Direct (m : ℕ) : Prop :=
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w^2+x^2+y^2+z^2 = (m : ℤ) ∧ x*y+2*y*z+4*z*x = 2*(t : ℤ)^3

private def Lifted (m : ℕ) : Prop :=
  Odd m ∧ ∃ w x y z : ℤ, P (4*m) w x y z ∧ Odd w ∧ Odd x ∧ Odd y ∧ Odd z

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

private theorem direct_family {m w a b : ℕ} (ha : 0 < a) (hm : m = w^2+a^6+4*b^6) : Direct m := by
  refine ⟨(w : ℤ), (a : ℤ)^3, 2*(b : ℤ)^3, 0, a*b, by positivity, by positivity, ?_, ?_⟩
  · have h : (m : ℤ) = (w : ℤ)^2+(a : ℤ)^6+4*(b : ℤ)^6 := by exact_mod_cast hm
    rw [h]
    ring
  · push_cast
    ring

private theorem odd_seed {m j k : ℕ} {x y z : ℤ} {t : ℕ}
    (hm : m=j*(j+1)+k) (hk : Odd k) (hx : 0 < x)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z)
    (hNorm : x^2+y^2+z^2+1 = 4*(k : ℤ))
    (hCube : x*y+2*y*z+4*z*x = (t : ℤ)^3) : Lifted m := by
  have ho : Odd m := by
    rw [hm]
    exact (Nat.even_mul_succ_self j).add_odd hk
  have hmZ : (m : ℤ) = (j : ℤ)*((j : ℤ)+1)+(k : ℤ) := by exact_mod_cast hm
  refine ⟨ho, 2*(j : ℤ)+1, x, y, z,
    ⟨by positivity, hx, ⟨t,hCube⟩, ?_⟩, ⟨(j : ℤ), by ring⟩, hxo, hyo, hzo⟩
  push_cast
  linear_combination hNorm - 4*hmZ

private theorem odd_triangle_family {m j k : ℕ} (hm : m=j*(j+1)+k)
    (hk : k=1 ∨ k=5 ∨ k=7) : Lifted m := by
  rcases hk with rfl | rfl | rfl
  · exact odd_seed (x := 1) (y := -1) (z := 1) (t := 1) hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact odd_seed (x := 3) (y := -1) (z := 3) (t := 3) hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact odd_seed (x := 1) (y := -5) (z := -1) (t := 1) hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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

private def LiftModel (m : ℕ) : Prop :=
  ∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+8*z^2
    let y := N/(x+2*z)-4*z
    0 ≤ w ∧ 0 < x ∧ Odd w ∧ Odd x ∧ Odd y ∧ Odd z ∧ (x+2*z) ∣ N ∧
      w^2+x^2+y^2+z^2 = ((4*m : ℕ) : ℤ)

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

private theorem lifted_of_model {m : ℕ} (hm : Odd m) (h : LiftModel m) : Lifted m := by
  obtain ⟨w,x,z,t,hw,hx,hwo,hxo,hyo,hzo,hDiv,hNorm⟩ := h
  let y := ((t : ℤ)^3+8*z^2)/(x+2*z)-4*z
  have hMul := Int.mul_ediv_cancel' hDiv
  refine ⟨hm, w, x, y, z, ⟨hw, hx, ⟨t,?_⟩, hNorm⟩, hwo, hxo, hyo, hzo⟩
  dsimp only [y]
  linear_combination hMul

/-- Even primitive numbers have two divisor models. -/
def H1 : Prop := ∀ m : ℕ, 512 < m → m%4=2 →
  (¬ ∃ w a b : ℕ, 0 < a ∧ m=w^2+a^6+4*b^6) →
  (∃ (w X z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*X^2
    let y := N/(X+z)-4*X
    0 ≤ w ∧ 0 < X ∧ (X+z) ∣ N ∧ w^2+(2*X)^2+y^2+z^2 = (m : ℤ)) ∨
  (∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*z^2
    let y := 2*(N/(x+2*z)-2*z)
    0 ≤ w ∧ 0 < x ∧ Odd x ∧ (x+2*z) ∣ N ∧ w^2+x^2+y^2+z^2 = (m : ℤ))

/-- Odd primitive numbers also have the lifted divisor model. -/
def H2 : Prop := ∀ m : ℕ, 512 < m → Odd m →
  (¬ ∃ w a b : ℕ, 0 < a ∧ m=w^2+a^6+4*b^6) →
  (¬ ∃ j k : ℕ, (k=1 ∨ k=5 ∨ k=7) ∧ m=j*(j+1)+k) →
  (∃ (w X z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*X^2
    let y := N/(X+z)-4*X
    0 ≤ w ∧ 0 < X ∧ (X+z) ∣ N ∧ w^2+(2*X)^2+y^2+z^2 = (m : ℤ)) ∨
  (∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+4*z^2
    let y := 2*(N/(x+2*z)-2*z)
    0 ≤ w ∧ 0 < x ∧ Odd x ∧ (x+2*z) ∣ N ∧ w^2+x^2+y^2+z^2 = (m : ℤ)) ∨
  (∃ (w x z : ℤ) (t : ℕ),
    let N := (t : ℤ)^3+8*z^2
    let y := N/(x+2*z)-4*z
    0 ≤ w ∧ 0 < x ∧ Odd w ∧ Odd x ∧ Odd y ∧ Odd z ∧ (x+2*z) ∣ N ∧
      w^2+x^2+y^2+z^2 = ((4*m : ℕ) : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1.H2 := by
  intro h1 h2 m hm h4
  change Direct m ∨ Lifted m
  by_cases hTriangle : ∃ j k : ℕ, (k=1 ∨ k=5 ∨ k=7) ∧ m=j*(j+1)+k
  · obtain ⟨j,k,hk,he⟩ := hTriangle
    exact Or.inr (odd_triangle_family he hk)
  by_cases hSmall : m ≤ 512
  · have h3 : m ≠ 3 := fun e => hTriangle ⟨1,1,by decide,by omega⟩
    have h7 : m ≠ 7 := fun e => hTriangle ⟨0,7,by decide,by omega⟩
    have h11 : m ≠ 11 := fun e => hTriangle ⟨2,5,by decide,by omega⟩
    exact Or.inl (small_direct hm h4 hSmall h3 h7 h11)
  by_cases hFamily : ∃ w a b : ℕ, 0 < a ∧ m=w^2+a^6+4*b^6
  · obtain ⟨w,a,b,ha,he⟩ := hFamily
    exact Or.inl (direct_family ha he)
  by_cases hEven : m%4=2
  · rcases h1 m (by omega) hEven hFamily with hx | hy
    · exact Or.inl (direct_of_even_model hx)
    · exact Or.inl (direct_of_odd_model hy)
  · have hNotZero : m%4 ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
    have hOdd : Odd m := Nat.odd_iff.mpr (by omega)
    rcases h2 m (by omega) hOdd hFamily hTriangle with hx | hy | hz
    · exact Or.inl (direct_of_even_model hx)
    · exact Or.inl (direct_of_odd_model hy)
    · exact Or.inr (lifted_of_model hOdd hz)

end OMA.R_oeis_a273875_R1_H2_R1_H2_R1
