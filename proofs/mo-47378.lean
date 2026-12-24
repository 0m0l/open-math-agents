import OMAStatements.S_mo_47378

/-!
Source: https://mathoverflow.net/questions/47378
Credit: @Kay0k1

Both snake identities in coordinates for finite free modules over any commutative ring (n = 1, point base). No higher categorical claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_47378.main := by
  intro R _ n x φ
  constructor <;> intro j <;> simp
