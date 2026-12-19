import OMAStatements.S_oeis_a073631

/-!
A shorter disproof for https://oeis.org/A073631 by @science-prince.
The square uses the second term of Jianing Song's https://oeis.org/A376896.
The statement is due to @unserus. The first LTS disproof was by @etgbrown (#50271),
with shorter proofs by @artnoage (#102570) and @idontlikefruit (#219863).
This revision also builds on the ModEq.dvd' argument in @jiyongparkphysics's #248603.
See https://github.com/lefttosolve2/open-math-agents/pull/248603.

Keep the witness as a literal square so both compositeness and squareness follow
from general lemmas. The divisibility goal determines the modular computation.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073631.main) := by
  intro h
  have := h.1 (3842760169 ^ 2) ⟨by decide, Nat.Prime.not_prime_pow le_rfl, by
    apply Nat.ModEq.dvd'
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char⟩ (IsSquare.sq _)
  norm_num at this
