import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2

/-!
# Step `Fermat.fermat_number_are_composite.R1.H2.R2.H1`

Bounded divisibility certificates (`d < 2 ^ 128`) for `F_21, F_22, F_23` and `F_25, ..., F_32`
certified by repeated modular squaring.
-/

namespace FermatH2R2H1Proof

private lemma iter_sq_mod (d k : ℕ) : (fun r => r * r % d)^[k] (2 % d) = 2 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← sq, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma cert (n d : ℕ) (hd2 : 2 ≤ d) (hd128 : d < 2 ^ 128)
    (hrem : (fun r => r * r % d)^[n] (2 % d) = d - 1) :
    ∃ d' : ℕ, 2 ≤ d' ∧ d' < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d' = d' - 1 :=
  ⟨d, hd2, hd128, (iter_sq_mod d n).symm.trans hrem⟩

end FermatH2R2H1Proof

open FermatH2R2H1Proof in
theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2.H1 := by
  intro n hlo hhi hne24
  interval_cases n
  · exact cert 21 4485296422913 (by norm_num) (by norm_num) rfl
  · exact cert 22 64658705994591851009055774868504577 (by norm_num) (by norm_num) rfl
  · exact cert 23 167772161 (by norm_num) (by norm_num) rfl
  · exact absurd rfl hne24
  · exact cert 25 25991531462657 (by norm_num) (by norm_num) rfl
  · exact cert 26 76861124116481 (by norm_num) (by norm_num) rfl
  · exact cert 27 151413703311361 (by norm_num) (by norm_num) rfl
  · exact cert 28 1766730974551267606529 (by norm_num) (by norm_num) rfl
  · exact cert 29 2405286912458753 (by norm_num) (by norm_num) rfl
  · exact cert 30 640126220763137 (by norm_num) (by norm_num) rfl
  · exact cert 31 46931635677864055013377 (by norm_num) (by norm_num) rfl
  · exact cert 32 25409026523137 (by norm_num) (by norm_num) rfl
