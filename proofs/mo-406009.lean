import OMAStatements.S_mo_406009
import Mathlib

/-!
The block swap sends `i` to `(i + m) % (n + m)`, so it is the `m`-th power of `finRotate (n + m)`.
Hence its sign is `((-1) ^ (n + m - 1)) ^ m`, and `(n + m - 1) * m` has the parity of `n * m`
since `(m - 1) * m` is even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  have hrot : ∀ (N : ℕ) (x : Fin N), (finRotate N x).val = (x.val + 1) % N := by
    intro N x
    cases N with
    | zero => exact x.elim0
    | succ k => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hpow : ∀ (N j : ℕ) (x : Fin N), ((finRotate N ^ j) x).val = (x.val + j) % N := by
    intro N j x
    induction j with
    | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hrot, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hval : ∀ i : Fin (n + m),
      (((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n))) i).val
        = (i.val + m) % (n + m) := by
    rintro ⟨k, hk⟩
    show ((finAddFlip (⟨k, hk⟩ : Fin (n + m)) : Fin (m + n)) : ℕ) = (k + m) % (n + m)
    by_cases h : k < n
    · rw [finAddFlip_apply_mk_left h]
      show m + k = (k + m) % (n + m)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [finAddFlip_apply_mk_right (by omega) hk]
      show k - n = (k + m) % (n + m)
      rw [show k + m = (k - n) + (n + m) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have heq : ((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n)))
      = finRotate (n + m) ^ m := Equiv.ext fun i => Fin.ext (by rw [hval, hpow])
  rw [heq, map_pow, sign_finRotate, ← pow_mul]
  cases m with
  | zero => simp only [Nat.mul_zero]
  | succ m' =>
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m'
    have h2 : (n + (m' + 1) - 1) * (m' + 1) = n * (m' + 1) + 2 * t := by
      rw [show n + (m' + 1) - 1 = n + m' by omega, add_mul, ht]
      ring
    rw [h2, pow_add, pow_mul (-1 : ℤˣ) 2 t, neg_one_sq, one_pow, mul_one]
