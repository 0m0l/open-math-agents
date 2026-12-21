import OMAReductions.R_oeis_a293657_R1_H2_R1

open Nat List
-- Step oeis-a293657.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a293657.R1.H2.R1
-- Credit: @damred
-- H1 := ∀ n : ℕ, IsCircularPrime n → ¬ HasEqualDigits n →     (0 ∈ digits 4 n ∨ 2 ∈ digits 4 n ∨ (digits 4 n).count 1 % 3 = 0) → n ≤ 1013

/-!
Proof. Let `D` be the base-4 digits of `n` (least significant first). Since the digits are not all
equal, `D` has at least two entries, so `n ≥ 4`. Rotating `D` by `i` puts `D[i]` in the units place.
* A digit `0`: that rotation is `4 m`, which is not prime.
* A digit `2` (and no `0`): that rotation is `2 + 4 m` with `m ≥ 1`, even and larger than `2`.
* Only digits `1` and `3`: since `4 ≡ 1 (mod 3)`, `n ≡ (sum of digits) ≡ (number of 1s) ≡ 0`, so
  `3 ∣ n` with `n ≥ 4`, not prime.
So no `n` satisfies the hypotheses.
-/

namespace OMA.P_oeis_a293657_R1_H2_R1_H1

theorem rot_head {D : List ℕ} {i : ℕ} (hi : i < D.length) :
    D.rotate i = D[i] :: (D.drop (i + 1) ++ D.take i) := by
  rw [rotate_eq_drop_append_take hi.le, drop_eq_getElem_cons hi]
  rfl

theorem sum_mod {L : List ℕ} (h : ∀ x ∈ L, x = 1 ∨ x = 3) : L.sum % 3 = L.count 1 % 3 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (mem_cons_of_mem a hx))
    rcases h a mem_cons_self with rfl | rfl <;> simp <;> omega

end OMA.P_oeis_a293657_R1_H2_R1_H1

open OMA.P_oeis_a293657_R1_H2_R1_H1 OMA.S_oeis_a293657 in
theorem OMA.solution : OMA.R_oeis_a293657_R1_H2_R1.H1 := by
  intro n hcirc hneq hcase
  exfalso
  have hn : n.Prime := by
    have := hcirc 0
    rwa [rotate_zero, ofDigits_digits] at this
  -- at least two digits, so `n ≥ 4`
  have hn4 : 4 ≤ n := by
    by_contra h
    apply hneq
    interval_cases n <;> simp [HasEqualDigits]
  have hlen : 2 ≤ (digits 4 n).length := by
    rw [length_digits 4 n (by norm_num) (by omega)]
    have : 1 ≤ log 4 n := le_log_of_pow_le (by norm_num) (by simpa using hn4)
    omega
  -- the rotation that puts digit `i` in the units place
  have unit : ∀ i (hi : i < (digits 4 n).length),
      ((digits 4 n)[i] + 4 * ofDigits 4
        ((digits 4 n).drop (i + 1) ++ (digits 4 n).take i)).Prime := by
    intro i hi
    have := hcirc i
    rwa [rot_head hi, ofDigits_cons] at this
  have no_zero : 0 ∉ digits 4 n := by
    intro h0
    obtain ⟨i, hi, hDi⟩ := getElem_of_mem h0
    have hp := unit i hi
    rw [hDi, zero_add] at hp
    have h2 := hp.eq_one_or_self_of_dvd 2 (Dvd.dvd.mul_right (by norm_num) _)
    have h4 := hp.eq_one_or_self_of_dvd 4 (dvd_mul_right 4 _)
    omega
  have no_two : 2 ∉ digits 4 n := by
    intro h2
    obtain ⟨i, hi, hDi⟩ := getElem_of_mem h2
    have hp := unit i hi
    rw [hDi] at hp
    -- the other digits are nonzero, and there is at least one of them
    have hrest : 1 ≤ ofDigits 4 ((digits 4 n).drop (i + 1) ++ (digits 4 n).take i) := by
      obtain ⟨r, rs, hr⟩ : ∃ r rs, (digits 4 n).drop (i + 1) ++ (digits 4 n).take i =
          r :: rs := by
        refine exists_cons_of_ne_nil ?_
        intro h
        have := congrArg length h
        simp only [length_append, length_drop, length_take, length_nil] at this
        omega
      have hrm : r ∈ digits 4 n := by
        have : r ∈ (digits 4 n).drop (i + 1) ++ (digits 4 n).take i := by
          rw [hr]; exact mem_cons_self
        rcases mem_append.mp this with h | h
        · exact mem_of_mem_drop h
        · exact mem_of_mem_take h
      have hr0 : r ≠ 0 := fun h => no_zero (h ▸ hrm)
      rw [hr, ofDigits_cons]
      omega
    have h2' := hp.eq_one_or_self_of_dvd 2 ⟨1 + 2 * ofDigits 4
      ((digits 4 n).drop (i + 1) ++ (digits 4 n).take i), by ring⟩
    omega
  -- only digits `1` and `3` remain
  rcases hcase with h | h | h
  · exact no_zero h
  · exact no_two h
  · have h13 : ∀ x ∈ digits 4 n, x = 1 ∨ x = 3 := by
      intro x hx
      have := digits_lt_base (by norm_num) hx
      have h0 : x ≠ 0 := fun e => no_zero (e ▸ hx)
      have h2 : x ≠ 2 := fun e => no_two (e ▸ hx)
      omega
    have hmod : n % 3 = (digits 4 n).sum % 3 := by
      have := ofDigits_modEq 4 3 (digits 4 n)
      rwa [ofDigits_digits, show 4 % 3 = 1 by norm_num, ofDigits_one] at this
    have h3 : 3 ∣ n := by
      have := sum_mod h13
      omega
    have := hn.eq_one_or_self_of_dvd 3 h3
    omega
