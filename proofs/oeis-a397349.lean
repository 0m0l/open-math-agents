import OMAStatements.S_oeis_a397349
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_oeis_a397349.main := fun a ha1 harec n hn => by
  have hmod3 : ∀ m : ℕ, 1 ≤ m → (a m : ZMod 3) = if m % 2 = 1 then 1 else 2 := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [ha1]
      · have hrec := harec (m + 1) (by omega)
        set D : ℕ := ∏ k ∈ Finset.Icc 2 m, (3 * k ^ 2 - 1)
        have hsum_int : (D : ℚ) * ∑ k ∈ Finset.Icc 2 m,
            (a (m + 1 - k) : ℚ) * (a k : ℚ) * (3 * (k : ℚ)) / ((3 * k ^ 2 - 1 : ℕ) : ℚ) =
            ((3 * ∑ k ∈ Finset.Icc 2 m,
              a (m + 1 - k) * a k * (k : ℤ) * ((∏ j ∈ (Finset.Icc 2 m).erase k, (3 * j ^ 2 - 1) : ℕ) : ℤ) : ℤ) : ℚ) := by
          rw [Finset.mul_sum]; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have : 4 ≤ k ^ 2 := by nlinarith
          have hne : ((3 * k ^ 2 - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hDk : (D : ℚ) = ((3 * k ^ 2 - 1 : ℕ) : ℚ) * ∏ j ∈ (Finset.Icc 2 m).erase k, ((3 * j ^ 2 - 1 : ℕ) : ℚ) := by
            dsimp [D]; rw [← Finset.mul_prod_erase (Finset.Icc 2 m) (fun j => 3 * j ^ 2 - 1) hk]; push_cast; rfl
          rw [hDk]; field_simp [hne]
        have heq_q : ((D : ℤ) * a (m + 1) : ℚ) = (((3 * (m + 1) ^ 2 - 1 : ℕ) : ℤ) * ((D : ℤ) * a m +
            3 * ∑ k ∈ Finset.Icc 2 m, a (m + 1 - k) * a k * (k : ℤ) * ((∏ j ∈ (Finset.Icc 2 m).erase k, (3 * j ^ 2 - 1) : ℕ) : ℤ)) : ℚ) := by
          have hm1 : (D : ℚ) * (a (m + 1) : ℚ) = (D : ℚ) * (((3 * (m + 1) ^ 2 - 1 : ℕ) : ℚ) * ((a m : ℚ) +
              ∑ k ∈ Finset.Icc 2 m, (a (m + 1 - k) : ℚ) * (a k : ℚ) * (3 * (k : ℚ)) / ((3 * k ^ 2 - 1 : ℕ) : ℚ))) := by
            simpa only [Nat.add_sub_cancel] using congr_arg (fun z : ℚ => (D : ℚ) * z) hrec
          calc ((D : ℤ) * a (m + 1) : ℚ) = (D : ℚ) * a (m + 1) := by push_cast; rfl
            _ = _ := hm1
            _ = ((3 * (m + 1) ^ 2 - 1 : ℕ) : ℚ) * ((D : ℚ) * a m +
                  (D : ℚ) * ∑ k ∈ Finset.Icc 2 m, (a (m + 1 - k) : ℚ) * (a k : ℚ) * (3 * (k : ℚ)) / ((3 * k ^ 2 - 1 : ℕ) : ℚ)) := by ring
            _ = _ := by rw [hsum_int]; push_cast; ring
        have heq_z : (D : ℤ) * a (m + 1) = ((3 * (m + 1) ^ 2 - 1 : ℕ) : ℤ) * ((D : ℤ) * a m +
            3 * ∑ k ∈ Finset.Icc 2 m, a (m + 1 - k) * a k * (k : ℤ) * ((∏ j ∈ (Finset.Icc 2 m).erase k, (3 * j ^ 2 - 1) : ℕ) : ℤ)) := by
          exact_mod_cast heq_q
        have hcast := congr_arg (Int.cast (R := ZMod 3)) heq_z
        push_cast at hcast
        have h30 : (3 : ZMod 3) = 0 := by decide
        have hcoeff : ((3 * (m + 1) ^ 2 - 1 : ℕ) : ZMod 3) = -1 := by
          rw [Nat.cast_sub (by nlinarith)]; push_cast; rw [h30]; ring
        have hDu : (D : ZMod 3) ≠ 0 := by
          dsimp [D]; rw [Nat.cast_prod]
          refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
          have hk2 := (Finset.mem_Icc.mp hk).1
          rw [Nat.cast_sub (by nlinarith)]; push_cast; rw [h30, zero_mul, zero_sub]; decide
        rw [h30, zero_mul, add_zero, hcoeff] at hcast
        have hadd0 := (mul_eq_zero.mp (by linear_combination hcast : (D : ZMod 3) * ((a (m + 1) : ZMod 3) + a m) = 0)).resolve_left hDu
        rw [ih hmpos] at hadd0
        have h3 : (1 : ZMod 3) + 2 = 0 := by decide
        by_cases hp : m % 2 = 1
        · rw [if_pos hp] at hadd0; rw [if_neg (by omega)]; linear_combination hadd0 - h3
        · rw [if_neg hp] at hadd0; rw [if_pos (by omega)]; linear_combination hadd0 - h3
  have hv : (a n : ZMod 3) = ((if n % 2 = 1 then (1 : ℤ) else 2 : ℤ) : ZMod 3) := by rw [hmod3 n hn]; split_ifs <;> simp
  exact (ZMod.intCast_eq_intCast_iff (a n) (if n % 2 = 1 then 1 else 2) 3).mp hv
