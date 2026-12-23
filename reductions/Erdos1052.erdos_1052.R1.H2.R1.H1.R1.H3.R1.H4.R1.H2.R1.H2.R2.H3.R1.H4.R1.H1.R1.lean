import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! The 64-mod-128 branch admits a smaller split. In the four-prime case the complete
factorization of the seed term fixes the repeated-prime set. The sum of the two possible
odd contributions at 17 is odd, so exactly one supplies an odd valuation. -/
-- Credit: @alexanderanthem-commits
-- Uses the seed factors and simple-769 argument credited in the parent reduction.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
private theorem prime_cofactor : Nat.Prime 26322932283994956204030979644111775026565819806572087391187777778930177 := by
  let modPower := fun (m a f : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev n =>
        let r := prev (n / 2)
        if n % 2 = 0 then r * r % m else a * (r * r % m) % m) f
  have cast_modPower (m a f n : ℕ) (hn : n < 2 ^ f) :
      ((modPower m a f n : ℕ) : ZMod m) = (a : ZMod m) ^ n := by
    induction f generalizing n with
    | zero =>
      have hz : n = 0 := by simpa using hn
      simp [hz, modPower]
    | succ f ih =>
      have hm : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
      simp only [modPower]
      split_ifs with he
      · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hm, ← pow_add]
        congr 1
        omega
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih _ hm,
          ← pow_add, ← pow_succ']
        congr 1
        omega

  have prime_dvd_list {q : ℕ} (hq : q.Prime) (xs : List ℕ)
      (hp : ∀ x ∈ xs, Nat.Prime x) (hd : q ∣ xs.prod) : q ∈ xs := by
    induction xs with
    | nil => exact (hq.not_dvd_one hd).elim
    | cons p ps ih =>
      rcases hq.dvd_mul.mp (by simpa only [List.prod_cons] using hd) with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime (hp p List.mem_cons_self)).mp h
          |>.resolve_left hq.ne_one))
      · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h))

  have lucas_of_list (n a f : ℕ) (xs : List ℕ) (hf : xs.prod = n - 1)
      (hsize : n - 1 < 2 ^ f)
      (hp : ∀ p ∈ xs, Nat.Prime p)
      (hfull : modPower n a f (n - 1) = 1)
      (hshort : ∀ p ∈ xs, modPower n a f ((n - 1) / p) % n ≠ 1 % n) :
      n.Prime := by
    apply lucas_primality n (a : ZMod n)
    · rw [← cast_modPower n a f (n - 1) hsize, hfull, Nat.cast_one]
    · intro p hpp hd
      rw [← hf] at hd
      have hm := prime_dvd_list hpp xs hp hd
      have hsize' := (Nat.div_le_self (n - 1) p).trans_lt hsize
      rw [← cast_modPower n a f _ hsize']
      intro h
      apply hshort p hm
      exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp (h.trans Nat.cast_one.symm)

  have pratt_17 : Nat.Prime 17 := by
    apply lucas_of_list 17 3 5 [2, 2, 2, 2] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_5 : Nat.Prime 5 := by
    apply lucas_of_list 5 2 3 [2, 2] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_11 : Nat.Prime 11 := by
    apply lucas_of_list 11 2 4 [2, 5] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_3 : Nat.Prime 3 := by
    apply lucas_of_list 3 2 2 [2] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst q
      all_goals first
      | exact Nat.prime_two
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst q
      all_goals decide

  have pratt_13 : Nat.Prime 13 := by
    apply lucas_of_list 13 2 4 [2, 2, 3] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_53 : Nat.Prime 53 := by
    apply lucas_of_list 53 2 6 [2, 2, 13] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_13
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_19 : Nat.Prime 19 := by
    apply lucas_of_list 19 2 5 [2, 3, 3] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_7 : Nat.Prime 7 := by
    apply lucas_of_list 7 3 3 [2, 3] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_29 : Nat.Prime 29 := by
    apply lucas_of_list 29 2 5 [2, 2, 7] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_7
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_1103 : Nat.Prime 1103 := by
    apply lucas_of_list 1103 5 11 [2, 19, 29] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_19
      | exact pratt_29
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_1286099 : Nat.Prime 1286099 := by
    apply lucas_of_list 1286099 2 21 [2, 11, 53, 1103] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_11
      | exact pratt_53
      | exact pratt_1103
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_10288793 : Nat.Prime 10288793 := by
    apply lucas_of_list 10288793 3 24 [2, 2, 2, 1286099] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_1286099
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_73 : Nat.Prime 73 := by
    apply lucas_of_list 73 5 7 [2, 2, 2, 3, 3] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_103 : Nat.Prime 103 := by
    apply lucas_of_list 103 5 7 [2, 3, 17] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_17
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_1031 : Nat.Prime 1031 := by
    apply lucas_of_list 1031 14 11 [2, 5, 103] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
      | exact pratt_103
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_451579 : Nat.Prime 451579 := by
    apply lucas_of_list 451579 2 19 [2, 3, 73, 1031] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_73
      | exact pratt_1031
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_94831591 : Nat.Prime 94831591 := by
    apply lucas_of_list 94831591 7 27 [2, 3, 5, 7, 451579] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_5
      | exact pratt_7
      | exact pratt_451579
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_2655284549 : Nat.Prime 2655284549 := by
    apply lucas_of_list 2655284549 2 32 [2, 2, 7, 94831591] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_7
      | exact pratt_94831591
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_157 : Nat.Prime 157 := by
    apply lucas_of_list 157 5 8 [2, 2, 3, 13] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_13
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_89 : Nat.Prime 89 := by
    apply lucas_of_list 89 3 7 [2, 2, 2, 11] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_11
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_179 : Nat.Prime 179 := by
    apply lucas_of_list 179 2 8 [2, 89] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_89
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_41 : Nat.Prime 41 := by
    apply lucas_of_list 41 6 6 [2, 2, 2, 5] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_821 : Nat.Prime 821 := by
    apply lucas_of_list 821 2 10 [2, 2, 5, 41] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
      | exact pratt_41
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_17635081 : Nat.Prime 17635081 := by
    apply lucas_of_list 17635081 17 25 [2, 2, 2, 3, 5, 179, 821] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_5
      | exact pratt_179
      | exact pratt_821
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_5501 : Nat.Prime 5501 := by
    apply lucas_of_list 5501 2 13 [2, 2, 5, 5, 5, 11] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
      | exact pratt_11
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_191 : Nat.Prime 191 := by
    apply lucas_of_list 191 19 8 [2, 5, 19] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_5
      | exact pratt_19
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_383 : Nat.Prime 383 := by
    apply lucas_of_list 383 5 9 [2, 191] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_191
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_8427533 : Nat.Prime 8427533 := by
    apply lucas_of_list 8427533 2 24 [2, 2, 383, 5501] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_383
      | exact pratt_5501
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_12484099075154533 : Nat.Prime 12484099075154533 := by
    apply lucas_of_list 12484099075154533 2 54 [2, 2, 3, 7, 8427533, 17635081] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_7
      | exact pratt_8427533
      | exact pratt_17635081
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_37 : Nat.Prime 37 := by
    apply lucas_of_list 37 2 6 [2, 2, 3, 3] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_149 : Nat.Prime 149 := by
    apply lucas_of_list 149 2 8 [2, 2, 37] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_37
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_151 : Nat.Prime 151 := by
    apply lucas_of_list 151 6 8 [2, 3, 5, 5] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_5
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_9967 : Nat.Prime 9967 := by
    apply lucas_of_list 9967 3 14 [2, 3, 11, 151] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_11
      | exact pratt_151
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_2970167 : Nat.Prime 2970167 := by
    apply lucas_of_list 2970167 5 22 [2, 149, 9967] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_149
      | exact pratt_9967
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_7753 : Nat.Prime 7753 := by
    apply lucas_of_list 7753 10 13 [2, 2, 2, 3, 17, 19] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_17
      | exact pratt_19
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_79 : Nat.Prime 79 := by
    apply lucas_of_list 79 3 7 [2, 3, 13] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_13
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_12799 : Nat.Prime 12799 := by
    apply lucas_of_list 12799 13 14 [2, 3, 3, 3, 3, 79] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_79
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_51197 : Nat.Prime 51197 := by
    apply lucas_of_list 51197 2 16 [2, 2, 12799] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_12799
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_3175442729 : Nat.Prime 3175442729 := by
    apply lucas_of_list 3175442729 3 32 [2, 2, 2, 7753, 51197] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_7753
      | exact pratt_51197
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_59 : Nat.Prime 59 := by
    apply lucas_of_list 59 2 6 [2, 29] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_29
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_158003 : Nat.Prime 158003 := by
    apply lucas_of_list 158003 2 18 [2, 13, 59, 103] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_13
      | exact pratt_59
      | exact pratt_103
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_23 : Nat.Prime 23 := by
    apply lucas_of_list 23 5 5 [2, 11] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_11
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide

  have pratt_23079555965468603 : Nat.Prime 23079555965468603 := by
    apply lucas_of_list 23079555965468603 2 55 [2, 23, 158003, 3175442729] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_23
      | exact pratt_158003
      | exact pratt_3175442729
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_13183 : Nat.Prime 13183 := by
    apply lucas_of_list 13183 3 14 [2, 3, 13, 13, 13] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_13
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_52733 : Nat.Prime 52733 := by
    apply lucas_of_list 52733 2 16 [2, 2, 13183] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_13183
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  have pratt_631794788340885233870145047370513368202229847 : Nat.Prime 631794788340885233870145047370513368202229847 := by
    apply lucas_of_list 631794788340885233870145047370513368202229847 5 149 [2, 7, 52733, 2970167, 12484099075154533, 23079555965468603] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_7
      | exact pratt_52733
      | exact pratt_2970167
      | exact pratt_12484099075154533
      | exact pratt_23079555965468603
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_11372306190135934209662610852669240627640137247 : Nat.Prime 11372306190135934209662610852669240627640137247 := by
    apply lucas_of_list 11372306190135934209662610852669240627640137247 5 153 [2, 3, 3, 631794788340885233870145047370513368202229847] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_631794788340885233870145047370513368202229847
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_9481766598733810727411664329428997914486678491958327933343 : Nat.Prime 9481766598733810727411664329428997914486678491958327933343 := by
    apply lucas_of_list 9481766598733810727411664329428997914486678491958327933343 5 193 [2, 157, 2655284549, 11372306190135934209662610852669240627640137247] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_157
      | exact pratt_2655284549
      | exact pratt_11372306190135934209662610852669240627640137247
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      all_goals decide

  have pratt_31 : Nat.Prime 31 := by
    apply lucas_of_list 31 3 5 [2, 3, 5] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_3
      | exact pratt_5
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      all_goals decide

  exact by
    apply lucas_of_list 26322932283994956204030979644111775026565819806572087391187777778930177 3 234 [2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 31, 10288793, 9481766598733810727411664329428997914486678491958327933343] (by decide) (by decide)
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | exact Nat.prime_two
      | exact pratt_17
      | exact pratt_31
      | exact pratt_10288793
      | exact pratt_9481766598733810727411664329428997914486678491958327933343
    · decide
    · intro q hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide

private theorem supplier_residues (n : ℕ) :
    (17 ∣ 1 + 769 ^ n → n % 4 = 2) ∧
    (17 ∣ 1 + 138497 ^ n → n % 8 = 4) ∧
    ¬ 17 ∣ 1 + 26322932283994956204030979644111775026565819806572087391187777778930177 ^ n := by
  have convert (p : ℕ) (h : 17 ∣ 1 + p ^ n) : (p : ZMod 17) ^ n = -1 := by
    have hz : ((1 + p ^ n : ℕ) : ZMod 17) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at hz
    linear_combination hz
  have reduce (p t : ℕ) (h : (p : ZMod 17) ^ t = 1) :
      (p : ZMod 17) ^ n = (p : ZMod 17) ^ (n % t) := by
    calc
      _ = (p : ZMod 17) ^ (n % t + t * (n / t)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := convert 769 h
    rw [reduce 769 4 (by decide)] at h'
    have hm := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases hmod : n % 4 <;> first | rfl | exact absurd h' (by decide)
  · intro h
    have h' := convert 138497 h
    rw [reduce 138497 8 (by decide)] at h'
    have hm := Nat.mod_lt n (by decide : 0 < 8)
    interval_cases hmod : n % 8 <;> first | rfl | exact absurd h' (by decide)
  · intro h
    have h' := convert 26322932283994956204030979644111775026565819806572087391187777778930177 h
    have hbase : ((26322932283994956204030979644111775026565819806572087391187777778930177 : ℕ) : ZMod 17) = 1 := by decide
    rw [hbase, one_pow] at h'
    exact (show (1 : ZMod 17) ≠ -1 by decide) h'

private theorem odd_two_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : S = {17, 769, 138497, 26322932283994956204030979644111775026565819806572087391187777778930177})
    (hmod : padicValNat 2 n % 8 = 4) (hnot17 : ¬ 17 ∣ padicValNat 2 n)
    (he : n.factorization 17 % 128 = 64)
    (hnosimple : ¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) :
    Odd ((1 + 769 ^ n.factorization 769).factorization 17 +
      (1 + 138497 ^ n.factorization 138497).factorization 17) := by
  classical
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 17
  let T : Finset ℕ := {769,138497}
  let U := n.primeFactors.erase 2
  have ht : T ⊆ U := by
    intro q hq
    have hs : q ∈ S := by
      rw [hcard]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      exact Or.inr (hq.imp_right Or.inl)
    obtain ⟨hp, h2, hd⟩ := (hS q).mp hs
    exact Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd, hn.2.ne'⟩⟩
  have hrest : Even (∑ q ∈ U \ T, f q) := by
    apply Finset.even_sum
    intro q hq
    obtain ⟨hqu, hqt⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨h2, hmem⟩ := Finset.mem_erase.mp hqu
    by_cases h17 : q = 17
    · subst q
      change Even ((1 + 17 ^ n.factorization 17).factorization 17)
      have hpos : n.factorization 17 ≠ 0 := by omega
      have hd : 17 ∣ 17 ^ n.factorization 17 := dvd_pow_self _ hpos
      have hnd : ¬ 17 ∣ 1 + 17 ^ n.factorization 17 := by
        intro h
        have h1 := (Nat.dvd_add_iff_left hd).mpr h
        norm_num at h1
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      exact Even.zero
    by_cases hw : q = 26322932283994956204030979644111775026565819806572087391187777778930177
    · subst q
      rw [show f 26322932283994956204030979644111775026565819806572087391187777778930177 = 0 from Nat.factorization_eq_zero_of_not_dvd
        (supplier_residues _).2.2]
      exact Even.zero
    have hnS : q ∉ S := by
      rw [hcard]
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hqt ⊢
      tauto
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hlt : ¬ 2 ≤ n.factorization q := fun h =>
      hnS ((hS q).2 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn.2.ne').2 h⟩)
    exact Nat.not_odd_iff_even.mp (fun ho => hnosimple ⟨q, hmem, h2, h17, by omega, ho⟩)
  have hbal := Erdos1052SeedAmplification.component17_balance hn hmod
  rw [padicValNat.eq_zero_of_not_dvd hnot17, add_zero] at hbal
  change n.factorization 17 = 1 + ∑ q ∈ U, f q at hbal
  rw [← Finset.sum_sdiff ht] at hbal
  have heven := Nat.even_iff.mp hrest
  have ho : Odd (∑ q ∈ T, f q) := Nat.odd_iff.mpr (by omega)
  simpa [T, f] using ho

/-- At least five distinct repeated odd primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 0 →
    n.factorization 17 % 128 = 64 → 138497 ∈ S →
    (∃ w ∈ S, w ∣ (1 + 17 ^ 64) / (2 * 769 * 138497) ∧ w % 3 = 2) →
    4 ≤ S.card → (769 ∉ S → 5 ∈ S ∧ 11 ∈ S ∧ 5 ≤ S.card) →
    5 ≤ S.card →
    padicValNat 2 n ≤ A

/-- Exactly four repeated odd primes, with 769 supplying an odd valuation at 17. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 0 →
    n.factorization 17 % 128 = 64 → 138497 ∈ S →
    (∃ w ∈ S, w ∣ (1 + 17 ^ 64) / (2 * 769 * 138497) ∧ w % 3 = 2) →
    4 ≤ S.card → (769 ∉ S → 5 ∈ S ∧ 11 ∈ S ∧ 5 ≤ S.card) →
    S = {17, 769, 138497, 26322932283994956204030979644111775026565819806572087391187777778930177} →
    n.factorization 769 % 4 = 2 →
    Odd ((1 + 769 ^ n.factorization 769).factorization 17) →
    Even ((1 + 138497 ^ n.factorization 138497).factorization 17) →
    padicValNat 2 n ≤ A

/-- Exactly four repeated odd primes, with 138497 supplying an odd valuation at 17. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 0 →
    n.factorization 17 % 128 = 64 → 138497 ∈ S →
    (∃ w ∈ S, w ∣ (1 + 17 ^ 64) / (2 * 769 * 138497) ∧ w % 3 = 2) →
    4 ≤ S.card → (769 ∉ S → 5 ∈ S ∧ 11 ∈ S ∧ 5 ≤ S.card) →
    S = {17, 769, 138497, 26322932283994956204030979644111775026565819806572087391187777778930177} →
    n.factorization 138497 % 8 = 4 →
    Even ((1 + 769 ^ n.factorization 769).factorization 17) →
    Odd ((1 + 138497 ^ n.factorization 138497).factorization 17) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64 he h138497 hw hfour hchain
  specialize hA n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64 he h138497 hw hfour hchain
  specialize hB n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64 he h138497 hw hfour hchain
  specialize hC n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 h64 he h138497 hw hfour hchain
  by_cases hfive : 5 ≤ S.card
  · exact (hA hfive).trans (le_max_left ..)
  have hcard : S.card = 4 := by omega
  have h769 : 769 ∈ S := by
    by_contra hm
    exact hfive (hchain hm).2.2
  obtain ⟨w, hwS, hwd, _⟩ := hw
  have hwval : w = 26322932283994956204030979644111775026565819806572087391187777778930177 := by
    have hp := ((hS w).mp hwS).1
    have eqC : (1 + (17 : ℕ) ^ 64) / (2 * 769 * 138497) = 26322932283994956204030979644111775026565819806572087391187777778930177 := by decide
    rw [eqC] at hwd
    exact ((Nat.dvd_prime prime_cofactor).mp hwd).resolve_left hp.ne_one
  have hset : S = {17, 769, 138497, 26322932283994956204030979644111775026565819806572087391187777778930177} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h17
      · exact h769
      · exact h138497
      · simpa only [hwval] using hwS
    · rw [hcard]
      decide
  have ho := odd_two_suppliers hn hS hset hmod hnot17 he hnosimple
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization 17
  change Odd (f 769 + f 138497) at ho
  have divides (q : ℕ) (h : Odd (f q)) : 17 ∣ 1 + q ^ n.factorization q := by
    by_contra hnd
    have hz : f q = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
    exact (by decide : ¬ Odd (0 : ℕ)) (hz ▸ h)
  have hodd := Nat.odd_iff.mp ho
  by_cases hl : Odd (f 769)
  · have hleft := (supplier_residues (n.factorization 769)).1 (divides 769 hl)
    have even_r : Even (f 138497) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hl; omega)
    exact (hB hset hleft hl even_r).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · have even_l := Nat.not_odd_iff_even.mp hl
    have hr : Odd (f 138497) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp even_l; omega)
    have hright := (supplier_residues (n.factorization 138497)).2.1 (divides 138497 hr)
    exact (hC hset hright even_l hr).trans
      ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1_H4_R1_H1_R1
