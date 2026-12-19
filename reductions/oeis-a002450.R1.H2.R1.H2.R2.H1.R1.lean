import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H2.R2.H1` modulo `2^23 = 8388608`

Lifting the 45 residue classes modulo `2^14 = 16384` in `oeis-a002450.R1.H2.R1.H2.R2.H1` by
9 more 2-adic bits (`512` lifts each, `23040` classes modulo `8,388,608`):
* `10369` classes (`45.00%`) have a uniform affine accelerated Collatz chain of at most `23` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^23`,
  certified by `checkDropAux_sound`.
* The remaining `12671` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 45 mod-16384 classes (`[11, 11, 11, 12]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1

open OMA.S_oeis_a002450

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_step (a x cur : ℕ) :
    T (2 * (a * x) + cur) = (if cur % 2 == 0 then a else 3 * a) * x + T cur := by
  unfold T
  by_cases h : cur % 2 = 0
  · have h2 : (2 * (a * x) + cur) % 2 = 0 := by omega
    simp [h, h2]
    omega
  · have h2 : (2 * (a * x) + cur) % 2 ≠ 0 := by omega
    have hbeq : (cur % 2 == 0) = false := beq_false_of_ne h
    simp only [h, h2, hbeq, ite_false, Bool.false_eq_true]
    rw [show 3 * (2 * (a * x) + cur) + 1 = (3 * cur + 1) + 2 * (3 * a * x) by ring,
      Nat.add_mul_div_left _ _ (by decide), add_comm]

private def checkDropAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, j, a, cur =>
    if 0 < j && cur < b && a ≤ 2 ^ j then true
    else
      let a' := if cur % 2 == 0 then a else 3 * a
      let cur' := T cur
      checkDropAux b fuel (j + 1) a' cur'

private lemma checkDropAux_sound (e b : ℕ) : ∀ fuel j a cur : ℕ,
    j + fuel = e + 1 →
    cur = T^[j] b →
    (∀ x : ℕ, T^[j] (2 ^ j * x + b) = a * x + cur) →
    checkDropAux b fuel j a cur = true →
    ∃ j' ≤ e, T^[j'] b < b ∧ ∀ x : ℕ, T^[j'] (2 ^ j' * x + b) ≤ 2 ^ j' * x + T^[j'] b
  | 0, _, _, _, _, _, _, h => by simp [checkDropAux] at h
  | fuel + 1, j, a, cur, hsum, hcur, haff, h => by
    unfold checkDropAux at h
    by_cases hc : (0 < j && cur < b && a ≤ 2 ^ j) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨j, by omega, hcur ▸ hc.1.2, fun x => ?_⟩
      rw [haff x, hcur]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right x hc.2) _
    · rw [if_neg hc] at h
      refine checkDropAux_sound e b fuel (j + 1) (if cur % 2 == 0 then a else 3 * a) (T cur)
        (by omega) ?_ (fun x => ?_) h
      · rw [Function.iterate_succ_apply', hcur]
      · rw [Function.iterate_succ_apply', pow_succ',
          show 2 * 2 ^ j * x + b = 2 ^ j * (2 * x) + b by ring,
          haff (2 * x), show a * (2 * x) + cur = 2 * (a * x) + cur by ring]
        exact T_step a x cur

private lemma forward_descent_23 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 23) 24 0 1 (n % 2 ^ 23) = true) :
    ∃ k : ℕ, collatz^[k] n < n := by
  let b := n % 2 ^ 23
  let q := n / 2 ^ 23
  have hn : 2 ^ 23 * q + b = n := Nat.div_add_mod n (2 ^ 23)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 23 b 24 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (23 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (23 - j') = 23 by omega]
    exact hn
  have hle := hbound x
  rw [hx] at hle
  have hlt : T^[j'] n < n := by
    calc T^[j'] n ≤ 2 ^ j' * x + T^[j'] b := hle
      _ < 2 ^ j' * x + b := Nat.add_lt_add_left hdrop _
      _ = n := hx
  obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate T (fun _ => rfl) n j'
  exact ⟨k, hk ▸ hlt⟩

private theorem chk_0 :
    ∀ s ∈ ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ), ∀ q ∈ List.range 512,
      (0x726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62eb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffc888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408e5959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6af0100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110101000164474157616564416065057460572545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444ffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbe282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b032a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb : ℕ).testBit (([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ).findIdx (· == s) * 512 + q) = true ∨
        checkDropAux (s + 16384 * q) 24 0 1 (s + 16384 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579] : List ℕ), ∀ q ∈ List.range 512,
      (0xc85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f54400004000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004040444000400440004044000040000000404440404000400040440004404040004044404040044000400400044040400040400040400440004044000400404000022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000200202000202220002002200027ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761620222000200220002022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000200202000fffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbff : ℕ).testBit (([3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579] : List ℕ).findIdx (· == s) * 512 + q) = true ∨
        checkDropAux (s + 16384 * q) 24 0 1 (s + 16384 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367] : List ℕ), ∀ q ∈ List.range 512,
      (0x5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcddfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028ff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e040850574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761656441606ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df454564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065057460572a7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aef7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc : ℕ).testBit (([8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367] : List ℕ).findIdx (· == s) * 512 + q) = true ∨
        checkDropAux (s + 16384 * q) 24 0 1 (s + 16384 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ), ∀ q ∈ List.range 512,
      (0xffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5f65644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3efebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaff819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d1815195157ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c9145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8195af9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbb5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebcffffffff7fffffff77ffffffffffffffffffffff7fffdfffffffffffffffffffffffffff7fffffffffffffff7f7fffffffffffff7fff7fffffffffffffbfffffeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb : ℕ).testBit (([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ).findIdx (· == s) * 512 + q) = true ∨
        checkDropAux (s + 16384 * q) 24 0 1 (s + 16384 * q) = true := by
  decide +kernel

private theorem split_45 :
    ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199, 3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579, 8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367, 11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ) =
      ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] ++ [3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579]) ++
      ([8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367] ++ [11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999]) := by
  rfl

/-- Surviving lifts mod `2^23 = 8388608`, group 1 of 4 (`11` mod-16384 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 16384 ∈ ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ) →
    (0x726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62eb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffc888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408e5959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6af0100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110101000164474157616564416065057460572545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444ffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbe282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b032a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb : ℕ).testBit (([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 2 of 4 (`11` mod-16384 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 16384 ∈ ([3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579] : List ℕ) →
    (0xc85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f54400004000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004040444000400440004044000040000000404440404000400040440004404040004044404040044000400400044040400040400040400440004044000400404000022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000200202000202220002002200027ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761620222000200220002022000020000000202220202000200020220002202020002022202020022000200200022020200020200020200220002022000200202000fffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbff : ℕ).testBit (([3711, 4187, 4735, 5223, 5503, 5999, 6255, 6555, 7015, 7295, 7579] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 3 of 4 (`11` mod-16384 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 16384 ∈ ([8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367] : List ℕ) →
    (0x5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcddfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028ff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e040850574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761656441606ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df454564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644464474157616564416065057460572a7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aef7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc : ℕ).testBit (([8039, 8303, 8603, 9063, 9343, 9819, 10087, 10343, 10651, 11111, 11367] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^23 = 8388608`, group 4 of 4 (`12` mod-16384 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 16384 ∈ ([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ) →
    (0xffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5f65644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3efebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaff819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d1815195157ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c9145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8195af9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbb5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebcffffffff7fffffff77ffffffffffffffffffffff7fffdfffffffffffffffffffffffffff7fffffffffffffff7f7fffffffffffff7fff7fffffffffffffbfffffeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb : ℕ).testBit (([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 16384 + 16384 * (n / 16384 % 512) = n % 2 ^ 23 := by omega
  have hq : n / 16384 % 512 ∈ List.range 512 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_45] at hr
  simp only [List.mem_append] at hr
  rcases hr with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 16384) hs (n / 16384 % 512) hq with hm | hc
    · exact h1 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_23 hc
  · rcases chk_1 (n % 16384) hs (n / 16384 % 512) hq with hm | hc
    · exact h2 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_23 hc
  · rcases chk_2 (n % 16384) hs (n / 16384 % 512) hq with hm | hc
    · exact h3 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_23 hc
  · rcases chk_3 (n % 16384) hs (n / 16384 % 512) hq with hm | hc
    · exact h4 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_23 hc

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1
