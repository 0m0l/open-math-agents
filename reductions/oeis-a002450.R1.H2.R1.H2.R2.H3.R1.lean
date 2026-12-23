import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H2.R2.H3`.

Lifting the 45 residue classes modulo `16384 = 2^14` by 9 additional 2-adic bits to
`8388608 = 2^23` eliminates 11,111 of the 23,040 lifted classes (`48.22%`) within at most
37 plain Collatz steps via affine congruence tracking `(8388608 * t + d)`. The 11,929
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H3_R1

open OMA.S_oeis_a002450 (collatz)

private def stepAffine (c d : ℕ) : ℕ × ℕ :=
  if d % 2 = 0 then (c / 2, d / 2) else (3 * c, 3 * d + 1)

private lemma collatz_stepAffine {c d q : ℕ} (hc : c % 2 = 0) :
    collatz (c * q + d) = (stepAffine c d).1 * q + (stepAffine c d).2 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = 2 * u := ⟨c / 2, by omega⟩
  have heq : 2 * u * q + d = 2 * (u * q) + d := by ring
  have hmod : (2 * u * q + d) % 2 = d % 2 := by rw [heq]; omega
  dsimp [collatz, stepAffine]
  rw [hmod]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd, if_pos hd]
    have h1 : 2 * u / 2 = u := by omega
    have h2 : (2 * u * q + d) / 2 = u * q + d / 2 := by rw [heq]; omega
    rw [h1, h2]
  · rw [if_neg hd, if_neg hd]
    ring

private def canDescendAux (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 then
      let p := stepAffine c d
      if p.1 < 8388608 && p.2 < r then true
      else canDescendAux r fuel p.1 p.2
    else false

private lemma canDescendAux_sound (r : ℕ) :
    ∀ (fuel c d q : ℕ),
    canDescendAux r fuel c d = true →
    ∃ s : ℕ, collatz^[s] (c * q + d) < 8388608 * q + r
  | 0, _, _, _, h => by simp [canDescendAux] at h
  | fuel + 1, c, d, q, h => by
    dsimp [canDescendAux] at h
    split_ifs at h with hc hcond
    · rw [Bool.and_eq_true] at hcond
      rcases hcond with ⟨h1, h2⟩
      have h1' : (stepAffine c d).1 < 8388608 := of_decide_eq_true h1
      have h2' : (stepAffine c d).2 < r := of_decide_eq_true h2
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, collatz_stepAffine hc]
      nlinarith
    · obtain ⟨s, hlt⟩ := canDescendAux_sound r fuel (stepAffine c d).1 (stepAffine c d).2 q h
      refine ⟨s + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatz_stepAffine hc]
      exact hlt

private def checkRowAux (idx r mask : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q0 =>
    (mask.testBit (idx * 512 + q0) || canDescendAux (r + 16384 * q0) 38 8388608 (r + 16384 * q0)) &&
    checkRowAux idx r mask n (q0 + 1)

private lemma checkRowAux_sound (idx r mask : ℕ) :
    ∀ (n q0 q : ℕ), q < n →
    checkRowAux idx r mask n q0 = true →
    mask.testBit (idx * 512 + (q0 + q)) = true ∨
      canDescendAux (r + 16384 * (q0 + q)) 38 8388608 (r + 16384 * (q0 + q)) = true
  | 0, _, q, hq, _ => by omega
  | n + 1, q0, q, hq, hok => by
    dsimp [checkRowAux] at hok
    rw [Bool.and_eq_true] at hok
    cases q with
    | zero =>
      rw [Nat.add_zero]
      exact Bool.or_eq_true _ _ |>.mp hok.1
    | succ q' =>
      have hrec := checkRowAux_sound idx r mask n (q0 + 1) q' (by omega) hok.2
      rwa [show q0 + 1 + q' = q0 + (q' + 1) by omega] at hrec

private def checkRow (idx r mask : ℕ) : Bool := checkRowAux idx r mask 512 0

private def checkBlk (orig : List ℕ) (mask : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => checkRow (orig.idxOf r) r mask && checkBlk orig mask rs

private lemma checkBlk_sound (orig : List ℕ) (mask : ℕ) :
    ∀ (rs : List ℕ) (r : ℕ), r ∈ rs →
    checkBlk orig mask rs = true →
    ∀ q < 512, mask.testBit (orig.idxOf r * 512 + q) = true ∨
      canDescendAux (r + 16384 * q) 38 8388608 (r + 16384 * q) = true
  | [], _, h, _, _, _ => by simp at h
  | x :: xs, r, h, hok, q, hq => by
    dsimp [checkBlk] at hok
    rw [Bool.and_eq_true] at hok
    rcases List.mem_cons.mp h with rfl | hxs
    · have hr := checkRowAux_sound (orig.idxOf r) r mask 512 0 q hq hok.1
      rwa [Nat.zero_add] at hr
    · exact checkBlk_sound orig mask xs r hxs hok.2 q hq

private def blk1 : List ℕ := [111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0xd1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167fffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffd1606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544554164674144614544516063257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576fdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ff371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f34000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000020220002202020002022202020022000200200022020200020200020200220002022000200202000202220002002200020220000200000002022202020002000fffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddff20200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022000220ffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeef blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0x9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabaeab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bed3223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b222ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b0319200080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800080800080800880008088000800808fe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cf173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dfba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aece022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac00a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233affdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fff blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fff00000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002b567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37d46447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644ffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fa0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233000101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100008eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e08088000880808000808880808008800080080008808080008080008080088000808800080080800080888000800880008088000080000000808880808000800fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664 blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0xfffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfeff404400004000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440000a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c2e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce4e022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0c2170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606751815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c91000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080888080800085cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f5559f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d70117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546545606ffffffffefefffffffffffffefffeffffffffffffff7ffffffffffffefffffffeeffffffffffffffffffffffeffffbffffffffffffffffffffffffffefffffff blk4 = true := by
  decide +kernel


private lemma l3_split : ([111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431, 3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807, 8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391, 11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] : List ℕ) =
    (([111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431] ++ [3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807]) ++ [8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391]) ++ [11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] := by
  decide

/-- Surviving classes mod `2^23 = 8388608` for `n % 16384 ∈ [111..3431]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431] : List ℕ) →
  Nat.testBit 0xd1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167fffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffd1606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544554164674144614544516063257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576fdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ff371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f34000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000020220002202020002022202020022000200200022020200020200020200220002022000200202000202220002002200020220000200000002022202020002000fffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddff20200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022000220ffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeef (([111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^23 = 8388608` for `n % 16384 ∈ [3943..7807]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807] : List ℕ) →
  Nat.testBit 0x9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabaeab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bed3223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b222ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b0319200080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800080800080800880008088000800808fe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cf173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dfba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aece022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac00a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233affdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fff (([3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^23 = 8388608` for `n % 16384 ∈ [8283..11391]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391] : List ℕ) →
  Nat.testBit 0x7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fff00000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002b567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37d46447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644ffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fa0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233000101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100008eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e08088000880808000808880808008800080080008808080008080008080088000808800080080800080888000800880008088000080000000808880808000800fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664 (([8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^23 = 8388608` for `n % 16384 ∈ [11903..16231]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] : List ℕ) →
  Nat.testBit 0xfffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfeff404400004000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440000a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c2e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce4e022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0c2170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606751815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c91000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080888080800085cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f5559f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d70117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546545606ffffffffefefffffffffffffefffeffffffffffffff7ffffffffffffefffffffeeffffffffffffffffffffffeffffbffffffffffffffffffffffffffefffffff (([11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 n hn hodd hr
  let r := n % 16384
  let q := n / 16384 % 512
  let t := n / 8388608
  have hq : q < 512 := Nat.mod_lt _ (by decide)
  have hnr : 8388608 * t + (r + 16384 * q) = n := by
    dsimp [r, q, t]
    have ha := Nat.div_add_mod n 16384
    have hb := Nat.div_add_mod (n / 16384) 512
    omega
  by_cases hb1 : r ∈ [111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431]
  · rcases checkBlk_sound blk1 0xd1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167fffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffd1606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544554164674144614544516063257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576fdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ff371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f34000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000020220002202020002022202020022000200200022020200020200020200220002022000200202000202220002002200020220000200000002022202020002000fffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddff20200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022000220ffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeef blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 16384 * q) 38 8388608 (r + 16384 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807]
    · rcases checkBlk_sound blk2 0x9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabaeab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bed3223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b222ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b0319200080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800080800080800880008088000800808fe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cf173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dfba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aece022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac00a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233affdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fff blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 16384 * q) 38 8388608 (r + 16384 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391]
      · rcases checkBlk_sound blk3 0x7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fff00000002022202020002000202200022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002b567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f77f7f167d1dff173f37d46447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606721702047644ffff7dff7dffff6f7f77ffee7fffffff7ff775ff7ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fa0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233000101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100008eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e08088000880808000808880808008800080080008808080008080008080088000808800080080800080888000800880008088000080000000808880808000800fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664 blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 16384 * q) 38 8388608 (r + 16384 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] := by
          have hmem : r ∈ ([111, 411, 871, 1151, 1627, 1895, 2151, 2459, 2919, 3175, 3431, 3943, 4699, 4991, 5247, 5759, 6235, 6503, 6767, 7271, 7527, 7807, 8283, 8347, 8831, 9307, 9575, 9855, 10111, 10367, 10863, 11135, 11391, 11903, 12379, 12927, 13415, 13695, 14191, 14447, 14747, 15207, 15487, 15771, 16231] : List ℕ) := hr
          rw [l3_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0xfffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfafffffefffffefbfefbfffedefeefffdcfffffffeffeeebfeff404400004000000040444040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440000a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c2e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce4e022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0c2170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011760656451606751815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c91000808800088080800080888080800880008008000880808000808000808008800080880008008080008088800080088000808800008000000080888080800085cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f5559f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d70117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063257460546545606ffffffffefefffffffffffffefffeffffffffffffff7ffffffffffffefffffffeeffffffffffffffffffffffeffffbffffffffffffffffffffffffffefffffff blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 16384 * q) 38 8388608 (r + 16384 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H3_R1
