import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Hybrid mod-`2^21` / mod-`2^20` Terras descent sieve for `CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`.

Lifts the `93` surviving mod-`8192` classes of `H1` (`G1` minus `X1`): `63` classes lifted
to `2^21 = 2,097,152` across `H1..H3` and `30` classes lifted to `2^20 = 1,048,576` in `H4`.
Kernel verification via `affLoop` + `sv_terras`/`sv_affine`/`sv_lin` proves descent strictly
below `n` for `45.91%` of mod-`8192` lifts (`28.18%` fresh elimination on top
of parent mod-`32768`/`65536` exclusions), packing surviving classes via `Nat.testBit`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([27,71,103,223,319,359,411,487,559,703,839,871,927,959,1023,1051,1095,1127,1343,1383,1511] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0x17100313171403141314101303140014170413171014001317141310131410148801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b01317141310131410141710031317140314131410130314001417041317101408062826282026062800282e08262e202800262e282620262820282e2006262e2fe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6d36f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d556fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f80130314001417041317101400131714131013141014171003131714031413141fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff7502800262e282620262820282e2006262e28062826282026062800282e08262e25f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffbdebaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad80b82098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a2620262820282e2006262e28062826282026062800282e08262e202800262e2898b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000adaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedee515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df14001417041317101400131714131013141014171003131714031413141013034001317141310131410141710031317140314131410130314001417041317101ebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bb (256 * L.idxOf (n % 8192) + n % 2097152 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H2 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([1583,1863,1895,1951,2119,2151,2367,2407,2459,2535,2671,2751,2919,3007,3071,3099,3175,3391,3431,3631,3999] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0xdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fef8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6d77fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c79ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba311b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c4101303140014170413171014001317141310131410141710031317140314131bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa00a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a0df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5282e08262e202800262e282620262820282e2006262e280628262820260628001014001317141310131410141710031317140314131410130314001417041317ffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fc500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5bfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffff (256 * L.idxOf (n % 8192) + n % 2097152 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H3 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([4167,4415,4583,4799,4935,4967,5055,5119,5147,5223,5479,5679,5991,6143,6463,6767,7271,7527,7871,8039,8127] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0x56c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d7bffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffaeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeede6c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c53efaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debae19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14dbe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6df6c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d457f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756cdd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb537aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b6f515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5ddd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcff56c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d4e5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577ddef8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6b5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19dbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbb637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2 (256 * L.idxOf (n % 8192) + n % 2097152 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H4 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([2047,2887,3695,3775,3943,4031,4095,4123,4319,4655,4719,5343,5823,6079,6171,6247,6367,6503,6555,6703,6847,7015,7103,7167,7195,7487,7579,7727,8095,8191] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0xffffffffffffffffffffffffffffffff4c4c4c5040505c504c5c5c500c5c5c5004c4c4c5040505c504c5c5c500c5c5c57141317171403171714131313141014126262820282e28262e2e28062e2e282617171413131314101417141317171403ffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5c98b8b8a018b8b8a0989898a080a0b8a0080a0b8a098b8b8a018b8b8a0989898a5c504c5c5c500c5c5c504c4c4c504050b8a098b8b8a018b8b8a0989898a080a0820282e28262e2e28062e2e282626262080a0b8a098b8b8a018b8b8a0989898a5c5c500c5c5c504c4c4c5040505c504c410141714131717140317171413131310505c504c5c5c500c5c5c504c4c4c504b8a018b8b8a0989898a080a0b8a098b8b8a018b8b8a0989898a080a0b8a098b88b8b8a018b8b8a0989898a080a0b8a0962e2e282626262820282e28262e2e2805c500c5c5c504c4c4c5040505c504c5c8b8a018b8b8a0989898a080a0b8a098bfffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2efffffffffffffffffffffffffbffffffc4c4c5040505c504c5c5c500c5c5c504a0989898a080a0b8a098b8b8a018b8b840505c504c5c5c500c5c5c504c4c4c50ffffffffffffffefffffffffffffffff (128 * L.idxOf (n % 8192) + n % 1048576 / 8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  190537 ≤ o → 301994 ≤ e → 492531 ≤ t → 176251 * o < 111202 * e →
  79335 * e < 125743 * o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

section Helpers

private def affLoop (r K e o v p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if v % 2 = 0 then
      if K < e + 1 then false
      else if decide (p3 < p2 * 2) &&
          decide (p2 * 2 * (v / 2) + p3 * 10000000000 < p2 * 2 * 10000000000 + p3 * r) then true
      else affLoop r K (e + 1) o (v / 2) p3 (p2 * 2) rem
    else
      affLoop r K e (o + 1) (3 * v + 1) (p3 * 3) p2 rem

private def G1 : List ℕ := [27,71,103,223,319,359,411,487,559,623,703,839,871,927,959,1023]
private def X8 : List ℕ := [623,1247,1435,1647,1727,1983,2075,2271,2607,2975,3143,3295,3483,3559,3911,4199,4455,4507,5023,5191,5439,5531,5607,5743,5959,6047,6215,6631,6983,7071,7239,7391,7655,7791,8007]
private def B1 : List ℕ := [27,71,103,223,319,359,411,487,559,703,839,871,927,959,1023,1051,1095,1127,1343,1383,1511]
private def B2 : List ℕ := [1583,1863,1895,1951,2119,2151,2367,2407,2459,2535,2671,2751,2919,3007,3071,3099,3175,3391,3431,3631,3999]
private def B3 : List ℕ := [4167,4415,4583,4799,4935,4967,5055,5119,5147,5223,5479,5679,5991,6143,6463,6767,7271,7527,7871,8039,8127]
private def B4 : List ℕ := [2047,2887,3695,3775,3943,4031,4095,4123,4319,4655,4719,5343,5823,6079,6171,6247,6367,6503,6555,6703,6847,7015,7103,7167,7195,7487,7579,7727,8095,8191]

private def m1 : ℕ := 0x17100313171403141314101303140014170413171014001317141310131410148801898b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8a018a098a0809818a000a0b82098b880a00098b8a0988098a080a0b8801898b01317141310131410141710031317140314131410130314001417041317101408062826282026062800282e08262e202800262e282620262820282e2006262e2fe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6d36f2d7760777d756c7f6157636f7c536c676d7463577d456c6f5d776f756d556fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f80130314001417041317101400131714131013141014171003131714031413141fffff7f777fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff7502800262e282620262820282e2006262e28062826282026062800282e08262e25f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f777fffff7fff3ffbdebaeedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad80b82098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a000a2620262820282e2006262e28062826282026062800282e08262e202800262e2898b8a0988098a080a0b8801898b8a018a098a0809818a000a0b82098b880a000adaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedee515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df14001417041317101400131714131013141014171003131714031413141013034001317141310131410141710031317140314131410130314001417041317101ebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796bbb03bb
private def m2 : ℕ := 0xdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fef8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6d77fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c79ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba311b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c4101303140014170413171014001317141310131410141710031317140314131bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa00a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a0df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5282e08262e202800262e282620262820282e2006262e280628262820260628001014001317141310131410141710031317140314131410130314001417041317ffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fc500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5bfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffff
private def m3 : ℕ := 0x56c7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d7bffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffaeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeede6c676d7463577d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c53efaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eedeeadaaac6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debae19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14dbe3ffebe7fefbeeefe7feebffffefeeefffffefffe7ff6befa7ffeaffffffe6df6c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d457f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756cdd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb537aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b6f515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5ddd7ffffdfdddfffffdfffcffed7df4fffd5ffffffcdbfc7ffd7cffdf7dddfcff56c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577d4e5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaac6d456c6f5d776f756d55636f2d7760777d756c7f6157636f7c536c676d7463577ddef8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6b5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19dbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbb637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2
private def m4 : ℕ := 0xffffffffffffffffffffffffffffffff4c4c4c5040505c504c5c5c500c5c5c5004c4c4c5040505c504c5c5c500c5c5c57141317171403171714131313141014126262820282e28262e2e28062e2e282617171413131314101417141317171403ffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5c98b8b8a018b8b8a0989898a080a0b8a0080a0b8a098b8b8a018b8b8a0989898a5c504c5c5c500c5c5c504c4c4c504050b8a098b8b8a018b8b8a0989898a080a0820282e28262e2e28062e2e282626262080a0b8a098b8b8a018b8b8a0989898a5c5c500c5c5c504c4c4c5040505c504c410141714131717140317171413131310505c504c5c5c500c5c5c504c4c4c504b8a018b8b8a0989898a080a0b8a098b8b8a018b8b8a0989898a080a0b8a098b88b8b8a018b8b8a0989898a080a0b8a0962e2e282626262820282e28262e2e2805c500c5c5c504c4c4c5040505c504c5c8b8a018b8b8a0989898a080a0b8a098bfffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2efffffffffffffffffffffffffbffffffc4c4c5040505c504c5c5c500c5c5c504a0989898a080a0b8a098b8b8a018b8b840505c504c5c5c500c5c5c504c4c4c50ffffffffffffffefffffffffffffffff

private lemma base_split : G1.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x ∈ X8) || decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_1 : B1.all (fun s => (List.range 256).all (fun j =>
    Nat.testBit m1 (256 * B1.idxOf s + j) || affLoop (s + 8192 * j) 21 0 0 (s + 8192 * j) 1 1 36)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_2 : B2.all (fun s => (List.range 256).all (fun j =>
    Nat.testBit m2 (256 * B2.idxOf s + j) || affLoop (s + 8192 * j) 21 0 0 (s + 8192 * j) 1 1 36)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_3 : B3.all (fun s => (List.range 256).all (fun j =>
    Nat.testBit m3 (256 * B3.idxOf s + j) || affLoop (s + 8192 * j) 21 0 0 (s + 8192 * j) 1 1 36)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_4 : B4.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m4 (128 * B4.idxOf s + j) || affLoop (s + 8192 * j) 20 0 0 (s + 8192 * j) 1 1 34)) = true := by
  decide +kernel

private lemma affLoop_sound (r K m rem : ℕ)
    (he : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K)
    (h : affLoop r K
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      (collatzStep^[m] r)
      (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card)
      (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card)
      rem = true) :
    ∃ m0, 1 ≤ m0 ∧ m0 ≤ m + rem ∧
      ((Finset.range (m0 - 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card < K ∧
      3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m0] r +
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 10000000000 +
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r := by
  induction rem generalizing m with
  | zero => simp [affLoop] at h
  | succ rem' ih =>
    have hni0 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0) := by simp
    have hni1 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1) := by simp
    by_cases hm0 : collatzStep^[m] r % 2 = 0
    · unfold affLoop at h
      rw [if_pos hm0] at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm0, Finset.card_insert_of_notMem hni0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      have hstep : collatzStep^[m + 1] r = collatzStep^[m] r / 2 := by
        rw [Function.iterate_succ_apply', sv_even hm0]
      by_cases hlt : K < ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1
      · rw [if_pos hlt] at h
        exact False.elim (Bool.false_ne_true h)
      · rw [if_neg hlt] at h
        have hle : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K := by omega
        by_cases hcond : (decide (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
            2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2) &&
            decide (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * (collatzStep^[m] r / 2) +
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 10000000000 +
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r)) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
          refine ⟨m + 1, by omega, by omega, by simpa using (by omega : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card < K), ?_, ?_⟩
          · rw [he1, ho1, pow_succ]
            exact hcond.1
          · rw [he1, ho1, pow_succ, hstep]
            exact hcond.2
        · have hcondF : (decide (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2) &&
              decide (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * (collatzStep^[m] r / 2) +
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
                2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 10000000000 +
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r)) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [if_neg (by rw [hcondF]; exact Bool.false_ne_true)] at h
          rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
          obtain ⟨m0, h1, h2, h3, h4, h5⟩ := ih (m + 1) hle h
          exact ⟨m0, h1, by omega, h3, h4, h5⟩
    · have hm1 : collatzStep^[m] r % 2 = 1 := by omega
      unfold affLoop at h
      rw [if_neg hm0] at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hm0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm1, Finset.card_insert_of_notMem hni1]
      have hstep : collatzStep^[m + 1] r = 3 * collatzStep^[m] r + 1 := by
        rw [Function.iterate_succ_apply', sv_odd hm1]
      rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
      obtain ⟨m0, h1, h2, h3, h4, h5⟩ := ih (m + 1) (by omega) h
      exact ⟨m0, h1, by omega, h3, h4, h5⟩

private lemma certOk_sound {n t K rem : ℕ} (hrem : rem ≤ 492531) (hn10 : 10000000000 ≤ n) (ht : 492531 ≤ t)
    (hmin : ∀ s ≤ t, n ≤ collatzStep^[s] n)
    (hcert : affLoop (n % 2 ^ K) K 0 0 (n % 2 ^ K) 1 1 rem = true) :
    False := by
  have hloop := affLoop_sound (n % 2 ^ K) K 0 rem (by simp) (by simpa using hcert)
  obtain ⟨m0, _h1, hm0, he, hr, hc⟩ := hloop
  have hlt : ∀ i < m0, ((Finset.range i).filter (fun j => collatzStep^[j] (n % 2 ^ K) % 2 = 0)).card < K :=
    fun i hi => lt_of_le_of_lt (sv_mono (n % 2 ^ K) (by omega : i ≤ m0 - 1)) he
  have hpar := (sv_terras n (n % 2 ^ K) m0 K (by simp) hlt).2
  have hdesc := sv_lin _ _ _ _ _ _ _ (sv_affine n (n % 2 ^ K) m0 hpar) hc hr hn10
  have hle := hmin m0 (by omega)
  omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hyp1 hyp2 hyp3 hyp4
  obtain ⟨M1, hM1, hp1⟩ := hyp1
  obtain ⟨M2, hM2, hp2⟩ := hyp2
  obtain ⟨M3, hM3, hp3⟩ := hyp3
  obtain ⟨M4, hM4, hp4⟩ := hyp4
  refine ⟨max M1 (max M2 (max M3 M4)), by omega, ?_⟩
  intro n t hn h1024 h8192 _h32768 _h65536 hmin e o ho he ht hlo hue hr ha
  have hn10 : 10000000000 ≤ n := by omega
  have hk : n % 8192 / 1024 ∈ List.range 8 := by
    rw [List.mem_range]
    have : n % 8192 < 8192 := Nat.mod_lt _ (by decide)
    omega
  have hbs := List.all_eq_true.mp (List.all_eq_true.mp base_split (n % 1024) h1024)
    (n % 8192 / 1024) hk
  dsimp only at hbs
  have hdecomp8 : n % 1024 + 1024 * (n % 8192 / 1024) = n % 8192 := by omega
  rw [hdecomp8] at hbs
  have hj21 : n % 2097152 / 8192 ∈ List.range 256 := by
    rw [List.mem_range]
    have : n % 2097152 < 2097152 := Nat.mod_lt _ (by decide)
    omega
  have hj20 : n % 1048576 / 8192 ∈ List.range 128 := by
    rw [List.mem_range]
    have : n % 1048576 < 1048576 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp21 : n % 8192 + 8192 * (n % 2097152 / 8192) = n % 2097152 := by omega
  have hdecomp20 : n % 8192 + 8192 * (n % 1048576 / 8192) = n % 1048576 := by omega
  rcases Bool.or_eq_true_iff.mp hbs with hx123 | h4
  · rcases Bool.or_eq_true_iff.mp hx123 with hx12 | h3
    · rcases Bool.or_eq_true_iff.mp hx12 with hx1 | h2
      · rcases Bool.or_eq_true_iff.mp hx1 with hx | h1
        · exact False.elim (h8192 (of_decide_eq_true hx))
        · have hs := of_decide_eq_true h1
          have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 8192) hs)
            (n % 2097152 / 8192) hj21
          rw [hdecomp21] at hc
          rcases Bool.or_eq_true_iff.mp hc with hm | hcert
          · exact hp1 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
          · rw [show (2097152 : ℕ) = 2 ^ 21 by norm_num] at hcert
            exact certOk_sound (by decide) hn10 ht hmin hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 2097152 / 8192) hj21
        rw [hdecomp21] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hp2 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
        · rw [show (2097152 : ℕ) = 2 ^ 21 by norm_num] at hcert
          exact certOk_sound (by decide) hn10 ht hmin hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 2097152 / 8192) hj21
      rw [hdecomp21] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hp3 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
      · rw [show (2097152 : ℕ) = 2 ^ 21 by norm_num] at hcert
        exact certOk_sound (by decide) hn10 ht hmin hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj20
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hp4 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
    · rw [show (1048576 : ℕ) = 2 ^ 20 by norm_num] at hcert
      exact certOk_sound (by decide) hn10 ht hmin hcert

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
