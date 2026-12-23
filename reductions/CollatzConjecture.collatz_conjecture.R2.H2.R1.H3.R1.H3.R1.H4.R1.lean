import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1 of step
CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.

The 99 surviving classes modulo 8192 in `H4` (`G4` minus `X4`) lift to 12672 classes modulo
`2 ^ 20 = 1048576`. Kernel verification via `terrasLoop` + `lift_cert` certifies `5021` of
these `12672` classes (`39.62%` of the mod-8192 classes, eliminating all parent
mod-32768/65536 exclusions plus 18.26% further classes at `e ≤ 20`). The remaining `7651` classes
are packed into four `Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343, 1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139] : List ℕ) →
    Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeac7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171777d756c7f7d776f7f7d576f6f6d7763ffbfffffffbfbf9fffafffffffbbffffffffffffffffffffffffffff7ffffffff7f7d576f6f6d7763777d756c7f7d7766f6d7763777d756c7f7d776f7f7d576fb8a0989898a080a0b8a098b8b8a018b8ffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6bdbdb5dd8dddf5d5b1fdf5ddbdfdf55d8a018b8b8a0989898a080a0b8a098b8b1410141714131717140317171413131300c5c5c504c4c4c5040505c504c5c5c5fffffff77ffffff7fffffff7f7f3fff52e28262e2e28062e2e2826262628202877d756c7f7d776f7f7d576f6f6d77637faead8fefaeedefefaaedededaeec6ee5c504c4c4c5040505c504c5c5c500c5c7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820efaaedededaeec6eefaead8fefaeedeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed (128 * ([91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343, 1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H2 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ) →
    Nat.testBit 0x7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028262e2e28062e2e282626262820282e28fffffffffffffffffffffffffbffffff8fefaeedefefaaedededaeec6eefaeadffffffbfffffffbfbf9fffafffffffbb76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef14171413171714031717141313131410031717141313131410141714131717141014171413171714031717141313131462e2e282626262820282e28262e2e280e282626262820282e28262e2e28062e2ddffffffdfffffffdfdfcfffd7ffffffbbbebab63fbebbb7bfbeabb7b7b6bbb13fbebbb7bfbeabb7b7b6bbb1bbbebab6b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a0989898a080a0b8a098b8b8a01098b8b8a018b8b8a0989898a080a0b8afefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a00a0b8a098b8b8a018b8b8a0989898a08ec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H3 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ) →
    Nat.testBit 0x28262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbe317171403171714131313141014171416c7f7d776f7f7d576f6f6d7763777d75ffffff77ffffff7fffffff7f7f3fff5ffdfdfcfffd7ffffffddffffffdffffff01417141317171403171714131313141bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c582e28262e2e28062e2e2826262628202e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded17171403171714131313141014171413ffffffbfffffffbfbf9fffafffffffbbaeedefefaaedededaeec6eefaead8fef0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6fbf9fffafffffffbbffffffbfffffffb71413131314101417141317171403171062e2e282626262820282e28262e2e28 (128 * ([4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H4 : Prop :=
  ∀ n : ℕ, 50000 ≤ n → n % 8192 ∈ ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ) →
    Nat.testBit 0x82e28262e2e28062e2e2826262628202262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa31717141313131410141714131717140fbfffffffbfbf9fffafffffffbbfffffffffffffffffffffdfffffffffffffff2e282626262820282e28262e2e28062efffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e282663fbebbb7bfbeabb7b7b6bbb1bbbebab7b7b6bbb1bbbebab63fbebbb7bfbeabb062e2e282626262820282e28262e2e28bbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a018b8b8a0989898a080a0b8a098b8b8a0ffffff77ffffff7fffffff7f7f3fff5ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b10282e28262e2e28062e2e28262626282bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55dbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd (128 * ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

section Helpers

private def G4 : List ℕ := [91, 111, 191, 207, 319, 383, 415, 447, 603, 615, 767, 795, 831, 871, 895, 935, 1019]
private def X4 : List ℕ := [191, 207, 383, 615, 935, 1019, 1135, 1215, 1231, 1855, 2239, 2431, 2663, 3067, 3455, 3675, 3687, 3903, 3967, 4091, 4479, 4711, 4927, 5031, 5115, 5327, 5439, 5723, 5951, 6335, 6559, 6747, 7079, 7259, 7375, 7771, 8103]
private def B1 : List ℕ := [91, 111, 319, 415, 447, 603, 767, 795, 831, 871, 895, 1115, 1343, 1407, 1439, 1471, 1627, 1639, 1791, 1819, 1895, 1919, 1959, 2043, 2139]
private def B2 : List ℕ := [2159, 2255, 2367, 2463, 2495, 2651, 2815, 2843, 2879, 2919, 2943, 2983, 3163, 3183, 3263, 3279, 3391, 3487, 3519, 3839, 3867, 3943, 4007, 4187, 4207]
private def B3 : List ℕ := [4287, 4303, 4415, 4511, 4543, 4699, 4863, 4891, 4967, 4991, 5211, 5231, 5311, 5503, 5535, 5567, 5735, 5887, 5915, 5991, 6015, 6055, 6139, 6235, 6255]
private def B4 : List ℕ := [6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187]

private def m1 : ℕ := 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeac7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171777d756c7f7d776f7f7d576f6f6d7763ffbfffffffbfbf9fffafffffffbbffffffffffffffffffffffffffff7ffffffff7f7d576f6f6d7763777d756c7f7d7766f6d7763777d756c7f7d776f7f7d576fb8a0989898a080a0b8a098b8b8a018b8ffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6bdbdb5dd8dddf5d5b1fdf5ddbdfdf55d8a018b8b8a0989898a080a0b8a098b8b1410141714131717140317171413131300c5c5c504c4c4c5040505c504c5c5c5fffffff77ffffff7fffffff7f7f3fff52e28262e2e28062e2e2826262628202877d756c7f7d776f7f7d576f6f6d77637faead8fefaeedefefaaedededaeec6ee5c504c4c4c5040505c504c5c5c500c5c7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820efaaedededaeec6eefaead8fefaeedeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed
private def m2 : ℕ := 0x7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028262e2e28062e2e282626262820282e28fffffffffffffffffffffffffbffffff8fefaeedefefaaedededaeec6eefaeadffffffbfffffffbfbf9fffafffffffbb76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c50efaaedededaeec6eefaead8fefaeedef14171413171714031717141313131410031717141313131410141714131717141014171413171714031717141313131462e2e282626262820282e28262e2e280e282626262820282e28262e2e28062e2ddffffffdfffffffdfdfcfffd7ffffffbbbebab63fbebbb7bfbeabb7b7b6bbb13fbebbb7bfbeabb7b7b6bbb1bbbebab6b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a0989898a080a0b8a098b8b8a01098b8b8a018b8b8a0989898a080a0b8afefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c580a0b8a098b8b8a018b8b8a0989898a00a0b8a098b8b8a018b8b8a0989898a08ec6eefaead8fefaeedefefaaedededae
private def m3 : ℕ := 0x28262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbe317171403171714131313141014171416c7f7d776f7f7d576f6f6d7763777d75ffffff77ffffff7fffffff7f7f3fff5ffdfdfcfffd7ffffffddffffffdffffff01417141317171403171714131313141bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffd040505c504c5c5c500c5c5c504c4c4c582e28262e2e28062e2e2826262628202e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded17171403171714131313141014171413ffffffbfffffffbfbf9fffafffffffbbaeedefefaaedededaeec6eefaead8fef0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f6fbf9fffafffffffbbffffffbfffffffb71413131314101417141317171403171062e2e282626262820282e28262e2e28
private def m4 : ℕ := 0x82e28262e2e28062e2e2826262628202262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa31717141313131410141714131717140fbfffffffbfbf9fffafffffffbbfffffffffffffffffffffdfffffffffffffff2e282626262820282e28262e2e28062efffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeecb8b8a0989898a080a0b8a098b8b8a01826262820282e28262e2e28062e2e282663fbebbb7bfbeabb7b7b6bbb1bbbebab7b7b6bbb1bbbebab63fbebbb7bfbeabb062e2e282626262820282e28262e2e28bbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a018b8b8a0989898a080a0b8a098b8b8a0ffffff77ffffff7fffffff7f7f3fff5ffdf5ddbdfdf55dbdbdb5dd8dddf5d5b10282e28262e2e28062e2e28262626282bfffffffbfbf9fffafffffffbbffffff080a0b8a098b8b8a018b8b8a0989898adbdb5dd8dddf5d5b1fdf5ddbdfdf55dbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd

private def terrasLoop (K e o cur p3 p2 p10 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if cur % 2 = 0 then
      let e' := e + 1
      let p2' := p2 * 2
      if K < e' then false
      else if p3 < p2' * p10 then true
      else terrasLoop K e' o (cur / 2) p3 p2' p10 rem
    else
      terrasLoop K e (o + 1) (3 * cur + 1) (p3 * 3001) p2 (p10 * 1000) rem

private def certOk (r : ℕ) : Bool := terrasLoop 20 0 0 r 1 1 1 35

private lemma base_split : G4.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x ∈ X4) || decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_1 : B1.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m1 (128 * B1.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_2 : B2.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m2 (128 * B2.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_3 : B3.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m3 (128 * B3.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_4 : B4.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m4 (128 * B4.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

private lemma terrasLoop_sound (r K m rem : ℕ)
    (he : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K)
    (h : terrasLoop K
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      (collatzStep^[m] r)
      (3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card)
      (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card)
      (1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card)
      rem = true) :
    ∃ m0, ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K ∧
      3001 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card *
        1000 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
  induction rem generalizing m with
  | zero => simp [terrasLoop] at h
  | succ rem' ih =>
    have hni0 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0) := by simp
    have hni1 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1) := by simp
    by_cases hm0 : collatzStep^[m] r % 2 = 0
    · unfold terrasLoop at h
      rw [if_pos hm0] at h
      dsimp only at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm0, Finset.card_insert_of_notMem hni0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      by_cases hlt : K < ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1
      · rw [if_pos hlt] at h
        exact False.elim (Bool.false_ne_true h)
      · rw [if_neg hlt] at h
        have hle : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K := by omega
        by_cases hrat : 3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
            2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 *
            1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
        · refine ⟨m + 1, hle, ?_⟩
          rw [he1, ho1, pow_succ]
          exact hrat
        · rw [if_neg hrat] at h
          have hstep : collatzStep^[m + 1] r = collatzStep^[m] r / 2 := by
            rw [Function.iterate_succ_apply', collatzStep_even hm0]
          rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
          exact ih (m + 1) hle h
    · have hm1 : collatzStep^[m] r % 2 = 1 := by omega
      unfold terrasLoop at h
      rw [if_neg hm0] at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hm0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm1, Finset.card_insert_of_notMem hni1]
      have hstep : collatzStep^[m + 1] r = 3 * collatzStep^[m] r + 1 := by
        rw [Function.iterate_succ_apply', collatzStep_odd hm1]
      rw [← pow_succ, ← pow_succ, ← he1, ← ho1, ← hstep] at h
      exact ih (m + 1) (by omega) h

private lemma certOk_sound {n : ℕ} (hcert : certOk (n % 1048576) = true) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  have hloop := terrasLoop_sound (n % 1048576) 20 0 35 (by simp) (by simpa [certOk] using hcert)
  obtain ⟨m0, he0, hratio0⟩ := hloop
  exact lift_cert n (n % 1048576) 20 m0
    (by rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num, Nat.mod_mod]) he0 hratio0

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.H4 := by
  intro hyp1 hyp2 hyp3 hyp4 n hn h1024 h8192 _h32768 _h65536 hmod3
  have hk : n % 8192 / 1024 ∈ List.range 8 := by
    rw [List.mem_range]
    have : n % 8192 < 8192 := Nat.mod_lt _ (by decide)
    omega
  have hbs := List.all_eq_true.mp (List.all_eq_true.mp base_split (n % 1024) h1024)
    (n % 8192 / 1024) hk
  dsimp only at hbs
  have hdecomp8 : n % 1024 + 1024 * (n % 8192 / 1024) = n % 8192 := by omega
  rw [hdecomp8] at hbs
  have hj : n % 1048576 / 8192 ∈ List.range 128 := by
    rw [List.mem_range]
    have : n % 1048576 < 1048576 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp20 : n % 8192 + 8192 * (n % 1048576 / 8192) = n % 1048576 := by omega
  rcases Bool.or_eq_true_iff.mp hbs with hx123 | h4
  · rcases Bool.or_eq_true_iff.mp hx123 with hx12 | h3
    · rcases Bool.or_eq_true_iff.mp hx12 with hx1 | h2
      · rcases Bool.or_eq_true_iff.mp hx1 with hx | h1
        · exact False.elim (h8192 (of_decide_eq_true hx))
        · have hs := of_decide_eq_true h1
          have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 8192) hs)
            (n % 1048576 / 8192) hj
          rw [hdecomp20] at hc
          rcases Bool.or_eq_true_iff.mp hc with hm | hcert
          · exact hyp1 n hn hs hm hmod3
          · exact certOk_sound hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 1048576 / 8192) hj
        rw [hdecomp20] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp2 n hn hs hm hmod3
        · exact certOk_sound hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 1048576 / 8192) hj
      rw [hdecomp20] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hyp3 n hn hs hm hmod3
      · exact certOk_sound hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n hn hs hm hmod3
    · exact certOk_sound hcert

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1
