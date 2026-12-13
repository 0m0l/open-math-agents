import OMAReductions.R_oeis_a006577_R2

/-!
Modular 2-adic odd-descent + mod-81 predecessor reduction for `oeis-a006577.R2.H2` (`2 ^ 68 ≤ m` odd).

For odd `m ≥ 2 ^ 68`:
1. Backward predecessors staying at or above `2 ^ 68` and strictly below `m`:
   * `m % 3 = 2` (`m > 3 * 2 ^ 67`): `p = (2 * m - 1) / 3` satisfies `collatz^[2] p = m`.
   * `m % 9 = 4` (`8 * m ≥ 9 * 2 ^ 68 + 5`): `p = (8 * m - 5) / 9` satisfies `collatz^[5] p = m`.
   * `m % 81 = 10` (`64 * m ≥ 81 * 2 ^ 68 + 73`): `p = (64 * m - 73) / 81` satisfies `collatz^[10] p = m`.
2. On `m ≥ 2 ^ 76`, affine 2-adic tracking modulo `32768` (`2 ^ 15`) discharges `14,744` of `16,384`
   odd residue classes (`89.99%`) directly to a strictly smaller odd integer `m' ≥ 2 ^ 68` within 55
   steps, leaving `1,640` classes mod `32768` intersected with `44` classes mod `81` (`5.44%` of odd
   integers, eliminating `94.56%` of `2 ^ 76 ≤ m` odd), partitioned across `H1..H3`.
3. The finite transition band `2 ^ 68 ≤ m < 2 ^ 76` (also pruned by the mod-`3`/`9`/`81`
   predecessors and `m % 8 ≠ 1` when `3 * m ≥ 2 ^ 70`) is isolated in `H4`.
-/

namespace OMA.R_oeis_a006577_R2_H2_R1

open OMA.S_oeis_a006577 (collatz)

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

private def pow61 : ℕ := 2305843009213693952
private def top61 : ℕ := 75557863725914323419136

private lemma pow61_eq : pow61 = 2 ^ 61 := by norm_num [pow61]
private lemma top61_eq : top61 = 32768 * 2 ^ 61 := by norm_num [top61]

private def canDescendOdd (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 then
      let cd := stepAffine c d
      if decide (cd.1 < 32768) && decide (cd.1 % 2 = 0) && decide (cd.2 % 2 = 1) &&
         decide (128 ≤ cd.1) && decide (cd.1 * pow61 + cd.2 < top61 + r)
      then true
      else canDescendOdd r fuel cd.1 cd.2
    else false

private lemma canDescendOdd_sound (r : ℕ) : ∀ (fuel c d q : ℕ), 2 ^ 61 ≤ q →
    canDescendOdd r fuel c d = true →
    ∃ s : ℕ, 1 ≤ s ∧ collatz^[s] (c * q + d) < 32768 * q + r ∧
      (collatz^[s] (c * q + d)) % 2 = 1 ∧ 2 ^ 68 ≤ collatz^[s] (c * q + d)
  | 0, _, _, _, _, h => by simp [canDescendOdd] at h
  | fuel + 1, c, d, q, hq, h => by
    dsimp [canDescendOdd] at h
    split_ifs at h with hc hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rw [pow61_eq, top61_eq] at h5
      refine ⟨1, le_rfl, ?_, ?_, ?_⟩
      · rw [Function.iterate_one, collatz_stepAffine hc]
        nlinarith
      · rw [Function.iterate_one, collatz_stepAffine hc]
        obtain ⟨u, hu⟩ : ∃ u, (stepAffine c d).1 = 2 * u := ⟨(stepAffine c d).1 / 2, by omega⟩
        rw [hu, mul_assoc]
        omega
      · rw [Function.iterate_one, collatz_stepAffine hc]
        have h268 : (2 : ℕ) ^ 68 = 128 * 2 ^ 61 := by norm_num
        nlinarith
    · obtain ⟨s, hs, hlt, hodd, hge⟩ :=
        canDescendOdd_sound r fuel (stepAffine c d).1 (stepAffine c d).2 q hq h
      refine ⟨s + 1, by omega, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, collatz_stepAffine hc]; exact hlt
      · rw [Function.iterate_succ_apply, collatz_stepAffine hc]; exact hodd
      · rw [Function.iterate_succ_apply, collatz_stepAffine hc]; exact hge

private def mask1 : ℕ := 0x8a0008080200000000000808880808000a0000088000880000000a0880080000880008088202880802000a0008000000880008088200800002000808800800000a000800820000080000080888080800080008008040880002000a08800800008a000800820080080a00080808000800080008008200880002000a08800008000a0008000200000800000808880008000a0000008240880002000208080800008a000808820088080a000a0800000800080008008200080002000a08000808000a000800800000080a000808880008000a0008008040880802000a08000808008a000808800008000a000a080800080008000800800008000a000a0880080800820008088000000800000a0888000800020008008000880002000a082808000088000808820008080a000a0808000800880008088000000002000800800808000a000800800000080a000800880808000800080080408008020008088800080088000808820008080a0008080800080008000800800080000a000808800808008a000808020000080a00080888000800080008000040880802000a080808080088800008820088080a0008080000080088000008820000000a000808800808008a000808000000080a00080800080800080008008040880802000a08880808008a000808820008000a0008080000080080000808800088000a080a08800808008a0008080200000008000808880808008a0008008000880802000a08a8080000880008088200880000000a0000000000880008088a00800002000808800808000a000808820000080800080888080800080008008040880802000a08880000000a000800820080000a00080808000808080008008200880002000a08800008000a0008080200800808000808880808000a0000008040880802000208080000008a000808820088080a000
private def mask2 : ℕ := 0x40040100040444000400450004044100000405000500040004000000040041004000050004044404040045000404410000040500040444000400040000000020440401000504040404004540000401004004050005000000040044000404410000040500040440040400450005044000000405000404000404000400000040204404010005044004040045000404410000000500050400000400400004044000440005000504400404004500040441000000000004044404040005000000400044000000050450040400440004044101440004000500000400004400040441004000010004044004000005000400410000040000040444040400040044004020440001000504400004000500040441004000050004040400040044000400410044000100050440000400050004000100000400000404440004000500000040204400010001044400040045000404410044040500050400000400440004004100040001000504000404000500040040000004450004040400040005000400402004040100050440000400450004044100440005000504040004004000040040000400050005044004040045000404400000040000040404000400010004004000440001000504540400004400040441004404050005000400040040000404400004000100040440044400040004004000000405000400040404000500040040204004010005044400040044000404410040040500040004000400000004004000440005000404400404004500040401000004050004044400040005000000002044040100050404040400444004040100400405000400040004004400000441000400050004044004040045000404000000040500040400040400050000004020440405000504400404004500040441000004050004040400040040000404400044000500050440040400
private def mask3 : ℕ := 0x282000002000200020020800200008002822002020002800202208000020280020202020200028002002000020200800282000002002280020220020200028002820200020000800200200002000280028220020200208002022080000200000202020202000080020020002200008002820a02000022000202208002020280028002000200200002022000000000800280200202000200020020800002028002000202020002000200201022020080020222000200220002022080000202800200020002000000020020002000028002822002020022800202008000020280020222000200020000002010220200800282020202002200000200802002028002000000020022000002208000000280028220020200228002020000000202800202020202000200000020102202008002822002020022800202208000000280020200000200200002022000220002800282200202002280020200800002008002022202020002800000200022000000028228020000220002022080a200000002800000020022000202208020000280020220020000228002002080000200800202220202000200020020102200008002822000000002800200208020000280020222000200020002022080220002800282200202002280020000800002008002022200020002800000200022000080028202000000228002022080220202800282000002000200020220802200028002820002020022800200200000020280020202000200028002002010028200800282000002002280020220000200028002820200020000000202208022000280028220020200208002022000020200000202020002000280020020002200008002820a02000022800202208002020280028002000200200002022080200000800200200202000200020020000002028002020282020002000200201

private def maskTest (i : ℕ) : Bool :=
  if i < 5461 then mask1.testBit i
  else if i < 10922 then mask2.testBit (i - 5461)
  else mask3.testBit (i - 10922)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma odd_descend_ok :
    (List.range 16384).all (fun i => canDescendOdd (2 * i + 1) 55 32768 (2 * i + 1) || maskTest i) = true := by
  decide +kernel

private lemma reach_of_pred {p m s : ℕ} (hp : collatz^[s] p = m)
    (hk : ∃ k : ℕ, collatz^[k] p = 1) (hs : ∀ j < s, collatz^[j] p ≠ 1) :
    ∃ k : ℕ, collatz^[k] m = 1 := by
  obtain ⟨t, ht⟩ := hk
  have hst : s ≤ t := by
    by_contra hlt
    exact hs t (by omega) ht
  refine ⟨t - s, ?_⟩
  rw [← hp, ← Function.iterate_add_apply, Nat.sub_add_cancel hst, ht]

private lemma pred_mod3 {m : ℕ} (hodd : m % 2 = 1) (hm3 : m % 3 = 2) (hbig : 3 * 2 ^ 67 < m) :
    ∃ p : ℕ, p < m ∧ p % 2 = 1 ∧ 2 ^ 68 ≤ p ∧ collatz^[2] p = m ∧ ∀ j < 2, collatz^[j] p ≠ 1 := by
  let q := m / 6
  have hm : m = 6 * q + 5 := by omega
  refine ⟨4 * q + 3, by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : collatz (4 * q + 3) = 12 * q + 10 := by rw [collatz, if_neg (by omega)]; omega
    have h2 : collatz (12 * q + 10) = 6 * q + 5 := by rw [collatz, if_pos (by omega)]; omega
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2, ← hm]
  · intro j hj
    interval_cases j
    · simp
    · rw [Function.iterate_one, collatz, if_neg (by omega)]; omega

private lemma pred_mod9 {m : ℕ} (hodd : m % 2 = 1) (hm9 : m % 9 = 4) (hbig : 9 * 2 ^ 68 + 5 ≤ 8 * m) :
    ∃ p : ℕ, p < m ∧ p % 2 = 1 ∧ 2 ^ 68 ≤ p ∧ collatz^[5] p = m ∧ ∀ j < 5, collatz^[j] p ≠ 1 := by
  let q := m / 18
  have hm : m = 18 * q + 13 := by omega
  refine ⟨16 * q + 11, by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : collatz (16 * q + 11) = 48 * q + 34 := by rw [collatz, if_neg (by omega)]; omega
    have h2 : collatz (48 * q + 34) = 24 * q + 17 := by rw [collatz, if_pos (by omega)]; omega
    have h3 : collatz (24 * q + 17) = 72 * q + 52 := by rw [collatz, if_neg (by omega)]; omega
    have h4 : collatz (72 * q + 52) = 36 * q + 26 := by rw [collatz, if_pos (by omega)]; omega
    have h5 : collatz (36 * q + 26) = 18 * q + 13 := by rw [collatz, if_pos (by omega)]; omega
    rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_one, h1, h2, h3, h4, h5, ← hm]
  · intro j hj
    have h1 : collatz (16 * q + 11) = 48 * q + 34 := by rw [collatz, if_neg (by omega)]; omega
    have h2 : collatz (48 * q + 34) = 24 * q + 17 := by rw [collatz, if_pos (by omega)]; omega
    have h3 : collatz (24 * q + 17) = 72 * q + 52 := by rw [collatz, if_neg (by omega)]; omega
    have h4 : collatz (72 * q + 52) = 36 * q + 26 := by rw [collatz, if_pos (by omega)]; omega
    interval_cases j
    · simp
    · rw [Function.iterate_one, h1]; omega
    · rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2]; omega
    · rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one, h1, h2, h3]; omega
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one, h1, h2, h3, h4]; omega

private lemma pred_mod81 {m : ℕ} (hodd : m % 2 = 1) (hm81 : m % 81 = 10) (hbig : 81 * 2 ^ 68 + 73 ≤ 64 * m) :
    ∃ p : ℕ, p < m ∧ p % 2 = 1 ∧ 2 ^ 68 ≤ p ∧ collatz^[10] p = m ∧ ∀ j < 10, collatz^[j] p ≠ 1 := by
  let q := m / 162
  have hm : m = 162 * q + 91 := by omega
  have h1 : collatz (128 * q + 71) = 384 * q + 214 := by rw [collatz, if_neg (by omega)]; omega
  have h2 : collatz (384 * q + 214) = 192 * q + 107 := by rw [collatz, if_pos (by omega)]; omega
  have h3 : collatz (192 * q + 107) = 576 * q + 322 := by rw [collatz, if_neg (by omega)]; omega
  have h4 : collatz (576 * q + 322) = 288 * q + 161 := by rw [collatz, if_pos (by omega)]; omega
  have h5 : collatz (288 * q + 161) = 864 * q + 484 := by rw [collatz, if_neg (by omega)]; omega
  have h6 : collatz (864 * q + 484) = 432 * q + 242 := by rw [collatz, if_pos (by omega)]; omega
  have h7 : collatz (432 * q + 242) = 216 * q + 121 := by rw [collatz, if_pos (by omega)]; omega
  have h8 : collatz (216 * q + 121) = 648 * q + 364 := by rw [collatz, if_neg (by omega)]; omega
  have h9 : collatz (648 * q + 364) = 324 * q + 182 := by rw [collatz, if_pos (by omega)]; omega
  have h10 : collatz (324 * q + 182) = 162 * q + 91 := by rw [collatz, if_pos (by omega)]; omega
  refine ⟨128 * q + 71, by omega, by omega, by omega, ?_, ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ← hm]
  · intro j hj
    interval_cases j <;> simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply',
      h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> omega

private lemma step_mod8_1 {m : ℕ} (hm8 : m % 8 = 1) (hbig : 2 ^ 70 ≤ 3 * m) :
    ∃ m' : ℕ, m' < m ∧ m' % 2 = 1 ∧ 2 ^ 68 ≤ m' ∧ collatz^[3] m = m' := by
  let q := m / 8
  have hm : m = 8 * q + 1 := by omega
  have h1 : collatz (8 * q + 1) = 24 * q + 4 := by rw [collatz, if_neg (by omega)]; omega
  have h2 : collatz (24 * q + 4) = 12 * q + 2 := by rw [collatz, if_pos (by omega)]; omega
  have h3 : collatz (12 * q + 2) = 6 * q + 1 := by rw [collatz, if_pos (by omega)]; omega
  refine ⟨6 * q + 1, by omega, by omega, by omega, ?_⟩
  rw [hm, show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_one, h1, h2, h3]

def H1 : Prop := ∀ m : ℕ, 2 ^ 76 ≤ m → m % 2 = 1 → m % 32768 < 10922 → (0x8a0008080200000000000808880808000a0000088000880000000a0880080000880008088202880802000a0008000000880008088200800002000808800800000a000800820000080000080888080800080008008040880002000a08800800008a000800820080080a00080808000800080008008200880002000a08800008000a0008000200000800000808880008000a0000008240880002000208080800008a000808820088080a000a0800000800080008008200080002000a08000808000a000800800000080a000808880008000a0008008040880802000a08000808008a000808800008000a000a080800080008000800800008000a000a0880080800820008088000000800000a0888000800020008008000880002000a082808000088000808820008080a000a0808000800880008088000000002000800800808000a000800800000080a000800880808000800080080408008020008088800080088000808820008080a0008080800080008000800800080000a000808800808008a000808020000080a00080888000800080008000040880802000a080808080088800008820088080a0008080000080088000008820000000a000808800808008a000808000000080a00080800080800080008008040880802000a08880808008a000808820008000a0008080000080080000808800088000a080a08800808008a0008080200000008000808880808008a0008008000880802000a08a8080000880008088200880000000a0000000000880008088a00800002000808800808000a000808820000080800080888080800080008008040880802000a08880000000a000800820080000a00080808000808080008008200880002000a08800008000a0008080200800808000808880808000a0000008040880802000208080000008a000808820088080a000 : ℕ).testBit (m % 32768 / 2) = true → m % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → m % 81 ≠ 10 → ∃ k : ℕ, collatz^[k] m = 1

def H2 : Prop := ∀ m : ℕ, 2 ^ 76 ≤ m → m % 2 = 1 → 10922 ≤ m % 32768 → m % 32768 < 21844 → (0x40040100040444000400450004044100000405000500040004000000040041004000050004044404040045000404410000040500040444000400040000000020440401000504040404004540000401004004050005000000040044000404410000040500040440040400450005044000000405000404000404000400000040204404010005044004040045000404410000000500050400000400400004044000440005000504400404004500040441000000000004044404040005000000400044000000050450040400440004044101440004000500000400004400040441004000010004044004000005000400410000040000040444040400040044004020440001000504400004000500040441004000050004040400040044000400410044000100050440000400050004000100000400000404440004000500000040204400010001044400040045000404410044040500050400000400440004004100040001000504000404000500040040000004450004040400040005000400402004040100050440000400450004044100440005000504040004004000040040000400050005044004040045000404400000040000040404000400010004004000440001000504540400004400040441004404050005000400040040000404400004000100040440044400040004004000000405000400040404000500040040204004010005044400040044000404410040040500040004000400000004004000440005000404400404004500040401000004050004044400040005000000002044040100050404040400444004040100400405000400040004004400000441000400050004044004040045000404000000040500040400040400050000004020440405000504400404004500040441000004050004040400040040000404400044000500050440040400 : ℕ).testBit ((m % 32768 - 10922) / 2) = true → m % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → m % 81 ≠ 10 → ∃ k : ℕ, collatz^[k] m = 1

def H3 : Prop := ∀ m : ℕ, 2 ^ 76 ≤ m → m % 2 = 1 → 21844 ≤ m % 32768 → (0x282000002000200020020800200008002822002020002800202208000020280020202020200028002002000020200800282000002002280020220020200028002820200020000800200200002000280028220020200208002022080000200000202020202000080020020002200008002820a02000022000202208002020280028002000200200002022000000000800280200202000200020020800002028002000202020002000200201022020080020222000200220002022080000202800200020002000000020020002000028002822002020022800202008000020280020222000200020000002010220200800282020202002200000200802002028002000000020022000002208000000280028220020200228002020000000202800202020202000200000020102202008002822002020022800202208000000280020200000200200002022000220002800282200202002280020200800002008002022202020002800000200022000000028228020000220002022080a200000002800000020022000202208020000280020220020000228002002080000200800202220202000200020020102200008002822000000002800200208020000280020222000200020002022080220002800282200202002280020000800002008002022200020002800000200022000080028202000000228002022080220202800282000002000200020220802200028002820002020022800200200000020280020202000200028002002010028200800282000002002280020220000200028002820200020000000202208022000280028220020200208002022000020200000202020002000280020020002200008002820a02000022800202208002020280028002000200200002022080200000800200200202000200020020000002028002020282020002000200201 : ℕ).testBit ((m % 32768 - 21844) / 2) = true → m % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → m % 81 ≠ 10 → ∃ k : ℕ, collatz^[k] m = 1

def H4 : Prop := ∀ m : ℕ, 2 ^ 68 ≤ m → m < 2 ^ 76 → m % 2 = 1 → (3 * 2 ^ 67 < m → m % 3 ≠ 2) → (9 * 2 ^ 68 + 5 ≤ 8 * m → m % 9 ≠ 4) → (81 * 2 ^ 68 + 73 ≤ 64 * m → m % 81 ≠ 10) → (2 ^ 70 ≤ 3 * m → m % 8 ≠ 1) → ∃ k : ℕ, collatz^[k] m = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006577_R2.H2 := by
  intro h1 h2 h3 h4 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hodd hge68
    by_cases hlt76 : m < 2 ^ 76
    · by_cases c3 : 3 * 2 ^ 67 < m → m % 3 ≠ 2
      · by_cases c9 : 9 * 2 ^ 68 + 5 ≤ 8 * m → m % 9 ≠ 4
        · by_cases c81 : 81 * 2 ^ 68 + 73 ≤ 64 * m → m % 81 ≠ 10
          · by_cases c8 : 2 ^ 70 ≤ 3 * m → m % 8 ≠ 1
            · exact h4 m hge68 hlt76 hodd c3 c9 c81 c8
            · simp only [Classical.not_imp, not_ne_iff] at c8
              obtain ⟨m', hm'lt, hm'odd, hm'68, hm'eq⟩ := step_mod8_1 c8.2 c8.1
              obtain ⟨k, hk⟩ := ih m' hm'lt hm'odd hm'68
              exact ⟨k + 3, by rw [Function.iterate_add_apply, hm'eq, hk]⟩
          · simp only [Classical.not_imp, not_ne_iff] at c81
            obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod81 hodd c81.2 c81.1
            exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
        · simp only [Classical.not_imp, not_ne_iff] at c9
          obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod9 hodd c9.2 c9.1
          exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
      · simp only [Classical.not_imp, not_ne_iff] at c3
        obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod3 hodd c3.2 c3.1
        exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
    · have hge76 : 2 ^ 76 ≤ m := by omega
      by_cases hm3 : m % 3 = 2
      · obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod3 hodd hm3 (by omega)
        exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
      · by_cases hm9 : m % 9 = 4
        · obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod9 hodd hm9 (by omega)
          exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
        · by_cases hm81 : m % 81 = 10
          · obtain ⟨p, hplt, hpodd, hp68, hpeq, hpne⟩ := pred_mod81 hodd hm81 (by omega)
            exact reach_of_pred hpeq (ih p hplt hpodd hp68) hpne
          · have hm9_mem : m % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) := by
              have hdiv := Nat.div_add_mod m 9
              have hlt9 : m % 9 < 9 := Nat.mod_lt _ (by decide)
              have hcases : m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 3 ∨ m % 9 = 6 ∨ m % 9 = 7 := by omega
              rcases hcases with h | h | h | h | h <;> simp [h]
            let r := m % 32768
            let q := m / 32768
            have hq : 2 ^ 61 ≤ q := by dsimp [q]; omega
            have hmq : 32768 * q + r = m := by dsimp [r, q]; omega
            have hi : r / 2 < 16384 := by dsimp [r]; omega
            have hr_eq : 2 * (r / 2) + 1 = r := by dsimp [r]; omega
            have hok := List.all_eq_true.mp odd_descend_ok (r / 2) (List.mem_range.mpr hi)
            rw [hr_eq] at hok
            rcases Bool.or_eq_true _ _ |>.mp hok with hdesc | hmask
            · obtain ⟨s, _, hlt, hodd', hge'⟩ := canDescendOdd_sound r 55 32768 r q hq hdesc
              rw [hmq] at hlt hodd' hge'
              obtain ⟨k, hk⟩ := ih (collatz^[s] m) hlt hodd' hge'
              exact ⟨k + s, by rw [Function.iterate_add_apply, hk]⟩
            · dsimp [maskTest] at hmask
              split_ifs at hmask with hs1 hs2
              · have hr1 : r < 10922 := by omega
                change mask1.testBit (r / 2) = true at hmask
                exact h1 m hge76 hodd hr1 hmask hm9_mem hm81
              · have hr1 : 10922 ≤ r := by omega
                have hr2 : r < 21844 := by omega
                have hidx : (r - 10922) / 2 = r / 2 - 5461 := by omega
                rw [← hidx] at hmask
                exact h2 m hge76 hodd hr1 hr2 hmask hm9_mem hm81
              · have hr2 : 21844 ≤ r := by omega
                have hidx : (r - 21844) / 2 = r / 2 - 10922 := by omega
                rw [← hidx] at hmask
                exact h3 m hge76 hodd hr2 hmask hm9_mem hm81

end OMA.R_oeis_a006577_R2_H2_R1
