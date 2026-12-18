import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H3` modulo `2^24 = 16777216`

Lifting the 106 residue classes modulo `2^18 = 262144` in `oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H3` by
6 more 2-adic bits (`64` lifts each, `6784` classes modulo `16,777,216`):
* `2672` classes (`39.39%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `4112` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 106 mod-262144 classes (`[27, 27, 26, 26]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H3_R1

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

private lemma forward_descent_24 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 24) 25 0 1 (n % 2 ^ 24) = true) :
    ∃ k : ℕ, collatz^[k] n < n := by
  let b := n % 2 ^ 24
  let q := n / 2 ^ 24
  have hn : 2 ^ 24 * q + b = n := Nat.div_add_mod n (2 ^ 24)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 24 b 25 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (24 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (24 - j') = 24 by omega]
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
    ∀ s ∈ ([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783] : List ℕ), ∀ q ∈ List.range 64,
      (0xb22032b0228230a045046141644065600461416440656045a6e3ebe6eae7ca6fa08c282c880cac08d371f5f37573e5378faf9bab9f29be9b573e537d371f5f3729be9b8faf9bab9f4406560450461416f37573e537d371f50195811411850591d7cdd5cf94df4dc7e3ebe6eae7ca6fa66df7ff7f7fff7fffffbfbfffbfffb6fbb9f29be9b8faf9baffffff7fffffffff9f29be9b8faf9bab1411850591019581dffdfdfffdfffdb7ffffffffffffdfffa6e3ebe6eae7ca6f37d371f5f37573e518505910195811415cf94df4dc7d7cddefffedbeffefefff : ℕ).testBit (([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903] : List ℕ), ∀ q ∈ List.range 64,
      (0xb0228230a0b22032dc7d7cdd5cf94df49be9b8faf9bab9f261416440656045049be9b8faf9bab9f2f5f37573e537d371ffdfdfffdfffdb7d573e537d371f5f379bab9f29be9b8faf81141185059101950656045046141644cf94df4dc7d7cdd55604504614164406f7ff7f7fff7fff6d406560450461416437d371f5f37573e53e537d371f5f37572032b0228230a0b29f29be9b8faf9bab6eae7ca6fa6e3ebe5046141644065604ffdb7dffdfdfffdf7dffdfdfffdfffdb4df4dc7d7cdd5cf9ffffffffffffffff6df7ff7f7fff7fffffb6fbffbfbfffbf : ℕ).testBit (([148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551] : List ℕ), ∀ q ∈ List.range 64,
      (0xbfffbfffb6fbffbffffbfffb6fbffbfb4065604504614164ffdb7dffdfdfffdfb8faf9bab9f29be9bfffbfffb6fbffbfdf4dc7d7cdd5cf94537d371f5f37573eab9f29be9b8faf9b9f29be9b8faf9babc08a08c282c880ca573e537d371f5f37fa6e3ebe6eae7ca6fffffbffffffffff0461416440656045f7fff7fff6df7ff7db7dffdfdfffdfffbfbfffbfffb6fbff28230a0b22032b02b8faf9bab9f29be908a08c282c880cacab9f29be9b8faf9bcdd5cf94df4dc7d7f37573e537d371f571f5f37573e537d35059101958114118 : ℕ).testBit (([163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891] : List ℕ), ∀ q ∈ List.range 64,
      (0xfff6df7ff7f7fff7604504614164406573e537d371f5f375e6eae7ca6fa6e3eb958114118505910180cac08a08c282c8f4dc7d7cdd5cf94df9bab9f29be9b8fab0228230a0b22032a0b22032b02282302c880cac08a08c28faf9bab9f29be9b87d371f5f37573e536fbffbfbfffbfffbcdd5cf94df4dc7d729be9b8faf9bab9f08c282c880cac08ae9b8faf9bab9f29bffffffffffffffff32b0228230a0b220fbfffb6fbffbfbff8114118505910195ffedbeffefefffef537d371f5f37573e9f29be9b8faf9bab371f5f37573e537d : ℕ).testBit (([180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem split_106 :
    ([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783, 148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903, 163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551, 180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891] : List ℕ) =
      ([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783] ++ [148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903]) ++
      ([163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551] ++ [180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`27` mod-262144 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783] : List ℕ) →
    (0xb22032b0228230a045046141644065600461416440656045a6e3ebe6eae7ca6fa08c282c880cac08d371f5f37573e5378faf9bab9f29be9b573e537d371f5f3729be9b8faf9bab9f4406560450461416f37573e537d371f50195811411850591d7cdd5cf94df4dc7e3ebe6eae7ca6fa66df7ff7f7fff7fffffbfbfffbfffb6fbb9f29be9b8faf9baffffff7fffffffff9f29be9b8faf9bab1411850591019581dffdfdfffdfffdb7ffffffffffffdfffa6e3ebe6eae7ca6f37d371f5f37573e518505910195811415cf94df4dc7d7cddefffedbeffefefff : ℕ).testBit (([131143, 131355, 131399, 131867, 132123, 132127, 132379, 132415, 132655, 132891, 133183, 133447, 133915, 134171, 134427, 134447, 134471, 134687, 134703, 134939, 134943, 135199, 135215, 147487, 147739, 147775, 147783] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`27` mod-262144 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903] : List ℕ) →
    (0xb0228230a0b22032dc7d7cdd5cf94df49be9b8faf9bab9f261416440656045049be9b8faf9bab9f2f5f37573e537d371ffdfdfffdfffdb7d573e537d371f5f379bab9f29be9b8faf81141185059101950656045046141644cf94df4dc7d7cdd55604504614164406f7ff7f7fff7fff6d406560450461416437d371f5f37573e53e537d371f5f37572032b0228230a0b29f29be9b8faf9bab6eae7ca6fa6e3ebe5046141644065604ffdb7dffdfdfffdf7dffdfdfffdfffdb4df4dc7d7cdd5cf9ffffffffffffffff6df7ff7f7fff7fffffb6fbffbfbfffbf : ℕ).testBit (([148251, 148507, 148511, 148763, 149039, 149275, 149319, 149567, 149575, 149831, 150299, 150335, 150343, 150555, 150811, 150831, 150847, 150855, 151067, 151071, 151087, 151323, 151327, 163867, 163871, 163887, 163903] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`26` mod-262144 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551] : List ℕ) →
    (0xbfffbfffb6fbffbffffbfffb6fbffbfb4065604504614164ffdb7dffdfdfffdfb8faf9bab9f29be9bfffbfffb6fbffbfdf4dc7d7cdd5cf94537d371f5f37573eab9f29be9b8faf9b9f29be9b8faf9babc08a08c282c880ca573e537d371f5f37fa6e3ebe6eae7ca6fffffbffffffffff0461416440656045f7fff7fff6df7ff7db7dffdfdfffdfffbfbfffbfffb6fbff28230a0b22032b02b8faf9bab9f29be908a08c282c880cacab9f29be9b8faf9bcdd5cf94df4dc7d7f37573e537d371f571f5f37573e537d35059101958114118 : ℕ).testBit (([163911, 164123, 164399, 164635, 164891, 164895, 165147, 165191, 165423, 165659, 165951, 166207, 166215, 166683, 166719, 166727, 166939, 166943, 167195, 167239, 167471, 167967, 180255, 180271, 180507, 180551] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`26` mod-262144 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891] : List ℕ) →
    (0xfff6df7ff7f7fff7604504614164406573e537d371f5f375e6eae7ca6fa6e3eb958114118505910180cac08a08c282c8f4dc7d7cdd5cf94df9bab9f29be9b8fab0228230a0b22032a0b22032b02282302c880cac08a08c28faf9bab9f29be9b87d371f5f37573e536fbffbfbfffbfffbcdd5cf94df4dc7d729be9b8faf9bab9f08c282c880cac08ae9b8faf9bab9f29bffffffffffffffff32b0228230a0b220fbfffb6fbffbfbff8114118505910195ffedbeffefefffef537d371f5f37573e9f29be9b8faf9bab371f5f37573e537d : ℕ).testBit (([180783, 181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599, 183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095, 184351, 196635, 196639, 196655, 196679, 196891] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 262144 + 262144 * (n / 262144 % 64) = n % 2 ^ 24 := by omega
  have hq : n / 262144 % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_106] at hr
  simp only [List.mem_append] at hr
  rcases hr with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 262144) hs (n / 262144 % 64) hq with hm | hc
    · exact h1 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_1 (n % 262144) hs (n / 262144 % 64) hq with hm | hc
    · exact h2 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_2 (n % 262144) hs (n / 262144 % 64) hq with hm | hc
    · exact h3 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_3 (n % 262144) hs (n / 262144 % 64) hq with hm | hc
    · exact h4 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H3_R1
