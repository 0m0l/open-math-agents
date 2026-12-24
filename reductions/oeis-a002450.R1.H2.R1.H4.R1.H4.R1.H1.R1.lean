import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H1` modulo `2^24 = 16777216`

Lifting the 75 residue classes modulo `2^17 = 131072` in `oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H1` by
7 more 2-adic bits (`128` lifts each, `9600` classes modulo `16,777,216`):
* `3561` classes (`37.09%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `6039` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 75 mod-131072 classes (`[19, 19, 19, 18]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1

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
    ∀ s ∈ ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ), ∀ q ∈ List.range 128,
      (0xaa48d28ee886dac0ea88fac6da88cac6bffbaf9f29ff9bffaf9fbb9faffebb8fffffbefbffbfffffbfffb7ffffffbfff020002822280020220020280220022825524694774436d6075447d636d446563f5dc7dffdd7cf94ffcdffd7cfddcfd7f1f7ff75f3e53ff37ff5f3f773f5ffd77450004044004050044004504040005047cf94ffcdffd7cfddcfd7ff5dc7dffddfffffff7df7ff7fffff7fff6fffffff711f58db511958d5491a51dd10db581d5fffefbeffefffffefffedffffffefffff9f29ff9bffaf9fbb9faffebb8fbffba0880080a0088008a0808000a088a0008511958d5491a51dd10db581d511f58db0044004504040005044500040440040575f3e53ff37ff5f3f773f5ffd771f7ffd636d4465635524694774436d6075447ffffffffffffffffffffffffffff7fff : ℕ).testBit (([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ), ∀ q ∈ List.range 128,
      (0xfffffefffffffffffffffffffffffffffdfffffffdf7dffdfffffdfffdbfffff1f7ff75f3e53ff37ff5f3f773f5ffd7714101000141114001011001014011001fdd7cf94ffcdffd7cfddcfd7ff5dc7df3aa23eb1b6a232b1aa9234a3ba21b6b0fbfffffffbefbffbfffffbfffb7fffff465635524694774436d6075447d636d46075447d636d4465635524694774436d773f5ffd771f7ff75f3e53ff37ff5f3f020280220022820200028222800202206075447d636d4465635524694774436d94774436d6075447d636d4465635524624694774436d6075447d636d44656355fffffffefbeffefffffefffedffffffefbfffffbfffb7ffffffbfffffffbefbf58d5491a51dd10db581d511f58db5119ee7ebffaee3effeebe7ca7fe6ffebe7ecdffd7cfddcfd7ff5dc7dffdd7cf94ff : ℕ).testBit (([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ), ∀ q ∈ List.range 128,
      (0x491a51dd10db581d511f58db511958d5bb9faffebb8fbffbaf9f29ff9bffaf9ffbfffffffbefbffbfffffbfffb7fffff75f3e53ff37ff5f3f773f5ffd771f7ffaa9234a3ba21b6b03aa23eb1b6a232b136d4465635524694774436d6075447d6ffffffffff7fffffffffffffffffffff8fac6da88cac6aa48d28ee886dac0ea8ffefffedffffffefffffffefbeffefff1b6a232b1aa9234a3ba21b6b03aa23ebffffffffffffffffffffffffffffeffffffbfffffffbefbffbfffffbfffb7fff86dac0ea88fac6da88cac6aa48d28ee81010001411140010110010140110011424694774436d6075447d636d44656355491a51dd10db581d511f58db511958d5447d636d4465635524694774436d6075fffff7fffffff7df7ff7fffff7fff6ff58d5491a51dd10db581d511f58db5119 : ℕ).testBit (([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ), ∀ q ∈ List.range 128,
      (0x10140110011410100014111400101100befbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffffffffffffb511958d5491a51dd10db581d511f58dffbfffffbfffb7ffffffbfffffffbefb36d4465635524694774436d6075447d6f7ff75f3e53ff37ff5f3f773f5ffd771faf9fbb9faffebb8fbffbaf9f29ff9bfffffffbfffffffbefbffbfffffbfffb7e3effeebe7ca7fe6ffebe7eee7ebffae1f58db511958d5491a51dd10db581d51fefffffffefbeffefffffefffedfffff10db581d511f58db511958d5491a51dd4450004044004050044004504040005000450404000504450004044004050044efffffffffffffffffffffffffffffffb8fbffbaf9f29ff9bffaf9fbb9faffeb4774436d6075447d636d446563552469 : ℕ).testBit (([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem split_75 :
    ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587, 14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671, 28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959, 31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ) =
      ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] ++ [14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671]) ++
      ([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] ++ [31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`19` mod-131072 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ) →
    (0xaa48d28ee886dac0ea88fac6da88cac6bffbaf9f29ff9bffaf9fbb9faffebb8fffffbefbffbfffffbfffb7ffffffbfff020002822280020220020280220022825524694774436d6075447d636d446563f5dc7dffdd7cf94ffcdffd7cfddcfd7f1f7ff75f3e53ff37ff5f3f773f5ffd77450004044004050044004504040005047cf94ffcdffd7cfddcfd7ff5dc7dffddfffffff7df7ff7fffff7fff6fffffff711f58db511958d5491a51dd10db581d5fffefbeffefffffefffedffffffefffff9f29ff9bffaf9fbb9faffebb8fbffba0880080a0088008a0808000a088a0008511958d5491a51dd10db581d511f58db0044004504040005044500040440040575f3e53ff37ff5f3f773f5ffd771f7ffd636d4465635524694774436d6075447ffffffffffffffffffffffffffff7fff : ℕ).testBit (([12287, 12527, 12539, 12767, 12783, 13031, 13039, 13055, 13311, 13543, 13551, 13791, 13823, 14055, 14079, 14331, 14335, 14575, 14587] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`19` mod-131072 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ) →
    (0xfffffefffffffffffffffffffffffffffdfffffffdf7dffdfffffdfffdbfffff1f7ff75f3e53ff37ff5f3f773f5ffd7714101000141114001011001014011001fdd7cf94ffcdffd7cfddcfd7ff5dc7df3aa23eb1b6a232b1aa9234a3ba21b6b0fbfffffffbefbffbfffffbfffb7fffff465635524694774436d6075447d636d46075447d636d4465635524694774436d773f5ffd771f7ff75f3e53ff37ff5f3f020280220022820200028222800202206075447d636d4465635524694774436d94774436d6075447d636d4465635524624694774436d6075447d636d44656355fffffffefbeffefffffefffedffffffefbfffffbfffb7ffffffbfffffffbefbf58d5491a51dd10db581d511f58db5119ee7ebffaee3effeebe7ca7fe6ffebe7ecdffd7cfddcfd7ff5dc7dffdd7cf94ff : ℕ).testBit (([14591, 14815, 14831, 14847, 15079, 15087, 15099, 15327, 15355, 15359, 15611, 15615, 15871, 16111, 16127, 16367, 16379, 16383, 28671] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`19` mod-131072 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ) →
    (0x491a51dd10db581d511f58db511958d5bb9faffebb8fbffbaf9f29ff9bffaf9ffbfffffffbefbffbfffffbfffb7fffff75f3e53ff37ff5f3f773f5ffd771f7ffaa9234a3ba21b6b03aa23eb1b6a232b136d4465635524694774436d6075447d6ffffffffff7fffffffffffffffffffff8fac6da88cac6aa48d28ee886dac0ea8ffefffedffffffefffffffefbeffefff1b6a232b1aa9234a3ba21b6b03aa23ebffffffffffffffffffffffffffffeffffffbfffffffbefbffbfffffbfffb7fff86dac0ea88fac6da88cac6aa48d28ee81010001411140010110010140110011424694774436d6075447d636d44656355491a51dd10db581d511f58db511958d5447d636d4465635524694774436d6075fffff7fffffff7df7ff7fffff7fff6ff58d5491a51dd10db581d511f58db5119 : ℕ).testBit (([28911, 28923, 29151, 29159, 29167, 29183, 29415, 29423, 29439, 29663, 29695, 29927, 29935, 29951, 30175, 30439, 30463, 30719, 30959] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`18` mod-131072 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ) →
    (0x10140110011410100014111400101100befbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffffffffffffb511958d5491a51dd10db581d511f58dffbfffffbfffb7ffffffbfffffffbefb36d4465635524694774436d6075447d6f7ff75f3e53ff37ff5f3f773f5ffd771faf9fbb9faffebb8fbffbaf9f29ff9bfffffffbfffffffbefbffbfffffbfffb7e3effeebe7ca7fe6ffebe7eee7ebffae1f58db511958d5491a51dd10db581d51fefffffffefbeffefffffefffedfffff10db581d511f58db511958d5491a51dd4450004044004050044004504040005000450404000504450004044004050044efffffffffffffffffffffffffffffffb8fbffbaf9f29ff9bffaf9fbb9faffeb4774436d6075447d636d446563552469 : ℕ).testBit (([31215, 31231, 31463, 31483, 31487, 31739, 31743, 31983, 31995, 31999, 32255, 32495, 32507, 32511, 32751, 32767, 45055, 45295] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 131072 + 131072 * (n / 131072 % 128) = n % 2 ^ 24 := by omega
  have hq : n / 131072 % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_75] at hr
  simp only [List.mem_append] at hr
  rcases hr with (hs | hs) | (hs | hs)
  · rcases chk_0 (n % 131072) hs (n / 131072 % 128) hq with hm | hc
    · exact h1 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_1 (n % 131072) hs (n / 131072 % 128) hq with hm | hc
    · exact h2 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_2 (n % 131072) hs (n / 131072 % 128) hq with hm | hc
    · exact h3 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc
  · rcases chk_3 (n % 131072) hs (n / 131072 % 128) hq with hm | hc
    · exact h4 n hn hodd hs hm
    · rw [hmod] at hc
      exact forward_descent_24 hc

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1
