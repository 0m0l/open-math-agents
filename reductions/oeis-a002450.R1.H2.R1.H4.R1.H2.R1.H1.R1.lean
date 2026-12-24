import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H1` modulo `2^24 = 16777216`

Lifting the 76 residue classes modulo `2^17 = 131072` in `oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H1` by
7 more 2-adic bits (`128` lifts each, `9728` classes modulo `16,777,216`):
* `3742` classes (`38.47%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `5986` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 76 mod-131072 classes (`[19, 19, 19, 19]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1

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
    ∀ s ∈ ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ), ∀ q ∈ List.range 128,
      (0x6d6075447d636d4465635524694774434a3ba21b6b03aa23eb1b6a232b1aa923f5ffd771f7ff75f3e53ff37ff5f3f77320020280220022820200028222800202fd7cfddcfd7ff5dc7dffdd7cf94ffcdffddcfd7ff5dc7dffdd7cf94ffcdffd7cbe7eee7ebffaee3effeebe7ca7fe6ffe8db511958d5491a51dd10db581d511f5f3e53ff37ff5f3f773f5ffd771f7ff75ffff7fff6fffffff7fffffff7df7ff7f21b6b03aa23eb1b6a232b1aa9234a3ba886dac0ea88fac6da88cac6aa48d28eeffdfffffdfffdbffffffdfffffffdf7dffffdfffffffdf7dffdfffffdfffdbffeebe7ca7fe6ffebe7eee7ebffaee3eff771f7ff75f3e53ff37ff5f3f773f5ffde886dac0ea88fac6da88cac6aa48d28e74436d6075447d636d44656355246947f773f5ffd771f7ff75f3e53ff37ff5f3 : ℕ).testBit (([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ), ∀ q ∈ List.range 128,
      (0xfffffffffffff7ffffffffffffffffffdb511958d5491a51dd10db581d511f58dfffdbffffffdfffffffdf7dffdfffff450004044004050044004504040005043f773f5ffd771f7ff75f3e53ff37ff5f8fbffbaf9f29ff9bffaf9fbb9faffebb774436d6075447d636d4465635524694ffd7cfddcfd7ff5dc7dffdd7cf94ffcd088a00080880080a0088008a0808000aee7ebffaee3effeebe7ca7fe6ffebe7eff7df7ff7fffff7fff6fffffff7fffff01141010001411140010110010140110635524694774436d6075447d636d44657fff6fffffff7fffffff7df7ff7fffffb03aa23eb1b6a232b1aa9234a3ba21b6ff7fffff7fff6fffffff7fffffff7df77ff75f3e53ff37ff5f3f773f5ffd771f000404400405004400450404000504458000a088a00080880080a0088008a080 : ℕ).testBit (([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ), ∀ q ∈ List.range 128,
      (0x228202000282228002022002028022dffdd7cf94ffcdffd7cfddcfd7ff5dc7dd10db581d511f58db511958d5491a51d771f7ff75f3e53ff37ff5f3f773f5ff74436d6075447d636d4465635524694744004504040005044500040440040500774436d6075447d636d4465635524694fffffdfffffffdf7dffdfffffdfffdbfffd7cfddcfd7ff5dc7dffdd7cf94ffcd48d28ee886dac0ea88fac6da88cac6aaf7dffdfffffdfffdbffffffdfffffffdb1aa9234a3ba21b6b03aa23eb1b6a232fffffdffffffffffffffffffffffffff773f5ffd771f7ff75f3e53ff37ff5f3fb1aa9234a3ba21b6b03aa23eb1b6a232d7ff5dc7dffdd7cf94ffcdffd7cfddcffbefbffbfffffbfffb7ffffffbffffff802200228202000282228002022002025dc7dffdd7cf94ffcdffd7cfddcfd7ff : ℕ).testBit (([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ), ∀ q ∈ List.range 128,
      (0x9faffebb8fbffbaf9f29ff9bffaf9fbb774436d6075447d636d4465635524694f5dc7dffdd7cf94ffcdffd7cfddcfd7f7ebffaee3effeebe7ca7fe6ffebe7eee3f5ffd771f7ff75f3e53ff37ff5f3f773e53ff37ff5f3f773f5ffd771f7ff75fa7fe6ffebe7eee7ebffaee3effeebe7c000282228002022002028022002282028db511958d5491a51dd10db581d511f5405004400450404000504450004044008ee886dac0ea88fac6da88cac6aa48d2d636d4465635524694774436d6075447fdfffffdfffdbffffffdfffffffdf7dfc6aa48d28ee886dac0ea88fac6da88ca4ffcdffd7cfddcfd7ff5dc7dffdd7cf90808000a088a00080880080a0088008aeffeebe7ca7fe6ffebe7eee7ebffaee3fd7ff5dc7dffdd7cf94ffcdffd7cfddcbffbfffffbfffb7ffffffbfffffffbef : ℕ).testBit (([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem split_76 :
    ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395, 6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191, 20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767, 22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ) =
      ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] ++ [6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191]) ++
      ([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] ++ [22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`19` mod-131072 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ) →
    (0x6d6075447d636d4465635524694774434a3ba21b6b03aa23eb1b6a232b1aa923f5ffd771f7ff75f3e53ff37ff5f3f77320020280220022820200028222800202fd7cfddcfd7ff5dc7dffdd7cf94ffcdffddcfd7ff5dc7dffdd7cf94ffcdffd7cbe7eee7ebffaee3effeebe7ca7fe6ffe8db511958d5491a51dd10db581d511f5f3e53ff37ff5f3f773f5ffd771f7ff75ffff7fff6fffffff7fffffff7df7ff7f21b6b03aa23eb1b6a232b1aa9234a3ba886dac0ea88fac6da88cac6aa48d28eeffdfffffdfffdbffffffdfffffffdf7dffffdfffffffdf7dffdfffffdfffdbffeebe7ca7fe6ffebe7eee7ebffaee3eff771f7ff75f3e53ff37ff5f3f773f5ffde886dac0ea88fac6da88cac6aa48d28e74436d6075447d636d44656355246947f773f5ffd771f7ff75f3e53ff37ff5f3 : ℕ).testBit (([4095, 4347, 4351, 4575, 4583, 4591, 4607, 4839, 4847, 4863, 5119, 5351, 5359, 5887, 6111, 6139, 6143, 6383, 6395] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`19` mod-131072 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ) →
    (0xfffffffffffff7ffffffffffffffffffdb511958d5491a51dd10db581d511f58dfffdbffffffdfffffffdf7dffdfffff450004044004050044004504040005043f773f5ffd771f7ff75f3e53ff37ff5f8fbffbaf9f29ff9bffaf9fbb9faffebb774436d6075447d636d4465635524694ffd7cfddcfd7ff5dc7dffdd7cf94ffcd088a00080880080a0088008a0808000aee7ebffaee3effeebe7ca7fe6ffebe7eff7df7ff7fffff7fff6fffffff7fffff01141010001411140010110010140110635524694774436d6075447d636d44657fff6fffffff7fffffff7df7ff7fffffb03aa23eb1b6a232b1aa9234a3ba21b6ff7fffff7fff6fffffff7fffffff7df77ff75f3e53ff37ff5f3f773f5ffd771f000404400405004400450404000504458000a088a00080880080a0088008a080 : ℕ).testBit (([6399, 6623, 6655, 6887, 6895, 6911, 7135, 7151, 7167, 7407, 7419, 7423, 7647, 7663, 7679, 7919, 7935, 8175, 8191] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`19` mod-131072 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ) →
    (0x228202000282228002022002028022dffdd7cf94ffcdffd7cfddcfd7ff5dc7dd10db581d511f58db511958d5491a51d771f7ff75f3e53ff37ff5f3f773f5ff74436d6075447d636d4465635524694744004504040005044500040440040500774436d6075447d636d4465635524694fffffdfffffffdf7dffdfffffdfffdbfffd7cfddcfd7ff5dc7dffdd7cf94ffcd48d28ee886dac0ea88fac6da88cac6aaf7dffdfffffdfffdbffffffdfffffffdb1aa9234a3ba21b6b03aa23eb1b6a232fffffdffffffffffffffffffffffffff773f5ffd771f7ff75f3e53ff37ff5f3fb1aa9234a3ba21b6b03aa23eb1b6a232d7ff5dc7dffdd7cf94ffcdffd7cfddcffbefbffbfffffbfffb7ffffffbffffff802200228202000282228002022002025dc7dffdd7cf94ffcdffd7cfddcfd7ff : ℕ).testBit (([20479, 20719, 20731, 20735, 20959, 20967, 20975, 20991, 21231, 21247, 21503, 21743, 21759, 21983, 22247, 22271, 22523, 22527, 22767] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`19` mod-131072 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ) →
    (0x9faffebb8fbffbaf9f29ff9bffaf9fbb774436d6075447d636d4465635524694f5dc7dffdd7cf94ffcdffd7cfddcfd7f7ebffaee3effeebe7ca7fe6ffebe7eee3f5ffd771f7ff75f3e53ff37ff5f3f773e53ff37ff5f3f773f5ffd771f7ff75fa7fe6ffebe7eee7ebffaee3effeebe7c000282228002022002028022002282028db511958d5491a51dd10db581d511f5405004400450404000504450004044008ee886dac0ea88fac6da88cac6aa48d2d636d4465635524694774436d6075447fdfffffdfffdbffffffdfffffffdf7dfc6aa48d28ee886dac0ea88fac6da88ca4ffcdffd7cfddcfd7ff5dc7dffdd7cf90808000a088a00080880080a0088008aeffeebe7ca7fe6ffebe7eee7ebffaee3fd7ff5dc7dffdd7cf94ffcdffd7cfddcbffbfffffbfffb7ffffffbfffffffbef : ℕ).testBit (([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 131072 + 131072 * (n / 131072 % 128) = n % 2 ^ 24 := by omega
  have hq : n / 131072 % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_76] at hr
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

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1
