import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H4` modulo `2^24 = 16777216`

Lifting the 76 residue classes modulo `2^17 = 131072` in `oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H4` by
7 more 2-adic bits (`128` lifts each, `9728` classes modulo `16,777,216`):
* `3991` classes (`41.03%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `5737` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 76 mod-131072 classes (`[19, 19, 19, 19]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1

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
    ∀ s ∈ ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ), ∀ q ∈ List.range 128,
      (0x447d636d4465635524694774436d607588a00080880080a0088008a0808000a05ffd771f7ff75f3e53ff37ff5f3f773fc0ea88fac6da88cac6aa48d28ee886daac0ea88fac6da88cac6aa48d28ee886da3ba21b6b03aa23eb1b6a232b1aa923428ee886dac0ea88fac6da88cac6aa48dfcdffd7cfddcfd7ff5dc7dffdd7cf94fa0088008a0808000a088a00080880080ebe7eee7ebffaee3effeebe7ca7fe6ffeffeebe7ca7fe6ffebe7eee7ebffaee3f9bffaf9fbb9faffebb8fbffbaf9f29febb8fbffbaf9f29ff9bffaf9fbb9faffb6a232b1aa9234a3ba21b6b03aa23eb1fdd7cf94ffcdffd7cfddcfd7ff5dc7dfc7dffdd7cf94ffcdffd7cfddcfd7ff5d450404000504450004044004050044007ff5dc7dffdd7cf94ffcdffd7cfddcfdcf94ffcdffd7cfddcfd7ff5dc7dffdd7 : ℕ).testBit (([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ), ∀ q ∈ List.range 128,
      (0xfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffac0ea88fac6da88cac6aa48d28ee886d0020220020280220022820200028222801100114101000141114001011001014f773f5ffd771f7ff75f3e53ff37ff5f321b6b03aa23eb1b6a232b1aa9234a3baffffffffffffffffffffffffffffffffddcfd7ff5dc7dffdd7cf94ffcdffd7cfeee7ebffaee3effeebe7ca7fe6ffebe7ebe7ca7fe6ffebe7eee7ebffaee3effee6ffebe7eee7ebffaee3effeebe7ca7f2002282020002822280020220020280214111400101100101401100114101000dac0ea88fac6da88cac6aa48d28ee8861a51dd10db581d511f58db511958d549fdd7cf94ffcdffd7cfddcfd7ff5dc7dffaee3effeebe7ca7fe6ffebe7eee7ebf20020280220022820200028222800202 : ℕ).testBit (([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ), ∀ q ∈ List.range 128,
      (0xf3e53ff37ff5f3f773f5ffd771f7ff7535524694774436d6075447d636d44656fffffefbeffefffffefffedffffffeffc7dffdd7cf94ffcdffd7cfddcfd7ff5d22280020220020280220022820200028dc7dffdd7cf94ffcdffd7cfddcfd7ff5bfffffbfffb7ffffffbfffffffbefbff008a0808000a088a00080880080a0088fffb7ffffffbfffffffbefbffbfffffb5447d636d4465635524694774436d60729ff9bffaf9fbb9faffebb8fbffbaf9fb581d511f58db511958d5491a51dd10debe7ca7fe6ffebe7eee7ebffaee3effe20220020280220022820200028222800eee7ebffaee3effeebe7ca7fe6ffebe780080a0088008a0808000a088a0008083e53ff37ff5f3f773f5ffd771f7ff75f6d4465635524694774436d6075447d63fffffbefbffbfffffbfffb7ffffffbff : ℕ).testBit (([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879] : List ℕ), ∀ q ∈ List.range 128,
      (0xfffdffffffffffffffffffffffffffff22280020220020280220022820200028fff7fffffff7df7ff7fffff7fff6ffffdc7dffdd7cf94ffcdffd7cfddcfd7ff57ff75f3e53ff37ff5f3f773f5ffd771fc0ea88fac6da88cac6aa48d28ee886da44004050044004504040005044500040ffefffffffefbeffefffffefffedffff20200028222800202200202802200228ffffdfffdbffffffdfffffffdf7dffdf28ee886dac0ea88fac6da88cac6aa48dd636d4465635524694774436d60754479bffaf9fbb9faffebb8fbffbaf9f29ffd6075447d636d4465635524694774436ff5f3f773f5ffd771f7ff75f3e53ff375491a51dd10db581d511f58db511958deb1b6a232b1aa9234a3ba21b6b03aa236d6075447d636d446563552469477443ff37ff5f3f773f5ffd771f7ff75f3e53 : ℕ).testBit (([121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem split_76 :
    ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443, 104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495, 118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831, 121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879] : List ℕ) =
      ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] ++ [104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495]) ++
      ([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] ++ [121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`19` mod-131072 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ) →
    (0x447d636d4465635524694774436d607588a00080880080a0088008a0808000a05ffd771f7ff75f3e53ff37ff5f3f773fc0ea88fac6da88cac6aa48d28ee886daac0ea88fac6da88cac6aa48d28ee886da3ba21b6b03aa23eb1b6a232b1aa923428ee886dac0ea88fac6da88cac6aa48dfcdffd7cfddcfd7ff5dc7dffdd7cf94fa0088008a0808000a088a00080880080ebe7eee7ebffaee3effeebe7ca7fe6ffeffeebe7ca7fe6ffebe7eee7ebffaee3f9bffaf9fbb9faffebb8fbffbaf9f29febb8fbffbaf9f29ff9bffaf9fbb9faffb6a232b1aa9234a3ba21b6b03aa23eb1fdd7cf94ffcdffd7cfddcfd7ff5dc7dfc7dffdd7cf94ffcdffd7cfddcfd7ff5d450404000504450004044004050044007ff5dc7dffdd7cf94ffcdffd7cfddcfdcf94ffcdffd7cfddcfd7ff5dc7dffdd7 : ℕ).testBit (([90111, 102399, 102639, 102651, 102879, 102887, 102895, 102911, 103151, 103167, 103391, 103423, 103655, 103663, 103679, 104167, 104191, 104415, 104443] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`19` mod-131072 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ) →
    (0xfffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffac0ea88fac6da88cac6aa48d28ee886d0020220020280220022820200028222801100114101000141114001011001014f773f5ffd771f7ff75f3e53ff37ff5f321b6b03aa23eb1b6a232b1aa9234a3baffffffffffffffffffffffffffffffffddcfd7ff5dc7dffdd7cf94ffcdffd7cfeee7ebffaee3effeebe7ca7fe6ffebe7ebe7ca7fe6ffebe7eee7ebffaee3effee6ffebe7eee7ebffaee3effeebe7ca7f2002282020002822280020220020280214111400101100101401100114101000dac0ea88fac6da88cac6aa48d28ee8861a51dd10db581d511f58db511958d549fdd7cf94ffcdffd7cfddcfd7ff5dc7dffaee3effeebe7ca7fe6ffebe7eee7ebf20020280220022820200028222800202 : ℕ).testBit (([104447, 104687, 104699, 104703, 104927, 104943, 104959, 105191, 105199, 105215, 105439, 105471, 105711, 105727, 105967, 105983, 106235, 106239, 106495] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`19` mod-131072 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ) →
    (0xf3e53ff37ff5f3f773f5ffd771f7ff7535524694774436d6075447d636d44656fffffefbeffefffffefffedffffffeffc7dffdd7cf94ffcdffd7cfddcfd7ff5d22280020220020280220022820200028dc7dffdd7cf94ffcdffd7cfddcfd7ff5bfffffbfffb7ffffffbfffffffbefbff008a0808000a088a00080880080a0088fffb7ffffffbfffffffbefbffbfffffb5447d636d4465635524694774436d60729ff9bffaf9fbb9faffebb8fbffbaf9fb581d511f58db511958d5491a51dd10debe7ca7fe6ffebe7eee7ebffaee3effe20220020280220022820200028222800eee7ebffaee3effeebe7ca7fe6ffebe780080a0088008a0808000a088a0008083e53ff37ff5f3f773f5ffd771f7ff75f6d4465635524694774436d6075447d63fffffbefbffbfffffbfffb7ffffffbff : ℕ).testBit (([118783, 119023, 119035, 119039, 119263, 119271, 119279, 119295, 119535, 119551, 119807, 120039, 120047, 120063, 120319, 120551, 120575, 120799, 120831] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`19` mod-131072 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879] : List ℕ) →
    (0xfffdffffffffffffffffffffffffffff22280020220020280220022820200028fff7fffffff7df7ff7fffff7fff6ffffdc7dffdd7cf94ffcdffd7cfddcfd7ff57ff75f3e53ff37ff5f3f773f5ffd771fc0ea88fac6da88cac6aa48d28ee886da44004050044004504040005044500040ffefffffffefbeffefffffefffedffff20200028222800202200202802200228ffffdfffdbffffffdfffffffdf7dffdf28ee886dac0ea88fac6da88cac6aa48dd636d4465635524694774436d60754479bffaf9fbb9faffebb8fbffbaf9f29ffd6075447d636d4465635524694774436ff5f3f773f5ffd771f7ff75f3e53ff375491a51dd10db581d511f58db511958deb1b6a232b1aa9234a3ba21b6b03aa236d6075447d636d446563552469477443ff37ff5f3f773f5ffd771f7ff75f3e53 : ℕ).testBit (([121083, 121087, 121311, 121327, 121343, 121575, 121583, 121599, 121839, 121855, 122095, 122111, 122335, 122351, 122367, 122619, 122623, 122875, 122879] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1.H4 := by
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

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H4_R1
