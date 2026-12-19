import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H1` modulo `2^24 = 16777216`

Lifting the 76 residue classes modulo `2^17 = 131072` in `oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H1` by
7 more 2-adic bits (`128` lifts each, `9728` classes modulo `16,777,216`):
* `3887` classes (`39.96%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `5841` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 76 mod-131072 classes (`[19, 19, 19, 19]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1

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
    ∀ s ∈ ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ), ∀ q ∈ List.range 128,
      (0xf5dc7dffdd7cf94ffcdffd7cfddcfd7f7ca7fe6ffebe7eee7ebffaee3effeebe3f5ffd771f7ff75f3e53ff37ff5f3f774450004044004050044004504040005004000504450004044004050044004504088008a0808000a088a00080880080a07cf94ffcdffd7cfddcfd7ff5dc7dffdd35524694774436d6075447d636d4465688cac6aa48d28ee886dac0ea88fac6da7ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff34ffcdffd7cfddcfd7ff5dc7dffdd7cf98000a088a00080880080a0088008a080ebe7eee7ebffaee3effeebe7ca7fe6ffffff7fff6fffffff7fffffff7df7ff7ffffffff7df7ff7fffff7fff6fffffff7ac0ea88fac6da88cac6aa48d28ee886d6b03aa23eb1b6a232b1aa9234a3ba21bffd7cfddcfd7ff5dc7dffdd7cf94ffcd : ℕ).testBit (([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ), ∀ q ∈ List.range 128,
      (0xdb511958d5491a51dd10db581d511f588d28ee886dac0ea88fac6da88cac6aa4cfd7ff5dc7dffdd7cf94ffcdffd7cfddd7cf94ffcdffd7cfddcfd7ff5dc7dffdff9bffaf9fbb9faffebb8fbffbaf9f2991a51dd10db581d511f58db511958d54fffbefbffbfffffbfffb7ffffffbffff080a0088008a0808000a088a000808805635524694774436d6075447d636d446b1b6a232b1aa9234a3ba21b6b03aa23e7cf94ffcdffd7cfddcfd7ff5dc7dffddffffbfffffffbefbffbfffffbfffb7ff6ffebe7eee7ebffaee3effeebe7ca7fea00080880080a0088008a0808000a0887d636d4465635524694774436d6075445447d636d4465635524694774436d607dac0ea88fac6da88cac6aa48d28ee886fbfffb7ffffffbfffffffbefbffbffff3f773f5ffd771f7ff75f3e53ff37ff5f : ℕ).testBit (([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ), ∀ q ∈ List.range 128,
      (0x8000a088a00080880080a0088008a080ffffffffffffffffffffffffffffffff7dffdd7cf94ffcdffd7cfddcfd7ff5dc6aa48d28ee886dac0ea88fac6da88cace7ebffaee3effeebe7ca7fe6ffebe7ee8fac6da88cac6aa48d28ee886dac0ea8dd10db581d511f58db511958d5491a5103aa23eb1b6a232b1aa9234a3ba21b6bf3f773f5ffd771f7ff75f3e53ff37ff5ac6aa48d28ee886dac0ea88fac6da88cff75f3e53ff37ff5f3f773f5ffd771f748d28ee886dac0ea88fac6da88cac6aaebe7ca7fe6ffebe7eee7ebffaee3effe000a088a00080880080a0088008a0808771f7ff75f3e53ff37ff5f3f773f5ffda3ba21b6b03aa23eb1b6a232b1aa9234effeebe7ca7fe6ffebe7eee7ebffaee3fefffedffffffefffffffefbeffeffffe7ca7fe6ffebe7eee7ebffaee3effeeb : ℕ).testBit (([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ), ∀ q ∈ List.range 128,
      (0x29ff9bffaf9fbb9faffebb8fbffbaf9fffffffffffffffeffffffffffffffffff5ffd771f7ff75f3e53ff37ff5f3f7737d636d4465635524694774436d6075441011001014011001141010001411140088008a0808000a088a00080880080a00e7ebffaee3effeebe7ca7fe6ffebe7eeffffffbefbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffbfff880080a0088008a0808000a088a00080c0ea88fac6da88cac6aa48d28ee886daffffbfffffffbefbffbfffffbfffb7ff002022002028022002282020002822287ff5f3f773f5ffd771f7ff75f3e53ff3ffffffffffffffffffffffffffffffffb9faffebb8fbffbaf9f29ff9bffaf9fb524694774436d6075447d636d446563550004044004050044004504040005044511958d5491a51dd10db581d511f58db : ℕ).testBit (([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem split_76 :
    ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983, 10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775, 12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855, 26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ) =
      ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] ++ [10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775]) ++
      ([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] ++ [26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`19` mod-131072 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ) →
    (0xf5dc7dffdd7cf94ffcdffd7cfddcfd7f7ca7fe6ffebe7eee7ebffaee3effeebe3f5ffd771f7ff75f3e53ff37ff5f3f774450004044004050044004504040005004000504450004044004050044004504088008a0808000a088a00080880080a07cf94ffcdffd7cfddcfd7ff5dc7dffdd35524694774436d6075447d636d4465688cac6aa48d28ee886dac0ea88fac6da7ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff34ffcdffd7cfddcfd7ff5dc7dffdd7cf98000a088a00080880080a0088008a080ebe7eee7ebffaee3effeebe7ca7fe6ffffff7fff6fffffff7fffffff7df7ff7ffffffff7df7ff7fffff7fff6fffffff7ac0ea88fac6da88cac6aa48d28ee886d6b03aa23eb1b6a232b1aa9234a3ba21bffd7cfddcfd7ff5dc7dffdd7cf94ffcd : ℕ).testBit (([8443, 8679, 8687, 8703, 8935, 8943, 8955, 8959, 9183, 9215, 9447, 9455, 9467, 9471, 9695, 9703, 9727, 9967, 9983] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`19` mod-131072 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ) →
    (0xdb511958d5491a51dd10db581d511f588d28ee886dac0ea88fac6da88cac6aa4cfd7ff5dc7dffdd7cf94ffcdffd7cfddd7cf94ffcdffd7cfddcfd7ff5dc7dffdff9bffaf9fbb9faffebb8fbffbaf9f2991a51dd10db581d511f58db511958d54fffbefbffbfffffbfffb7ffffffbffff080a0088008a0808000a088a000808805635524694774436d6075447d636d446b1b6a232b1aa9234a3ba21b6b03aa23e7cf94ffcdffd7cfddcfd7ff5dc7dffddffffbfffffffbefbffbfffffbfffb7ff6ffebe7eee7ebffaee3effeebe7ca7fea00080880080a0088008a0808000a0887d636d4465635524694774436d6075445447d636d4465635524694774436d607dac0ea88fac6da88cac6aa48d28ee886fbfffb7ffffffbfffffffbefbffbffff3f773f5ffd771f7ff75f3e53ff37ff5f : ℕ).testBit (([10235, 10239, 10471, 10479, 10491, 10495, 10719, 10751, 10983, 10991, 11003, 11007, 11263, 11495, 11503, 11515, 11519, 11759, 11775] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`19` mod-131072 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ) →
    (0x8000a088a00080880080a0088008a080ffffffffffffffffffffffffffffffff7dffdd7cf94ffcdffd7cfddcfd7ff5dc6aa48d28ee886dac0ea88fac6da88cace7ebffaee3effeebe7ca7fe6ffebe7ee8fac6da88cac6aa48d28ee886dac0ea8dd10db581d511f58db511958d5491a5103aa23eb1b6a232b1aa9234a3ba21b6bf3f773f5ffd771f7ff75f3e53ff37ff5ac6aa48d28ee886dac0ea88fac6da88cff75f3e53ff37ff5f3f773f5ffd771f748d28ee886dac0ea88fac6da88cac6aaebe7ca7fe6ffebe7eee7ebffaee3effe000a088a00080880080a0088008a0808771f7ff75f3e53ff37ff5f3f773f5ffda3ba21b6b03aa23eb1b6a232b1aa9234effeebe7ca7fe6ffebe7eee7ebffaee3fefffedffffffefffffffefbeffeffffe7ca7fe6ffebe7eee7ebffaee3effeeb : ℕ).testBit (([12015, 12031, 24827, 25055, 25063, 25071, 25087, 25319, 25327, 25339, 25343, 25567, 25839, 25855, 26079, 26095, 26111, 26623, 26855] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`19` mod-131072 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ) →
    (0x29ff9bffaf9fbb9faffebb8fbffbaf9fffffffffffffffeffffffffffffffffff5ffd771f7ff75f3e53ff37ff5f3f7737d636d4465635524694774436d6075441011001014011001141010001411140088008a0808000a088a00080880080a00e7ebffaee3effeebe7ca7fe6ffebe7eeffffffbefbffbfffffbfffb7ffffffbfffffffffffffffffffffffffffffbfff880080a0088008a0808000a088a00080c0ea88fac6da88cac6aa48d28ee886daffffbfffffffbefbffbfffffbfffb7ff002022002028022002282020002822287ff5f3f773f5ffd771f7ff75f3e53ff3ffffffffffffffffffffffffffffffffb9faffebb8fbffbaf9f29ff9bffaf9fb524694774436d6075447d636d446563550004044004050044004504040005044511958d5491a51dd10db581d511f58db : ℕ).testBit (([26863, 26875, 26879, 27103, 27135, 27367, 27375, 27387, 27391, 27631, 27647, 27887, 27899, 28143, 28159, 28391, 28399, 28415, 41211] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1.H1 := by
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

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H1_R1
