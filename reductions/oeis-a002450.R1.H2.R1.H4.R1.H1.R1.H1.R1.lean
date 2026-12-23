import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1` modulo `2^24 = 16777216`

Lifting the 70 residue classes modulo `2^17 = 131072` in `oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H1` by
7 more 2-adic bits (`128` lifts each, `8960` classes modulo `16,777,216`):
* `3902` classes (`43.55%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `5058` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 70 mod-131072 classes (`[18, 18, 17, 17]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1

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
    ∀ s ∈ ([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791] : List ℕ), ∀ q ∈ List.range 128,
      (0x80080a0088008a0808000a088a0008088fac6da88cac6aa48d28ee886dac0ea804400450404000504450004044004050465635524694774436d6075447d636d4e3effeebe7ca7fe6ffebe7eee7ebffaefffffff7df7ff7fffff7fff6fffffff786dac0ea88fac6da88cac6aa48d28ee800282228002022002028022002282020b1aa9234a3ba21b6b03aa23eb1b6a232447d636d4465635524694774436d6075cac6aa48d28ee886dac0ea88fac6da88be7ca7fe6ffebe7eee7ebffaee3effee51dd10db581d511f58db511958d5491a00228202000282228002022002028022bffbaf9f29ff9bffaf9fbb9faffebb8f50445000404400405004400450404000dd7cf94ffcdffd7cfddcfd7ff5dc7dff40005044500040440040500440045040 : ℕ).testBit (([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ), ∀ q ∈ List.range 128,
      (0xff7fffffff7df7ff7fffff7fff6ffffffaee3effeebe7ca7fe6ffebe7eee7ebf200202802200228202000282228002029faffebb8fbffbaf9f29ff9bffaf9fbb0080880080a0088008a0808000a088a07ff5dc7dffdd7cf94ffcdffd7cfddcfd03aa23eb1b6a232b1aa9234a3ba21b6bfffdfffdbffffffdfffffffdf7dffdfffffefffffffefbeffefffffefffedfffac0ea88fac6da88cac6aa48d28ee886da0088008a0808000a088a00080880080df7dffdfffffdfffdbffffffdfffffff40010110010140110011410100014111ebe7ca7fe6ffebe7eee7ebffaee3effe5ffd771f7ff75f3e53ff37ff5f3f773ff7fff6fffffff7fffffff7df7ff7fffffdfffffffdf7dffdfffffdfffdbfffff22800202200202802200228202000282 : ℕ).testBit (([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ), ∀ q ∈ List.range 128,
      (0xffdfffffffffffffffffffffffffffff71f7ff75f3e53ff37ff5f3f773f5ffd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7dd7cf94ffcdffd7cfddcfd7ff5dc7dff1a51dd10db581d511f58db511958d5490ea88fac6da88cac6aa48d28ee886dac03aa23eb1b6a232b1aa9234a3ba21b6bfe6ffebe7eee7ebffaee3effeebe7ca735524694774436d6075447d636d446567fffffffffffffffffffffffffffffff808000a088a00080880080a0088008a05ffd771f7ff75f3e53ff37ff5f3f773f44500040440040500440045040400050636d4465635524694774436d6075447df5f3f773f5ffd771f7ff75f3e53ff37fa7fe6ffebe7eee7ebffaee3effeebe7c5635524694774436d6075447d636d446 : ℕ).testBit (([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ), ∀ q ∈ List.range 128,
      (0xea88fac6da88cac6aa48d28ee886dac0dd10db581d511f58db511958d5491a513effeebe7ca7fe6ffebe7eee7ebffaeeffdd7cf94ffcdffd7cfddcfd7ff5dc7ddfffffdfffdbffffffdfffffffdf7dff234a3ba21b6b03aa23eb1b6a232b1aa981d511f58db511958d5491a51dd10db5a88fac6da88cac6aa48d28ee886dac0ea3ba21b6b03aa23eb1b6a232b1aa9234447d636d4465635524694774436d6075fffffffffffffffffffffffffdffffff51dd10db581d511f58db511958d5491aa232b1aa9234a3ba21b6b03aa23eb1b68008a0808000a088a00080880080a008694774436d6075447d636d4465635524ffffffffffffff7fffffffffffffffffcac6aa48d28ee886dac0ea88fac6da88 : ℕ).testBit (([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ).findIdx (· == s) * 128 + q) = true ∨
        checkDropAux (s + 131072 * q) 25 0 1 (s + 131072 * q) = true := by
  decide +kernel

private theorem split_70 :
    ([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791, 2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839, 16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431, 18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ) =
      ([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791] ++ [2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839]) ++
      ([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] ++ [18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`18` mod-131072 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791] : List ℕ) →
    (0x80080a0088008a0808000a088a0008088fac6da88cac6aa48d28ee886dac0ea804400450404000504450004044004050465635524694774436d6075447d636d4e3effeebe7ca7fe6ffebe7eee7ebffaefffffff7df7ff7fffff7fff6fffffff786dac0ea88fac6da88cac6aa48d28ee800282228002022002028022002282020b1aa9234a3ba21b6b03aa23eb1b6a232447d636d4465635524694774436d6075cac6aa48d28ee886dac0ea88fac6da88be7ca7fe6ffebe7eee7ebffaee3effee51dd10db581d511f58db511958d5491a00228202000282228002022002028022bffbaf9f29ff9bffaf9fbb9faffebb8f50445000404400405004400450404000dd7cf94ffcdffd7cfddcfd7ff5dc7dff40005044500040440040500440045040 : ℕ).testBit (([239, 251, 487, 495, 511, 743, 751, 763, 991, 1007, 1023, 1255, 1263, 1279, 1503, 1511, 1767, 1791] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`18` mod-131072 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ) →
    (0xff7fffffff7df7ff7fffff7fff6ffffffaee3effeebe7ca7fe6ffebe7eee7ebf200202802200228202000282228002029faffebb8fbffbaf9f29ff9bffaf9fbb0080880080a0088008a0808000a088a07ff5dc7dffdd7cf94ffcdffd7cfddcfd03aa23eb1b6a232b1aa9234a3ba21b6bfffdfffdbffffffdfffffffdf7dffdfffffefffffffefbeffefffffefffedfffac0ea88fac6da88cac6aa48d28ee886da0088008a0808000a088a00080880080df7dffdfffffdfffdbffffffdfffffff40010110010140110011410100014111ebe7ca7fe6ffebe7eee7ebffaee3effe5ffd771f7ff75f3e53ff37ff5f3f773ff7fff6fffffff7fffffff7df7ff7fffffdfffffffdf7dffdfffffdfffdbfffff22800202200202802200228202000282 : ℕ).testBit (([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`17` mod-131072 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ) →
    (0xffdfffffffffffffffffffffffffffff71f7ff75f3e53ff37ff5f3f773f5ffd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7dd7cf94ffcdffd7cfddcfd7ff5dc7dff1a51dd10db581d511f58db511958d5490ea88fac6da88cac6aa48d28ee886dac03aa23eb1b6a232b1aa9234a3ba21b6bfe6ffebe7eee7ebffaee3effeebe7ca735524694774436d6075447d636d446567fffffffffffffffffffffffffffffff808000a088a00080880080a0088008a05ffd771f7ff75f3e53ff37ff5f3f773f44500040440040500440045040400050636d4465635524694774436d6075447df5f3f773f5ffd771f7ff75f3e53ff37fa7fe6ffebe7eee7ebffaee3effeebe7c5635524694774436d6075447d636d446 : ℕ).testBit (([16623, 16879, 16895, 17151, 17375, 17407, 17639, 17647, 17663, 17887, 17895, 17903, 17919, 18151, 18175, 18427, 18431] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`17` mod-131072 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 131072 ∈ ([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ) →
    (0xea88fac6da88cac6aa48d28ee886dac0dd10db581d511f58db511958d5491a513effeebe7ca7fe6ffebe7eee7ebffaeeffdd7cf94ffcdffd7cfddcfd7ff5dc7ddfffffdfffdbffffffdfffffffdf7dff234a3ba21b6b03aa23eb1b6a232b1aa981d511f58db511958d5491a51dd10db5a88fac6da88cac6aa48d28ee886dac0ea3ba21b6b03aa23eb1b6a232b1aa9234447d636d4465635524694774436d6075fffffffffffffffffffffffffdffffff51dd10db581d511f58db511958d5491aa232b1aa9234a3ba21b6b03aa23eb1b68008a0808000a088a00080880080a008694774436d6075447d636d4465635524ffffffffffffff7fffffffffffffffffcac6aa48d28ee886dac0ea88fac6da88 : ℕ).testBit (([18663, 18671, 18683, 18687, 18911, 18927, 18943, 19175, 19183, 19195, 19439, 19455, 19695, 19711, 19951, 19967, 20223] : List ℕ).findIdx (· == n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 131072 + 131072 * (n / 131072 % 128) = n % 2 ^ 24 := by omega
  have hq : n / 131072 % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_70] at hr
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

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1
