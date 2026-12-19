import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H1.R1.H2.R1.H4` modulo `2^24 = 16777216`

Lifting the 102 residue classes modulo `2^18 = 262144` in `oeis-a002450.R1.H2.R1.H1.R1.H2.R1.H4` by
6 more 2-adic bits (`64` lifts each, `6528` classes modulo `16,777,216`):
* `2748` classes (`42.10%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `3780` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 102 mod-262144 classes (`[26, 26, 25, 25]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H4_R1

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
    ∀ s ∈ ([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627] : List ℕ), ∀ q ∈ List.range 64,
      (0x14164406560450461416440656045046164406560450461482c880cac08a08c2fefffedbeffefeff0591019581141185450461416440656019581141185059101f5f37573e537d37efffefffedbeffefffffbfffffffffffdf7ff7f7fff7fff6ca6fa6e3ebe6eae7d371f5f37573e5371185059101958114fedbeffefefffeffeffefefffefffedb7cdd5cf94df4dc7d411850591019581132b0228230a0b2200cac08a08c282c886fbffbfbfffbfffb7ca6fa6e3ebe6eae2c880cac08a08c280228230a0b22032b9bab9f29be9b8faf : ℕ).testBit (([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271] : List ℕ), ∀ q ∈ List.range 64,
      (0xbe6eae7ca6fa6e3eff6df7ff7f7fff7f880cac08a08c282cd5cf94df4dc7d7cdffffffffff7ffffffffbfffb6fbffbfb80cac08a08c282c837d371f5f37573e5d371f5f37573e53732b0228230a0b220f4dc7d7cdd5cf94d228230a0b22032b06eae7ca6fa6e3ebeffefffedbeffefefab9f29be9b8faf9bfff6df7ff7f7fff716440656045046141411850591019581dbeffefefffefffefdfffdfffdb7dffd4dc7d7cdd5cf94dff29be9b8faf9bab9dd5cf94df4dc7d7c5cf94df4dc7d7cddf4dc7d7cdd5cf94d1958114118505910 : ℕ).testBit (([217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139] : List ℕ), ∀ q ∈ List.range 64,
      (0x11411850591019588505910195811411fdfffdfffdb7dffd0591019581141185fbfffbfffb6fbffb64406560450461411019581141185059effefefffefffedb1958114118505910228230a0b22032b0ffdb7dffdfdfffdfa08c282c880cac08beffefefffefffedffffffff7fffffff0a0b22032b0228232b0228230a0b2203fdfdfffdfffdb7df9581141185059101e537d371f5f375737dffdfdfffdfffdb4df4dc7d7cdd5cf930a0b22032b02282c7d7cdd5cf94df4d9be9b8faf9bab9f2537d371f5f37573e : ℕ).testBit (([234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723] : List ℕ), ∀ q ∈ List.range 64,
      (0xdc7d7cdd5cf94df4cdd5cf94df4dc7d7f7fff6df7ff7f7ff7573e537d371f5f382c880cac08a08c2e9b8faf9bab9f29bd5cf94df4dc7d7cd6e3ebe6eae7ca6faffffffffffff7fff1141185059101958efffefffedbeffef50461416440656049bab9f29be9b8faff4dc7d7cdd5cf94dffdfffffffffffffe3ebe6eae7ca6fa694df4dc7d7cdd5cf910195811411850582c880cac08a08c2fffb6fbffbfbfffba6e3ebe6eae7ca6f1850591019581141bfffb6fbffbfbfff50461416440656045811411850591019 : ℕ).testBit (([250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem split_102 :
    ([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627, 217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271, 234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139, 250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723] : List ℕ) =
      ([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627] ++ [217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271]) ++
      ([234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139] ++ [250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`26` mod-262144 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627] : List ℕ) →
    (0x14164406560450461416440656045046164406560450461482c880cac08a08c2fefffedbeffefeff0591019581141185450461416440656019581141185059101f5f37573e537d37efffefffedbeffefffffbfffffffffffdf7ff7f7fff7fff6ca6fa6e3ebe6eae7d371f5f37573e5371185059101958114fedbeffefefffeffeffefefffefffedb7cdd5cf94df4dc7d411850591019581132b0228230a0b2200cac08a08c282c886fbffbfbfffbfffb7ca6fa6e3ebe6eae2c880cac08a08c280228230a0b22032b9bab9f29be9b8faf : ℕ).testBit (([201031, 201247, 201499, 201543, 201755, 201775, 202011, 202055, 202267, 202287, 202523, 202779, 202799, 203035, 203071, 203079, 203547, 203551, 203803, 204315, 204571, 204607, 217159, 217371, 217407, 217627] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`26` mod-262144 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271] : List ℕ) →
    (0xbe6eae7ca6fa6e3eff6df7ff7f7fff7f880cac08a08c282cd5cf94df4dc7d7cdffffffffff7ffffffffbfffb6fbffbfb80cac08a08c282c837d371f5f37573e5d371f5f37573e53732b0228230a0b220f4dc7d7cdd5cf94d228230a0b22032b06eae7ca6fa6e3ebeffefffedbeffefefab9f29be9b8faf9bfff6df7ff7f7fff716440656045046141411850591019581dbeffefefffefffefdfffdfffdb7dffd4dc7d7cdd5cf94dff29be9b8faf9bab9dd5cf94df4dc7d7c5cf94df4dc7d7cddf4dc7d7cdd5cf94d1958114118505910 : ℕ).testBit (([217883, 217927, 218139, 218143, 218395, 218651, 218671, 218907, 219199, 219455, 219463, 219695, 219931, 219935, 220187, 220463, 220479, 220699, 220703, 220719, 233543, 233791, 233799, 234011, 234267, 234271] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`25` mod-262144 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139] : List ℕ) →
    (0x11411850591019588505910195811411fdfffdfffdb7dffd0591019581141185fbfffbfffb6fbffb64406560450461411019581141185059effefefffefffedb1958114118505910228230a0b22032b0ffdb7dffdfdfffdfa08c282c880cac08beffefefffefffedffffffff7fffffff0a0b22032b0228232b0228230a0b2203fdfdfffdfffdb7df9581141185059101e537d371f5f375737dffdfdfffdfffdb4df4dc7d7cdd5cf930a0b22032b02282c7d7cdd5cf94df4d9be9b8faf9bab9f2537d371f5f37573e : ℕ).testBit (([234311, 234523, 234527, 234543, 234799, 234823, 235039, 235055, 235291, 235567, 235583, 235839, 235847, 236079, 236315, 236319, 236351, 236571, 236607, 236847, 237083, 237087, 237339, 237375, 250139] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`25` mod-262144 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723] : List ℕ) →
    (0xdc7d7cdd5cf94df4cdd5cf94df4dc7d7f7fff6df7ff7f7ff7573e537d371f5f382c880cac08a08c2e9b8faf9bab9f29bd5cf94df4dc7d7cd6e3ebe6eae7ca6faffffffffffff7fff1141185059101958efffefffedbeffef50461416440656049bab9f29be9b8faff4dc7d7cdd5cf94dffdfffffffffffffe3ebe6eae7ca6fa694df4dc7d7cdd5cf910195811411850582c880cac08a08c2fffb6fbffbfbfffba6e3ebe6eae7ca6f1850591019581141bfffb6fbffbfbfff50461416440656045811411850591019 : ℕ).testBit (([250175, 250183, 250395, 250415, 250655, 250695, 250907, 251163, 251207, 251419, 251439, 251675, 251931, 251951, 251967, 252223, 252231, 252463, 252699, 252703, 252959, 253231, 253467, 253471, 253723] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 262144 + 262144 * (n / 262144 % 64) = n % 2 ^ 24 := by omega
  have hq : n / 262144 % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_102] at hr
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

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H4_R1
