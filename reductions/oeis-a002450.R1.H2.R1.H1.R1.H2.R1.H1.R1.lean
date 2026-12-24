import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H1.R1.H2.R1.H1` modulo `2^24 = 16777216`

Lifting the 103 residue classes modulo `2^18 = 262144` in `oeis-a002450.R1.H2.R1.H1.R1.H2.R1.H1` by
6 more 2-adic bits (`64` lifts each, `6592` classes modulo `16,777,216`):
* `2960` classes (`44.90%`) have a uniform affine accelerated Collatz chain of at most `24` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^24`,
  certified by `checkDropAux_sound`.
* The remaining `3632` classes are packed into four `Nat.testBit` hypotheses `H1..H4`
  partitioning the 103 mod-262144 classes (`[26, 26, 26, 25]`).
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
    ∀ s ∈ ([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999] : List ℕ), ∀ q ∈ List.range 64,
      (0xac08a08c282c880cf37573e537d371f5be9b8faf9bab9f29a08c282c880cac082b0228230a0b2203fbfffbfffb6fbffb537d371f5f37573effffffffffffffff61416440656045048230a0b22032b022ffbfbfffbfffb6fb71f5f37573e537d3f5f37573e537d371282c880cac08a08c0656045046141644371f5f37573e537d5604504614164406d7cdd5cf94df4dc7cdd5cf94df4dc7d7f9bab9f29be9b8fa910195811411850545046141644065606e3ebe6eae7ca6fa046141644065604541185059101958118c282c880cac08a0 : ℕ).testBit (([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ s ∈ ([21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183] : List ℕ), ∀ q ∈ List.range 64,
      (0xf7ff7f7fff7fff6df5f37573e537d37132b0228230a0b2207d7cdd5cf94df4dcb9f29be9b8faf9ba1850591019581141fffffffffffffeff56045046141644061416440656045046f7fff6df7ff7f7ff7f7fff7fff6df7ffc08a08c282c880ca45046141644065608230a0b22032b0224df4dc7d7cdd5cf9fff6df7ff7f7fff710195811411850593e537d371f5f3757df4dc7d7cdd5cf94db7dffdfdfffdfffeae7ca6fa6e3ebe65604504614164406ffedbeffefefffef73e537d371f5f375e3ebe6eae7ca6fa682c880cac08a08c2 : ℕ).testBit (([21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ s ∈ ([37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531] : List ℕ), ∀ q ∈ List.range 64,
      (0x7d371f5f37573e53ffefefffefffedbeb22032b0228230a02032b0228230a0b2880cac08a08c282c7d371f5f37573e53032b0228230a0b22282c880cac08a08c5046141644065604ffffffdfffffffff1185059101958114ff6df7ff7f7fff7fff7f7fff7fff6df76045046141644065faf9bab9f29be9b8fffffffffffffffd4118505910195811fedbeffefefffeff46141644065604503ebe6eae7ca6fa6e537d371f5f37573e7dffdfdfffdfffdb1185059101958114032b0228230a0b2250461416440656046045046141644065 : ℕ).testBit (([37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ s ∈ ([53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951] : List ℕ), ∀ q ∈ List.range 64,
      (0x6e3ebe6eae7ca6fadc7d7cdd5cf94df4e537d371f5f37573f94df4dc7d7cdd5cfefffedbeffefeff6045046141644065bfffb6fbffbfbfffffffffffffffff7f1f5f37573e537d37f7f7fff7fff6df7f6df7ff7f7fff7fff7d371f5f37573e5380cac08a08c282c8cac08a08c282c88073e537d371f5f375ffdfffdb7dffdfdfb22032b0228230a037573e537d371f5f2032b0228230a0b25910195811411850c7d7cdd5cf94df4d9f29be9b8faf9bab0228230a0b22032b08c282c880cac08a537d371f5f37573e : ℕ).testBit (([53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951] : List ℕ).findIdx (· == s) * 64 + q) = true ∨
        checkDropAux (s + 262144 * q) 25 0 1 (s + 262144 * q) = true := by
  decide +kernel

private theorem split_103 :
    ([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999, 21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183, 37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531, 53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951] : List ℕ) =
      ([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999] ++ [21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183]) ++
      ([37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531] ++ [53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951]) := by
  rfl

/-- Surviving lifts mod `2^24 = 16777216`, group 1 of 4 (`26` mod-262144 classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999] : List ℕ) →
    (0xac08a08c282c880cf37573e537d371f5be9b8faf9bab9f29a08c282c880cac082b0228230a0b2203fbfffbfffb6fbffb537d371f5f37573effffffffffffffff61416440656045048230a0b22032b022ffbfbfffbfffb6fb71f5f37573e537d3f5f37573e537d371282c880cac08a08c0656045046141644371f5f37573e537d5604504614164406d7cdd5cf94df4dc7cdd5cf94df4dc7d7f9bab9f29be9b8fa910195811411850545046141644065606e3ebe6eae7ca6fa046141644065604541185059101958118c282c880cac08a0 : ℕ).testBit (([4167, 4399, 4415, 4423, 4639, 4891, 4935, 5147, 5151, 5403, 5447, 5659, 5679, 5915, 6171, 6191, 6427, 6463, 6471, 6939, 6943, 7195, 7707, 7727, 7963, 7999] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 2 of 4 (`26` mod-262144 classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183] : List ℕ) →
    (0xf7ff7f7fff7fff6df5f37573e537d37132b0228230a0b2207d7cdd5cf94df4dcb9f29be9b8faf9ba1850591019581141fffffffffffffeff56045046141644061416440656045046f7fff6df7ff7f7ff7f7fff7fff6df7ffc08a08c282c880ca45046141644065608230a0b22032b0224df4dc7d7cdd5cf9fff6df7ff7f7fff710195811411850593e537d371f5f3757df4dc7d7cdd5cf94db7dffdfdfffdfffeae7ca6fa6e3ebe65604504614164406ffedbeffefefffef73e537d371f5f375e3ebe6eae7ca6fa682c880cac08a08c2 : ℕ).testBit (([21019, 21279, 21319, 21531, 21535, 21551, 21787, 21831, 22043, 22063, 22299, 22559, 22591, 22855, 23087, 23323, 23327, 23855, 23871, 24091, 24095, 24111, 24347, 36935, 37147, 37183] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 3 of 4 (`26` mod-262144 classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531] : List ℕ) →
    (0x7d371f5f37573e53ffefefffefffedbeb22032b0228230a02032b0228230a0b2880cac08a08c282c7d371f5f37573e53032b0228230a0b22282c880cac08a08c5046141644065604ffffffdfffffffff1185059101958114ff6df7ff7f7fff7fff7f7fff7fff6df76045046141644065faf9bab9f29be9b8fffffffffffffffd4118505910195811fedbeffefefffeff46141644065604503ebe6eae7ca6fa6e537d371f5f37573e7dffdfdfffdfffdb1185059101958114032b0228230a0b2250461416440656046045046141644065 : ℕ).testBit (([37191, 37659, 37663, 37703, 37915, 37919, 37935, 38191, 38215, 38431, 38683, 38939, 38959, 39231, 39239, 39471, 39707, 39711, 39963, 39999, 40219, 40239, 40475, 40479, 40731, 53531] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^24 = 16777216`, group 4 of 4 (`25` mod-262144 classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 262144 ∈ ([53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951] : List ℕ) →
    (0x6e3ebe6eae7ca6fadc7d7cdd5cf94df4e537d371f5f37573f94df4dc7d7cdd5cfefffedbeffefeff6045046141644065bfffb6fbffbfbfffffffffffffffff7f1f5f37573e537d37f7f7fff7fff6df7f6df7ff7f7fff7fff7d371f5f37573e5380cac08a08c282c8cac08a08c282c88073e537d371f5f375ffdfffdb7dffdfdfb22032b0228230a037573e537d371f5f2032b0228230a0b25910195811411850c7d7cdd5cf94df4d9f29be9b8faf9bab0228230a0b22032b08c282c880cac08a537d371f5f37573e : ℕ).testBit (([53567, 53575, 53787, 54047, 54087, 54299, 54555, 54599, 54811, 54831, 55067, 55323, 55359, 55615, 55623, 55855, 56091, 56095, 56623, 56859, 56863, 56879, 57115, 57151, 69951] : List ℕ).findIdx (· == n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hmod : n % 262144 + 262144 * (n / 262144 % 64) = n % 2 ^ 24 := by omega
  have hq : n / 262144 % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_103] at hr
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

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H1_R1
