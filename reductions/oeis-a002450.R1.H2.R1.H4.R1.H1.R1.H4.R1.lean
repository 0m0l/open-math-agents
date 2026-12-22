import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H4`.

Lifting the 70 residue classes modulo `131072 = 2^17` by 7 additional 2-adic bits to
`16777216 = 2^24` eliminates 4,425 of the 8,960 lifted classes (`49.39%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 4,535
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H4_R1

open OMA.S_oeis_a002450 (collatz)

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

private def canDescendAux (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 then
      let p := stepAffine c d
      if p.1 < 16777216 && p.2 < r then true
      else canDescendAux r fuel p.1 p.2
    else false

private lemma canDescendAux_sound (r : ℕ) :
    ∀ (fuel c d q : ℕ),
    canDescendAux r fuel c d = true →
    ∃ s : ℕ, collatz^[s] (c * q + d) < 16777216 * q + r
  | 0, _, _, _, h => by simp [canDescendAux] at h
  | fuel + 1, c, d, q, h => by
    dsimp [canDescendAux] at h
    split_ifs at h with hc hcond
    · rw [Bool.and_eq_true] at hcond
      rcases hcond with ⟨h1, h2⟩
      have h1' : (stepAffine c d).1 < 16777216 := of_decide_eq_true h1
      have h2' : (stepAffine c d).2 < r := of_decide_eq_true h2
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, collatz_stepAffine hc]
      nlinarith
    · obtain ⟨s, hlt⟩ := canDescendAux_sound r fuel (stepAffine c d).1 (stepAffine c d).2 q h
      refine ⟨s + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatz_stepAffine hc]
      exact hlt

private def checkRowAux (idx r mask : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q0 =>
    (mask.testBit (idx * 128 + q0) || canDescendAux (r + 131072 * q0) 40 16777216 (r + 131072 * q0)) &&
    checkRowAux idx r mask n (q0 + 1)

private lemma checkRowAux_sound (idx r mask : ℕ) :
    ∀ (n q0 q : ℕ), q < n →
    checkRowAux idx r mask n q0 = true →
    mask.testBit (idx * 128 + (q0 + q)) = true ∨
      canDescendAux (r + 131072 * (q0 + q)) 40 16777216 (r + 131072 * (q0 + q)) = true
  | 0, _, q, hq, _ => by omega
  | n + 1, q0, q, hq, hok => by
    dsimp [checkRowAux] at hok
    rw [Bool.and_eq_true] at hok
    cases q with
    | zero =>
      rw [Nat.add_zero]
      exact Bool.or_eq_true _ _ |>.mp hok.1
    | succ q' =>
      have hrec := checkRowAux_sound idx r mask n (q0 + 1) q' (by omega) hok.2
      rwa [show q0 + 1 + q' = q0 + (q' + 1) by omega] at hrec

private def checkRow (idx r mask : ℕ) : Bool := checkRowAux idx r mask 128 0

private def checkBlk (orig : List ℕ) (mask : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => checkRow (orig.idxOf r) r mask && checkBlk orig mask rs

private lemma checkBlk_sound (orig : List ℕ) (mask : ℕ) :
    ∀ (rs : List ℕ) (r : ℕ), r ∈ rs →
    checkBlk orig mask rs = true →
    ∀ q < 128, mask.testBit (orig.idxOf r * 128 + q) = true ∨
      canDescendAux (r + 131072 * q) 40 16777216 (r + 131072 * q) = true
  | [], _, h, _, _, _ => by simp at h
  | x :: xs, r, h, hok, q, hq => by
    dsimp [checkBlk] at hok
    rw [Bool.and_eq_true] at hok
    rcases List.mem_cons.mp h with rfl | hxs
    · have hr := checkRowAux_sound (orig.idxOf r) r mask 128 0 q hq hok.1
      rwa [Nat.zero_add] at hr
    · exact checkBlk_sound orig mask xs r hxs hok.2 q hq

private def blk1 : List ℕ := [98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0x436d6075447d636d446563552469477411f58db511958d5491a51dd10db581d521b6b03aa23eb1b6a232b1aa9234a3ba58db511958d5491a51dd10db581d511fa88cac6aa48d28ee886dac0ea88fac6dbaf9f29ff9bffaf9fbb9faffebb8fbffffeebe7ca7fe6ffebe7eee7ebffaee3ebffbaf9f29ff9bffaf9fbb9faffebb8f94774436d6075447d636d44656355246b581d511f58db511958d5491a51dd10d94ffcdffd7cfddcfd7ff5dc7dffdd7cfcac6aa48d28ee886dac0ea88fac6da8850404000504450004044004050044004fac6da88cac6aa48d28ee886dac0ea8865635524694774436d6075447d636d44100114101000141114001011001014010a088a00080880080a0088008a08080008a0808000a088a00080880080a00880 blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0x47d636d4465635524694774436d60754b6b03aa23eb1b6a232b1aa9234a3ba21e3effeebe7ca7fe6ffebe7eee7ebffae4050044004504040005044500040440010140110011410100014111400101100447d636d4465635524694774436d607511001014011001141010001411140010581d511f58db511958d5491a51dd10db0080a0088008a0808000a088a0008088be7ca7fe6ffebe7eee7ebffaee3effeeaf9fbb9faffebb8fbffbaf9f29ff9bff5dc7dffdd7cf94ffcdffd7cfddcfd7ffda88cac6aa48d28ee886dac0ea88fac6f29ff9bffaf9fbb9faffebb8fbffbaf945040400050445000404400405004400c7dffdd7cf94ffcdffd7cfddcfd7ff5d7eee7ebffaee3effeebe7ca7fe6ffebe8fbffbaf9f29ff9bffaf9fbb9faffebb blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x11f58db511958d5491a51dd10db581d5465635524694774436d6075447d636d44400405004400450404000504450004008a0808000a088a00080880080a00880ffd771f7ff75f3e53ff37ff5f3f773f5f9f29ff9bffaf9fbb9faffebb8fbffba00504450004044004050044004504040dcfd7ff5dc7dffdd7cf94ffcdffd7cfd80880080a0088008a0808000a088a0009ff9bffaf9fbb9faffebb8fbffbaf9f2581d511f58db511958d5491a51dd10db00014111400101100101401100114101cdffd7cfddcfd7ff5dc7dffdd7cf94ffeb1b6a232b1aa9234a3ba21b6b03aa23a00080880080a0088008a0808000a088a51dd10db581d511f58db511958d5491ffaf9fbb9faffebb8fbffbaf9f29ff9b blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0x35524694774436d6075447d636d446561b6b03aa23eb1b6a232b1aa9234a3ba2af9f29ff9bffaf9fbb9faffebb8fbffb636d4465635524694774436d6075447d4436d6075447d636d446563552469477bffaf9fbb9faffebb8fbffbaf9f29ff9a48d28ee886dac0ea88fac6da88cac6a511f58db511958d5491a51dd10db581dac6aa48d28ee886dac0ea88fac6da88c5524694774436d6075447d636d44656394ffcdffd7cfddcfd7ff5dc7dffdd7cfebe7eee7ebffaee3effeebe7ca7fe6fffac6da88cac6aa48d28ee886dac0ea883eb1b6a232b1aa9234a3ba21b6b03aa2ebe7eee7ebffaee3effeebe7ca7fe6ffebb8fbffbaf9f29ff9bffaf9fbb9faff7ca7fe6ffebe7eee7ebffaee3effeebe blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l4_split : ([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347, 100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939, 115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731, 116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] : List ℕ) =
    (([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347] ++ [100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939]) ++ [115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731]) ++ [116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [98555..100347]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347] : List ℕ) →
  Nat.testBit 0x436d6075447d636d446563552469477411f58db511958d5491a51dd10db581d521b6b03aa23eb1b6a232b1aa9234a3ba58db511958d5491a51dd10db581d511fa88cac6aa48d28ee886dac0ea88fac6dbaf9f29ff9bffaf9fbb9faffebb8fbffffeebe7ca7fe6ffebe7eee7ebffaee3ebffbaf9f29ff9bffaf9fbb9faffebb8f94774436d6075447d636d44656355246b581d511f58db511958d5491a51dd10d94ffcdffd7cfddcfd7ff5dc7dffdd7cfcac6aa48d28ee886dac0ea88fac6da8850404000504450004044004050044004fac6da88cac6aa48d28ee886dac0ea8865635524694774436d6075447d636d44100114101000141114001011001014010a088a00080880080a0088008a08080008a0808000a088a00080880080a00880 (([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [100351..114939]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939] : List ℕ) →
  Nat.testBit 0x47d636d4465635524694774436d60754b6b03aa23eb1b6a232b1aa9234a3ba21e3effeebe7ca7fe6ffebe7eee7ebffae4050044004504040005044500040440010140110011410100014111400101100447d636d4465635524694774436d607511001014011001141010001411140010581d511f58db511958d5491a51dd10db0080a0088008a0808000a088a0008088be7ca7fe6ffebe7eee7ebffaee3effeeaf9fbb9faffebb8fbffbaf9f29ff9bff5dc7dffdd7cf94ffcdffd7cfddcfd7ffda88cac6aa48d28ee886dac0ea88fac6f29ff9bffaf9fbb9faffebb8fbffbaf945040400050445000404400405004400c7dffdd7cf94ffcdffd7cfddcfd7ff5d7eee7ebffaee3effeebe7ca7fe6ffebe8fbffbaf9f29ff9bffaf9fbb9faffebb (([100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [115183..116731]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731] : List ℕ) →
  Nat.testBit 0x11f58db511958d5491a51dd10db581d5465635524694774436d6075447d636d44400405004400450404000504450004008a0808000a088a00080880080a00880ffd771f7ff75f3e53ff37ff5f3f773f5f9f29ff9bffaf9fbb9faffebb8fbffba00504450004044004050044004504040dcfd7ff5dc7dffdd7cf94ffcdffd7cfd80880080a0088008a0808000a088a0009ff9bffaf9fbb9faffebb8fbffbaf9f2581d511f58db511958d5491a51dd10db00014111400101100101401100114101cdffd7cfddcfd7ff5dc7dffdd7cf94ffeb1b6a232b1aa9234a3ba21b6b03aa23a00080880080a0088008a0808000a088a51dd10db581d511f58db511958d5491ffaf9fbb9faffebb8fbffbaf9f29ff9b (([115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [116735..118527]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] : List ℕ) →
  Nat.testBit 0x35524694774436d6075447d636d446561b6b03aa23eb1b6a232b1aa9234a3ba2af9f29ff9bffaf9fbb9faffebb8fbffb636d4465635524694774436d6075447d4436d6075447d636d446563552469477bffaf9fbb9faffebb8fbffbaf9f29ff9a48d28ee886dac0ea88fac6da88cac6a511f58db511958d5491a51dd10db581dac6aa48d28ee886dac0ea88fac6da88c5524694774436d6075447d636d44656394ffcdffd7cfddcfd7ff5dc7dffdd7cfebe7eee7ebffaee3effeebe7ca7fe6fffac6da88cac6aa48d28ee886dac0ea883eb1b6a232b1aa9234a3ba21b6b03aa2ebe7eee7ebffaee3effeebe7ca7fe6ffebb8fbffbaf9f29ff9bffaf9fbb9faff7ca7fe6ffebe7eee7ebffaee3effeebe (([116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn hodd hr
  let r := n % 131072
  let q := n / 131072 % 128
  let t := n / 16777216
  have hq : q < 128 := Nat.mod_lt _ (by decide)
  have hnr : 16777216 * t + (r + 131072 * q) = n := by
    dsimp [r, q, t]
    have ha := Nat.div_add_mod n 131072
    have hb := Nat.div_add_mod (n / 131072) 128
    omega
  by_cases hb1 : r ∈ [98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347]
  · rcases checkBlk_sound blk1 0x436d6075447d636d446563552469477411f58db511958d5491a51dd10db581d521b6b03aa23eb1b6a232b1aa9234a3ba58db511958d5491a51dd10db581d511fa88cac6aa48d28ee886dac0ea88fac6dbaf9f29ff9bffaf9fbb9faffebb8fbffffeebe7ca7fe6ffebe7eee7ebffaee3ebffbaf9f29ff9bffaf9fbb9faffebb8f94774436d6075447d636d44656355246b581d511f58db511958d5491a51dd10d94ffcdffd7cfddcfd7ff5dc7dffdd7cfcac6aa48d28ee886dac0ea88fac6da8850404000504450004044004050044004fac6da88cac6aa48d28ee886dac0ea8865635524694774436d6075447d636d44100114101000141114001011001014010a088a00080880080a0088008a08080008a0808000a088a00080880080a00880 blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939]
    · rcases checkBlk_sound blk2 0x47d636d4465635524694774436d60754b6b03aa23eb1b6a232b1aa9234a3ba21e3effeebe7ca7fe6ffebe7eee7ebffae4050044004504040005044500040440010140110011410100014111400101100447d636d4465635524694774436d607511001014011001141010001411140010581d511f58db511958d5491a51dd10db0080a0088008a0808000a088a0008088be7ca7fe6ffebe7eee7ebffaee3effeeaf9fbb9faffebb8fbffbaf9f29ff9bff5dc7dffdd7cf94ffcdffd7cfddcfd7ffda88cac6aa48d28ee886dac0ea88fac6f29ff9bffaf9fbb9faffebb8fbffbaf945040400050445000404400405004400c7dffdd7cf94ffcdffd7cfddcfd7ff5d7eee7ebffaee3effeebe7ca7fe6ffebe8fbffbaf9f29ff9bffaf9fbb9faffebb blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731]
      · rcases checkBlk_sound blk3 0x11f58db511958d5491a51dd10db581d5465635524694774436d6075447d636d44400405004400450404000504450004008a0808000a088a00080880080a00880ffd771f7ff75f3e53ff37ff5f3f773f5f9f29ff9bffaf9fbb9faffebb8fbffba00504450004044004050044004504040dcfd7ff5dc7dffdd7cf94ffcdffd7cfd80880080a0088008a0808000a088a0009ff9bffaf9fbb9faffebb8fbffbaf9f2581d511f58db511958d5491a51dd10db00014111400101100101401100114101cdffd7cfddcfd7ff5dc7dffdd7cf94ffeb1b6a232b1aa9234a3ba21b6b03aa23a00080880080a0088008a0808000a088a51dd10db581d511f58db511958d5491ffaf9fbb9faffebb8fbffbaf9f29ff9b blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] := by
          have hmem : r ∈ ([98555, 98783, 98799, 98815, 99047, 99055, 99071, 99295, 99311, 99327, 99559, 99567, 99583, 99815, 99823, 99839, 100095, 100347, 100351, 100591, 100831, 100839, 100863, 101095, 101359, 101375, 101615, 101627, 101631, 101871, 101887, 102119, 102127, 102143, 114927, 114939, 115183, 115199, 115431, 115439, 115455, 115695, 115711, 115951, 115963, 115967, 116191, 116207, 116223, 116455, 116463, 116479, 116731, 116735, 116975, 117215, 117223, 117231, 117247, 117479, 117499, 117743, 117759, 117991, 117999, 118011, 118015, 118255, 118511, 118527] : List ℕ) := hr
          rw [l4_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0x35524694774436d6075447d636d446561b6b03aa23eb1b6a232b1aa9234a3ba2af9f29ff9bffaf9fbb9faffebb8fbffb636d4465635524694774436d6075447d4436d6075447d636d446563552469477bffaf9fbb9faffebb8fbffbaf9f29ff9a48d28ee886dac0ea88fac6da88cac6a511f58db511958d5491a51dd10db581dac6aa48d28ee886dac0ea88fac6da88c5524694774436d6075447d636d44656394ffcdffd7cfddcfd7ff5dc7dffdd7cfebe7eee7ebffaee3effeebe7ca7fe6fffac6da88cac6aa48d28ee886dac0ea883eb1b6a232b1aa9234a3ba21b6b03aa2ebe7eee7ebffaee3effeebe7ca7fe6ffebb8fbffbaf9f29ff9bffaf9fbb9faff7ca7fe6ffebe7eee7ebffaee3effeebe blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H4_R1
