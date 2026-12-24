import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H2`.

Lifting the 76 residue classes modulo `131072 = 2^17` by 7 additional 2-adic bits to
`16777216 = 2^24` eliminates 4,596 of the 9,728 lifted classes (`47.25%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 5,132
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H2_R1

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

private def blk1 : List ℕ := [41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0x11001014011001141010001411140010ac6aa48d28ee886dac0ea88fac6da88cefffffffefbeffefffffefffedffffffcac6aa48d28ee886dac0ea88fac6da884a3ba21b6b03aa23eb1b6a232b1aa923d511f58db511958d5491a51dd10db581aa48d28ee886dac0ea88fac6da88cac6e53ff37ff5f3f773f5ffd771f7ff75f303aa23eb1b6a232b1aa9234a3ba21b6b141010001411140010110010140110016da88cac6aa48d28ee886dac0ea88fac0080880080a0088008a0808000a088a0dfffffdfffdbffffffdfffffffdf7dff23eb1b6a232b1aa9234a3ba21b6b03aaffcdffd7cfddcfd7ff5dc7dffdd7cf941b6b03aa23eb1b6a232b1aa9234a3ba2dfffffdfffdbffffffdfffffffdf7dffc6aa48d28ee886dac0ea88fac6da88ca02282020002822280020220020280220 blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0xd6075447d636d4465635524694774436dffdd7cf94ffcdffd7cfddcfd7ff5dc750004044004050044004504040005044fbaf9f29ff9bffaf9fbb9faffebb8fbffac6da88cac6aa48d28ee886dac0ea88aa9234a3ba21b6b03aa23eb1b6a232b18fbffbaf9f29ff9bffaf9fbb9faffebbfffffffffffffffffffffffffffffffb04000504450004044004050044004504d5491a51dd10db581d511f58db511958774436d6075447d636d44656355246946075447d636d4465635524694774436d3ba21b6b03aa23eb1b6a232b1aa9234a03aa23eb1b6a232b1aa9234a3ba21b6bfbeffefffffefffedffffffefffffffe58d5491a51dd10db581d511f58db5119fbfffffbfffb7ffffffbfffffffbefbfbe7eee7ebffaee3effeebe7ca7fe6ffe94774436d6075447d636d44656355246 blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x228202000282228002022002028022411140010110010140110011410100012b1aa9234a3ba21b6b03aa23eb1b6a23f7fffffff7df7ff7fffff7fff6ffffffd7cfddcfd7ff5dc7dffdd7cf94ffcdff00202802200228202000282228002022028222800202200202802200228202009fbb9faffebb8fbffbaf9f29ff9bffaf080880080a0088008a0808000a088a00aa9234a3ba21b6b03aa23eb1b6a232b1ffdfffdbffffffdfffffffdf7dffdfff022820200028222800202200202802206dac0ea88fac6da88cac6aa48d28ee8802000282228002022002028022002282c7dffdd7cf94ffcdffd7cfddcfd7ff5d8ee886dac0ea88fac6da88cac6aa48d21b6a232b1aa9234a3ba21b6b03aa23eb10db581d511f58db511958d5491a51dd00101100101401100114101000141114 blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0xfff6fffffff7fffffff7df7ff7fffff7a48d28ee886dac0ea88fac6da88cac6a94774436d6075447d636d44656355246ddcfd7ff5dc7dffdd7cf94ffcdffd7cf28022002282020002822280020220020d5491a51dd10db581d511f58db511958958d5491a51dd10db581d511f58db511b6a232b1aa9234a3ba21b6b03aa23eb1df7dffdfffffdfffdbffffffdfffffff7ebffaee3effeebe7ca7fe6ffebe7eee020220020280220022820200028222808db511958d5491a51dd10db581d511f5dfffffdfffdbffffffdfffffffdf7dfffdfffffffdf7dffdfffffdfffdbfffff40500440045040400050445000404400ffffffffffffffffffffbfffffffffffaf9f29ff9bffaf9fbb9faffebb8fbffbffdbffffffdfffffffdf7dffdfffffdf0080a0088008a0808000a088a0008088 blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l2_split : ([41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247, 43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799, 57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135, 59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] : List ℕ) =
    (([41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247] ++ [43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799]) ++ [57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135]) ++ [59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [41439..43247]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247] : List ℕ) →
  Nat.testBit 0x11001014011001141010001411140010ac6aa48d28ee886dac0ea88fac6da88cefffffffefbeffefffffefffedffffffcac6aa48d28ee886dac0ea88fac6da884a3ba21b6b03aa23eb1b6a232b1aa923d511f58db511958d5491a51dd10db581aa48d28ee886dac0ea88fac6da88cac6e53ff37ff5f3f773f5ffd771f7ff75f303aa23eb1b6a232b1aa9234a3ba21b6b141010001411140010110010140110016da88cac6aa48d28ee886dac0ea88fac0080880080a0088008a0808000a088a0dfffffdfffdbffffffdfffffffdf7dff23eb1b6a232b1aa9234a3ba21b6b03aaffcdffd7cfddcfd7ff5dc7dffdd7cf941b6b03aa23eb1b6a232b1aa9234a3ba2dfffffdfffdbffffffdfffffffdf7dffc6aa48d28ee886dac0ea88fac6da88ca02282020002822280020220020280220 (([41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [43259..44799]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799] : List ℕ) →
  Nat.testBit 0xd6075447d636d4465635524694774436dffdd7cf94ffcdffd7cfddcfd7ff5dc750004044004050044004504040005044fbaf9f29ff9bffaf9fbb9faffebb8fbffac6da88cac6aa48d28ee886dac0ea88aa9234a3ba21b6b03aa23eb1b6a232b18fbffbaf9f29ff9bffaf9fbb9faffebbfffffffffffffffffffffffffffffffb04000504450004044004050044004504d5491a51dd10db581d511f58db511958774436d6075447d636d44656355246946075447d636d4465635524694774436d3ba21b6b03aa23eb1b6a232b1aa9234a03aa23eb1b6a232b1aa9234a3ba21b6bfbeffefffffefffedffffffefffffffe58d5491a51dd10db581d511f58db5119fbfffffbfffb7ffffffbfffffffbefbfbe7eee7ebffaee3effeebe7ca7fe6ffe94774436d6075447d636d44656355246 (([43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [57583..59135]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135] : List ℕ) →
  Nat.testBit 0x228202000282228002022002028022411140010110010140110011410100012b1aa9234a3ba21b6b03aa23eb1b6a23f7fffffff7df7ff7fffff7fff6ffffffd7cfddcfd7ff5dc7dffdd7cf94ffcdff00202802200228202000282228002022028222800202200202802200228202009fbb9faffebb8fbffbaf9f29ff9bffaf080880080a0088008a0808000a088a00aa9234a3ba21b6b03aa23eb1b6a232b1ffdfffdbffffffdfffffffdf7dffdfff022820200028222800202200202802206dac0ea88fac6da88cac6aa48d28ee8802000282228002022002028022002282c7dffdd7cf94ffcdffd7cfddcfd7ff5d8ee886dac0ea88fac6da88cac6aa48d21b6a232b1aa9234a3ba21b6b03aa23eb10db581d511f58db511958d5491a51dd00101100101401100114101000141114 (([57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [59387..61183]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] : List ℕ) →
  Nat.testBit 0xfff6fffffff7fffffff7df7ff7fffff7a48d28ee886dac0ea88fac6da88cac6a94774436d6075447d636d44656355246ddcfd7ff5dc7dffdd7cf94ffcdffd7cf28022002282020002822280020220020d5491a51dd10db581d511f58db511958958d5491a51dd10db581d511f58db511b6a232b1aa9234a3ba21b6b03aa23eb1df7dffdfffffdfffdbffffffdfffffff7ebffaee3effeebe7ca7fe6ffebe7eee020220020280220022820200028222808db511958d5491a51dd10db581d511f5dfffffdfffdbffffffdfffffffdf7dfffdfffffffdf7dffdfffffdfffdbfffff40500440045040400050445000404400ffffffffffffffffffffbfffffffffffaf9f29ff9bffaf9fbb9faffebb8fbffbffdbffffffdfffffffdf7dffdfffffdf0080a0088008a0808000a088a0008088 (([59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  by_cases hb1 : r ∈ [41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247]
  · rcases checkBlk_sound blk1 0x11001014011001141010001411140010ac6aa48d28ee886dac0ea88fac6da88cefffffffefbeffefffffefffedffffffcac6aa48d28ee886dac0ea88fac6da884a3ba21b6b03aa23eb1b6a232b1aa923d511f58db511958d5491a51dd10db581aa48d28ee886dac0ea88fac6da88cac6e53ff37ff5f3f773f5ffd771f7ff75f303aa23eb1b6a232b1aa9234a3ba21b6b141010001411140010110010140110016da88cac6aa48d28ee886dac0ea88fac0080880080a0088008a0808000a088a0dfffffdfffdbffffffdfffffffdf7dff23eb1b6a232b1aa9234a3ba21b6b03aaffcdffd7cfddcfd7ff5dc7dffdd7cf941b6b03aa23eb1b6a232b1aa9234a3ba2dfffffdfffdbffffffdfffffffdf7dffc6aa48d28ee886dac0ea88fac6da88ca02282020002822280020220020280220 blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799]
    · rcases checkBlk_sound blk2 0xd6075447d636d4465635524694774436dffdd7cf94ffcdffd7cfddcfd7ff5dc750004044004050044004504040005044fbaf9f29ff9bffaf9fbb9faffebb8fbffac6da88cac6aa48d28ee886dac0ea88aa9234a3ba21b6b03aa23eb1b6a232b18fbffbaf9f29ff9bffaf9fbb9faffebbfffffffffffffffffffffffffffffffb04000504450004044004050044004504d5491a51dd10db581d511f58db511958774436d6075447d636d44656355246946075447d636d4465635524694774436d3ba21b6b03aa23eb1b6a232b1aa9234a03aa23eb1b6a232b1aa9234a3ba21b6bfbeffefffffefffedffffffefffffffe58d5491a51dd10db581d511f58db5119fbfffffbfffb7ffffffbfffffffbefbfbe7eee7ebffaee3effeebe7ca7fe6ffe94774436d6075447d636d44656355246 blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135]
      · rcases checkBlk_sound blk3 0x228202000282228002022002028022411140010110010140110011410100012b1aa9234a3ba21b6b03aa23eb1b6a23f7fffffff7df7ff7fffff7fff6ffffffd7cfddcfd7ff5dc7dffdd7cf94ffcdff00202802200228202000282228002022028222800202200202802200228202009fbb9faffebb8fbffbaf9f29ff9bffaf080880080a0088008a0808000a088a00aa9234a3ba21b6b03aa23eb1b6a232b1ffdfffdbffffffdfffffffdf7dffdfff022820200028222800202200202802206dac0ea88fac6da88cac6aa48d28ee8802000282228002022002028022002282c7dffdd7cf94ffcdffd7cfddcfd7ff5d8ee886dac0ea88fac6da88cac6aa48d21b6a232b1aa9234a3ba21b6b03aa23eb10db581d511f58db511958d5491a51dd00101100101401100114101000141114 blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] := by
          have hmem : r ∈ ([41439, 41455, 41471, 41703, 41711, 41727, 41951, 41967, 41983, 42223, 42235, 42463, 42495, 42735, 42751, 43003, 43007, 43239, 43247, 43259, 43263, 43487, 43495, 43519, 43751, 43759, 43771, 44015, 44031, 44263, 44271, 44283, 44287, 44527, 44543, 44775, 44783, 44799, 57583, 57595, 57823, 57831, 57855, 58087, 58095, 58107, 58111, 58335, 58367, 58607, 58619, 58623, 58847, 58879, 59111, 59119, 59135, 59387, 59391, 59631, 59871, 59887, 59903, 60135, 60155, 60159, 60399, 60415, 60647, 60655, 60667, 60671, 60927, 61159, 61167, 61183] : List ℕ) := hr
          rw [l2_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0xfff6fffffff7fffffff7df7ff7fffff7a48d28ee886dac0ea88fac6da88cac6a94774436d6075447d636d44656355246ddcfd7ff5dc7dffdd7cf94ffcdffd7cf28022002282020002822280020220020d5491a51dd10db581d511f58db511958958d5491a51dd10db581d511f58db511b6a232b1aa9234a3ba21b6b03aa23eb1df7dffdfffffdfffdbffffffdfffffff7ebffaee3effeebe7ca7fe6ffebe7eee020220020280220022820200028222808db511958d5491a51dd10db581d511f5dfffffdfffdbffffffdfffffffdf7dfffdfffffffdf7dffdfffffdfffdbfffff40500440045040400050445000404400ffffffffffffffffffffbfffffffffffaf9f29ff9bffaf9fbb9faffebb8fbffbffdbffffffdfffffffdf7dffdfffffdf0080a0088008a0808000a088a0008088 blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H2_R1
