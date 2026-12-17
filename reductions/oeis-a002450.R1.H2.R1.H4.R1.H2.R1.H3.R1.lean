import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H3`.

Lifting the 76 residue classes modulo `131072 = 2^17` by 7 additional 2-adic bits to
`16777216 = 2^24` eliminates 4,273 of the 9,728 lifted classes (`43.92%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 5,455
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H3_R1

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

private def blk1 : List ℕ := [69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0x114101000141114001011001014011080a0088008a0808000a088a00080880088fac6da88cac6aa48d28ee886dac0ea524694774436d6075447d636d446563521b6b03aa23eb1b6a232b1aa9234a3bab03aa23eb1b6a232b1aa9234a3ba21b67ff7fffff7fff6fffffff7fffffff7dfd771f7ff75f3e53ff37ff5f3f773f5ffaa48d28ee886dac0ea88fac6da88cac673f5ffd771f7ff75f3e53ff37ff5f3f788008a0808000a088a00080880080a00220022820200028222800202200202807cfddcfd7ff5dc7dffdd7cf94ffcdffdffdd7cf94ffcdffd7cfddcfd7ff5dc7dfff7fffffff7df7ff7fffff7fff6ffff6da88cac6aa48d28ee886dac0ea88fac0220022820200028222800202200202801100114101000141114001011001014c0ea88fac6da88cac6aa48d28ee886da blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0xffffefbeffefffffefffedffffffefff04450004044004050044004504040005fffffffffffffffffffffffffffff7ffa88cac6aa48d28ee886dac0ea88fac6dac0ea88fac6da88cac6aa48d28ee886dd4465635524694774436d6075447d63640110011410100014111400101100101a21b6b03aa23eb1b6a232b1aa9234a3bdb511958d5491a51dd10db581d511f58fffff7fff6fffffff7fffffff7df7ff7ffffffffffdfffffffffffffffffffffb6b03aa23eb1b6a232b1aa9234a3ba2110110010140110011410100014111400ffd771f7ff75f3e53ff37ff5f3f773f58a0808000a088a00080880080a008800f3f773f5ffd771f7ff75f3e53ff37ff58cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da811f58db511958d5491a51dd10db581d5 blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x36d6075447d636d44656355246947744232b1aa9234a3ba21b6b03aa23eb1b6a00440045040400050445000404400405ffb7ffffffbfffffffbefbffbfffffbf01100114101000141114001011001014886dac0ea88fac6da88cac6aa48d28ee40110011410100014111400101100101ffffffffffffffffffffff7ffffffffffbeffefffffefffedffffffefffffffef29ff9bffaf9fbb9faffebb8fbffbaf9ffd7cfddcfd7ff5dc7dffdd7cf94ffcdeebe7ca7fe6ffebe7eee7ebffaee3effbffbfffffbfffb7ffffffbfffffffbef0ea88fac6da88cac6aa48d28ee886dac080880080a0088008a0808000a088a0023eb1b6a232b1aa9234a3ba21b6b03aa9bffaf9fbb9faffebb8fbffbaf9f29ff774436d6075447d636d4465635524694fedffffffefffffffefbeffefffffeff blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0xfffdfffdbffffffdfffffffdf7dffdff40110011410100014111400101100101b1b6a232b1aa9234a3ba21b6b03aa23e511f58db511958d5491a51dd10db581dfffbfffb7ffffffbfffffffbefbffbffa48d28ee886dac0ea88fac6da88cac6afffff7df7ff7fffff7fff6fffffff7ff47d636d4465635524694774436d60754d771f7ff75f3e53ff37ff5f3f773f5ffd28ee886dac0ea88fac6da88cac6aa48f9bffaf9fbb9faffebb8fbffbaf9f29f01411140010110010140110011410100cfddcfd7ff5dc7dffdd7cf94ffcdffd7baf9f29ff9bffaf9fbb9faffebb8fbff34a3ba21b6b03aa23eb1b6a232b1aa921d511f58db511958d5491a51dd10db58ffffff7fffffff7df7ff7fffff7fff6fffefffedffffffefffffffefbeffefffaf9fbb9faffebb8fbffbaf9f29ff9bff blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l3_split : ([69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931, 71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727, 86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303, 88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] : List ℕ) =
    (([69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931] ++ [71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727]) ++ [86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303]) ++ [88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [69631..71931]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931] : List ℕ) →
  Nat.testBit 0x114101000141114001011001014011080a0088008a0808000a088a00080880088fac6da88cac6aa48d28ee886dac0ea524694774436d6075447d636d446563521b6b03aa23eb1b6a232b1aa9234a3bab03aa23eb1b6a232b1aa9234a3ba21b67ff7fffff7fff6fffffff7fffffff7dfd771f7ff75f3e53ff37ff5f3f773f5ffaa48d28ee886dac0ea88fac6da88cac673f5ffd771f7ff75f3e53ff37ff5f3f788008a0808000a088a00080880080a00220022820200028222800202200202807cfddcfd7ff5dc7dffdd7cf94ffcdffdffdd7cf94ffcdffd7cfddcfd7ff5dc7dfff7fffffff7df7ff7fffff7fff6ffff6da88cac6aa48d28ee886dac0ea88fac0220022820200028222800202200202801100114101000141114001011001014c0ea88fac6da88cac6aa48d28ee886da (([69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [71935..73727]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727] : List ℕ) →
  Nat.testBit 0xffffefbeffefffffefffedffffffefff04450004044004050044004504040005fffffffffffffffffffffffffffff7ffa88cac6aa48d28ee886dac0ea88fac6dac0ea88fac6da88cac6aa48d28ee886dd4465635524694774436d6075447d63640110011410100014111400101100101a21b6b03aa23eb1b6a232b1aa9234a3bdb511958d5491a51dd10db581d511f58fffff7fff6fffffff7fffffff7df7ff7ffffffffffdfffffffffffffffffffffb6b03aa23eb1b6a232b1aa9234a3ba2110110010140110011410100014111400ffd771f7ff75f3e53ff37ff5f3f773f58a0808000a088a00080880080a008800f3f773f5ffd771f7ff75f3e53ff37ff58cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da811f58db511958d5491a51dd10db581d5 (([71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [86015..88303]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303] : List ℕ) →
  Nat.testBit 0x36d6075447d636d44656355246947744232b1aa9234a3ba21b6b03aa23eb1b6a00440045040400050445000404400405ffb7ffffffbfffffffbefbffbfffffbf01100114101000141114001011001014886dac0ea88fac6da88cac6aa48d28ee40110011410100014111400101100101ffffffffffffffffffffff7ffffffffffbeffefffffefffedffffffefffffffef29ff9bffaf9fbb9faffebb8fbffbaf9ffd7cfddcfd7ff5dc7dffdd7cf94ffcdeebe7ca7fe6ffebe7eee7ebffaee3effbffbfffffbfffb7ffffffbfffffffbef0ea88fac6da88cac6aa48d28ee886dac080880080a0088008a0808000a088a0023eb1b6a232b1aa9234a3ba21b6b03aa9bffaf9fbb9faffebb8fbffbaf9f29ff774436d6075447d636d4465635524694fedffffffefffffffefbeffefffffeff (([86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [88315..89855]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] : List ℕ) →
  Nat.testBit 0xfffdfffdbffffffdfffffffdf7dffdff40110011410100014111400101100101b1b6a232b1aa9234a3ba21b6b03aa23e511f58db511958d5491a51dd10db581dfffbfffb7ffffffbfffffffbefbffbffa48d28ee886dac0ea88fac6da88cac6afffff7df7ff7fffff7fff6fffffff7ff47d636d4465635524694774436d60754d771f7ff75f3e53ff37ff5f3f773f5ffd28ee886dac0ea88fac6da88cac6aa48f9bffaf9fbb9faffebb8fbffbaf9f29f01411140010110010140110011410100cfddcfd7ff5dc7dffdd7cf94ffcdffd7baf9f29ff9bffaf9fbb9faffebb8fbff34a3ba21b6b03aa23eb1b6a232b1aa921d511f58db511958d5491a51dd10db58ffffff7fffffff7df7ff7fffff7fff6fffefffedffffffefffffffefbeffefffaf9fbb9faffebb8fbffbaf9f29ff9bff (([88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  by_cases hb1 : r ∈ [69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931]
  · rcases checkBlk_sound blk1 0x114101000141114001011001014011080a0088008a0808000a088a00080880088fac6da88cac6aa48d28ee886dac0ea524694774436d6075447d636d446563521b6b03aa23eb1b6a232b1aa9234a3bab03aa23eb1b6a232b1aa9234a3ba21b67ff7fffff7fff6fffffff7fffffff7dfd771f7ff75f3e53ff37ff5f3f773f5ffaa48d28ee886dac0ea88fac6da88cac673f5ffd771f7ff75f3e53ff37ff5f3f788008a0808000a088a00080880080a00220022820200028222800202200202807cfddcfd7ff5dc7dffdd7cf94ffcdffdffdd7cf94ffcdffd7cfddcfd7ff5dc7dfff7fffffff7df7ff7fffff7fff6ffff6da88cac6aa48d28ee886dac0ea88fac0220022820200028222800202200202801100114101000141114001011001014c0ea88fac6da88cac6aa48d28ee886da blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727]
    · rcases checkBlk_sound blk2 0xffffefbeffefffffefffedffffffefff04450004044004050044004504040005fffffffffffffffffffffffffffff7ffa88cac6aa48d28ee886dac0ea88fac6dac0ea88fac6da88cac6aa48d28ee886dd4465635524694774436d6075447d63640110011410100014111400101100101a21b6b03aa23eb1b6a232b1aa9234a3bdb511958d5491a51dd10db581d511f58fffff7fff6fffffff7fffffff7df7ff7ffffffffffdfffffffffffffffffffffb6b03aa23eb1b6a232b1aa9234a3ba2110110010140110011410100014111400ffd771f7ff75f3e53ff37ff5f3f773f58a0808000a088a00080880080a008800f3f773f5ffd771f7ff75f3e53ff37ff58cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da811f58db511958d5491a51dd10db581d5 blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303]
      · rcases checkBlk_sound blk3 0x36d6075447d636d44656355246947744232b1aa9234a3ba21b6b03aa23eb1b6a00440045040400050445000404400405ffb7ffffffbfffffffbefbffbfffffbf01100114101000141114001011001014886dac0ea88fac6da88cac6aa48d28ee40110011410100014111400101100101ffffffffffffffffffffff7ffffffffffbeffefffffefffedffffffefffffffef29ff9bffaf9fbb9faffebb8fbffbaf9ffd7cfddcfd7ff5dc7dffdd7cf94ffcdeebe7ca7fe6ffebe7eee7ebffaee3effbffbfffffbfffb7ffffffbfffffffbef0ea88fac6da88cac6aa48d28ee886dac080880080a0088008a0808000a088a0023eb1b6a232b1aa9234a3ba21b6b03aa9bffaf9fbb9faffebb8fbffbaf9f29ff774436d6075447d636d4465635524694fedffffffefffffffefbeffefffffeff blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] := by
          have hmem : r ∈ ([69631, 69883, 69887, 70111, 70119, 70127, 70143, 70375, 70383, 70399, 70655, 70887, 70895, 71423, 71647, 71675, 71679, 71919, 71931, 71935, 72159, 72191, 72423, 72431, 72447, 72671, 72687, 72703, 72943, 72955, 72959, 73183, 73199, 73215, 73455, 73471, 73711, 73727, 86015, 86255, 86267, 86271, 86495, 86503, 86511, 86527, 86767, 86783, 87039, 87279, 87295, 87519, 87783, 87807, 88059, 88063, 88303, 88315, 88319, 88543, 88559, 88575, 88807, 88815, 88827, 88831, 89055, 89071, 89083, 89087, 89327, 89343, 89567, 89599, 89851, 89855] : List ℕ) := hr
          rw [l3_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0xfffdfffdbffffffdfffffffdf7dffdff40110011410100014111400101100101b1b6a232b1aa9234a3ba21b6b03aa23e511f58db511958d5491a51dd10db581dfffbfffb7ffffffbfffffffbefbffbffa48d28ee886dac0ea88fac6da88cac6afffff7df7ff7fffff7fff6fffffff7ff47d636d4465635524694774436d60754d771f7ff75f3e53ff37ff5f3f773f5ffd28ee886dac0ea88fac6da88cac6aa48f9bffaf9fbb9faffebb8fbffbaf9f29f01411140010110010140110011410100cfddcfd7ff5dc7dffdd7cf94ffcdffd7baf9f29ff9bffaf9fbb9faffebb8fbff34a3ba21b6b03aa23eb1b6a232b1aa921d511f58db511958d5491a51dd10db58ffffff7fffffff7df7ff7fffff7fff6fffefffedffffffefffffffefbeffefffaf9fbb9faffebb8fbffbaf9f29ff9bff blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H3_R1
