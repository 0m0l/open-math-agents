import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1

/-!
Modular 2-adic affine-descent reduction for `oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H2`.

Lifting the 75 residue classes modulo `131072 = 2^17` by 7 additional 2-adic bits to
`16777216 = 2^24` eliminates 4,333 of the 9,600 lifted classes (`45.14%`) within at most
39 plain Collatz steps via affine congruence tracking `(16777216 * t + d)`. The 5,267
surviving classes are split cleanly across four balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H2_R1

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

private def blk1 : List ℕ := [45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359]
set_option maxHeartbeats 8000000 in
private lemma ok1 : checkBlk blk1 0xb1b6a232b1aa9234a3ba21b6b03aa23e82020002822280020220020280220022fffffffefbeffefffffefffedffffffeee3effeebe7ca7fe6ffebe7eee7ebffaa21b6b03aa23eb1b6a232b1aa9234a3b5447d636d4465635524694774436d6074a3ba21b6b03aa23eb1b6a232b1aa923e886dac0ea88fac6da88cac6aa48d28ef5f3f773f5ffd771f7ff75f3e53ff37fffffdfffffffffffffffffffffffffff32b1aa9234a3ba21b6b03aa23eb1b6a21a51dd10db581d511f58db511958d5490202200202802200228202000282228035524694774436d6075447d636d44656ffffbfffffffffffffffffffffffffffc6da88cac6aa48d28ee886dac0ea88fa0440045040400050445000404400405001100114101000141114001011001014ffffff7fffffffffffffffffffffffff blk1 = true := by
  decide +kernel

private def blk2 : List ℕ := [47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691]
set_option maxHeartbeats 8000000 in
private lemma ok2 : checkBlk blk2 0xb1b6a232b1aa9234a3ba21b6b03aa23e29ff9bffaf9fbb9faffebb8fbffbaf9ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffe886dac0ea88fac6da88cac6aa48d28ebb8fbffbaf9f29ff9bffaf9fbb9faffeebffaee3effeebe7ca7fe6ffebe7eee76d4465635524694774436d6075447d636d6075447d636d44656355246947744314001011001014011001141010001411febe7eee7ebffaee3effeebe7ca7fe6fffebb8fbffbaf9f29ff9bffaf9fbb9fa1aa9234a3ba21b6b03aa23eb1b6a232b636d4465635524694774436d6075447d01000141114001011001014011001141465635524694774436d6075447d636d4e7ca7fe6ffebe7eee7ebffaee3effeeb045040400050445000404400405004408d5491a51dd10db581d511f58db51195 blk2 = true := by
  decide +kernel

private def blk3 : List ℕ := [61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743]
set_option maxHeartbeats 8000000 in
private lemma ok3 : checkBlk blk3 0x20220020280220022820200028222858db511958d5491a51dd10db581d511f11f58db511958d5491a51dd10db581d5fffedffffffefffffffefbeffefffffe511958d5491a51dd10db581d511f58dbffffdf7dffdfffffdfffdbffffffdfffa0808000a088a00080880080a0088008ffffffffffffffbfffffffffffffffff002028022002282020002822280020226d6075447d636d446563552469477443ba21b6b03aa23eb1b6a232b1aa9234a3f7df7ff7fffff7fff6fffffff7ffffffdb511958d5491a51dd10db581d511f5822800202200202802200228202000282cf94ffcdffd7cfddcfd7ff5dc7dffdd76ffebe7eee7ebffaee3effeebe7ca7fe11f58db511958d5491a51dd10db581d510010140110011410100014111400101a23eb1b6a232b1aa9234a3ba21b6b03a blk3 = true := by
  decide +kernel

private def blk4 : List ℕ := [63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535]
set_option maxHeartbeats 8000000 in
private lemma ok4 : checkBlk blk4 0xffffffffffffffffffffffffffffffffa0808000a088a00080880080a008800800440045040400050445000404400405be7ca7fe6ffebe7eee7ebffaee3effee886dac0ea88fac6da88cac6aa48d28eeffffefffedffffffefffffffefbeffefd511f58db511958d5491a51dd10db581f58db511958d5491a51dd10db581d511dd10db581d511f58db511958d5491a51a51dd10db581d511f58db511958d5491faffebb8fbffbaf9f29ff9bffaf9fbb905044500040440040500440045040400ff5f3f773f5ffd771f7ff75f3e53ff376da88cac6aa48d28ee886dac0ea88facfffff7df7ff7fffff7fff6fffffff7ffffefffffffefbeffefffffefffedffffbe7eee7ebffaee3effeebe7ca7fe6ffe01401100114101000141114001011001 blk4 = true := by
  decide +kernel


set_option maxRecDepth 10000 in
private lemma l2_split : ([45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359, 47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691, 61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743, 63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] : List ℕ) =
    (([45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359] ++ [47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691]) ++ [61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743]) ++ [63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] := by
  decide

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [45307..47359]` (part 1 of 4). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359] : List ℕ) →
  Nat.testBit 0xb1b6a232b1aa9234a3ba21b6b03aa23e82020002822280020220020280220022fffffffefbeffefffffefffedffffffeee3effeebe7ca7fe6ffebe7eee7ebffaa21b6b03aa23eb1b6a232b1aa9234a3b5447d636d4465635524694774436d6074a3ba21b6b03aa23eb1b6a232b1aa923e886dac0ea88fac6da88cac6aa48d28ef5f3f773f5ffd771f7ff75f3e53ff37fffffdfffffffffffffffffffffffffff32b1aa9234a3ba21b6b03aa23eb1b6a21a51dd10db581d511f58db511958d5490202200202802200228202000282228035524694774436d6075447d636d44656ffffbfffffffffffffffffffffffffffc6da88cac6aa48d28ee886dac0ea88fa0440045040400050445000404400405001100114101000141114001011001014ffffff7fffffffffffffffffffffffff (([45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [47583..61691]` (part 2 of 4). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691] : List ℕ) →
  Nat.testBit 0xb1b6a232b1aa9234a3ba21b6b03aa23e29ff9bffaf9fbb9faffebb8fbffbaf9ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffe886dac0ea88fac6da88cac6aa48d28ebb8fbffbaf9f29ff9bffaf9fbb9faffeebffaee3effeebe7ca7fe6ffebe7eee76d4465635524694774436d6075447d636d6075447d636d44656355246947744314001011001014011001141010001411febe7eee7ebffaee3effeebe7ca7fe6fffebb8fbffbaf9f29ff9bffaf9fbb9fa1aa9234a3ba21b6b03aa23eb1b6a232b636d4465635524694774436d6075447d01000141114001011001014011001141465635524694774436d6075447d636d4e7ca7fe6ffebe7eee7ebffaee3effeeb045040400050445000404400405004408d5491a51dd10db581d511f58db51195 (([47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [61695..63743]` (part 3 of 4). -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743] : List ℕ) →
  Nat.testBit 0x20220020280220022820200028222858db511958d5491a51dd10db581d511f11f58db511958d5491a51dd10db581d5fffedffffffefffffffefbeffefffffe511958d5491a51dd10db581d511f58dbffffdf7dffdfffffdfffdbffffffdfffa0808000a088a00080880080a0088008ffffffffffffffbfffffffffffffffff002028022002282020002822280020226d6075447d636d446563552469477443ba21b6b03aa23eb1b6a232b1aa9234a3f7df7ff7fffff7fff6fffffff7ffffffdb511958d5491a51dd10db581d511f5822800202200202802200228202000282cf94ffcdffd7cfddcfd7ff5dc7dffdd76ffebe7eee7ebffaee3effeebe7ca7fe11f58db511958d5491a51dd10db581d510010140110011410100014111400101a23eb1b6a232b1aa9234a3ba21b6b03a (([61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `2^24 = 16777216` for `n % 131072 ∈ [63967..65535]` (part 4 of 4). -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ ([63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] : List ℕ) →
  Nat.testBit 0xffffffffffffffffffffffffffffffffa0808000a088a00080880080a008800800440045040400050445000404400405be7ca7fe6ffebe7eee7ebffaee3effee886dac0ea88fac6da88cac6aa48d28eeffffefffedffffffefffffffefbeffefd511f58db511958d5491a51dd10db581f58db511958d5491a51dd10db581d511dd10db581d511f58db511958d5491a51a51dd10db581d511f58db511958d5491faffebb8fbffbaf9f29ff9bffaf9fbb905044500040440040500440045040400ff5f3f773f5ffd771f7ff75f3e53ff376da88cac6aa48d28ee886dac0ea88facfffff7df7ff7fffff7fff6fffffff7ffffefffffffefbeffefffffefffedffffbe7eee7ebffaee3effeebe7ca7fe6ffe01401100114101000141114001011001 (([63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] : List ℕ).idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
  ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n


set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  by_cases hb1 : r ∈ [45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359]
  · rcases checkBlk_sound blk1 0xb1b6a232b1aa9234a3ba21b6b03aa23e82020002822280020220020280220022fffffffefbeffefffffefffedffffffeee3effeebe7ca7fe6ffebe7eee7ebffaa21b6b03aa23eb1b6a232b1aa9234a3b5447d636d4465635524694774436d6074a3ba21b6b03aa23eb1b6a232b1aa923e886dac0ea88fac6da88cac6aa48d28ef5f3f773f5ffd771f7ff75f3e53ff37fffffdfffffffffffffffffffffffffff32b1aa9234a3ba21b6b03aa23eb1b6a21a51dd10db581d511f58db511958d5490202200202802200228202000282228035524694774436d6075447d636d44656ffffbfffffffffffffffffffffffffffc6da88cac6aa48d28ee886dac0ea88fa0440045040400050445000404400405001100114101000141114001011001014ffffff7fffffffffffffffffffffffff blk1 r hb1 ok1 q hq with hbit | hdesc
    · exact h1 n hn hodd hb1 hbit
    · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
      rw [hnr] at hlt
      exact ⟨s, hlt⟩
  · by_cases hb2 : r ∈ [47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691]
    · rcases checkBlk_sound blk2 0xb1b6a232b1aa9234a3ba21b6b03aa23e29ff9bffaf9fbb9faffebb8fbffbaf9ffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffe886dac0ea88fac6da88cac6aa48d28ebb8fbffbaf9f29ff9bffaf9fbb9faffeebffaee3effeebe7ca7fe6ffebe7eee76d4465635524694774436d6075447d636d6075447d636d44656355246947744314001011001014011001141010001411febe7eee7ebffaee3effeebe7ca7fe6fffebb8fbffbaf9f29ff9bffaf9fbb9fa1aa9234a3ba21b6b03aa23eb1b6a232b636d4465635524694774436d6075447d01000141114001011001014011001141465635524694774436d6075447d636d4e7ca7fe6ffebe7eee7ebffaee3effeeb045040400050445000404400405004408d5491a51dd10db581d511f58db51195 blk2 r hb2 ok2 q hq with hbit | hdesc
      · exact h2 n hn hodd hb2 hbit
      · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
        rw [hnr] at hlt
        exact ⟨s, hlt⟩
    · by_cases hb3 : r ∈ [61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743]
      · rcases checkBlk_sound blk3 0x20220020280220022820200028222858db511958d5491a51dd10db581d511f11f58db511958d5491a51dd10db581d5fffedffffffefffffffefbeffefffffe511958d5491a51dd10db581d511f58dbffffdf7dffdfffffdfffdbffffffdfffa0808000a088a00080880080a0088008ffffffffffffffbfffffffffffffffff002028022002282020002822280020226d6075447d636d446563552469477443ba21b6b03aa23eb1b6a232b1aa9234a3f7df7ff7fffff7fff6fffffff7ffffffdb511958d5491a51dd10db581d511f5822800202200202802200228202000282cf94ffcdffd7cfddcfd7ff5dc7dffdd76ffebe7eee7ebffaee3effeebe7ca7fe11f58db511958d5491a51dd10db581d510010140110011410100014111400101a23eb1b6a232b1aa9234a3ba21b6b03a blk3 r hb3 ok3 q hq with hbit | hdesc
        · exact h3 n hn hodd hb3 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩
      · have hb4 : r ∈ [63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] := by
          have hmem : r ∈ ([45307, 45543, 45551, 45567, 45807, 45823, 46047, 46079, 46311, 46319, 46559, 46591, 46823, 46847, 47071, 47103, 47343, 47355, 47359, 47583, 47599, 47615, 47847, 47855, 47867, 47871, 48123, 48127, 48367, 48383, 48623, 48639, 48895, 49147, 49151, 61439, 61679, 61691, 61695, 61919, 61927, 61935, 61951, 62183, 62191, 62207, 62431, 62463, 62695, 62703, 62975, 63207, 63231, 63487, 63727, 63739, 63743, 63967, 63983, 63999, 64231, 64239, 64255, 64495, 64511, 64751, 64763, 64767, 64991, 65023, 65263, 65279, 65519, 65531, 65535] : List ℕ) := hr
          rw [l2_split] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        rcases checkBlk_sound blk4 0xffffffffffffffffffffffffffffffffa0808000a088a00080880080a008800800440045040400050445000404400405be7ca7fe6ffebe7eee7ebffaee3effee886dac0ea88fac6da88cac6aa48d28eeffffefffedffffffefffffffefbeffefd511f58db511958d5491a51dd10db581f58db511958d5491a51dd10db581d511dd10db581d511f58db511958d5491a51a51dd10db581d511f58db511958d5491faffebb8fbffbaf9f29ff9bffaf9fbb905044500040440040500440045040400ff5f3f773f5ffd771f7ff75f3e53ff376da88cac6aa48d28ee886dac0ea88facfffff7df7ff7fffff7fff6fffffff7ffffefffffffefbeffefffffefffedffffbe7eee7ebffaee3effeebe7ca7fe6ffe01401100114101000141114001011001 blk4 r hb4 ok4 q hq with hbit | hdesc
        · exact h4 n hn hodd hb4 hbit
        · obtain ⟨s, hlt⟩ := canDescendAux_sound (r + 131072 * q) 40 16777216 (r + 131072 * q) t hdesc
          rw [hnr] at hlt
          exact ⟨s, hlt⟩

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H2_R1
