import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1

/-!
2-adic accelerated Collatz affine-drop reduction of `oeis-a002450.R1.H2.R1.H3.R1.H2`
(`47` classes mod `2^14 = 16,384`) lifted to `mod 2^23 = 8,388,608`.

A six-stage sieve (`14 → 15 → 16 → 18 → 20 → 21 → 23`) certifies uniform affine
descent below `n` via `residue_affine` and `accelerated_iterate` for `12,284` of
`24,064` residue classes (`51.05%` of `H2`), partitioning the `11,780` surviving
classes across `H1..H4` via `Nat.testBit` masks indexed by `n % 16384`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a002450

private lemma cert_drop (k b n : ℕ) (hb : b = n % 2 ^ k)
    (hdrop : (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k] b < b)
    (hslope : (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k] (2 ^ k + b) ≤
      2 ^ k + (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k] b) :
    ∃ m : ℕ, collatz^[m] n < n := by
  let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine T (fun _ => rfl) k b
  have ha1 := ha 1
  simp only [mul_one] at ha1
  have ha_le : a ≤ 2 ^ k := by
    have h1 : a + T^[k] b ≤ 2 ^ k + T^[k] b := by rw [← ha1]; exact hslope
    omega
  let q := n / 2 ^ k
  have hnq : n = 2 ^ k * q + b := by dsimp [q]; rw [hb, Nat.div_add_mod]
  have hcalc : T^[k] n = a * q + T^[k] b := by
    calc T^[k] n = T^[k] (2 ^ k * q + b) := by rw [← hnq]
      _ = a * q + T^[k] b := ha q
  obtain ⟨m, hm⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate T (fun _ => rfl) n k
  refine ⟨m, ?_⟩
  have hqm : a * q ≤ 2 ^ k * q := Nat.mul_le_mul_right q ha_le
  calc collatz^[m] n = T^[k] n := hm
    _ = a * q + T^[k] b := hcalc
    _ ≤ 2 ^ k * q + T^[k] b := Nat.add_le_add_right hqm _
    _ < 2 ^ k * q + b := Nat.add_lt_add_left hdrop _
    _ = n := hnq.symm

private lemma stage_step (k0 k1 n : ℕ) (hk : k0 ≤ k1) {L : List ℕ} (hmem : n % 2 ^ k0 ∈ L) :
    (n % 2 ^ k1 ∈ L.flatMap (fun r =>
      (List.range (2 ^ (k1 - k0))).map (fun t => r + t * 2 ^ k0) |>.filter
        (fun c => !(decide ((fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k1] c < c) &&
          decide ((fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k1] (2 ^ k1 + c) ≤
            2 ^ k1 + (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[k1] c))))) ∨
      ∃ m : ℕ, collatz^[m] n < n := by
  let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let M0 := 2 ^ k0
  let M1 := 2 ^ k1
  have hM1 : M1 = 2 ^ (k1 - k0) * M0 := by
    dsimp [M0, M1]
    rw [← pow_add, show k1 - k0 + k0 = k1 by omega]
  have hM0pos : 0 < M0 := by dsimp [M0]; positivity
  have hMdvd : M0 ∣ M1 := ⟨2 ^ (k1 - k0), by rw [hM1, mul_comm]⟩
  let r := n % M0
  let t := (n % M1) / M0
  have ht : t < 2 ^ (k1 - k0) := by
    dsimp [t]
    rw [Nat.div_lt_iff_lt_mul hM0pos, ← hM1]
    exact Nat.mod_lt n (by dsimp [M1]; positivity)
  have hEq : r + t * M0 = n % M1 := by
    dsimp [r, t]
    rw [← Nat.mod_mod_of_dvd n hMdvd, mul_comm ((n % M1) / M0) M0, Nat.mod_add_div]
  by_cases hdrop : (decide (T^[k1] (n % M1) < n % M1) &&
      decide (T^[k1] (M1 + n % M1) ≤ M1 + T^[k1] (n % M1))) = true
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hdrop
    exact cert_drop k1 (n % M1) n rfl hdrop.1 hdrop.2
  · left
    refine List.mem_flatMap.mpr ⟨r, hmem, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, hEq⟩
    · simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr hdrop

private lemma block_run (base : List ℕ) (mask n : ℕ) (hmem : n % 16384 ∈ base)
    (hcov :
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      let stages : List (ℕ × ℕ) := [(14, 15), (15, 16), (16, 18), (18, 20), (20, 21), (21, 23)]
      let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
        L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
          (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
        base
      surv.all (fun x => mask.testBit (base.idxOf (x % 16384) * 512 + x / 16384)) = true) :
    mask.testBit (base.idxOf (n % 16384) * 512 + n / 16384 % 512) = true ∨
      ∃ t : ℕ, collatz^[t] n < n := by
  have m14 : n % 2 ^ 14 ∈ base := by
    simpa [show (2 : ℕ) ^ 14 = 16384 by norm_num] using hmem
  rcases stage_step 14 15 n (by decide) m14 with m15 | hwin; swap; exact Or.inr hwin
  rcases stage_step 15 16 n (by decide) m15 with m16 | hwin; swap; exact Or.inr hwin
  rcases stage_step 16 18 n (by decide) m16 with m18 | hwin; swap; exact Or.inr hwin
  rcases stage_step 18 20 n (by decide) m18 with m20 | hwin; swap; exact Or.inr hwin
  rcases stage_step 20 21 n (by decide) m20 with m21 | hwin; swap; exact Or.inr hwin
  rcases stage_step 21 23 n (by decide) m21 with m23 | hwin; swap; exact Or.inr hwin
  left
  have hb := List.all_eq_true.mp hcov (n % 2 ^ 23) m23
  have hm16384 : (n % 2 ^ 23) % 16384 = n % 16384 := by omega
  have hdiv16384 : (n % 2 ^ 23) / 16384 = n / 16384 % 512 := by omega
  rw [← hm16384, ← hdiv16384]
  exact hb

private lemma mem_blocks :
    ([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815, 5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055, 6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327, 7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ).all (fun x =>
      decide (x ∈ ([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] : List ℕ)) || decide (x ∈ ([5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] : List ℕ)) ||
      decide (x ∈ ([6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] : List ℕ)) || decide (x ∈ ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(14, 15), (15, 16), (16, 18), (18, 20), (20, 21), (21, 23)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] : List ℕ)
    surv.all (fun x =>
      (0xc0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a28c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8284ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c654605765416467414461454451606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724ffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffff10100010100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110efa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36a0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42ed9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022007cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfdfaf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7 : ℕ).testBit (([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] : List ℕ).idxOf (x % 16384) * 512 + x / 16384)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(14, 15), (15, 16), (16, 18), (18, 20), (20, 21), (21, 23)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] : List ℕ)
    surv.all (fun x =>
      (0x5746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063223b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81000040040400040444000400440004044000040000000404440404000400040440004404040004044404040044000400400044040400040400040400440004044f8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0ae37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3ffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfaff4040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000040000000404408080008080088000808800080080800080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011762a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230aeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726fe : ℕ).testBit (([5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] : List ℕ).idxOf (x % 16384) * 512 + x / 16384)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(14, 15), (15, 16), (16, 18), (18, 20), (20, 21), (21, 23)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] : List ℕ)
    surv.all (fun x =>
      (0x1815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c915ac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cf9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9f00101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100000fbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9ab257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160637f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f70010010001101010001010001010011000101100010010100010111000100110001011000010000000101110101000100010110001101010001011101010011067f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f39415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8595910581afffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbf33808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b0 : ℕ).testBit (([6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] : List ℕ).idxOf (x % 16384) * 512 + x / 16384)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(14, 15), (15, 16), (16, 18), (18, 20), (20, 21), (21, 23)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ)
    surv.all (fun x =>
      (0x4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5dfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfa82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aecfffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbffffff0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42eb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbb8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0aefffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfa0b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b229c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515816d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf : ℕ).testBit (([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ).idxOf (x % 16384) * 512 + x / 16384)) = true := by
  decide +kernel

/-- Surviving classes mod `8,388,608` (`2^23`), block 1 (`12` of `47` base classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] : List ℕ) →
    (0xc0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a28c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8284ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c654605765416467414461454451606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724ffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffff10100010100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110efa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36a0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42ed9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022007cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfdfaf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7 : ℕ).testBit (([4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `8,388,608` (`2^23`), block 2 (`12` of `47` base classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] : List ℕ) →
    (0x5746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063223b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81000040040400040444000400440004044000040000000404440404000400040440004404040004044404040044000400400044040400040400040400440004044f8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0ae37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3ffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfaff4040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000040000000404408080008080088000808800080080800080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011762a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230aeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726fe : ℕ).testBit (([5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `8,388,608` (`2^23`), block 3 (`12` of `47` base classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] : List ℕ) →
    (0x1815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c915ac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cf9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9f00101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100000fbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9ab257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160637f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f70010010001101010001010001010011000101100010010100010111000100110001011000010000000101110101000100010110001101010001011101010011067f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f39415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8595910581afffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbf33808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b0 : ℕ).testBit (([6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `8,388,608` (`2^23`), block 4 (`11` of `47` base classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ) →
    (0x4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5dfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfa82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aecfffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbffffff0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42eb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbb8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0aefffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfa0b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b229c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515816d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf : ℕ).testBit (([7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] : List ℕ).idxOf (n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  have hmb := List.all_eq_true.mp mem_blocks (n % 16384) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | h4b
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3b
    · rcases Bool.or_eq_true_iff.mp h12 with h1b | h2b
      · have hm := of_decide_eq_true h1b
        rcases block_run [4255, 4263, 4287, 4303, 4319, 4511, 4543, 4763, 4767, 4775, 4799, 4815] 0xc0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a28c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8284ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c654605765416467414461454451606325746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724ffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5fffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffff10100010100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110efa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36a0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42ed9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815022020200020222020200220002002000220202000202000202002200020220002002020002022200020022000202200002000000020222020200020002022007cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfdfaf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7 n hm cover_b0 with htb | hwin
        · exact h1 n hn hodd hm htb
        · exact hwin
      · have hm := of_decide_eq_true h2b
        rcases block_run [5055, 5279, 5287, 5311, 5343, 5535, 5567, 5583, 5791, 5823, 5839, 6055] 0x5746054654560670117606564516067217020476444644741576165644160650574605725456467415741656051606724546057654164674144614544516063223b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81000040040400040444000400440004044000040000000404440404000400040440004404040004044404040044000400400044040400040400040400440004044f8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0ae37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3ffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfaff4040400040004044000440404000404440404004400040040004404040004040004040044000404400040040400040444000400440004044000040000000404408080008080088000808800080080800080888000800880008088000080000000808880808000800080880008808080008088808080088000800800088080800065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160632574605465456067011762a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230aeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726fe n hm cover_b1 with htb | hwin
        · exact h2 n hn hodd hm htb
        · exact hwin
    · have hm := of_decide_eq_true h3b
      rcases block_run [6079, 6303, 6311, 6351, 6367, 6591, 6811, 6823, 6847, 6863, 7103, 7327] 0x1815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c915ac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cf9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9f00101110101000100010110001101010001011101010011000100100011010100010100010100110001011000100101000101110001001100010110000100000fbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9ab257460546545606701176065645160672170204764446447415761656441606505746057254564674157416560516067245460576541646741446145445160637f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f367f1f775f3f37db575d3ff357f70010010001101010001010001010011000101100010010100010111000100110001011000010000000101110101000100010110001101010001011101010011067f1f775f3f37db575d3ff357f77f7f167d1dff173f37db567c1fd5573f7777367f1eff5f3f371b577d3ff757fd3f7b327f1fff5e2f17db173937f757ff7f5f39415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8595910581afffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbf33808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b0 n hm cover_b2 with htb | hwin
      · exact h3 n hn hodd hm htb
      · exact hwin
  · have hm := of_decide_eq_true h4b
    rcases block_run [7335, 7359, 7583, 7615, 7835, 7839, 7871, 7887, 8095, 8127, 8351] 0x4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf6d59f07f555cfddddcd9fc7bfd7cfcdc6d5dfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfa82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aecfffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbffffff0408ec888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42eb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbb8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c88e82aec2cac882c0ca0aefffffefffffefbfefbfffedefeefffdcfffffffeffeeebfefffffa9effe6feeefffffffffffefbfefffffedeffeffffeffefffdfdffefbfefffefedeffcffbfa0b03282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b229c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515816d59f07f555cfddddcd9fc7bfd7cfcdc6d5df4ffdd5ff4fdecc9fc7ffd78bc5f6c5ce4dfdd5ffdfd7cd9fc7ddd7cfcdf6d5d74ffcd5fddfdfc59f477fc5cfcdf n hm cover_b3 with htb | hwin
    · exact h4 n hn hodd hm htb
    · exact hwin

end OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H2_R1
