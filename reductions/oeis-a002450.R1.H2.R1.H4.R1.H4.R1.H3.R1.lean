import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1

/-!
2-adic accelerated Collatz affine-drop reduction of `oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H3`
(`75` classes mod `2^17 = 131,072`) lifted to `mod 2^24 = 16,777,216`.

A five-stage sieve (`17 → 18 → 20 → 21 → 23 → 24`) certifies uniform affine descent
below `n` via `residue_affine` and `accelerated_iterate` for `3,840` of `9,600`
residue classes (`40.00%` of `H3`), partitioning the `5,760` surviving classes
across `H1..H4` via `Nat.testBit` masks indexed by `n % 131072`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H3_R1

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

private lemma block_run (base : List ℕ) (mask n : ℕ) (hmem : n % 131072 ∈ base)
    (hcov :
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      let stages : List (ℕ × ℕ) := [(17, 18), (18, 20), (20, 21), (21, 23), (23, 24)]
      let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
        L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
          (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
        base
      surv.all (fun x => mask.testBit (base.idxOf (x % 131072) * 128 + x / 131072)) = true) :
    mask.testBit (base.idxOf (n % 131072) * 128 + n / 131072 % 128) = true ∨
      ∃ t : ℕ, collatz^[t] n < n := by
  have m17 : n % 2 ^ 17 ∈ base := by
    simpa [show (2 : ℕ) ^ 17 = 131072 by norm_num] using hmem
  rcases stage_step 17 18 n (by decide) m17 with m18 | hwin; swap; exact Or.inr hwin
  rcases stage_step 18 20 n (by decide) m18 with m20 | hwin; swap; exact Or.inr hwin
  rcases stage_step 20 21 n (by decide) m20 with m21 | hwin; swap; exact Or.inr hwin
  rcases stage_step 21 23 n (by decide) m21 with m23 | hwin; swap; exact Or.inr hwin
  rcases stage_step 23 24 n (by decide) m23 with m24 | hwin; swap; exact Or.inr hwin
  left
  have hb := List.all_eq_true.mp hcov (n % 2 ^ 24) m24
  have hm131072 : (n % 2 ^ 24) % 131072 = n % 131072 := by omega
  have hdiv131072 : (n % 2 ^ 24) / 131072 = n / 131072 % 128 := by omega
  rw [← hm131072, ← hdiv131072]
  exact hb

private lemma mem_blocks :
    ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ).all (fun x =>
      decide (x ∈ ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123] : List ℕ)) || decide (x ∈ ([80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207] : List ℕ)) ||
      decide (x ∈ ([94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495] : List ℕ)) || decide (x ∈ ([96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(17, 18), (18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123] : List ℕ)
    surv.all (fun x =>
      (0xf9f29ff9bffaf9fbb9faffebb8fbffba465635524694774436d6075447d636d4ffffffffffffefffffffffffffffffff5447d636d4465635524694774436d60711001014011001141010001411140010b1b6a232b1aa9234a3ba21b6b03aa23ea88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6defffffffefbeffefffffefffedffffff3e53ff37ff5f3f773f5ffd771f7ff75f400050445000404400405004400450407fe6ffebe7eee7ebffaee3effeebe7cadfffffffdf7dffdfffffdfffdbffffffd5491a51dd10db581d511f58db5119581f7ff75f3e53ff37ff5f3f773f5ffd77ee886dac0ea88fac6da88cac6aa48d28ffbfffffffbefbffbfffffbfffb7ffffff5dc7dffdd7cf94ffcdffd7cfddcfd7fffedffffffefffffffefbeffefffffe : ℕ).testBit (([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123] : List ℕ).idxOf (x % 131072) * 128 + x / 131072)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(17, 18), (18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207] : List ℕ)
    surv.all (fun x =>
      (0xdffdfffffdfffdbffffffdfffffffdf7ffffffffffffffffff7fffffffffffffa88cac6aa48d28ee886dac0ea88fac6db03aa23eb1b6a232b1aa9234a3ba21b6fffefffffffefbeffefffffefffedfff0808000a088a00080880080a0088008afffffffffffffffffeffffffffffffff4001011001014011001141010001411114101000141114001011001014011001fffffbfffb7ffffffbfffffffbefbffb4694774436d6075447d636d4465635521410100014111400101100101401100101401100114101000141114001011001f94ffcdffd7cfddcfd7ff5dc7dffdd7ce7ca7fe6ffebe7eee7ebffaee3effeebfffefffffffffffffffffffffffffffff75f3e53ff37ff5f3f773f5ffd771f7f1d511f58db511958d5491a51dd10db583ba21b6b03aa23eb1b6a232b1aa9234a : ℕ).testBit (([80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207] : List ℕ).idxOf (x % 131072) * 128 + x / 131072)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(17, 18), (18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495] : List ℕ)
    surv.all (fun x =>
      (0x40040500440045040400050445000404075447d636d4465635524694774436d6af9f29ff9bffaf9fbb9faffebb8fbffbc6aa48d28ee886dac0ea88fac6da88ca0880080a0088008a0808000a088a000841114001011001014011001141010001ffffffffffffffffffffffffffffffffaffebb8fbffbaf9f29ff9bffaf9fbb9f7ebffaee3effeebe7ca7fe6ffebe7eeea088a00080880080a0088008a0808000dfffdbffffffdfffffffdf7dffdffffffbaf9f29ff9bffaf9fbb9faffebb8fbffaf9fbb9faffebb8fbffbaf9f29ff9bf3aa23eb1b6a232b1aa9234a3ba21b6b0f94ffcdffd7cfddcfd7ff5dc7dffdd7c40040500440045040400050445000404fd7ff5dc7dffdd7cf94ffcdffd7cfddc7ff75f3e53ff37ff5f3f773f5ffd771ff75f3e53ff37ff5f3f773f5ffd771f7f : ℕ).testBit (([94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495] : List ℕ).idxOf (x % 131072) * 128 + x / 131072)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(17, 18), (18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ)
    surv.all (fun x =>
      (0x34a3ba21b6b03aa23eb1b6a232b1aa92bffaf9fbb9faffebb8fbffbaf9f29ff9fffffffffffffffffffffffffffeffff71f7ff75f3e53ff37ff5f3f773f5ffd7ffffefffffffffffffffffffffffffff4111400101100101401100114101000188cac6aa48d28ee886dac0ea88fac6da436d6075447d636d4465635524694774fbffbaf9f29ff9bffaf9fbb9faffebb8b511958d5491a51dd10db581d511f58d00050445000404400405004400450404ffffffffffffffffffbfffffffffffff44004504040005044500040440040500da88cac6aa48d28ee886dac0ea88fac66dac0ea88fac6da88cac6aa48d28ee88ffffdfffdbffffffdfffffffdf7dffdf6d4465635524694774436d6075447d63fcdffd7cfddcfd7ff5dc7dffdd7cf94f : ℕ).testBit (([96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ).idxOf (x % 131072) * 128 + x / 131072)) = true := by
  decide +kernel

/-- Surviving classes mod `16,777,216` (`2^24`), block 1 (`19` of `75` base classes). -/
def H1 : Prop :=
  let L : List ℕ := [77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123]
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ L →
    (0xf9f29ff9bffaf9fbb9faffebb8fbffba465635524694774436d6075447d636d4ffffffffffffefffffffffffffffffff5447d636d4465635524694774436d60711001014011001141010001411140010b1b6a232b1aa9234a3ba21b6b03aa23ea88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6defffffffefbeffefffffefffedffffff3e53ff37ff5f3f773f5ffd771f7ff75f400050445000404400405004400450407fe6ffebe7eee7ebffaee3effeebe7cadfffffffdf7dffdfffffdfffdbffffffd5491a51dd10db581d511f58db5119581f7ff75f3e53ff37ff5f3f773f5ffd77ee886dac0ea88fac6da88cac6aa48d28ffbfffffffbefbffbfffffbfffb7ffffff5dc7dffdd7cf94ffcdffd7cfddcfd7fffedffffffefffffffefbeffefffffe : ℕ).testBit (L.idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 2 (`19` of `75` base classes). -/
def H2 : Prop :=
  let L : List ℕ := [80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207]
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ L →
    (0xdffdfffffdfffdbffffffdfffffffdf7ffffffffffffffffff7fffffffffffffa88cac6aa48d28ee886dac0ea88fac6db03aa23eb1b6a232b1aa9234a3ba21b6fffefffffffefbeffefffffefffedfff0808000a088a00080880080a0088008afffffffffffffffffeffffffffffffff4001011001014011001141010001411114101000141114001011001014011001fffffbfffb7ffffffbfffffffbefbffb4694774436d6075447d636d4465635521410100014111400101100101401100101401100114101000141114001011001f94ffcdffd7cfddcfd7ff5dc7dffdd7ce7ca7fe6ffebe7eee7ebffaee3effeebfffefffffffffffffffffffffffffffff75f3e53ff37ff5f3f773f5ffd771f7f1d511f58db511958d5491a51dd10db583ba21b6b03aa23eb1b6a232b1aa9234a : ℕ).testBit (L.idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 3 (`19` of `75` base classes). -/
def H3 : Prop :=
  let L : List ℕ := [94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495]
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ L →
    (0x40040500440045040400050445000404075447d636d4465635524694774436d6af9f29ff9bffaf9fbb9faffebb8fbffbc6aa48d28ee886dac0ea88fac6da88ca0880080a0088008a0808000a088a000841114001011001014011001141010001ffffffffffffffffffffffffffffffffaffebb8fbffbaf9f29ff9bffaf9fbb9f7ebffaee3effeebe7ca7fe6ffebe7eeea088a00080880080a0088008a0808000dfffdbffffffdfffffffdf7dffdffffffbaf9f29ff9bffaf9fbb9faffebb8fbffaf9fbb9faffebb8fbffbaf9f29ff9bf3aa23eb1b6a232b1aa9234a3ba21b6b0f94ffcdffd7cfddcfd7ff5dc7dffdd7c40040500440045040400050445000404fd7ff5dc7dffdd7cf94ffcdffd7cfddc7ff75f3e53ff37ff5f3f773f5ffd771ff75f3e53ff37ff5f3f773f5ffd771f7f : ℕ).testBit (L.idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 4 (`18` of `75` base classes). -/
def H4 : Prop :=
  let L : List ℕ := [96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831]
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 131072 ∈ L →
    (0x34a3ba21b6b03aa23eb1b6a232b1aa92bffaf9fbb9faffebb8fbffbaf9f29ff9fffffffffffffffffffffffffffeffff71f7ff75f3e53ff37ff5f3f773f5ffd7ffffefffffffffffffffffffffffffff4111400101100101401100114101000188cac6aa48d28ee886dac0ea88fac6da436d6075447d636d4465635524694774fbffbaf9f29ff9bffaf9fbb9faffebb8b511958d5491a51dd10db581d511f58d00050445000404400405004400450404ffffffffffffffffffbfffffffffffff44004504040005044500040440040500da88cac6aa48d28ee886dac0ea88fac66dac0ea88fac6da88cac6aa48d28ee88ffffdfffdbffffffdfffffffdf7dffdf6d4465635524694774436d6075447d63fcdffd7cfddcfd7ff5dc7dffdd7cf94f : ℕ).testBit (L.idxOf (n % 131072) * 128 + n / 131072 % 128) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  have hmb := List.all_eq_true.mp mem_blocks (n % 131072) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | h4b
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3b
    · rcases Bool.or_eq_true_iff.mp h12 with h1b | h2b
      · have hm := of_decide_eq_true h1b
        rcases block_run [77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087, 79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123] 0xf9f29ff9bffaf9fbb9faffebb8fbffba465635524694774436d6075447d636d4ffffffffffffefffffffffffffffffff5447d636d4465635524694774436d60711001014011001141010001411140010b1b6a232b1aa9234a3ba21b6b03aa23ea88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6defffffffefbeffefffffefffedffffff3e53ff37ff5f3f773f5ffd771f7ff75f400050445000404400405004400450407fe6ffebe7eee7ebffaee3effeebe7cadfffffffdf7dffdfffffdfffdbffffffd5491a51dd10db581d511f58db5119581f7ff75f3e53ff37ff5f3f773f5ffd77ee886dac0ea88fac6da88cac6aa48d28ffbfffffffbefbffbfffffbfffb7ffffff5dc7dffdd7cf94ffcdffd7cfddcfd7fffedffffffefffffffefbeffefffffe n hm cover_b0 with htb | hwin
        · exact h1 n hn hodd hm htb
        · exact hwin
      · have hm := of_decide_eq_true h2b
        rcases block_run [80127, 80351, 80367, 80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647, 81663, 81903, 81915, 81919, 94207] 0xdffdfffffdfffdbffffffdfffffffdf7ffffffffffffffffff7fffffffffffffa88cac6aa48d28ee886dac0ea88fac6db03aa23eb1b6a232b1aa9234a3ba21b6fffefffffffefbeffefffffefffedfff0808000a088a00080880080a0088008afffffffffffffffffeffffffffffffff4001011001014011001141010001411114101000141114001011001014011001fffffbfffb7ffffffbfffffffbefbffb4694774436d6075447d636d4465635521410100014111400101100101401100101401100114101000141114001011001f94ffcdffd7cfddcfd7ff5dc7dffdd7ce7ca7fe6ffebe7eee7ebffaee3effeebfffefffffffffffffffffffffffffffff75f3e53ff37ff5f3f773f5ffd771f7f1d511f58db511958d5491a51dd10db583ba21b6b03aa23eb1b6a232b1aa9234a n hm cover_b1 with htb | hwin
        · exact h2 n hn hodd hm htb
        · exact hwin
    · have hm := of_decide_eq_true h3b
      rcases block_run [94447, 94459, 94687, 94695, 94703, 94719, 94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999, 96255, 96495] 0x40040500440045040400050445000404075447d636d4465635524694774436d6af9f29ff9bffaf9fbb9faffebb8fbffbc6aa48d28ee886dac0ea88fac6da88ca0880080a0088008a0808000a088a000841114001011001014011001141010001ffffffffffffffffffffffffffffffffaffebb8fbffbaf9f29ff9bffaf9fbb9f7ebffaee3effeebe7ca7fe6ffebe7eeea088a00080880080a0088008a0808000dfffdbffffffdfffffffdf7dffdffffffbaf9f29ff9bffaf9fbb9faffebb8fbffaf9fbb9faffebb8fbffbaf9f29ff9bf3aa23eb1b6a232b1aa9234a3ba21b6b0f94ffcdffd7cfddcfd7ff5dc7dffdd7c40040500440045040400050445000404fd7ff5dc7dffdd7cf94ffcdffd7cfddc7ff75f3e53ff37ff5f3f773f5ffd771ff75f3e53ff37ff5f3f773f5ffd771f7f n hm cover_b2 with htb | hwin
      · exact h3 n hn hodd hm htb
      · exact hwin
  · have hm := of_decide_eq_true h4b
    rcases block_run [96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531, 97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] 0x34a3ba21b6b03aa23eb1b6a232b1aa92bffaf9fbb9faffebb8fbffbaf9f29ff9fffffffffffffffffffffffffffeffff71f7ff75f3e53ff37ff5f3f773f5ffd7ffffefffffffffffffffffffffffffff4111400101100101401100114101000188cac6aa48d28ee886dac0ea88fac6da436d6075447d636d4465635524694774fbffbaf9f29ff9bffaf9fbb9faffebb8b511958d5491a51dd10db581d511f58d00050445000404400405004400450404ffffffffffffffffffbfffffffffffff44004504040005044500040440040500da88cac6aa48d28ee886dac0ea88fac66dac0ea88fac6da88cac6aa48d28ee88ffffdfffdbffffffdfffffffdf7dffdf6d4465635524694774436d6075447d63fcdffd7cfddcfd7ff5dc7dffdd7cf94f n hm cover_b3 with htb | hwin
    · exact h4 n hn hodd hm htb
    · exact hwin

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H3_R1
