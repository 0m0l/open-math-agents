import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1

/-!
2-adic accelerated Collatz affine-drop reduction of `oeis-a002450.R1.H2.R1.H1.R1.H3.R1.H1`
(`110` classes mod `2^18 = 262,144`) lifted to `mod 2^24 = 16,777,216`.

A four-stage sieve (`18 → 20 → 21 → 23 → 24`) certifies uniform affine descent
below `n` via `residue_affine` and `accelerated_iterate` for `3,112` of `7,040`
residue classes (`44.20%` of `H1`), partitioning the `3,928` surviving classes
across `H1..H4` via `Nat.testBit` masks indexed by `n % 262144`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1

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

private lemma block_run (base : List ℕ) (mask n : ℕ) (hmem : n % 262144 ∈ base)
    (hcov :
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      let stages : List (ℕ × ℕ) := [(18, 20), (20, 21), (21, 23), (23, 24)]
      let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
        L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
          (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
        base
      surv.all (fun x => mask.testBit (base.idxOf (x % 262144) * 64 + x / 262144)) = true) :
    mask.testBit (base.idxOf (n % 262144) * 64 + n / 262144 % 64) = true ∨
      ∃ t : ℕ, collatz^[t] n < n := by
  have m18 : n % 2 ^ 18 ∈ base := by
    simpa [show (2 : ℕ) ^ 18 = 262144 by norm_num] using hmem
  rcases stage_step 18 20 n (by decide) m18 with m20 | hwin; swap; exact Or.inr hwin
  rcases stage_step 20 21 n (by decide) m20 with m21 | hwin; swap; exact Or.inr hwin
  rcases stage_step 21 23 n (by decide) m21 with m23 | hwin; swap; exact Or.inr hwin
  rcases stage_step 23 24 n (by decide) m23 with m24 | hwin; swap; exact Or.inr hwin
  left
  have hb := List.all_eq_true.mp hcov (n % 2 ^ 24) m24
  have hm262144 : (n % 2 ^ 24) % 262144 = n % 262144 := by omega
  have hdiv262144 : (n % 2 ^ 24) / 262144 = n / 262144 % 64 := by omega
  rw [← hm262144, ← hdiv262144]
  exact hb

private lemma mem_blocks :
    ([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315, 12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991, 41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627, 57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ).all (fun x =>
      decide (x ∈ ([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ)) || decide (x ∈ ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ)) ||
      decide (x ∈ ([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ)) || decide (x ∈ ([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b0 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ)
    surv.all (fun x =>
      (0x2032b0228230a0b2282c880cac08a08c850591019581141150461416440656047cdd5cf94df4dc7d461416440656045094df4dc7d7cdd5cf9581141185059101fbfffb6fbffbfbff880cac08a08c282c4118505910195811ffdfdfffdfffdb7d5f37573e537d371f032b0228230a0b227d7cdd5cf94df4dcdf4dc7d7cdd5cf9450461416440656046e3ebe6eae7ca6fab9f29be9b8faf9ba82c880cac08a08c2eae7ca6fa6e3ebe68a08c282c880cac04164406560450461644065604504614137573e537d371f5fffefefffefffedbef4dc7d7cdd5cf94ddc7d7cdd5cf94df4 : ℕ).testBit (([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ).idxOf (x % 262144) * 64 + x / 262144)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b1 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ)
    surv.all (fun x =>
      (0x7573e537d371f5f3fffdb7dffdfdfffde3ebe6eae7ca6fa6fffedbeffefefffedfffdfffdb7dffdf1141185059101958ffffffffffffff7f1f5f37573e537d372c880cac08a08c28df4dc7d7cdd5cf946141644065604504dc7d7cdd5cf94df4dfdfffdfffdb7dfffbffffffffffffffc7d7cdd5cf94df4d9f29be9b8faf9bab371f5f37573e537d282c880cac08a08cfefffedbeffefeff019581141185059185059101958114115cf94df4dc7d7cddfffffffff7fffffffdfffdb7dffdfdff6fa6e3ebe6eae7ca6440656045046141fffefffedbeffefe6eae7ca6fa6e3ebe : ℕ).testBit (([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ).idxOf (x % 262144) * 64 + x / 262144)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b2 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ)
    surv.all (fun x =>
      (0xa0b22032b022823d371f5f37573e53711850591019581148a08c282c880cac0c7d7cdd5cf94df4db0228230a0b220321019581141185059bffbfbfffbfffb6f880cac08a08c282cfffdb7dffdfdfffd141644065604504616440656045046147573e537d371f5f38230a0b22032b022ffbfffb6fbffbfbf6df7ff7f7fff7fff06560450461416446fbffbfbfffbfffba6e3ebe6eae7ca6fffbfffffffffffff0591019581141185fff6df7ff7f7fff71416440656045046d7cdd5cf94df4dc781141185059101956eae7ca6fa6e3ebec7d7cdd5cf94df4d : ℕ).testBit (([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ).idxOf (x % 262144) * 64 + x / 262144)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_b3 :
    let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    let stages : List (ℕ × ℕ) := [(18, 20), (20, 21), (21, 23), (23, 24)]
    let surv := stages.foldl (fun (L : List ℕ) (p : ℕ × ℕ) =>
      L.flatMap (fun r => (List.range (2 ^ (p.2 - p.1))).map (fun t => r + t * 2 ^ p.1) |>.filter
        (fun c => !(decide (T^[p.2] c < c) && decide (T^[p.2] (2 ^ p.2 + c) ≤ 2 ^ p.2 + T^[p.2] c)))))
      ([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ)
    surv.all (fun x =>
      (0xffffffffffffdffff5f37573e537d371059101958114118560450461416440659bab9f29be9b8faf6440656045046141b0228230a0b22032f94df4dc7d7cdd5cefffefffedbeffef5811411850591019dd5cf94df4dc7d7c37573e537d371f5f1f5f37573e537d37c08a08c282c880ca1141185059101958af9bab9f29be9b8ffefefffefffedbef3e537d371f5f375759101958114118505cf94df4dc7d7cdd22032b0228230a0befefffefffedbeff6eae7ca6fa6e3ebe032b0228230a0b22880cac08a08c282cfdfdfffdfffdb7df230a0b22032b0228 : ℕ).testBit (([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ).idxOf (x % 262144) * 64 + x / 262144)) = true := by
  decide +kernel

/-- Surviving classes mod `16,777,216` (`2^24`), block 1 (`28` of `110` base classes). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ) →
    (0x2032b0228230a0b2282c880cac08a08c850591019581141150461416440656047cdd5cf94df4dc7d461416440656045094df4dc7d7cdd5cf9581141185059101fbfffb6fbffbfbff880cac08a08c282c4118505910195811ffdfdfffdfffdb7d5f37573e537d371f032b0228230a0b227d7cdd5cf94df4dcdf4dc7d7cdd5cf9450461416440656046e3ebe6eae7ca6fab9f29be9b8faf9ba82c880cac08a08c2eae7ca6fa6e3ebe68a08c282c880cac04164406560450461644065604504614137573e537d371f5fffefefffefffedbef4dc7d7cdd5cf94ddc7d7cdd5cf94df4 : ℕ).testBit (([8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 2 (`28` of `110` base classes). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ) →
    (0x7573e537d371f5f3fffdb7dffdfdfffde3ebe6eae7ca6fa6fffedbeffefefffedfffdfffdb7dffdf1141185059101958ffffffffffffff7f1f5f37573e537d372c880cac08a08c28df4dc7d7cdd5cf946141644065604504dc7d7cdd5cf94df4dfdfffdfffdb7dfffbffffffffffffffc7d7cdd5cf94df4d9f29be9b8faf9bab371f5f37573e537d282c880cac08a08cfefffedbeffefeff019581141185059185059101958114115cf94df4dc7d7cddfffffffff7fffffffdfffdb7dffdfdff6fa6e3ebe6eae7ca6440656045046141fffefffedbeffefe6eae7ca6fa6e3ebe : ℕ).testBit (([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 3 (`27` of `110` base classes). -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ) →
    (0xa0b22032b022823d371f5f37573e53711850591019581148a08c282c880cac0c7d7cdd5cf94df4db0228230a0b220321019581141185059bffbfbfffbfffb6f880cac08a08c282cfffdb7dffdfdfffd141644065604504616440656045046147573e537d371f5f38230a0b22032b022ffbfffb6fbffbfbf6df7ff7f7fff7fff06560450461416446fbffbfbfffbfffba6e3ebe6eae7ca6fffbfffffffffffff0591019581141185fff6df7ff7f7fff71416440656045046d7cdd5cf94df4dc781141185059101956eae7ca6fa6e3ebec7d7cdd5cf94df4d : ℕ).testBit (([41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

/-- Surviving classes mod `16,777,216` (`2^24`), block 4 (`27` of `110` base classes). -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 262144 ∈ ([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ) →
    (0xffffffffffffdffff5f37573e537d371059101958114118560450461416440659bab9f29be9b8faf6440656045046141b0228230a0b22032f94df4dc7d7cdd5cefffefffedbeffef5811411850591019dd5cf94df4dc7d7c37573e537d371f5f1f5f37573e537d37c08a08c282c880ca1141185059101958af9bab9f29be9b8ffefefffefffedbef3e537d371f5f375759101958114118505cf94df4dc7d7cdd22032b0228230a0befefffefffedbeff6eae7ca6fa6e3ebe032b0228230a0b22880cac08a08c282cfdfdfffdfffdb7df230a0b22032b0228 : ℕ).testBit (([57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  have hmb := List.all_eq_true.mp mem_blocks (n % 262144) hmem
  rcases Bool.or_eq_true_iff.mp hmb with h123 | h4b
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3b
    · rcases Bool.or_eq_true_iff.mp h12 with h1b | h2b
      · have hm := of_decide_eq_true h1b
        rcases block_run [8219, 8223, 8239, 8255, 8475, 8511, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9775, 10011, 10303, 10311, 11039, 11071, 11291, 11295, 11547, 11583, 11591, 11803, 12315] 0x2032b0228230a0b2282c880cac08a08c850591019581141150461416440656047cdd5cf94df4dc7d461416440656045094df4dc7d7cdd5cf9581141185059101fbfffb6fbffbfbff880cac08a08c282c4118505910195811ffdfdfffdfffdb7d5f37573e537d371f032b0228230a0b227d7cdd5cf94df4dcdf4dc7d7cdd5cf9450461416440656046e3ebe6eae7ca6fab9f29be9b8faf9ba82c880cac08a08c2eae7ca6fa6e3ebe68a08c282c880cac04164406560450461644065604504614137573e537d371f5fffefefffefffedbef4dc7d7cdd5cf94ddc7d7cdd5cf94df4 n hm cover_b0 with htb | hwin
        · exact h1 n hn hodd hm htb
        · exact hwin
      · have hm := of_decide_eq_true h2b
        rcases block_run [12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] 0x7573e537d371f5f3fffdb7dffdfdfffde3ebe6eae7ca6fa6fffedbeffefefffedfffdfffdb7dffdf1141185059101958ffffffffffffff7f1f5f37573e537d372c880cac08a08c28df4dc7d7cdd5cf946141644065604504dc7d7cdd5cf94df4dfdfffdfffdb7dfffbffffffffffffffc7d7cdd5cf94df4d9f29be9b8faf9bab371f5f37573e537d282c880cac08a08cfefffedbeffefeff019581141185059185059101958114115cf94df4dc7d7cddfffffffff7fffffffdfffdb7dffdfdff6fa6e3ebe6eae7ca6440656045046141fffefffedbeffefe6eae7ca6fa6e3ebe n hm cover_b1 with htb | hwin
        · exact h2 n hn hodd hm htb
        · exact hwin
    · have hm := of_decide_eq_true h3b
      rcases block_run [41007, 41031, 41279, 41287, 41755, 41791, 41799, 42011, 42055, 42267, 42311, 42543, 42779, 43079, 43327, 43803, 43807, 43839, 44059, 44315, 44351, 44571, 44827, 45087, 57371, 57391, 57627] 0xa0b22032b022823d371f5f37573e53711850591019581148a08c282c880cac0c7d7cdd5cf94df4db0228230a0b220321019581141185059bffbfbfffbfffb6f880cac08a08c282cfffdb7dffdfdfffd141644065604504616440656045046147573e537d371f5f38230a0b22032b022ffbfffb6fbffbfbf6df7ff7f7fff7fff06560450461416446fbffbfbfffbfffba6e3ebe6eae7ca6fffbfffffffffffff0591019581141185fff6df7ff7f7fff71416440656045046d7cdd5cf94df4dc781141185059101956eae7ca6fa6e3ebec7d7cdd5cf94df4d n hm cover_b2 with htb | hwin
      · exact h3 n hn hodd hm htb
      · exact hwin
  · have hm := of_decide_eq_true h4b
    rcases block_run [57663, 57903, 58139, 58183, 58395, 58399, 58439, 58651, 58687, 58695, 58927, 59163, 59207, 59455, 59711, 60187, 60223, 60443, 60447, 60699, 60735, 60975, 61211, 61215, 61467, 61487, 73755] 0xffffffffffffdffff5f37573e537d371059101958114118560450461416440659bab9f29be9b8faf6440656045046141b0228230a0b22032f94df4dc7d7cdd5cefffefffedbeffef5811411850591019dd5cf94df4dc7d7c37573e537d371f5f1f5f37573e537d37c08a08c282c880ca1141185059101958af9bab9f29be9b8ffefefffefffedbef3e537d371f5f375759101958114118505cf94df4dc7d7cdd22032b0228230a0befefffefffedbeff6eae7ca6fa6e3ebe032b0228230a0b22880cac08a08c282cfdfdfffdfffdb7df230a0b22032b0228 n hm cover_b3 with htb | hwin
    · exact h4 n hn hodd hm htb
    · exact hwin

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1
