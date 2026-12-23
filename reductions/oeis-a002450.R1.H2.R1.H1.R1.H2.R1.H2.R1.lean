import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step H2 of oeis-a002450.R1.H2.R1.H1.R1.H2.R1
(102 Collatz residue classes modulo 262144 = 2^18).

Lifts each class 6 bits to 6528 classes modulo 2^24 = 16777216, certifies classes whose
accelerated Collatz trajectory stays affine and drops strictly below its starting value within
at most 24 accelerated steps, and partitions the surviving classes across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([69959, 70471, 70683, 70687, 70703, 70983, 71195, 71215, 71451, 71707, 71727, 71963, 71999, 72007, 72475, 72479, 73263, 73499, 73535, 86087, 86299, 86335, 86811, 86815, 86855, 87067] : List ℕ) →
  (0x4504614164406560ffdb7dffdfdfffdf5910195811411850be6eae7ca6fa6e3ebe9b8faf9bab9f299b8faf9bab9f29bed371f5f37573e53794df4dc7d7cdd5cfa6e3ebe6eae7ca6f61416440656045041019581141185059f7fffffffffffffffefefffefffedbef3ebe6eae7ca6fa6e230a0b22032b02280591019581141185ca6fa6e3ebe6eae7ffffffffff7fffffd7cdd5cf94df4dc765604504614164407ca6fa6e3ebe6eae5f37573e537d371f2032b0228230a0b2fffffffdffffffffffefffedbeffefeffbfbfffbfffb6fbf : ℕ).testBit (([69959, 70471, 70683, 70687, 70703, 70983, 71195, 71215, 71451, 71707, 71727, 71963, 71999, 72007, 72475, 72479, 73263, 73499, 73535, 86087, 86299, 86335, 86811, 86815, 86855, 87067] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([87071, 87087, 87323, 87367, 87579, 87599, 87835, 88095, 88383, 88391, 88623, 88859, 88863, 89115, 89391, 89627, 89631, 89647, 89883, 102471, 102683, 102719, 102727, 102939, 103195, 103199] : List ℕ) →
  (0x32b0228230a0b220a6e3ebe6eae7ca6f1f5f37573e537d370450461416440656fdb7dffdfdfffdff880cac08a08c282c3e537d371f5f375722032b0228230a0bf5f37573e537d3718505910195811411ff6df7ff7f7fff7f41644065604504615cf94df4dc7d7cddb0228230a0b22032f94df4dc7d7cdd5c08a08c282c880cacfa6e3ebe6eae7ca69b8faf9bab9f29be230a0b22032b0228c7d7cdd5cf94df4dab9f29be9b8faf9bfdb7dffdfdfffdff30a0b22032b0228208c282c880cac08a58114118505910196045046141644065 : ℕ).testBit (([87071, 87087, 87323, 87367, 87579, 87599, 87835, 88095, 88383, 88391, 88623, 88859, 88863, 89115, 89391, 89627, 89631, 89647, 89883, 102471, 102683, 102719, 102727, 102939, 103195, 103199] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([103239, 103451, 103455, 103471, 103727, 103751, 103967, 103983, 104219, 104475, 104511, 104767, 104775, 105243, 105279, 105499, 105755, 106011, 106267, 106303, 119067, 119103, 119323, 119343, 119583] : List ℕ) →
  (0xfedbeffefefffeffa6fa6e3ebe6eae7c37d371f5f37573e56eae7ca6fa6e3ebeae7ca6fa6e3ebe6e6fa6e3ebe6eae7caab9f29be9b8faf9b573e537d371f5f37c282c880cac08a08d7cdd5cf94df4dc7be6eae7ca6fa6e3effffffffffefffff7d7cdd5cf94df4dcb7dffdfdfffdfffddf4dc7d7cdd5cf944406560450461416fffeffffffffffffe6eae7ca6fa6e3eb1185059101958114faf9bab9f29be9b861416440656045044df4dc7d7cdd5cf9b7dffdfdfffdfffdc282c880cac08a081850591019581141 : ℕ).testBit (([103239, 103451, 103455, 103471, 103727, 103751, 103967, 103983, 104219, 104475, 104511, 104767, 104775, 105243, 105279, 105499, 105755, 106011, 106267, 106303, 119067, 119103, 119323, 119343, 119583] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([119623, 120135, 120347, 120367, 120603, 120859, 120879, 120895, 121151, 121159, 121391, 121627, 121631, 121887, 122159, 122395, 122399, 122415, 122651, 122687, 135239, 135471, 135487, 135495, 135711] : List ℕ) →
  (0x5cf94df4dc7d7cdd5910195811411850f94df4dc7d7cdd5c3e537d371f5f375729be9b8faf9bab9f0b22032b0228230adb7dffdfdfffdfff28230a0b22032b025604504614164406a6fa6e3ebe6eae7c8114118505910195d371f5f37573e537ffb6fbffbfbfffbffdfffdfffdb7dffdb22032b0228230a0fffdb7dffdfdfffdae7ca6fa6e3ebe6e5cf94df4dc7d7cdd9f29be9b8faf9babac08a08c282c880cffdb7dffdfdfffdf7f7fff7fff6df7ff22032b0228230a0bfdfffdb7dffdfdfffffffffffffdffff : ℕ).testBit (([119623, 120135, 120347, 120367, 120603, 120859, 120879, 120895, 121151, 121159, 121391, 121627, 121631, 121887, 122159, 122395, 122399, 122415, 122651, 122687, 135239, 135471, 135487, 135495, 135711] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0x4504614164406560ffdb7dffdfdfffdf5910195811411850be6eae7ca6fa6e3ebe9b8faf9bab9f299b8faf9bab9f29bed371f5f37573e53794df4dc7d7cdd5cfa6e3ebe6eae7ca6f61416440656045041019581141185059f7fffffffffffffffefefffefffedbef3ebe6eae7ca6fa6e230a0b22032b02280591019581141185ca6fa6e3ebe6eae7ffffffffff7fffffd7cdd5cf94df4dc765604504614164407ca6fa6e3ebe6eae5f37573e537d371f2032b0228230a0b2fffffffdffffffffffefffedbeffefeffbfbfffbfffb6fbf
private def M2 : ℕ := 0x32b0228230a0b220a6e3ebe6eae7ca6f1f5f37573e537d370450461416440656fdb7dffdfdfffdff880cac08a08c282c3e537d371f5f375722032b0228230a0bf5f37573e537d3718505910195811411ff6df7ff7f7fff7f41644065604504615cf94df4dc7d7cddb0228230a0b22032f94df4dc7d7cdd5c08a08c282c880cacfa6e3ebe6eae7ca69b8faf9bab9f29be230a0b22032b0228c7d7cdd5cf94df4dab9f29be9b8faf9bfdb7dffdfdfffdff30a0b22032b0228208c282c880cac08a58114118505910196045046141644065
private def M3 : ℕ := 0xfedbeffefefffeffa6fa6e3ebe6eae7c37d371f5f37573e56eae7ca6fa6e3ebeae7ca6fa6e3ebe6e6fa6e3ebe6eae7caab9f29be9b8faf9b573e537d371f5f37c282c880cac08a08d7cdd5cf94df4dc7be6eae7ca6fa6e3effffffffffefffff7d7cdd5cf94df4dcb7dffdfdfffdfffddf4dc7d7cdd5cf944406560450461416fffeffffffffffffe6eae7ca6fa6e3eb1185059101958114faf9bab9f29be9b861416440656045044df4dc7d7cdd5cf9b7dffdfdfffdfffdc282c880cac08a081850591019581141
private def M4 : ℕ := 0x5cf94df4dc7d7cdd5910195811411850f94df4dc7d7cdd5c3e537d371f5f375729be9b8faf9bab9f0b22032b0228230adb7dffdfdfffdfff28230a0b22032b025604504614164406a6fa6e3ebe6eae7c8114118505910195d371f5f37573e537ffb6fbffbfbfffbffdfffdfffdb7dffdb22032b0228230a0fffdb7dffdfdfffdae7ca6fa6e3ebe6e5cf94df4dc7d7cdd9f29be9b8faf9babac08a08c282c880cffdb7dffdfdfffdf7f7fff7fff6df7ff22032b0228230a0bfdfffdb7dffdfdfffffffffffffdffff

private def G1 : List ℕ := [69959, 70471, 70683, 70687, 70703, 70983, 71195, 71215, 71451, 71707, 71727, 71963, 71999, 72007, 72475, 72479, 73263, 73499, 73535, 86087, 86299, 86335, 86811, 86815, 86855, 87067]
private def G2 : List ℕ := [87071, 87087, 87323, 87367, 87579, 87599, 87835, 88095, 88383, 88391, 88623, 88859, 88863, 89115, 89391, 89627, 89631, 89647, 89883, 102471, 102683, 102719, 102727, 102939, 103195, 103199]
private def G3 : List ℕ := [103239, 103451, 103455, 103471, 103727, 103751, 103967, 103983, 104219, 104475, 104511, 104767, 104775, 105243, 105279, 105499, 105755, 106011, 106267, 106303, 119067, 119103, 119323, 119343, 119583]
private def G4 : List ℕ := [119623, 120135, 120347, 120367, 120603, 120859, 120879, 120895, 121151, 121159, 121391, 121627, 121631, 121887, 122159, 122395, 122399, 122415, 122651, 122687, 135239, 135471, 135487, 135495, 135711]

private lemma list_part : ([69959, 70471, 70683, 70687, 70703, 70983, 71195, 71215, 71451, 71707, 71727, 71963, 71999, 72007, 72475, 72479, 73263, 73499, 73535, 86087, 86299, 86335, 86811, 86815, 86855, 87067, 87071, 87087, 87323, 87367, 87579, 87599, 87835, 88095, 88383, 88391, 88623, 88859, 88863, 89115, 89391, 89627, 89631, 89647, 89883, 102471, 102683, 102719, 102727, 102939, 103195, 103199, 103239, 103451, 103455, 103471, 103727, 103751, 103967, 103983, 104219, 104475, 104511, 104767, 104775, 105243, 105279, 105499, 105755, 106011, 106267, 106303, 119067, 119103, 119323, 119343, 119583, 119623, 120135, 120347, 120367, 120603, 120859, 120879, 120895, 121151, 121159, 121391, 121627, 121631, 121887, 122159, 122395, 122399, 122415, 122651, 122687, 135239, 135471, 135487, 135495, 135711] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

private def accelStep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def dropsAux (b0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, j, v, w =>
    if j ≤ 24 ∧ v < b0 ∧ w ≤ 16777216 + v then true
    else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 64 + t) ||
      dropsAux (b0 + 262144 * t) 24 1 (accelStep (b0 + 262144 * t))
        (accelStep (16777216 + (b0 + 262144 * t)))) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 64 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b0 : ℕ) : ∀ rem j v w : ℕ,
    v = accelStep^[j] b0 →
    w = accelStep^[j] (16777216 + b0) →
    dropsAux b0 rem j v w = true →
    ∃ j' : ℕ, j' ≤ 24 ∧ accelStep^[j'] b0 < b0 ∧
      accelStep^[j'] (16777216 + b0) ≤ 16777216 + accelStep^[j'] b0
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, j, v, w, hv, hw, h => by
    change (if j ≤ 24 ∧ v < b0 ∧ w ≤ 16777216 + v then true
      else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)) = true at h
    split_ifs at h with hcond
    · exact ⟨j, hcond.1, hv ▸ hcond.2.1, hv ▸ hw ▸ hcond.2.2⟩
    · have hv' : accelStep v = accelStep^[j + 1] b0 := by
        rw [hv, iterate_succ_apply']
      have hw' : accelStep w = accelStep^[j + 1] (16777216 + b0) := by
        rw [hw, iterate_succ_apply']
      exact dropsAux_sound b0 rem (j + 1) (accelStep v) (accelStep w) hv' hw' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 64 + t') = true ∨
        dropsAux (b0 + 262144 * t') 24 1 (accelStep (b0 + 262144 * t'))
          (accelStep (16777216 + (b0 + 262144 * t'))) = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 64 + t) ||
      dropsAux (b0 + 262144 * t) 24 1 (accelStep (b0 + 262144 * t))
        (accelStep (16777216 + (b0 + 262144 * t)))) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 64,
      mask.testBit ((idx + gs.idxOf x) * 64 + t) = true ∨
        dropsAux (x + 262144 * t) 24 1 (accelStep (x + 262144 * t))
          (accelStep (16777216 + (x + 262144 * t))) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 64 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 64 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (hmem : n % 262144 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, 1 < n' → n' % 2 = 1 → n' % 262144 ∈ gs →
      mask.testBit (gs.idxOf (n' % 262144) * 64 + n' / 262144 % 64) = true →
      ∃ k : ℕ, collatz^[k] n' < n') :
    ∃ k : ℕ, collatz^[k] n < n := by
  have ht : n / 262144 % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 262144) hmem (n / 262144 % 64) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hodd hmem hbit
  · let b := n % 262144 + 262144 * (n / 262144 % 64)
    let q := n / 16777216
    have hb_eq : b = n % 16777216 := by
      have h1 : n % 16777216 % 262144 = n % 262144 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 16777216 / 262144 = n / 262144 % 64 := by
        rw [show (16777216 : ℕ) = 262144 * 64 by norm_num]
        exact Nat.mod_mul_right_div_self n 262144 64
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 16777216) 262144
    have hnq : n = 16777216 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 16777216).symm
    obtain ⟨j, hj, hlt, hslope⟩ := dropsAux_sound b 24 1 (accelStep b) (accelStep (16777216 + b))
      rfl rfl hdrop
    let d := 2 ^ (24 - j)
    have hd : 2 ^ j * d = 16777216 := by
      dsimp [d]
      rw [← pow_add, show j + (24 - j) = 24 by omega]
      norm_num
    obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine accelStep (fun _ => rfl) j b
    have ha' := ha d
    rw [hd] at ha'
    have had : a * d ≤ 16777216 := by omega
    have hcalc : accelStep^[j] n = a * d * q + accelStep^[j] b := by
      calc accelStep^[j] n = accelStep^[j] (2 ^ j * (d * q) + b) := by
            rw [← Nat.mul_assoc, hd, ← hnq]
        _ = a * d * q + accelStep^[j] b := by rw [ha, Nat.mul_assoc]
    obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate accelStep (fun _ => rfl) n j
    exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H2_R1_H2_R1
