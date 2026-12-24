import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H1.R1.H3.R1.H2.R1 of step H2 of oeis-a002450.R1.H2.R1.H1.R1.H3.R1
(110 Collatz residue classes modulo 262144 = 2^18).

Lifts each class 6 bits to 7040 classes modulo 2^24 = 16777216, certifies classes whose
accelerated Collatz trajectory stays affine and drops strictly below its starting value within
at most 24 accelerated steps, and partitions the surviving classes across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([73759, 73775, 73791, 74055, 74287, 74523, 74559, 74567, 74779, 74783, 74823, 75035, 75071, 75311, 75547, 75839, 76103, 76575, 76607, 76827, 76831, 77083, 77595, 77871, 90139, 90143, 90159, 90395] : List ℕ) →
  (0xac08a08c282c880cd5cf94df4dc7d7cd440656045046141606560450461416449581141185059101ebe6eae7ca6fa6e3e9b8faf9bab9f29be3ebe6eae7ca6fa66df7ff7f7fff7ffff29be9b8faf9bab95811411850591019eae7ca6fa6e3ebe61185059101958114573e537d371f5f37fffffffff7ffffff32b0228230a0b2209be9b8faf9bab9f2ab9f29be9b8faf9ba6e3ebe6eae7ca6fffffffffffffefffffedbeffefefffef2c880cac08a08c28bfffb6fbffbfbffff4dc7d7cdd5cf94de6eae7ca6fa6e3ebcac08a08c282c880b6fbffbfbfffbfff0a0b22032b022823 : ℕ).testBit (([73759, 73775, 73791, 74055, 74287, 74523, 74559, 74567, 74779, 74783, 74823, 75035, 75071, 75311, 75547, 75839, 76103, 76575, 76607, 76827, 76831, 77083, 77595, 77871, 90139, 90143, 90159, 90395] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([90431, 90439, 90671, 91163, 91167, 91419, 91455, 91463, 91695, 91931, 92223, 92231, 92479, 92487, 92955, 92991, 92999, 93215, 93467, 93503, 93723, 93979, 94235, 94255, 106523, 106527, 106543, 106567] : List ℕ) →
  (0x958114118505910129be9b8faf9bab9fdfffdb7dffdfdfff08a08c282c880cac94df4dc7d7cdd5cf0450461416440656ff7f7fff7fff6df771f5f37573e537d3ffb6fbffbfbfffbfc880cac08a08c282cdd5cf94df4dc7d729be9b8faf9bab9fae7ca6fa6e3ebe6e30a0b22032b022823ebe6eae7ca6fa6eaf9bab9f29be9b8ff37573e537d371f5f7f7fff7fff6df7ff7ff7f7fff7fff6dffffffffffffffffb22032b0228230a0fedbeffefefffeff82c880cac08a08c2d7cdd5cf94df4dc7e9b8faf9bab9f29bfaf9bab9f29be9b80228230a0b22032bbffbfbfffbfffb6f : ℕ).testBit (([90431, 90439, 90671, 91163, 91167, 91419, 91455, 91463, 91695, 91931, 92223, 92231, 92479, 92487, 92955, 92991, 92999, 93215, 93467, 93503, 93723, 93979, 94235, 94255, 106523, 106527, 106543, 106567] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([106815, 106823, 107055, 107291, 107327, 107335, 107547, 107551, 107591, 107803, 107847, 108079, 108315, 108615, 108863, 109339, 109375, 109595, 109599, 109851, 109887, 110107, 110127, 110363, 122927, 123199, 123439] : List ℕ) →
  (0xdf7ff7f7fff7fff671f5f37573e537d3282c880cac08a08c29be9b8faf9bab9fca6fa6e3ebe6eae7537d371f5f37573eab9f29be9b8faf9beae7ca6fa6e3ebe6f5f37573e537d37180cac08a08c282c8fff7fff6df7ff7f76440656045046141ac08a08c282c880c371f5f37573e537dffffffffffdfffff230a0b22032b02286560450461416440e6eae7ca6fa6e3eb505910195811411871f5f37573e537d3ffffffdfffffffff5910195811411850228230a0b22032b041644065604504616e3ebe6eae7ca6fabe9b8faf9bab9f299be9b8faf9bab9f2 : ℕ).testBit (([106815, 106823, 107055, 107291, 107327, 107335, 107547, 107551, 107591, 107803, 107847, 108079, 108315, 108615, 108863, 109339, 109375, 109595, 109599, 109851, 109887, 110107, 110127, 110363, 122927, 123199, 123439] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([123931, 123935, 123975, 124187, 124223, 124231, 124463, 124699, 124743, 124991, 125247, 125255, 125723, 125727, 125759, 125983, 126235, 126255, 126271, 126495, 126511, 126747, 127023, 139291, 139295, 139311, 139327] : List ℕ) →
  (0xac08a08c282c880cbe6eae7ca6fa6e3ea0b22032b0228230edbeffefefffefff880cac08a08c282c371f5f37573e537d6eae7ca6fa6e3ebed5cf94df4dc7d7cd537d371f5f37573e73e537d371f5f375f6df7ff7f7fff7ffffbfbfffbfffb6fbb8faf9bab9f29be9b8faf9bab9f29be9fdfffdb7dffdfdff5f37573e537d371fa6fa6e3ebe6eae7c08a08c282c880cac14118505910195817d371f5f37573e536fbffbfbfffbfffbfdb7dffdfdfffdff9101958114118505fff6df7ff7f7fff72032b0228230a0b2fbffbfbfffbfffb6fbfffb6fbffbfbff : ℕ).testBit (([123931, 123935, 123975, 124187, 124223, 124231, 124463, 124699, 124743, 124991, 125247, 125255, 125723, 125727, 125759, 125983, 126235, 126255, 126271, 126495, 126511, 126747, 127023, 139291, 139295, 139311, 139327] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xac08a08c282c880cd5cf94df4dc7d7cd440656045046141606560450461416449581141185059101ebe6eae7ca6fa6e3e9b8faf9bab9f29be3ebe6eae7ca6fa66df7ff7f7fff7ffff29be9b8faf9bab95811411850591019eae7ca6fa6e3ebe61185059101958114573e537d371f5f37fffffffff7ffffff32b0228230a0b2209be9b8faf9bab9f2ab9f29be9b8faf9ba6e3ebe6eae7ca6fffffffffffffefffffedbeffefefffef2c880cac08a08c28bfffb6fbffbfbffff4dc7d7cdd5cf94de6eae7ca6fa6e3ebcac08a08c282c880b6fbffbfbfffbfff0a0b22032b022823
private def M2 : ℕ := 0x958114118505910129be9b8faf9bab9fdfffdb7dffdfdfff08a08c282c880cac94df4dc7d7cdd5cf0450461416440656ff7f7fff7fff6df771f5f37573e537d3ffb6fbffbfbfffbfc880cac08a08c282cdd5cf94df4dc7d729be9b8faf9bab9fae7ca6fa6e3ebe6e30a0b22032b022823ebe6eae7ca6fa6eaf9bab9f29be9b8ff37573e537d371f5f7f7fff7fff6df7ff7ff7f7fff7fff6dffffffffffffffffb22032b0228230a0fedbeffefefffeff82c880cac08a08c2d7cdd5cf94df4dc7e9b8faf9bab9f29bfaf9bab9f29be9b80228230a0b22032bbffbfbfffbfffb6f
private def M3 : ℕ := 0xdf7ff7f7fff7fff671f5f37573e537d3282c880cac08a08c29be9b8faf9bab9fca6fa6e3ebe6eae7537d371f5f37573eab9f29be9b8faf9beae7ca6fa6e3ebe6f5f37573e537d37180cac08a08c282c8fff7fff6df7ff7f76440656045046141ac08a08c282c880c371f5f37573e537dffffffffffdfffff230a0b22032b02286560450461416440e6eae7ca6fa6e3eb505910195811411871f5f37573e537d3ffffffdfffffffff5910195811411850228230a0b22032b041644065604504616e3ebe6eae7ca6fabe9b8faf9bab9f299be9b8faf9bab9f2
private def M4 : ℕ := 0xac08a08c282c880cbe6eae7ca6fa6e3ea0b22032b0228230edbeffefefffefff880cac08a08c282c371f5f37573e537d6eae7ca6fa6e3ebed5cf94df4dc7d7cd537d371f5f37573e73e537d371f5f375f6df7ff7f7fff7ffffbfbfffbfffb6fbb8faf9bab9f29be9b8faf9bab9f29be9fdfffdb7dffdfdff5f37573e537d371fa6fa6e3ebe6eae7c08a08c282c880cac14118505910195817d371f5f37573e536fbffbfbfffbfffbfdb7dffdfdfffdff9101958114118505fff6df7ff7f7fff72032b0228230a0b2fbffbfbfffbfffb6fbfffb6fbffbfbff

private def G1 : List ℕ := [73759, 73775, 73791, 74055, 74287, 74523, 74559, 74567, 74779, 74783, 74823, 75035, 75071, 75311, 75547, 75839, 76103, 76575, 76607, 76827, 76831, 77083, 77595, 77871, 90139, 90143, 90159, 90395]
private def G2 : List ℕ := [90431, 90439, 90671, 91163, 91167, 91419, 91455, 91463, 91695, 91931, 92223, 92231, 92479, 92487, 92955, 92991, 92999, 93215, 93467, 93503, 93723, 93979, 94235, 94255, 106523, 106527, 106543, 106567]
private def G3 : List ℕ := [106815, 106823, 107055, 107291, 107327, 107335, 107547, 107551, 107591, 107803, 107847, 108079, 108315, 108615, 108863, 109339, 109375, 109595, 109599, 109851, 109887, 110107, 110127, 110363, 122927, 123199, 123439]
private def G4 : List ℕ := [123931, 123935, 123975, 124187, 124223, 124231, 124463, 124699, 124743, 124991, 125247, 125255, 125723, 125727, 125759, 125983, 126235, 126255, 126271, 126495, 126511, 126747, 127023, 139291, 139295, 139311, 139327]

private lemma list_part : ([73759, 73775, 73791, 74055, 74287, 74523, 74559, 74567, 74779, 74783, 74823, 75035, 75071, 75311, 75547, 75839, 76103, 76575, 76607, 76827, 76831, 77083, 77595, 77871, 90139, 90143, 90159, 90395, 90431, 90439, 90671, 91163, 91167, 91419, 91455, 91463, 91695, 91931, 92223, 92231, 92479, 92487, 92955, 92991, 92999, 93215, 93467, 93503, 93723, 93979, 94235, 94255, 106523, 106527, 106543, 106567, 106815, 106823, 107055, 107291, 107327, 107335, 107547, 107551, 107591, 107803, 107847, 108079, 108315, 108615, 108863, 109339, 109375, 109595, 109599, 109851, 109887, 110107, 110127, 110363, 122927, 123199, 123439, 123931, 123935, 123975, 124187, 124223, 124231, 124463, 124699, 124743, 124991, 125247, 125255, 125723, 125727, 125759, 125983, 126235, 126255, 126271, 126495, 126511, 126747, 127023, 139291, 139295, 139311, 139327] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H2_R1
