import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step H2 of oeis-a002450.R1.H2.R1.H1.R1.H1.R1
(107 Collatz residue classes modulo 262144 = 2^18).

Lifts each class 6 bits to 6848 classes modulo 2^24 = 16777216, certifies 2886 classes (42.144%)
whose accelerated Collatz trajectory stays affine and drops strictly below its starting value
within at most 24 accelerated steps, and partitions the 3962 surviving classes across H1..H4
via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([53019, 53023, 65563, 65567, 65583, 65599, 65607, 65819, 65855, 65863, 66591, 66843, 66879, 67119, 67355, 67399, 67647, 67911, 68379, 68415, 68911, 68927, 69151, 69167, 69659, 69663, 69679] : List ℕ) →
  (0xe537d371f5f3757328230a0b22032b028114118505910195efffefffedbeffeffaf9bab9f29be9b8a0b22032b0228230be6eae7ca6fa6e3ea08c282c880cac08fffffffffffeffffa6e3ebe6eae7ca6f019581141185059132b0228230a0b220feffffffffffffffefefffefffedbeff1141185059101958ffffffffffffffffdc7d7cdd5cf94df46fbffbfbfffbfffb032b0228230a0b22fa6e3ebe6eae7ca6bab9f29be9b8faf9c282c880cac08a0814118505910195812b0228230a0b2203e6eae7ca6fa6e3eb4164406560450461cac08a08c282c880 : ℕ).testBit (([53019, 53023, 65563, 65567, 65583, 65599, 65607, 65819, 65855, 65863, 66591, 66843, 66879, 67119, 67355, 67399, 67647, 67911, 68379, 68415, 68911, 68927, 69151, 69167, 69659, 69663, 69679] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([81951, 81983, 82203, 82239, 82247, 82479, 82715, 82751, 82971, 82975, 83227, 83503, 83739, 83783, 84295, 84763, 84807, 85019, 85023, 85275, 85295, 85311, 85319, 85535, 85551, 85787, 85791] : List ℕ) →
  (0x81141185059101950a0b22032b022823d371f5f37573e537be9b8faf9bab9f29ae7ca6fa6e3ebe6efffefffedbeffefea6e3ebe6eae7ca6fbab9f29be9b8faf96560450461416440dfdfffdfffdb7dffaf9bab9f29be9b8f32b0228230a0b22022032b0228230a0bfedbeffefefffeffffffffffffffffff37d371f5f37573e5c08a08c282c880caffffefffffffffffffdfdfffdfffdb7d08a08c282c880cacbeffefefffefffed880cac08a08c282cf7f7fff7fff6df7fffedbeffefefffef29be9b8faf9bab9f91019581141185055046141644065604 : ℕ).testBit (([81951, 81983, 82203, 82239, 82247, 82479, 82715, 82751, 82971, 82975, 83227, 83503, 83739, 83783, 84295, 84763, 84807, 85019, 85023, 85275, 85295, 85311, 85319, 85535, 85551, 85787, 85791] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([98331, 98367, 98375, 98587, 98631, 99099, 99355, 99359, 99611, 99655, 99887, 100123, 100415, 100671, 100679, 101147, 101183, 101191, 101403, 101659, 101703, 101935, 114715, 114719, 114735, 114759, 114971] : List ℕ) →
  (0xbe6eae7ca6fa6e3e22032b0228230a0baf9bab9f29be9b8fdf7ff7f7fff7fff62c880cac08a08c28ebe6eae7ca6fa6e3ebe6eae7ca6fa6e38faf9bab9f29be9b4dc7d7cdd5cf94dfac08a08c282c880c2032b0228230a0b24504614164406560ab9f29be9b8faf9b29be9b8faf9bab9ffdfffdb7dffdfdffffffffffffffbfffe3ebe6eae7ca6fa6228230a0b22032b0fffedbeffefefffefffdb7dffdfdfffddf4dc7d7cdd5cf94ca6fa6e3ebe6eae70656045046141644fffdb7dffdfdfffd8505910195811411f7fff6df7ff7f7ff4614164406560450 : ℕ).testBit (([98331, 98367, 98375, 98587, 98631, 99099, 99355, 99359, 99611, 99655, 99887, 100123, 100415, 100671, 100679, 101147, 101183, 101191, 101403, 101659, 101703, 101935, 114715, 114719, 114735, 114759, 114971] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([115007, 115015, 115247, 115483, 115527, 115739, 115743, 115783, 115995, 116271, 116507, 116551, 116799, 117063, 117575, 117787, 117791, 118063, 118079, 118303, 118319, 118815, 131099, 131103, 131119, 131135] : List ℕ) →
  (0x282c880cac08a08ce9b8faf9bab9f29be537d371f5f37573ffbfffb6fbffbfbf5f37573e537d371f2b0228230a0b22034dc7d7cdd5cf94df118505910195811471f5f37573e537d38505910195811411af9bab9f29be9b8fa6fa6e3ebe6eae7cdb7dffdfdfffdfff7cdd5cf94df4dc7d9101958114118505ffffffffffffffff032b0228230a0b22fedbeffefefffeff58114118505910196fbffbfbfffbfffb8faf9bab9f29be9b11411850591019584dc7d7cdd5cf94df8230a0b22032b022ffff7fffffffffff5910195811411850 : ℕ).testBit (([115007, 115015, 115247, 115483, 115527, 115739, 115743, 115783, 115995, 116271, 116507, 116551, 116799, 117063, 117575, 117787, 117791, 118063, 118079, 118303, 118319, 118815, 131099, 131103, 131119, 131135] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xe537d371f5f3757328230a0b22032b028114118505910195efffefffedbeffeffaf9bab9f29be9b8a0b22032b0228230be6eae7ca6fa6e3ea08c282c880cac08fffffffffffeffffa6e3ebe6eae7ca6f019581141185059132b0228230a0b220feffffffffffffffefefffefffedbeff1141185059101958ffffffffffffffffdc7d7cdd5cf94df46fbffbfbfffbfffb032b0228230a0b22fa6e3ebe6eae7ca6bab9f29be9b8faf9c282c880cac08a0814118505910195812b0228230a0b2203e6eae7ca6fa6e3eb4164406560450461cac08a08c282c880
private def M2 : ℕ := 0x81141185059101950a0b22032b022823d371f5f37573e537be9b8faf9bab9f29ae7ca6fa6e3ebe6efffefffedbeffefea6e3ebe6eae7ca6fbab9f29be9b8faf96560450461416440dfdfffdfffdb7dffaf9bab9f29be9b8f32b0228230a0b22022032b0228230a0bfedbeffefefffeffffffffffffffffff37d371f5f37573e5c08a08c282c880caffffefffffffffffffdfdfffdfffdb7d08a08c282c880cacbeffefefffefffed880cac08a08c282cf7f7fff7fff6df7fffedbeffefefffef29be9b8faf9bab9f91019581141185055046141644065604
private def M3 : ℕ := 0xbe6eae7ca6fa6e3e22032b0228230a0baf9bab9f29be9b8fdf7ff7f7fff7fff62c880cac08a08c28ebe6eae7ca6fa6e3ebe6eae7ca6fa6e38faf9bab9f29be9b4dc7d7cdd5cf94dfac08a08c282c880c2032b0228230a0b24504614164406560ab9f29be9b8faf9b29be9b8faf9bab9ffdfffdb7dffdfdffffffffffffffbfffe3ebe6eae7ca6fa6228230a0b22032b0fffedbeffefefffefffdb7dffdfdfffddf4dc7d7cdd5cf94ca6fa6e3ebe6eae70656045046141644fffdb7dffdfdfffd8505910195811411f7fff6df7ff7f7ff4614164406560450
private def M4 : ℕ := 0x282c880cac08a08ce9b8faf9bab9f29be537d371f5f37573ffbfffb6fbffbfbf5f37573e537d371f2b0228230a0b22034dc7d7cdd5cf94df118505910195811471f5f37573e537d38505910195811411af9bab9f29be9b8fa6fa6e3ebe6eae7cdb7dffdfdfffdfff7cdd5cf94df4dc7d9101958114118505ffffffffffffffff032b0228230a0b22fedbeffefefffeff58114118505910196fbffbfbfffbfffb8faf9bab9f29be9b11411850591019584dc7d7cdd5cf94df8230a0b22032b022ffff7fffffffffff5910195811411850

private def G1 : List ℕ := [53019, 53023, 65563, 65567, 65583, 65599, 65607, 65819, 65855, 65863, 66591, 66843, 66879, 67119, 67355, 67399, 67647, 67911, 68379, 68415, 68911, 68927, 69151, 69167, 69659, 69663, 69679]
private def G2 : List ℕ := [81951, 81983, 82203, 82239, 82247, 82479, 82715, 82751, 82971, 82975, 83227, 83503, 83739, 83783, 84295, 84763, 84807, 85019, 85023, 85275, 85295, 85311, 85319, 85535, 85551, 85787, 85791]
private def G3 : List ℕ := [98331, 98367, 98375, 98587, 98631, 99099, 99355, 99359, 99611, 99655, 99887, 100123, 100415, 100671, 100679, 101147, 101183, 101191, 101403, 101659, 101703, 101935, 114715, 114719, 114735, 114759, 114971]
private def G4 : List ℕ := [115007, 115015, 115247, 115483, 115527, 115739, 115743, 115783, 115995, 116271, 116507, 116551, 116799, 117063, 117575, 117787, 117791, 118063, 118079, 118303, 118319, 118815, 131099, 131103, 131119, 131135]

private lemma list_part : ([53019, 53023, 65563, 65567, 65583, 65599, 65607, 65819, 65855, 65863, 66591, 66843, 66879, 67119, 67355, 67399, 67647, 67911, 68379, 68415, 68911, 68927, 69151, 69167, 69659, 69663, 69679, 81951, 81983, 82203, 82239, 82247, 82479, 82715, 82751, 82971, 82975, 83227, 83503, 83739, 83783, 84295, 84763, 84807, 85019, 85023, 85275, 85295, 85311, 85319, 85535, 85551, 85787, 85791, 98331, 98367, 98375, 98587, 98631, 99099, 99355, 99359, 99611, 99655, 99887, 100123, 100415, 100671, 100679, 101147, 101183, 101191, 101403, 101659, 101703, 101935, 114715, 114719, 114735, 114759, 114971, 115007, 115015, 115247, 115483, 115527, 115739, 115743, 115783, 115995, 116271, 116507, 116551, 116799, 117063, 117575, 117787, 117791, 118063, 118079, 118303, 118319, 118815, 131099, 131103, 131119, 131135] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H2_R1
