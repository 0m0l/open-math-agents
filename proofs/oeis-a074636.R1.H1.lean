import OMAReductions.R_oeis_a074636_R1

-- uses note #1006975

namespace OMA_oeis_a074636_R1_H1

open OMA.S_oeis_a074636

private def val : Bool → ℕ → ℤ
  | false, m => (m : ℤ)
  | true, m => -(m : ℤ)

private lemma b_succ (n k : ℕ) (hk : 1 ≤ k) : b n (k + 1) = b n k - Int.fdiv (k : ℤ) (b n k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : b n (j + 1 + 1) = b n (j + 1) - Int.fdiv ((j : ℤ) + 1) (b n (j + 1)) := rfl
  rw [h, Nat.cast_add, Nat.cast_one]

private lemma fdiv_pos (k m : ℕ) (hk : 1 ≤ k) : Int.fdiv (k : ℤ) (m : ℤ) = ((k / m : ℕ) : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

private lemma fdiv_neg (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    Int.fdiv (k : ℤ) (-(M : ℤ)) = -(((k - 1) / M + 1 : ℕ) : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have h1 : (-((N + 1 : ℕ) : ℤ)) = Int.negSucc N := rfl
  have h2 : Int.fdiv ((j + 1 : ℕ) : ℤ) (Int.negSucc N) = Int.negSucc (j / (N + 1)) := rfl
  rw [h1, h2, Int.negSucc_eq, Nat.add_sub_cancel]
  push_cast
  ring

private lemma jump_zero (n m : ℕ) : ∀ (j k : ℕ), 1 ≤ k → k + j ≤ m →
    b n k = (m : ℤ) → b n (k + j) = (m : ℤ)
  | 0, k, _, _, hb => by simpa using hb
  | j + 1, k, hk, hle, hb => by
    have hdiv : k / m = 0 := Nat.div_eq_of_lt (by omega)
    have hstep : b n (k + 1) = (m : ℤ) := by
      rw [b_succ n k hk, hb, fdiv_pos k m hk, hdiv]
      simp
    have hih := jump_zero n m j (k + 1) (by omega) (by omega) hstep
    rwa [show k + (j + 1) = k + 1 + j by omega]

private lemma jump_pos (n q : ℕ) : ∀ (j k r : ℕ), 1 ≤ k → b n k = ((r + j * q : ℕ) : ℤ) →
    q * (r + j * q) ≤ k → k + j ≤ (q + 1) * (r + q) → b n (k + j) = (r : ℤ)
  | 0, k, r, _, hb, _, _ => by simpa using hb
  | j + 1, k, r, hk, hb, h1, h2 => by
    have e : (j + 1) * q = j * q + q := Nat.succ_mul j q
    have hdiv : k / (r + (j + 1) * q) = q := by
      apply Nat.div_eq_of_lt_le h1
      have h3 : (q + 1) * (r + q) ≤ (q + 1) * (r + (j + 1) * q) :=
        Nat.mul_le_mul_left (q + 1) (by omega)
      omega
    have hstep : b n (k + 1) = ((r + j * q : ℕ) : ℤ) := by
      rw [b_succ n k hk, hb, fdiv_pos k _ hk, hdiv, e]
      push_cast; ring
    have h4 : q * (r + j * q) ≤ q * (r + (j + 1) * q) := Nat.mul_le_mul_left q (by omega)
    have h5 := jump_pos n q j (k + 1) r (by omega) hstep (by omega) (by omega)
    rwa [show k + (j + 1) = k + 1 + j by omega]

private lemma jump_neg (n c : ℕ) (hc : 1 ≤ c) : ∀ (j k r : ℕ), 1 ≤ k →
    b n k = -((r + j * c : ℕ) : ℤ) → (c - 1) * (r + j * c) + 1 ≤ k →
    k + j ≤ c * (r + c) + 1 → b n (k + j) = -(r : ℤ)
  | 0, k, r, _, hb, _, _ => by simpa using hb
  | j + 1, k, r, hk, hb, h1, h2 => by
    have e : (j + 1) * c = j * c + c := Nat.succ_mul j c
    have hMpos : 1 ≤ r + (j + 1) * c := by nlinarith
    have hdiv : (k - 1) / (r + (j + 1) * c) = c - 1 := by
      apply Nat.div_eq_of_lt_le (by omega)
      have h3 : c * (r + c) ≤ c * (r + (j + 1) * c) := Nat.mul_le_mul_left c (by omega)
      rw [show c - 1 + 1 = c by omega]
      omega
    have hstep : b n (k + 1) = -((r + j * c : ℕ) : ℤ) := by
      rw [b_succ n k hk, hb, fdiv_neg k _ hk hMpos, hdiv, show c - 1 + 1 = c by omega, e]
      push_cast; ring
    have h4 : (c - 1) * (r + j * c) ≤ (c - 1) * (r + (j + 1) * c) :=
      Nat.mul_le_mul_left (c - 1) (by omega)
    have h5 := jump_neg n c hc j (k + 1) r (by omega) hstep (by omega) (by omega)
    rwa [show k + (j + 1) = k + 1 + j by omega]

private def runJump : ℕ → ℕ → Bool → ℕ → Bool
  | _, _, _, 0 => true
  | 0, _, _, _ + 1 => false
  | fuel + 1, k, false, m =>
    let q := k / m
    if q = 0 then
      if k < m then runJump fuel m false m else false
    else
      let j := min (m / q) (((q + 1) * (m + q) - k) / (q * (q + 1) + 1))
      if 1 ≤ j then
        let r := m - j * q
        if j * q ≤ m ∧ q * m ≤ k ∧ k + j ≤ (q + 1) * (r + q) then
          runJump fuel (k + j) false r
        else false
      else
        if m < q then runJump fuel (k + 1) true (q - m) else false
  | fuel + 1, k, true, m =>
    let c := (k - 1) / m + 1
    let j := min (m / c) ((c * (m + c) + 1 - k) / (c * c + 1))
    if 1 ≤ j then
      let r := m - j * c
      if j * c ≤ m ∧ (c - 1) * m + 1 ≤ k ∧ k + j ≤ c * (r + c) + 1 then
        runJump fuel (k + j) true r
      else false
    else
      if m < c then runJump fuel (k + 1) false (c - m) else false

private lemma runJump_sound (n : ℕ) : ∀ (fuel k : ℕ) (neg : Bool) (m : ℕ),
    1 ≤ k → b n k = val neg m → runJump fuel k neg m = true →
    ∃ k', 1 ≤ k' ∧ b n k' = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k neg m hk hb h
    cases m with
    | zero =>
      refine ⟨k, hk, ?_⟩
      cases neg <;> simpa [val] using hb
    | succ m => simp [runJump] at h
  | succ fuel ih =>
    intro k neg m hk hb h
    cases m with
    | zero =>
      refine ⟨k, hk, ?_⟩
      cases neg <;> simpa [val] using hb
    | succ m0 =>
      set m := m0 + 1 with hm_def
      have hm_succ : m0.succ = m := rfl
      have hmpos : 1 ≤ m := by omega
      cases neg with
      | false =>
        rw [hm_def] at h
        dsimp only [runJump] at h
        rw [hm_succ] at h
        set q := k / m
        by_cases hq0 : q = 0
        · rw [if_pos hq0] at h
          by_cases hkm : k < m
          · rw [if_pos hkm] at h
            have hb' : b n m = (m : ℤ) := by
              have := jump_zero n m (m - k) k hk (by omega) (by simpa [val] using hb)
              rwa [show k + (m - k) = m by omega] at this
            exact ih m false m (by omega) hb' h
          · rw [if_neg hkm] at h; exact absurd h (by decide)
        · rw [if_neg hq0] at h
          set j := min (m / q) (((q + 1) * (m + q) - k) / (q * (q + 1) + 1))
          by_cases hj1 : 1 ≤ j
          · rw [if_pos hj1] at h
            set r := m - j * q
            by_cases hcond : j * q ≤ m ∧ q * m ≤ k ∧ k + j ≤ (q + 1) * (r + q)
            · rw [if_pos hcond] at h
              rcases hcond with ⟨hjq, hqm, hkj⟩
              have hmr : r + j * q = m := by omega
              have hb' : b n (k + j) = (r : ℤ) := by
                apply jump_pos n q j k r hk
                · rw [hmr]; exact hb
                · rw [hmr]; exact hqm
                · exact hkj
              exact ih (k + j) false r (by omega) hb' h
            · rw [if_neg hcond] at h; exact absurd h (by decide)
          · rw [if_neg hj1] at h
            by_cases hmq : m < q
            · rw [if_pos hmq] at h
              have hstep : b n (k + 1) = -((q - m : ℕ) : ℤ) := by
                rw [b_succ n k hk, hb, val, fdiv_pos k m hk]
                have hqge : m ≤ q := by omega
                rw [Nat.cast_sub hqge]
                ring
              exact ih (k + 1) true (q - m) (by omega) hstep h
            · rw [if_neg hmq] at h; exact absurd h (by decide)
      | true =>
        rw [hm_def] at h
        dsimp only [runJump] at h
        rw [hm_succ] at h
        set c := (k - 1) / m + 1
        have hc1 : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
        set j := min (m / c) ((c * (m + c) + 1 - k) / (c * c + 1))
        by_cases hj1 : 1 ≤ j
        · rw [if_pos hj1] at h
          set r := m - j * c
          by_cases hcond : j * c ≤ m ∧ (c - 1) * m + 1 ≤ k ∧ k + j ≤ c * (r + c) + 1
          · rw [if_pos hcond] at h
            rcases hcond with ⟨hjc, hcm, hkj⟩
            have hmr : r + j * c = m := by omega
            have hb' : b n (k + j) = -(r : ℤ) := by
              apply jump_neg n c hc1 j k r hk
              · rw [hmr]; exact hb
              · rw [hmr]; exact hcm
              · exact hkj
            exact ih (k + j) true r (by omega) hb' h
          · rw [if_neg hcond] at h; exact absurd h (by decide)
        · rw [if_neg hj1] at h
          by_cases hmc : m < c
          · rw [if_pos hmc] at h
            have hstep : b n (k + 1) = ((c - m : ℕ) : ℤ) := by
              rw [b_succ n k hk, hb, val, fdiv_neg k m hk hmpos]
              have hcge : m ≤ c := by omega
              rw [Nat.cast_sub hcge]
              ring
            exact ih (k + 1) false (c - m) (by omega) hstep h
          · rw [if_neg hmc] at h; exact absurd h (by decide)

private def checkList (L : List ℕ) : Bool :=
  L.all (fun n => runJump 12000 1 false n)

private def chunk0 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]
private lemma chunk0_ok : checkList chunk0 = true := by decide +kernel

private def chunk1 : List ℕ := [59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85]
private lemma chunk1_ok : checkList chunk1 = true := by decide +kernel

private def chunk2 : List ℕ := [86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116]
private lemma chunk2_ok : checkList chunk2 = true := by decide +kernel

private def chunk3 : List ℕ := [117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149]
private lemma chunk3_ok : checkList chunk3 = true := by decide +kernel

private def chunk4 : List ℕ := [150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166]
private lemma chunk4_ok : checkList chunk4 = true := by decide +kernel

private def chunk5 : List ℕ := [167, 168, 169]
private lemma chunk5_ok : checkList chunk5 = true := by decide +kernel

private def chunk6 : List ℕ := [170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208]
private lemma chunk6_ok : checkList chunk6 = true := by decide +kernel

private def chunk7 : List ℕ := [209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231]
private lemma chunk7_ok : checkList chunk7 = true := by decide +kernel

private def chunk8 : List ℕ := [232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253]
private lemma chunk8_ok : checkList chunk8 = true := by decide +kernel

private def chunk9 : List ℕ := [254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275]
private lemma chunk9_ok : checkList chunk9 = true := by decide +kernel

private def chunk10 : List ℕ := [276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300]
private lemma chunk10_ok : checkList chunk10 = true := by decide +kernel

private def allN : List ℕ := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10

private lemma allN_covers : ∀ n : Fin 301, 1 ≤ n.val → n.val ∈ allN := by decide +kernel

private lemma allN_ok : ∀ n ∈ allN, runJump 12000 1 false n = true := by
  have hok : checkList allN = true := by
    unfold allN checkList
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨chunk0_ok, chunk1_ok⟩, chunk2_ok⟩, chunk3_ok⟩, chunk4_ok⟩, chunk5_ok⟩, chunk6_ok⟩, chunk7_ok⟩, chunk8_ok⟩, chunk9_ok⟩, chunk10_ok⟩
  exact List.all_eq_true.mp hok

end OMA_oeis_a074636_R1_H1

theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n hn1 hn300
  have hmem : n ∈ OMA_oeis_a074636_R1_H1.allN :=
    OMA_oeis_a074636_R1_H1.allN_covers ⟨n, by omega⟩ hn1
  exact OMA_oeis_a074636_R1_H1.runJump_sound n 12000 1 false n le_rfl rfl
    (OMA_oeis_a074636_R1_H1.allN_ok n hmem)
