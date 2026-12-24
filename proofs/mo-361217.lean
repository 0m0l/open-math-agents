import OMAStatements.S_mo_361217
import Mathlib

namespace OMA

open OMA.S_mo_361217

private def t1Data : List (List (Fin 8)) :=
  [
    [7, 3, 5, 2, 6, 3, 5, 2, 7, 3, 4, 2, 7, 3, 6, 0],
    [5, 4, 6, 3, 5, 1, 7, 3, 4, 0, 5, 2, 6, 0, 5, 1],
    [3, 1, 4, 1, 7, 1, 5, 2, 7, 1, 3, 6, 0, 5, 0, 7],
    [2, 5, 1, 7, 0, 6, 2, 6, 0, 4, 1, 7, 0, 1, 4, 6],
    [3, 2, 6, 2, 0, 3, 5, 0, 7, 3, 4, 2, 7, 2, 4, 6],
    [4, 1, 5, 0, 4, 2, 6, 1, 5, 1, 4, 1, 6, 2, 7, 3],
    [4, 0, 7, 2, 5, 0, 7, 3, 4, 2, 6, 1, 6, 2, 3, 0],
    [5, 3, 4, 1, 7, 6, 7, 3, 4, 0, 5, 1, 4, 0, 6, 3],
    [4, 1, 5, 2, 4, 0, 7, 3, 5, 7, 4, 0, 5, 2, 4, 0],
    [7, 1, 5, 0, 6, 3, 5, 2, 7, 0, 4, 2, 4, 1, 4, 2],
    [7, 3, 6, 0, 6, 2, 6, 0, 5, 1, 6, 0, 7, 3, 4, 1],
    [6, 2, 4, 1, 5, 3, 4, 0, 7, 3, 4, 2, 5, 1, 6, 2],
    [6, 3, 6, 2, 5, 1, 6, 0, 5, 3, 6, 1, 7, 2, 4, 1],
    [6, 3, 7, 5, 3, 7, 0, 4, 3, 5, 0, 7, 1, 2, 6, 4],
    [5, 0, 7, 1, 4, 0, 7, 3, 6, 1, 5, 2, 6, 1, 7, 3],
    [5, 0, 7, 3, 5, 2, 7, 1, 4, 2, 1, 2, 6, 3, 5, 0]
  ]

private def inv1Data : List (List ℕ) :=
  [
    [0, 255, 143, 144, 183, 184, 98, 97, 115, 36, 116, 35, 214, 215, 133, 134],
    [113, 32, 142, 31, 182, 217, 141, 96, 114, 33, 131, 34, 181, 216, 132, 95],
    [127, 254, 54, 103, 210, 43, 55, 138, 128, 253, 177, 104, 209, 42, 178, 41],
    [112, 111, 29, 30, 219, 218, 140, 139, 129, 110, 130, 105, 180, 109, 179, 106],
    [9, 228, 120, 227, 46, 47, 73, 24, 10, 157, 119, 158, 153, 154, 74, 23],
    [230, 229, 121, 122, 241, 242, 26, 25, 11, 156, 76, 159, 12, 155, 75, 160],
    [126, 125, 53, 52, 45, 44, 56, 57, 175, 252, 176, 249, 208, 251, 207, 250],
    [173, 124, 28, 123, 240, 59, 27, 58, 174, 247, 205, 248, 239, 108, 206, 107],
    [1, 146, 100, 145, 212, 185, 99, 136, 2, 37, 117, 38, 213, 186, 80, 135],
    [200, 199, 167, 168, 15, 16, 164, 163, 233, 188, 234, 93, 82, 187, 81, 94],
    [148, 147, 101, 102, 211, 18, 64, 137, 3, 86, 66, 39, 4, 85, 65, 40],
    [201, 170, 222, 169, 220, 17, 221, 194, 202, 189, 235, 190, 83, 84, 236, 193],
    [8, 49, 225, 226, 7, 48, 72, 71, 151, 90, 118, 89, 152, 21, 79, 22],
    [231, 198, 166, 197, 14, 243, 165, 162, 232, 91, 77, 92, 13, 244, 78, 161],
    [149, 50, 224, 51, 6, 19, 63, 70, 150, 87, 67, 88, 5, 20, 68, 69],
    [172, 171, 223, 196, 61, 60, 62, 195, 203, 246, 204, 191, 238, 245, 237, 192]
  ]

private def t2Data : List (List (Fin 8)) :=
  [
    [7, 1, 0, 4, 2, 6, 7, 2, 0, 5, 4, 1, 6, 3, 4, 2],
    [5, 0, 5, 2, 5, 3, 5, 0, 5, 3, 4, 1, 7, 1, 5, 2],
    [7, 3, 4, 0, 5, 7, 5, 0, 6, 0, 4, 3, 4, 2, 1, 2],
    [7, 6, 2, 6, 1, 5, 2, 5, 3, 4, 1, 4, 7, 0, 7, 5],
    [7, 2, 6, 2, 5, 0, 3, 0, 4, 2, 6, 0, 6, 2, 5, 3],
    [5, 0, 6, 1, 5, 3, 7, 2, 4, 1, 4, 2, 4, 1, 7, 3],
    [6, 2, 5, 1, 6, 0, 7, 1, 4, 7, 0, 6, 2, 5, 3, 7],
    [1, 4, 0, 3, 5, 2, 7, 3, 1, 3, 6, 0, 7, 3, 4, 1],
    [6, 2, 3, 6, 1, 4, 3, 7, 1, 4, 1, 7, 1, 4, 2, 7],
    [1, 6, 1, 5, 0, 6, 1, 0, 3, 7, 0, 4, 6, 7, 6, 1],
    [4, 1, 6, 3, 0, 2, 5, 0, 4, 2, 6, 0, 5, 0, 7, 1],
    [4, 2, 4, 3, 7, 5, 3, 7, 2, 3, 5, 0, 6, 0, 4, 3],
    [4, 2, 5, 2, 3, 2, 5, 0, 7, 3, 6, 3, 7, 1, 4, 0],
    [7, 4, 7, 3, 6, 2, 7, 1, 6, 0, 4, 2, 6, 0, 1, 6],
    [1, 4, 1, 6, 3, 5, 2, 7, 3, 6, 2, 6, 3, 5, 0, 4],
    [1, 5, 3, 2, 5, 3, 5, 4, 7, 0, 6, 0, 5, 1, 7, 6]
  ]

private def inv2Data : List (List ℕ) :=
  [
    [0, 157, 189, 190, 239, 238, 200, 199, 27, 214, 28, 193, 112, 213, 113, 194],
    [25, 22, 246, 191, 240, 37, 241, 116, 26, 21, 245, 192, 17, 18, 114, 115],
    [13, 232, 248, 197, 34, 237, 131, 198, 14, 233, 129, 196, 33, 236, 130, 195],
    [24, 23, 247, 118, 35, 36, 242, 117, 15, 20, 244, 51, 16, 19, 243, 50],
    [255, 156, 188, 187, 206, 211, 205, 180, 88, 175, 91, 176, 87, 212, 92, 179],
    [154, 155, 9, 8, 207, 208, 64, 7, 89, 54, 90, 177, 94, 55, 93, 178],
    [12, 105, 11, 186, 133, 58, 132, 59, 127, 234, 128, 185, 140, 235, 141, 184],
    [125, 104, 10, 103, 134, 57, 63, 60, 126, 53, 143, 52, 135, 56, 142, 49],
    [1, 158, 2, 3, 110, 229, 201, 80, 30, 215, 29, 216, 111, 228, 202, 79],
    [98, 163, 67, 4, 97, 38, 68, 5, 165, 164, 148, 149, 166, 223, 221, 222],
    [108, 231, 249, 250, 109, 230, 82, 81, 31, 170, 74, 77, 32, 169, 73, 78],
    [99, 122, 100, 119, 40, 39, 69, 70, 146, 121, 147, 120, 167, 168, 72, 71],
    [254, 159, 253, 160, 85, 210, 204, 181, 173, 174, 218, 217, 86, 227, 203, 226],
    [153, 162, 66, 161, 96, 209, 65, 6, 152, 151, 219, 150, 95, 224, 220, 225],
    [107, 106, 252, 251, 84, 43, 83, 182, 172, 171, 75, 76, 139, 44, 138, 183],
    [124, 123, 101, 102, 41, 42, 62, 61, 145, 46, 144, 47, 136, 45, 137, 48]
  ]

private lemma t1Data_ok : t1Data.length = 16 ∧ t1Data.all (fun r => r.length == 16) = true := by decide
private lemma t2Data_ok : t2Data.length = 16 ∧ t2Data.all (fun r => r.length == 16) = true := by decide
private lemma inv1Data_ok : inv1Data.length = 16 ∧ inv1Data.all (fun r => r.length == 16) = true := by decide
private lemma inv2Data_ok : inv2Data.length = 16 ∧ inv2Data.all (fun r => r.length == 16) = true := by decide

private def lookup16 {α : Type} (a : List (List α))
    (ha : a.length = 16 ∧ a.all (fun r => r.length == 16) = true) (i : ℕ) (hi : i < 256) : α :=
  have hr : i / 16 < a.length := by rw [ha.1]; omega
  have hc : i % 16 < (a[i / 16]'hr).length := by
    have hall := List.all_eq_true.mp ha.2 (a[i / 16]'hr) (List.getElem_mem hr)
    simp only [beq_iff_eq] at hall
    rw [hall]
    exact Nat.mod_lt _ (by decide)
  (a[i / 16]'hr)[i % 16]'hc

private def t1 (i : Fin 256) : Fin 8 := lookup16 t1Data t1Data_ok i.val i.isLt
private def t2 (i : Fin 256) : Fin 8 := lookup16 t2Data t2Data_ok i.val i.isLt
private def inv1 (i : ℕ) : ℕ := if h : i < 256 then lookup16 inv1Data inv1Data_ok i h else 0
private def inv2 (i : ℕ) : ℕ := if h : i < 256 then lookup16 inv2Data inv2Data_ok i h else 0

private def wordMask (t : Fin 256 → Fin 8) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if hk : k < 256 then wordMask t k ^^^ (1 <<< (t ⟨k, hk⟩).val) else wordMask t k

private lemma wordMask_lt (t : Fin 256 → Fin 8) : ∀ k, wordMask t k < 2 ^ 8
  | 0 => by simp [wordMask]
  | k + 1 => by
    simp only [wordMask]
    split_ifs with hk
    · have ih := wordMask_lt t k
      have hshift : 1 <<< (t ⟨k, hk⟩).val < 2 ^ 8 := by
        have hb : (t ⟨k, hk⟩).val < 8 := (t ⟨k, hk⟩).isLt
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) hb
      exact Nat.xor_lt_two_pow ih hshift
    · exact wordMask_lt t k

private lemma word_zero (t : Fin 256 → Fin 8) (b : Fin 8) : word t 0 b = false := by
  simp [word]

private lemma word_succ (t : Fin 256 → Fin 8) (k : ℕ) (hk : k < 256) (b : Fin 8) :
    word t (k + 1) b = xor (word t k b) (decide (t ⟨k, hk⟩ = b)) := by
  simp only [word]
  have hsub : Finset.univ.filter (fun i : Fin 256 => i.val < k + 1 ∧ t i = b) =
      if t ⟨k, hk⟩ = b then
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b))
      else
        Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b) := by
    ext i
    split_ifs with htb
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hik, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
        · exact Or.inr ⟨h, hi⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hik, hi⟩)
        · exact ⟨Nat.lt_succ_self k, htb⟩
        · exact ⟨Nat.lt_succ_of_lt hik, hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hik, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
        · exact ⟨h, hi⟩
        · exfalso; apply htb; rw [← hi]; congr 1; exact Fin.ext h.symm
      · rintro ⟨hik, hi⟩
        exact ⟨Nat.lt_succ_of_lt hik, hi⟩
  rw [hsub]
  split_ifs with htb
  · have hnot : ⟨k, hk⟩ ∉ Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b) := by
      simp
    have hcard : (insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b))).card =
        (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)).card + 1 :=
      Finset.card_insert_of_notMem hnot
    simp only [hcard, htb, decide_true]
    by_cases hodd : Odd (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)).card
    · simp [hodd, Nat.odd_add_one]
    · simp [hodd, Nat.odd_add_one]
  · simp [htb]

private lemma word_eq_testBit_wordMask (t : Fin 256 → Fin 8) :
    ∀ k ≤ 256, ∀ b : Fin 8, word t k b = (wordMask t k).testBit b.val
  | 0, _, b => by simp [word_zero, wordMask]
  | k + 1, hk, b => by
    have hk' : k < 256 := hk
    rw [word_succ t k hk' b, word_eq_testBit_wordMask t k (Nat.le_of_lt hk') b]
    simp only [wordMask, hk', ↓reduceDIte, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have h1 : ∀ n, (1 : ℕ).testBit n = decide (n = 0) := by
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.succ_ne_zero, decide_false]
        rw [Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero n) (by decide))]
        rfl
    rcases le_or_gt (t ⟨k, hk'⟩).val b.val with hle | hgt
    · simp only [hle, decide_true, Bool.true_and, h1]
      congr 1
      rw [decide_eq_decide]
      constructor
      · intro h; rw [h, Nat.sub_self]
      · intro h; apply Fin.ext; omega
    · have hnle : ¬ (t ⟨k, hk'⟩).val ≤ b.val := by omega
      have hne : t ⟨k, hk'⟩ ≠ b := by intro h; rw [h] at hgt; exact Nat.lt_irrefl _ hgt
      simp [hnle, hne]

private def checkStep (t : Fin 256 → Fin 8) (inv : ℕ → ℕ) (k : ℕ) (mask : ℕ) : Option ℕ :=
  if hk : k < 256 then
    if inv mask = k then some (mask ^^^ (1 <<< (t ⟨k, hk⟩).val)) else none
  else some mask

private def checkBlock (t : Fin 256 → Fin 8) (inv : ℕ → ℕ) (base : ℕ) : ℕ → ℕ → Option ℕ
  | 0, mask => some mask
  | n + 1, mask =>
    match checkBlock t inv base n mask with
    | none => none
    | some m => checkStep t inv (base + n) m

private def checkRows (t : Fin 256 → Fin 8) (inv : ℕ → ℕ) (r : ℕ) (mask : ℕ) : Option ℕ :=
  match r with
  | 0 => some mask
  | r' + 1 =>
    match checkRows t inv r' mask with
    | none => none
    | some m => checkBlock t inv (r' * 16) 16 m

private lemma checkBlock_spec (t : Fin 256 → Fin 8) (inv : ℕ → ℕ) (base : ℕ) :
    ∀ n m, checkBlock t inv base n (wordMask t base) = some m →
      m = wordMask t (base + n) ∧
        ∀ j, base ≤ j → j < base + n → j < 256 → inv (wordMask t j) = j
  | 0, m, h => by
    simp only [checkBlock, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun j h1 h2 _ => by omega⟩
  | n + 1, m, h => by
    simp only [checkBlock] at h
    cases hblk : checkBlock t inv base n (wordMask t base) with
    | none => simp [hblk] at h
    | some m0 =>
      simp only [hblk] at h
      have ih := checkBlock_spec t inv base n m0 hblk
      rw [ih.1] at h
      by_cases hk : base + n < 256
      · by_cases hinv : inv (wordMask t (base + n)) = base + n
        · simp only [checkStep, hk, hinv, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨?_, fun j h1 h2 hj => ?_⟩
          · rw [← Nat.add_assoc]; simp [wordMask, hk]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < (base + n) + 1) with hlt | heq
            · exact ih.2 j h1 (by omega) hj
            · rw [heq]; exact hinv
        · simp [checkStep, hk, hinv] at h
      · simp only [checkStep, hk, ↓reduceDIte, Option.some.injEq] at h
        subst h
        refine ⟨?_, fun j h1 h2 hj => ih.2 j h1 (by omega) hj⟩
        rw [← Nat.add_assoc]
        simp [wordMask, hk]

private lemma checkRows_spec (t : Fin 256 → Fin 8) (inv : ℕ → ℕ) :
    ∀ r m, checkRows t inv r 0 = some m →
      m = wordMask t (r * 16) ∧ ∀ j, j < r * 16 → j < 256 → inv (wordMask t j) = j
  | 0, m, h => by
    simp only [checkRows, Option.some.injEq] at h
    subst h
    exact ⟨by simp [wordMask], fun j hj _ => by omega⟩
  | r + 1, m, h => by
    simp only [checkRows] at h
    cases hr : checkRows t inv r 0 with
    | none => simp [hr] at h
    | some m0 =>
      simp only [hr] at h
      have ih := checkRows_spec t inv r m0 hr
      rw [ih.1] at h
      have hblk := checkBlock_spec t inv (r * 16) 16 m h
      refine ⟨?_, fun j hj1 hj2 => ?_⟩
      · rw [hblk.1, Nat.succ_mul]
      · by_cases hlt : j < r * 16
        · exact ih.2 j hlt hj2
        · exact hblk.2 j (by omega) (by rw [Nat.succ_mul] at hj1; exact hj1) hj2

private lemma injective_of_checkRows (t : Fin 256 → Fin 8) (inv : ℕ → ℕ)
    (hchk : (checkRows t inv 16 0).isSome = true) :
    Function.Injective (fun k : Fin 256 => word t k.val) := by
  cases hr : checkRows t inv 16 0 with
  | none => simp [hr] at hchk
  | some m =>
    have hinv := (checkRows_spec t inv 16 m hr).2
    intro k1 k2 heq
    have hmask : wordMask t k1.val = wordMask t k2.val := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 8
      · rw [← word_eq_testBit_wordMask t k1.val (Nat.le_of_lt k1.isLt) ⟨j, hj⟩,
            ← word_eq_testBit_wordMask t k2.val (Nat.le_of_lt k2.isLt) ⟨j, hj⟩]
        exact congrFun heq ⟨j, hj⟩
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (wordMask_lt t k1.val)
          (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ j)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (wordMask_lt t k2.val)
          (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ j)))
        rw [h1, h2]
    have hk1 := hinv k1.val k1.isLt k1.isLt
    have hk2 := hinv k2.val k2.isLt k2.isLt
    apply Fin.ext
    rw [← hk1, ← hk2, hmask]

private def count16x16 (p : Fin 256 → Bool) : ℕ :=
  ((List.finRange 16).map (fun r =>
    (List.finRange 16).countP (fun c => p ⟨r.val * 16 + c.val, by omega⟩))).sum

private lemma filter_card_eq_count16x16 (p : Fin 256 → Bool) :
    (Finset.univ.filter (fun i : Fin 256 => p i = true)).card = count16x16 p := by
  let f : Fin 16 × Fin 16 ≃ Fin 256 :=
    { toFun := fun rc => ⟨rc.1.val * 16 + rc.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 16, by omega⟩, ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun rc => by
        have hr := rc.1.isLt
        have hc := rc.2.isLt
        ext <;> simp <;> omega
      right_inv := fun i => by
        ext; simp; omega }
  have hcard : (Finset.univ.filter (fun i : Fin 256 => p i = true)).card =
      (Finset.univ.filter (fun rc : Fin 16 × Fin 16 => p (f rc) = true)).card := by
    refine Finset.card_bij (fun i _ => f.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro i1 _ i2 _ h
      exact f.symm.injective h
    · intro rc hrc
      refine ⟨f rc, ?_, by simp⟩
      simpa using hrc
  rw [hcard]
  have hprod : (Finset.univ.filter (fun rc : Fin 16 × Fin 16 => p (f rc) = true)).card =
      ∑ r : Fin 16, (Finset.univ.filter (fun c : Fin 16 => p (f (r, c)) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext r
    rw [Finset.card_filter]
  rw [hprod]
  have hlist : ∀ q : Fin 16 → Bool,
      (Finset.univ.filter (fun c : Fin 16 => q c = true)).card = (List.finRange 16).countP q := by
    intro q
    have hset : Finset.univ.filter (fun c : Fin 16 => q c = true) =
        ((List.finRange 16).filter q).toFinset := by
      ext c; simp
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter q),
      List.countP_eq_length_filter]
  simp_rw [hlist]
  have hsum : ∀ g : Fin 16 → ℕ, (∑ r : Fin 16, g r) = ((List.finRange 16).map g).sum := by
    intro g
    rw [Fin.sum_univ_def]
  rw [hsum]
  rfl

private lemma t1_check : (checkRows t1 inv1 16 0).isSome = true := by decide
private lemma t2_check : (checkRows t2 inv2 16 0).isSome = true := by decide

private lemma t1_bal : ∀ b : Fin 8, count16x16 (fun i => decide (t1 i = b)) = 32 := by decide
private lemma t2_bal : ∀ b : Fin 8, count16x16 (fun i => decide (t2 i = b)) = 32 := by decide

private lemma t1_gray : IsBalancedCyclicGray t1 := by
  refine ⟨injective_of_checkRows t1 inv1 t1_check, fun b => ?_⟩
  have h := filter_card_eq_count16x16 (fun i => decide (t1 i = b))
  simp only [decide_eq_true_eq] at h
  rw [h]
  exact t1_bal b

private lemma t2_gray : IsBalancedCyclicGray t2 := by
  refine ⟨injective_of_checkRows t2 inv2 t2_check, fun b => ?_⟩
  have h := filter_card_eq_count16x16 (fun i => decide (t2 i = b))
  simp only [decide_eq_true_eq] at h
  rw [h]
  exact t2_bal b

private def count2 (t : Fin 256 → Fin 8) : ℕ :=
  (Finset.univ.filter (fun i : Fin 256 => t i = t (i + 2))).card

private lemma count2_invariant {t t' : Fin 256 → Fin 8} (heq : Equivalent t t') :
    count2 t = count2 t' := by
  rcases heq with ⟨σ, s, hfwd | hrev⟩
  · symm
    refine Finset.card_bij (fun i _ => s + i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hfwd i, hfwd (i + 2)] at hi
      have h := σ.injective hi
      simpa [add_assoc] using h
    · intro i1 _ i2 _ h
      exact add_left_cancel h
    · intro j hj
      refine ⟨j - s, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hfwd (j - s), hfwd (j - s + 2)]
      congr 1
      have h1 : s + (j - s) = j := by abel
      have h2 : s + (j - s + 2) = j + 2 := by abel
      rw [h1, h2]
      exact hj
  · symm
    refine Finset.card_bij (fun i _ => s - (i + 2)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hrev i, hrev (i + 2)] at hi
      have h := σ.injective hi
      have h2 : s - (i + 2) + 2 = s - i := by abel
      rw [h2]
      exact h.symm
    · intro i1 _ i2 _ h
      have h1 : i1 + 2 = i2 + 2 := by
        have := congrArg (fun x => s - x) h
        simpa using this
      exact add_right_cancel h1
    · intro j hj
      refine ⟨s - j - 2, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hrev (s - j - 2), hrev (s - j - 2 + 2)]
      congr 1
      have h1 : s - (s - j - 2) = j + 2 := by abel
      have h2 : s - (s - j - 2 + 2) = j := by abel
      rw [h1, h2]
      exact hj.symm

private lemma count2_t1 : count2 t1 = 19 := by
  have h := filter_card_eq_count16x16 (fun i => decide (t1 i = t1 (i + 2)))
  simp only [decide_eq_true_eq] at h
  rw [count2, h]
  decide

private lemma count2_t2 : count2 t2 = 40 := by
  have h := filter_card_eq_count16x16 (fun i => decide (t2 i = t2 (i + 2)))
  simp only [decide_eq_true_eq] at h
  rw [count2, h]
  decide

end OMA

open OMA OMA.S_mo_361217 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := by
  intro hmain
  have heq : Equivalent t1 t2 := hmain t1 t2 t1_gray t2_gray
  have hc := count2_invariant heq
  rw [count2_t1, count2_t2] at hc
  omega
