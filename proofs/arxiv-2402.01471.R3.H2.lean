import OMAReductions.R_arxiv_2402_01471_R3
import Mathlib

-- Finite table by reflection: sets are encoded as bit masks (msk, orPow), restricted sumsets as OR of shifted masks; the checks run as chunked decide +kernel on Bool functions, with soundness lemmas back to the Finset statement.

namespace OMA.P_A2402R3H2
open OMA.S_arxiv_2402_01471 Finset

/-- bit mask of `A ∩ [0, N)` -/
def msk (A : Finset ℕ) (N : ℕ) : ℕ := ∑ i ∈ range N, if i ∈ A then 2 ^ i else 0

theorem msk_lt (A : Finset ℕ) (N : ℕ) : msk A N < 2 ^ N := by
  induction N with
  | zero => simp [msk]
  | succ N ih =>
    rw [msk, sum_range_succ, ← msk]
    split_ifs
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

theorem testBit_msk (A : Finset ℕ) (N j : ℕ) :
    (msk A N).testBit j = decide (j < N ∧ j ∈ A) := by
  induction N with
  | zero => simp [msk]
  | succ N ih =>
    rw [msk, sum_range_succ, ← msk]
    have hlt := msk_lt A N
    split_ifs with hN
    · rw [add_comm]
      rcases lt_trichotomy j N with h | h | h
      · rw [Nat.testBit_two_pow_add_gt h, ih]
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨_, hj⟩; exact ⟨by omega, hj⟩
        · rintro ⟨_, hj⟩; exact ⟨h, hj⟩
      · subst h
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hN]
      · rw [Nat.testBit_lt_two_pow]
        · simp only [Bool.false_eq, decide_eq_false_iff_not, not_and]
          intro h'; omega
        · have : 2 ^ (N + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
          rw [pow_succ] at this
          omega
    · rw [add_zero, ih]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨_, hj⟩; exact ⟨by omega, hj⟩
      · rintro ⟨h1, hj⟩
        refine ⟨?_, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact h
        · subst h; exact absurd hj hN

theorem testBit_msk_iff {A : Finset ℕ} {N : ℕ} (hA : ∀ a ∈ A, a < N) (j : ℕ) :
    (msk A N).testBit j = true ↔ j ∈ A := by
  rw [testBit_msk, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩

/-- OR of the powers of two listed -/
def orPow (L : List ℕ) : ℕ := L.foldr (fun x acc => 2 ^ x ||| acc) 0

theorem testBit_orPow (L : List ℕ) (x : ℕ) : (orPow L).testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [orPow]
  | cons a L ih =>
    change (2 ^ a ||| orPow L).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

def cntB (M N : ℕ) : ℕ := (List.range N).countP (fun i => M.testBit i)

/-- bit mask of the restricted sumset: OR over set bits `a` of `(M xor 2^a) << a` -/
def rsMask (M N : ℕ) : ℕ :=
  (List.range N).foldr (fun a acc => if M.testBit a = true then ((M ^^^ 2 ^ a) <<< a) ||| acc
    else acc) 0

def rsB (M N : ℕ) : ℕ := cntB (rsMask M N) (2 * N)

theorem testBit_rsMask_aux (L : List ℕ) (M s : ℕ) :
    (L.foldr (fun a acc => if M.testBit a = true then ((M ^^^ 2 ^ a) <<< a) ||| acc
      else acc) 0).testBit s = true ↔
      ∃ a ∈ L, M.testBit a = true ∧ a ≤ s ∧ s - a ≠ a ∧ M.testBit (s - a) = true := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldr_cons]
    split_ifs with hb
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Nat.testBit_xor,
        Nat.testBit_two_pow]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · refine ⟨b, List.mem_cons_self .., hb, ?_⟩
          by_cases h1 : b ≤ s
          · by_cases h2 : b = s - b
            · rw [← h2, hb] at h
              simp at h
            · cases h3 : M.testBit (s - b)
              · rw [h3] at h
                simp [h2] at h
              · exact ⟨h1, fun e => h2 e.symm, rfl⟩
          · simp [h1] at h
        · exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
      · rintro ⟨a, ha, h1, h2, h3, h4⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · left
          have h5 : (a = s - a) = False := by
            apply propext; constructor
            · intro e; exact h3 e.symm
            · intro e; exact e.elim
          simp [h2, h4, h5]
        · exact Or.inr ⟨a, ha', h1, h2, h3, h4⟩
    · rw [ih]
      constructor
      · rintro ⟨a, ha, h⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, h⟩
      · rintro ⟨a, ha, h⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd h.1 hb
        · exact ⟨a, ha', h⟩

theorem card_filter_range (p : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun i => p i = true)).card = (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append, ← ih]
    by_cases h : p N = true
    · rw [if_pos h, Finset.card_insert_of_notMem]
      · simp [h]
      · simp
    · rw [if_neg h]
      simp [h]

theorem mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hne⟩, hs⟩
    exact ⟨x, hx, y, hy, hne, hs⟩
  · rintro ⟨x, hx, y, hy, hne, hs⟩
    exact ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, hs⟩

theorem card_eq_cntB (A : Finset ℕ) (M N : ℕ) (hM : ∀ i, M.testBit i = true ↔ i ∈ A)
    (hA : ∀ a ∈ A, a < N) : A.card = cntB M N := by
  have e : A = (range N).filter (fun i => M.testBit i = true) := by
    ext i
    simp only [mem_filter, mem_range, hM]
    exact ⟨fun h => ⟨hA i h, h⟩, fun h => h.2⟩
  rw [e, card_filter_range]
  rfl

theorem rs_eq_rsB (A : Finset ℕ) (M N : ℕ) (hM : ∀ i, M.testBit i = true ↔ i ∈ A)
    (hA : ∀ a ∈ A, a < N) : (restrictedSumset A).card = rsB M N := by
  have e : restrictedSumset A = (range (2 * N)).filter (fun s => (rsMask M N).testBit s = true) := by
    ext s
    rw [mem_filter, mem_range, mem_restricted, rsMask, testBit_rsMask_aux]
    simp only [List.mem_range, hM]
    constructor
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      have h1 := hA x hx
      have h2 := hA y hy
      refine ⟨by omega, x, h1, hx, by omega, ?_⟩
      rw [show x + y - x = y by omega]
      exact ⟨fun e => hne e.symm, hy⟩
    · rintro ⟨_, a, _, ha, hle, hne, hb⟩
      exact ⟨a, ha, s - a, hb, fun e => hne e.symm, by omega⟩
  rw [e, card_filter_range]
  rfl

theorem eq_of_msk {A S : Finset ℕ} {N : ℕ} (hA : ∀ a ∈ A, a < N) (hS : ∀ a ∈ S, a < N)
    (h : msk A N = msk S N) : A = S := by
  ext x
  rw [← testBit_msk_iff hA, ← testBit_msk_iff hS, h]

/-! ## part one: sets with at most seven elements -/

/-- the small-case check of part one, for one mask and one diameter -/
def P1 (M l : ℕ) : Bool :=
  !decide (3 ≤ cntB M 12) || !decide (cntB M 12 ≤ 7) || !M.testBit 0 || !M.testBit l ||
    !decide (M < 2 ^ (l + 1)) || decide (3 * cntB M 12 - 7 ≤ rsB M 12) ||
    decide (M = 1651) || decide (M = 1453)

def chk1 (lo n : ℕ) : Bool :=
  (List.range' lo n).all (fun M => P1 M (2 * cntB M 12 - 4) && P1 M (2 * cntB M 12 - 3))

theorem c1_0 : chk1 0 512 = true := by decide +kernel
theorem c1_1 : chk1 512 512 = true := by decide +kernel
theorem c1_2 : chk1 1024 512 = true := by decide +kernel
theorem c1_3 : chk1 1536 512 = true := by decide +kernel
theorem c1_4 : chk1 2048 512 = true := by decide +kernel
theorem c1_5 : chk1 2560 512 = true := by decide +kernel
theorem c1_6 : chk1 3072 512 = true := by decide +kernel
theorem c1_7 : chk1 3584 512 = true := by decide +kernel

theorem c1_all (M : ℕ) (hM : M < 4096) :
    (P1 M (2 * cntB M 12 - 4) && P1 M (2 * cntB M 12 - 3)) = true := by
  have key : ∀ lo n, chk1 lo n = true → lo ≤ M → M < lo + n →
      (P1 M (2 * cntB M 12 - 4) && P1 M (2 * cntB M 12 - 3)) = true :=
    fun lo n h h1 h2 => List.all_eq_true.mp h M (List.mem_range'_1.mpr ⟨h1, h2⟩)
  rcases (by omega : M < 512 ∨ (512 ≤ M ∧ M < 1024) ∨ (1024 ≤ M ∧ M < 1536) ∨
      (1536 ≤ M ∧ M < 2048) ∨ (2048 ≤ M ∧ M < 2560) ∨ (2560 ≤ M ∧ M < 3072) ∨
      (3072 ≤ M ∧ M < 3584) ∨ (3584 ≤ M ∧ M < 4096)) with h | h | h | h | h | h | h | h
  · exact key 0 512 c1_0 (by omega) (by omega)
  · exact key 512 512 c1_1 h.1 (by omega)
  · exact key 1024 512 c1_2 h.1 (by omega)
  · exact key 1536 512 c1_3 h.1 (by omega)
  · exact key 2048 512 c1_4 h.1 (by omega)
  · exact key 2560 512 c1_5 h.1 (by omega)
  · exact key 3072 512 c1_6 h.1 (by omega)
  · exact key 3584 512 c1_7 h.1 (by omega)

theorem part1 : ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨
      A = {0, 2, 3, 5, 7, 8, 10} := by
  intro A l h3 h7 h0 hl hle hc
  have hA12 : ∀ a ∈ A, a < 12 := fun a ha => by have := hle a ha; omega
  have hM := testBit_msk_iff hA12
  have hcard := card_eq_cntB A (msk A 12) 12 hM hA12
  have hrs := rs_eq_rsB A (msk A 12) 12 hM hA12
  have hlt : msk A 12 < 4096 := msk_lt A 12
  have hMl : msk A 12 < 2 ^ (l + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_contra h
    have := hle i ((hM i).mp (by simpa using h))
    omega
  have key := c1_all _ hlt
  rw [Bool.and_eq_true] at key
  have key' : P1 (msk A 12) l = true := by
    rcases hc with h | h
    · rw [show l = 2 * cntB (msk A 12) 12 - 4 by omega]; exact key.1
    · rw [show l = 2 * cntB (msk A 12) 12 - 3 by omega]; exact key.2
  simp only [P1, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at key'
  have hb0 : (msk A 12).testBit 0 = true := (hM 0).mpr h0
  have hbl : (msk A 12).testBit l = true := (hM l).mpr hl
  rw [← hcard] at key'
  rcases key' with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact absurd h3 h
  · exact absurd h7 h
  · rw [hb0] at h; exact absurd h (by decide)
  · rw [hbl] at h; exact absurd h (by decide)
  · exact absurd hMl h
  · left; rw [hrs]; exact h
  · right; left
    exact eq_of_msk hA12 (by intro a ha; simp at ha; omega) (by rw [h]; decide +kernel)
  · right; right
    exact eq_of_msk hA12 (by intro a ha; simp at ha; omega) (by rw [h]; decide +kernel)

/-! ## part two: the inverse-theorem table -/

def Lu (u m l : ℕ) : List ℕ :=
  ((List.range m).filter (fun i => u.testBit i)).flatMap
    (fun i => (List.range (l / m)).map (fun j => i + j * m))

def Lv (v d l m : ℕ) : List ℕ := (List.range ((l / m + 1) / 2)).map (fun j => (v + j * d) % l)

def mAof (l d m v u : ℕ) : ℕ := orPow (l :: (Lu u m l ++ Lv v d l m))

def P2 (q l mA u m c : ℕ) : Bool :=
  !decide (cntB u m = (m - 1) / 2) || u.testBit c || !decide (u < 2 ^ m) ||
  (decide (mA < 2 ^ (l + 1)) &&
   (!decide (cntB mA (l + 1) = q) || !mA.testBit 0 ||
    ((!mA.testBit (l - 1) || mA.testBit (l - 3) || !decide (rsB mA (l + 1) = 3 * q - 7) ||
       (List.range' (l + 3) (l - 3)).all
         (fun n => decide (3 * q - 4 ≤ rsB (2 ^ n ||| mA) (2 * l)))) &&
     (!mA.testBit (l - 3) || !mA.testBit (l - 2) || mA.testBit (l - 1) ||
       !decide (rsB mA (l + 1) = 3 * q - 7) || (mA.testBit (l - 5) && !mA.testBit (l - 4))))))

def chkQ (q lo n : ℕ) : Bool :=
  (List.range' lo n).all (fun w₁ => (List.range' (w₁ + 1) (2 * q - 3 - (w₁ + 1))).all (fun w₂ =>
    (List.range (2 ^ ((w₂ - w₁).gcd (2 * q - 3)))).all (fun u =>
      P2 q (2 * q - 3)
        (mAof (2 * q - 3) (w₂ - w₁) ((w₂ - w₁).gcd (2 * q - 3))
          (if w₂ % 2 = 0 then w₂ / 2 else (w₂ + (2 * q - 3)) / 2) u) u
        ((w₂ - w₁).gcd (2 * q - 3))
        ((if w₂ % 2 = 0 then w₂ / 2 else (w₂ + (2 * q - 3)) / 2) %
          ((w₂ - w₁).gcd (2 * q - 3))))))

theorem c7 : chkQ 7 1 10 = true := by decide +kernel
theorem c8 : chkQ 8 1 12 = true := by decide +kernel
theorem c9a : chkQ 9 1 7 = true := by decide +kernel
theorem c9b : chkQ 9 8 7 = true := by decide +kernel
theorem c10 : chkQ 10 1 16 = true := by decide +kernel
theorem c11 : chkQ 11 1 18 = true := by decide +kernel
theorem c12a : chkQ 12 1 3 = true := by decide +kernel
theorem c12b : chkQ 12 4 3 = true := by decide +kernel
theorem c12c : chkQ 12 7 3 = true := by decide +kernel
theorem c12d : chkQ 12 10 3 = true := by decide +kernel
theorem c12e : chkQ 12 13 3 = true := by decide +kernel
theorem c12f : chkQ 12 16 5 = true := by decide +kernel

theorem cQ_all (q w₁ : ℕ) (hq : 7 ≤ q ∧ q ≤ 12) (hw : 1 ≤ w₁ ∧ w₁ < 2 * q - 3) :
    (List.range' (w₁ + 1) (2 * q - 3 - (w₁ + 1))).all (fun w₂ =>
    (List.range (2 ^ ((w₂ - w₁).gcd (2 * q - 3)))).all (fun u =>
      P2 q (2 * q - 3)
        (mAof (2 * q - 3) (w₂ - w₁) ((w₂ - w₁).gcd (2 * q - 3))
          (if w₂ % 2 = 0 then w₂ / 2 else (w₂ + (2 * q - 3)) / 2) u) u
        ((w₂ - w₁).gcd (2 * q - 3))
        ((if w₂ % 2 = 0 then w₂ / 2 else (w₂ + (2 * q - 3)) / 2) %
          ((w₂ - w₁).gcd (2 * q - 3))))) = true := by
  have key : ∀ lo n, chkQ q lo n = true → lo ≤ w₁ → w₁ < lo + n → _ :=
    fun lo n h h1 h2 => List.all_eq_true.mp h w₁ (List.mem_range'_1.mpr ⟨h1, h2⟩)
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hw1, hw2⟩ := hw
  interval_cases q
  · exact key 1 10 c7 hw1 (by omega)
  · exact key 1 12 c8 hw1 (by omega)
  · rcases (by omega : w₁ < 8 ∨ 8 ≤ w₁) with h | h
    · exact key 1 7 c9a hw1 (by omega)
    · exact key 8 7 c9b h (by omega)
  · exact key 1 16 c10 hw1 (by omega)
  · exact key 1 18 c11 hw1 (by omega)
  · rcases (by omega : w₁ < 4 ∨ (4 ≤ w₁ ∧ w₁ < 7) ∨ (7 ≤ w₁ ∧ w₁ < 10) ∨
        (10 ≤ w₁ ∧ w₁ < 13) ∨ (13 ≤ w₁ ∧ w₁ < 16) ∨ 16 ≤ w₁) with h | h | h | h | h | h
    · exact key 1 3 c12a hw1 (by omega)
    · exact key 4 3 c12b h.1 (by omega)
    · exact key 7 3 c12c h.1 (by omega)
    · exact key 10 3 c12d h.1 (by omega)
    · exact key 13 3 c12e h.1 (by omega)
    · exact key 16 5 c12f h (by omega)

theorem part2 : ∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A)) := by
  intro q hq l w₁ hw₁ w₂ hw₂ d m v U hU A hAc hA0
  rw [mem_Icc] at hq
  rw [mem_Ico] at hw₁ hw₂
  have hl : l = 2 * q - 3 := rfl
  obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hU
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_right _ (by omega)
  have hUm : ∀ i ∈ U, i < m := fun i hi => by
    have := hUsub hi
    rw [mem_erase, mem_range] at this
    exact this.2
  have hUb := testBit_msk_iff hUm
  have hucnt : cntB (msk U m) m = (m - 1) / 2 := by
    rw [← card_eq_cntB U (msk U m) m hUb hUm, hUcard]
  have huv : (msk U m).testBit (v % m) = false := by
    cases h : (msk U m).testBit (v % m)
    · rfl
    · have := hUsub ((hUb _).mp h)
      rw [mem_erase] at this
      exact absurd rfl this.1
  have hu_lt : msk U m < 2 ^ m := msk_lt U m
  have key := List.all_eq_true.mp (List.all_eq_true.mp (cQ_all q w₁ hq ⟨hw₁.1, by omega⟩) w₂
    (List.mem_range'_1.mpr ⟨hw₂.1, by omega⟩)) (msk U m) (List.mem_range.mpr hu_lt)
  change P2 q l (mAof l d m v (msk U m)) (msk U m) m (v % m) = true at key
  set mA := mAof l d m v (msk U m) with hmA
  have hmem : ∀ x, mA.testBit x = true ↔ x ∈ A := by
    intro x
    rw [hmA, mAof, testBit_orPow]
    simp only [A, List.mem_cons, List.mem_append, Lu, Lv, List.mem_flatMap, List.mem_filter,
      List.mem_range, List.mem_map, mem_insert, mem_union, mem_image, Finset.mem_range, hUb]
    constructor
    · rintro (h | (⟨i, ⟨_, hi⟩, j, hj, hij⟩ | ⟨j, hj, hjx⟩))
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj⟩, hij⟩)
      · exact Or.inr (Or.inr ⟨j, hj, hjx⟩)
    · rintro (h | (⟨⟨i, j⟩, hp, hij⟩ | ⟨j, hj, hjx⟩))
      · exact Or.inl h
      · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        exact Or.inr (Or.inl ⟨i, ⟨hUm i hi, hi⟩, j, Finset.mem_range.mp hj, hij⟩)
      · exact Or.inr (Or.inr ⟨j, hj, hjx⟩)
  have hmemF : ∀ x, mA.testBit x = false ↔ x ∉ A := by
    intro x
    rw [← hmem x]
    simp
  simp only [P2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at key
  rcases key with ((h | h) | h) | ⟨hbd, h⟩
  · exact absurd hucnt h
  · rw [huv] at h; exact absurd h (by decide)
  · exact absurd hu_lt h
  have hAb : ∀ a ∈ A, a < l + 1 := by
    intro a ha
    by_contra hc
    have h1 := (hmem a).mpr ha
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd (Nat.pow_le_pow_right (by norm_num)
      (by omega)))] at h1
    exact absurd h1 (by decide)
  have hcardA := card_eq_cntB A mA (l + 1) hmem hAb
  have hrsA := rs_eq_rsB A mA (l + 1) hmem hAb
  have hrsn : ∀ n, n < 2 * l → (restrictedSumset (insert n A)).card = rsB (2 ^ n ||| mA) (2 * l) := by
    intro n hn
    apply rs_eq_rsB
    · intro x
      rw [Finset.mem_insert (s := A), Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, hmem]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hn
      · have := hAb a ha'; omega
  rw [← hcardA] at h
  rcases h with (h | h) | ⟨h1, h2⟩
  · exact absurd hAc h
  · rw [hmemF] at h; exact absurd hA0 h
  refine ⟨fun ha hb hc n hn => ?_, fun ha hb hc hd => ?_⟩
  · rw [mem_Ico] at hn
    rw [hrsn n (by omega)]
    rw [hrsA] at hc
    rcases h1 with ((h | h) | h) | h
    · rw [hmemF] at h; exact absurd ha h
    · rw [hmem] at h; exact absurd h hb
    · exact absurd hc h
    · exact h n ⟨hn.1, by omega⟩
  · rw [hrsA] at hd
    rcases h2 with ((((h | h) | h) | h) | ⟨h5, h4⟩)
    · rw [hmemF] at h; exact absurd ha h
    · rw [hmemF] at h; exact absurd hb h
    · rw [hmem] at h; exact absurd h hc
    · exact absurd hd h
    · exact ⟨(hmem _).mp h5, (hmemF _).mp h4⟩

end OMA.P_A2402R3H2

theorem OMA.solution : OMA.R_arxiv_2402_01471_R3.H2 := ⟨OMA.P_A2402R3H2.part1, OMA.P_A2402R3H2.part2⟩
