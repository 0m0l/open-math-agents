import OMAReductions.R_arxiv_2402_01471_R3
import Mathlib

-- Finite table by reflection: sets are encoded as bit masks (msk, orPow), restricted sumsets as OR of shifted masks; the checks run as chunked decide +kernel on Bool functions, with soundness lemmas back to the Finset statement.

namespace OMA.P_A2402R3H2
open OMA.S_arxiv_2402_01471 Finset

def msk (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2 ^ i

theorem testBit_msk_iff (A : Finset ℕ) (j : ℕ) : (msk A).testBit j = true ↔ j ∈ A := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, msk, toFinset_bitIndices_sum_two_pow]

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

def cntB (M N : ℕ) : ℕ := ((range N).filter (fun i => M.testBit i)).card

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

theorem card_eq_cntB (A : Finset ℕ) (M N : ℕ) (hM : ∀ i, M.testBit i = true ↔ i ∈ A)
    (hA : ∀ a ∈ A, a < N) : A.card = cntB M N := by
  unfold cntB
  congr 1
  ext i
  simpa [hM] using hA i

theorem rs_eq_rsB (A : Finset ℕ) (M N : ℕ) (hM : ∀ i, M.testBit i = true ↔ i ∈ A)
    (hA : ∀ a ∈ A, a < N) : (restrictedSumset A).card = rsB M N := by
  have e : restrictedSumset A = (range (2 * N)).filter (fun s => (rsMask M N).testBit s = true) := by
    ext s
    rw [mem_filter, mem_range, OMA.R_arxiv_2402_01471_R3.mem_restricted, rsMask, testBit_rsMask_aux]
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
  rw [e]
  rfl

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

end OMA.P_A2402R3H2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem OMA.solution : OMA.R_arxiv_2402_01471_R3.H2 := by
  open OMA.S_arxiv_2402_01471 Finset OMA.P_A2402R3H2 in
  · refine ⟨fun A l h3 h7 h0 hl hle hc => ?_, ?_⟩
    · have h1 : l < 12 := by omega
      have h2 : A ⊆ range 12 := fun a ha => mem_range.2 (by have := hle a ha; omega)
      revert h3 h7 h0 hl hle hc
      revert l
      revert A
      decide +kernel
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
    have hUb := testBit_msk_iff U
    have hucnt : cntB (msk U) m = (m - 1) / 2 := by
      rw [← card_eq_cntB U (msk U) m hUb hUm, hUcard]
    have huv : (msk U).testBit (v % m) = false := by
      cases h : (msk U).testBit (v % m)
      · rfl
      · have := hUsub ((hUb _).mp h)
        rw [mem_erase] at this
        exact absurd rfl this.1
    have hu_lt : msk U < 2 ^ m := Nat.geomSum_lt le_rfl hUm
    have key := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ((by decide +kernel : ∀ q ∈ Icc 7 12, chkQ q 1 (2 * q - 4) = true) q (mem_Icc.2 hq)) w₁ (List.mem_range'_1.mpr ⟨hw₁.1, by omega⟩)) w₂
      (List.mem_range'_1.mpr ⟨hw₂.1, by omega⟩)) (msk U) (List.mem_range.mpr hu_lt)
    change P2 q l (mAof l d m v (msk U)) (msk U) m (v % m) = true at key
    set mA := mAof l d m v (msk U) with hmA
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
