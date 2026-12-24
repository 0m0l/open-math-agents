import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4.R1.H1
-- Every n in [1510000, 2120000) drops below itself under the Collatz map; this is checked
-- for all n in the range by a kernel-evaluated Boolean checker (the sieve premise is not needed).
-- The checker (cstep, dropsBelow, checkBlock and their soundness lemmas) is adapted from the merged file
-- proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H3.lean
-- Credit: @Whiteoak789

open CollatzConjecture

namespace OMACollatzR1H4H1Check

def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  unfold cstep CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]

def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (cstep x)

lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (cstep x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

def checkQ (q : ℕ) : Bool :=
  if Nat.blt q 1510000 || Nat.ble 2120000 q then true else dropsBelow q 1000 q

lemma c0 : checkBlock checkQ 1510000 16 = true := by decide +kernel
lemma c1 : checkBlock checkQ 1575536 16 = true := by decide +kernel
lemma c2 : checkBlock checkQ 1641072 16 = true := by decide +kernel
lemma c3 : checkBlock checkQ 1706608 16 = true := by decide +kernel
lemma c4 : checkBlock checkQ 1772144 16 = true := by decide +kernel
lemma c5 : checkBlock checkQ 1837680 16 = true := by decide +kernel
lemma c6 : checkBlock checkQ 1903216 16 = true := by decide +kernel
lemma c7 : checkBlock checkQ 1968752 16 = true := by decide +kernel
lemma c8 : checkBlock checkQ 2034288 16 = true := by decide +kernel
lemma c9 : checkBlock checkQ 2099824 16 = true := by decide +kernel

lemma checkQ_range (q : ℕ) (h1 : 1510000 ≤ q) (h2 : q < 2120000) : checkQ q = true := by
  by_cases a1 : q < 1575536
  · exact checkBlock_sound 16 _ q c0 h1 (by norm_num; omega)
  by_cases a2 : q < 1641072
  · exact checkBlock_sound 16 _ q c1 (by omega) (by norm_num; omega)
  by_cases a3 : q < 1706608
  · exact checkBlock_sound 16 _ q c2 (by omega) (by norm_num; omega)
  by_cases a4 : q < 1772144
  · exact checkBlock_sound 16 _ q c3 (by omega) (by norm_num; omega)
  by_cases a5 : q < 1837680
  · exact checkBlock_sound 16 _ q c4 (by omega) (by norm_num; omega)
  by_cases a6 : q < 1903216
  · exact checkBlock_sound 16 _ q c5 (by omega) (by norm_num; omega)
  by_cases a7 : q < 1968752
  · exact checkBlock_sound 16 _ q c6 (by omega) (by norm_num; omega)
  by_cases a8 : q < 2034288
  · exact checkBlock_sound 16 _ q c7 (by omega) (by norm_num; omega)
  by_cases a9 : q < 2099824
  · exact checkBlock_sound 16 _ q c8 (by omega) (by norm_num; omega)
  · exact checkBlock_sound 16 _ q c9 (by omega) (by norm_num; omega)

lemma drops (n : ℕ) (h1 : 1510000 ≤ n) (h2 : n < 2120000) :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  have h := checkQ_range n h1 h2
  unfold checkQ at h
  cases hb : (Nat.blt n 1510000 || Nat.ble 2120000 n)
  · rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact dropsBelow_sound n 1000 n h
  · simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
    omega

end OMACollatzR1H4H1Check

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro n h1 h2 _
  exact OMACollatzR1H4H1Check.drops n h1 h2
