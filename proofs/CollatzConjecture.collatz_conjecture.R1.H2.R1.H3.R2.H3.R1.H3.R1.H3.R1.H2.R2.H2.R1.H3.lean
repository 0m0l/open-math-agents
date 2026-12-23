import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H3
-- Boolean checker adapted from our accepted proof of
-- CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H1, which credits
-- proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H3.lean and
-- proofs/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H2.lean.
-- Every n in [1572864, 2097152) with n % 1024 in the list drops below itself; only the
-- residues modulo 1024 are used, the residue premise modulo 8192 is not needed.

open CollatzConjecture

namespace OMACollatzW3H3Check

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

/-- the residues modulo 1024 of the step -/
def RS : List ℕ := [27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255,283,303,319,327,359,383,411,415,447,463,479,487,495,511,539,543,559,603,615,623,639,667,671,679,703,719,743,751,763,767,795,799,831,839,859,871,879,895,927,935,959,991,1007,1019,1023]

/-- all `n = 1024 * q + r` with `r` in `RS` drop below themselves within 400 steps -/
def checkQ (q : ℕ) : Bool :=
  RS.all (fun r => dropsBelow (1024 * q + r) 400 (1024 * q + r))

lemma checkQ_sound (q r : ℕ) (hq : checkQ q = true) (hr : r ∈ RS) :
    ∃ i : ℕ, collatzStep^[i] (1024 * q + r) < 1024 * q + r := by
  unfold checkQ at hq
  rw [List.all_eq_true] at hq
  exact dropsBelow_sound _ 400 _ (hq r hr)

lemma c0 : checkBlock checkQ 1536 7 = true := by decide +kernel
lemma c1 : checkBlock checkQ 1664 7 = true := by decide +kernel
lemma c2 : checkBlock checkQ 1792 7 = true := by decide +kernel
lemma c3 : checkBlock checkQ 1920 7 = true := by decide +kernel

lemma drops (n : ℕ) (h1 : 1572864 ≤ n) (h2 : n < 2097152)
    (hr : n % 1024 ∈ RS) :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  have hn : n = 1024 * (n / 1024) + n % 1024 := (Nat.div_add_mod n 1024).symm
  have hq : checkQ (n / 1024) = true := by
    by_cases b0 : n / 1024 < 1664
    · exact checkBlock_sound 7 1536 _ c0 (by omega) (by omega)
    by_cases b1 : n / 1024 < 1792
    · exact checkBlock_sound 7 1664 _ c1 (by omega) (by omega)
    by_cases b2 : n / 1024 < 1920
    · exact checkBlock_sound 7 1792 _ c2 (by omega) (by omega)
    exact checkBlock_sound 7 1920 _ c3 (by omega) (by omega)
  rw [hn]
  exact checkQ_sound _ _ hq hr

end OMACollatzW3H3Check

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1.H3 := by
  intro n h1 h2 r1 _
  exact OMACollatzW3H3Check.drops n h1 h2 r1
