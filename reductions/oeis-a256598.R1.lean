import OMAStatements.S_oeis_a256598

-- Reduction oeis-a256598.R1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a256598_R1

private abbrev S := OMA.S_oeis_a256598.collatzStep
private abbrev I := OMA.S_oeis_a256598.collatzIter
private def A (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2
private def AI : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => A (AI k n)
private def reaches (n : ℕ) : Prop := ∃ k : ℕ, I k n = 1

private lemma join (k j n : ℕ) : I (k+j) n = I j (I k n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    change S (I (k+j) n) = S (I j (I k n))
    rw [ih]

private theorem afterStep {n : ℕ} (h : reaches n) : reaches (S n) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    change n = 1 at hk
    subst n
    exact ⟨2, by decide⟩
  | succ k =>
    refine ⟨k, ?_⟩
    have h := join 1 k n
    rw [Nat.add_comm] at h
    change I (k+1) n = I k (S n) at h
    exact h.symm.trans hk

private theorem beforeStep {n : ℕ} (h : reaches (S n)) : reaches n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨1+k, (join 1 k n).trans hk⟩

private theorem accelerated (n : ℕ) : reaches (A n) ↔ reaches n := by
  by_cases he : n % 2 = 0
  · have h : A n = S n := by simp [A, OMA.S_oeis_a256598.collatzStep, he]
    rw [h]
    exact ⟨beforeStep, afterStep⟩
  · have h : A n = S (S n) := by
      have hs : S n = 3*n+1 := by simp [OMA.S_oeis_a256598.collatzStep, he]
      unfold A
      rw [if_neg he, hs]
      have hpar : (3*n+1)%2 = 0 := by omega
      simp [OMA.S_oeis_a256598.collatzStep, hpar]
    rw [h]
    exact ⟨fun ha => beforeStep (beforeStep ha), fun hn => afterStep (afterStep hn)⟩

private theorem acceleratedIter (k n : ℕ) : reaches (AI k n) ↔ reaches n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (accelerated (AI k n)).trans ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checkedSmall (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 64) : reaches n := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨23, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨111, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨106, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨21, by decide⟩
  · exact ⟨21, by decide⟩
  · exact ⟨21, by decide⟩
  · exact ⟨34, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨109, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨104, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨112, by decide⟩
  · exact ⟨112, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨32, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨32, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨107, by decide⟩
  · exact ⟨107, by decide⟩
  · exact ⟨6, by decide⟩

/-- Two explicit reverse paths with smaller positive starting values. -/
theorem reverse9 (n : ℕ) (hn : 64 < n)
    (hr : n % 3 = 2 ∨ n % 9 = 4)
    (ih : ∀ m : ℕ, m < n → 1 ≤ m → reaches m) : reaches n := by
  rcases hr with h | h
  · let m := (2*n-1)/3
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    have hodd : m % 2 ≠ 0 := by dsimp [m]; omega
    have step : A m = n := by unfold A; rw [if_neg hodd]; dsimp [m]; omega
    have out := (accelerated m).mpr (ih m hmn hm)
    rwa [step] at out
  · let m := (8*n-5)/9
    let b := (4*n-1)/3
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    have hodd : m % 2 ≠ 0 := by dsimp [m]; omega
    have hbodd : b % 2 ≠ 0 := by dsimp [b]; omega
    have step₁ : A m = b := by unfold A; rw [if_neg hodd]; dsimp [m,b]; omega
    have step₂ : A b = 2*n := by unfold A; rw [if_neg hbodd]; dsimp [b]; omega
    have step₃ : A (2*n) = n := by unfold A; split <;> omega
    have hb : reaches b := by simpa only [step₁] using (accelerated m).mpr (ih m hmn hm)
    have hb2 : reaches (2*n) := by simpa only [step₂] using (accelerated b).mpr hb
    simpa only [step₃] using (accelerated (2*n)).mpr hb2

private theorem descend0 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+0) = m ∧ 1 ≤ m ∧ m < 64*t+0 := by
  have e1 : A (64 * t + 0) = 32 * t + 0 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 0, by simp only [AI, e1], by omega, by omega⟩

private theorem descend1 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+1) = m ∧ 1 ≤ m ∧ m < 64*t+1 := by
  have e1 : A (64 * t + 1) = 96 * t + 2 := by unfold A; split <;> omega
  have e2 : A (96 * t + 2) = 48 * t + 1 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 1, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend2 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+2) = m ∧ 1 ≤ m ∧ m < 64*t+2 := by
  have e1 : A (64 * t + 2) = 32 * t + 1 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 1, by simp only [AI, e1], by omega, by omega⟩

private theorem descend3 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+3) = m ∧ 1 ≤ m ∧ m < 64*t+3 := by
  have e1 : A (64 * t + 3) = 96 * t + 5 := by unfold A; split <;> omega
  have e2 : A (96 * t + 5) = 144 * t + 8 := by unfold A; split <;> omega
  have e3 : A (144 * t + 8) = 72 * t + 4 := by unfold A; split <;> omega
  have e4 : A (72 * t + 4) = 36 * t + 2 := by unfold A; split <;> omega
  exact ⟨4, 36 * t + 2, by simp only [AI, e1, e2, e3, e4], by omega, by omega⟩

private theorem descend4 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+4) = m ∧ 1 ≤ m ∧ m < 64*t+4 := by
  have e1 : A (64 * t + 4) = 32 * t + 2 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 2, by simp only [AI, e1], by omega, by omega⟩

private theorem descend5 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+5) = m ∧ 1 ≤ m ∧ m < 64*t+5 := by
  have e1 : A (64 * t + 5) = 96 * t + 8 := by unfold A; split <;> omega
  have e2 : A (96 * t + 8) = 48 * t + 4 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 4, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend6 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+6) = m ∧ 1 ≤ m ∧ m < 64*t+6 := by
  have e1 : A (64 * t + 6) = 32 * t + 3 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 3, by simp only [AI, e1], by omega, by omega⟩

private theorem descend8 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+8) = m ∧ 1 ≤ m ∧ m < 64*t+8 := by
  have e1 : A (64 * t + 8) = 32 * t + 4 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 4, by simp only [AI, e1], by omega, by omega⟩

private theorem descend9 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+9) = m ∧ 1 ≤ m ∧ m < 64*t+9 := by
  have e1 : A (64 * t + 9) = 96 * t + 14 := by unfold A; split <;> omega
  have e2 : A (96 * t + 14) = 48 * t + 7 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 7, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend10 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+10) = m ∧ 1 ≤ m ∧ m < 64*t+10 := by
  have e1 : A (64 * t + 10) = 32 * t + 5 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 5, by simp only [AI, e1], by omega, by omega⟩

private theorem descend11 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+11) = m ∧ 1 ≤ m ∧ m < 64*t+11 := by
  have e1 : A (64 * t + 11) = 96 * t + 17 := by unfold A; split <;> omega
  have e2 : A (96 * t + 17) = 144 * t + 26 := by unfold A; split <;> omega
  have e3 : A (144 * t + 26) = 72 * t + 13 := by unfold A; split <;> omega
  have e4 : A (72 * t + 13) = 108 * t + 20 := by unfold A; split <;> omega
  have e5 : A (108 * t + 20) = 54 * t + 10 := by unfold A; split <;> omega
  exact ⟨5, 54 * t + 10, by simp only [AI, e1, e2, e3, e4, e5], by omega, by omega⟩

private theorem descend12 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+12) = m ∧ 1 ≤ m ∧ m < 64*t+12 := by
  have e1 : A (64 * t + 12) = 32 * t + 6 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 6, by simp only [AI, e1], by omega, by omega⟩

private theorem descend13 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+13) = m ∧ 1 ≤ m ∧ m < 64*t+13 := by
  have e1 : A (64 * t + 13) = 96 * t + 20 := by unfold A; split <;> omega
  have e2 : A (96 * t + 20) = 48 * t + 10 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 10, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend14 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+14) = m ∧ 1 ≤ m ∧ m < 64*t+14 := by
  have e1 : A (64 * t + 14) = 32 * t + 7 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 7, by simp only [AI, e1], by omega, by omega⟩

private theorem descend16 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+16) = m ∧ 1 ≤ m ∧ m < 64*t+16 := by
  have e1 : A (64 * t + 16) = 32 * t + 8 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 8, by simp only [AI, e1], by omega, by omega⟩

private theorem descend17 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+17) = m ∧ 1 ≤ m ∧ m < 64*t+17 := by
  have e1 : A (64 * t + 17) = 96 * t + 26 := by unfold A; split <;> omega
  have e2 : A (96 * t + 26) = 48 * t + 13 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 13, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend18 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+18) = m ∧ 1 ≤ m ∧ m < 64*t+18 := by
  have e1 : A (64 * t + 18) = 32 * t + 9 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 9, by simp only [AI, e1], by omega, by omega⟩

private theorem descend19 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+19) = m ∧ 1 ≤ m ∧ m < 64*t+19 := by
  have e1 : A (64 * t + 19) = 96 * t + 29 := by unfold A; split <;> omega
  have e2 : A (96 * t + 29) = 144 * t + 44 := by unfold A; split <;> omega
  have e3 : A (144 * t + 44) = 72 * t + 22 := by unfold A; split <;> omega
  have e4 : A (72 * t + 22) = 36 * t + 11 := by unfold A; split <;> omega
  exact ⟨4, 36 * t + 11, by simp only [AI, e1, e2, e3, e4], by omega, by omega⟩

private theorem descend20 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+20) = m ∧ 1 ≤ m ∧ m < 64*t+20 := by
  have e1 : A (64 * t + 20) = 32 * t + 10 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 10, by simp only [AI, e1], by omega, by omega⟩

private theorem descend21 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+21) = m ∧ 1 ≤ m ∧ m < 64*t+21 := by
  have e1 : A (64 * t + 21) = 96 * t + 32 := by unfold A; split <;> omega
  have e2 : A (96 * t + 32) = 48 * t + 16 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 16, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend22 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+22) = m ∧ 1 ≤ m ∧ m < 64*t+22 := by
  have e1 : A (64 * t + 22) = 32 * t + 11 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 11, by simp only [AI, e1], by omega, by omega⟩

private theorem descend23 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+23) = m ∧ 1 ≤ m ∧ m < 64*t+23 := by
  have e1 : A (64 * t + 23) = 96 * t + 35 := by unfold A; split <;> omega
  have e2 : A (96 * t + 35) = 144 * t + 53 := by unfold A; split <;> omega
  have e3 : A (144 * t + 53) = 216 * t + 80 := by unfold A; split <;> omega
  have e4 : A (216 * t + 80) = 108 * t + 40 := by unfold A; split <;> omega
  have e5 : A (108 * t + 40) = 54 * t + 20 := by unfold A; split <;> omega
  exact ⟨5, 54 * t + 20, by simp only [AI, e1, e2, e3, e4, e5], by omega, by omega⟩

private theorem descend24 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+24) = m ∧ 1 ≤ m ∧ m < 64*t+24 := by
  have e1 : A (64 * t + 24) = 32 * t + 12 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 12, by simp only [AI, e1], by omega, by omega⟩

private theorem descend25 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+25) = m ∧ 1 ≤ m ∧ m < 64*t+25 := by
  have e1 : A (64 * t + 25) = 96 * t + 38 := by unfold A; split <;> omega
  have e2 : A (96 * t + 38) = 48 * t + 19 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 19, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend26 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+26) = m ∧ 1 ≤ m ∧ m < 64*t+26 := by
  have e1 : A (64 * t + 26) = 32 * t + 13 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 13, by simp only [AI, e1], by omega, by omega⟩

private theorem descend28 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+28) = m ∧ 1 ≤ m ∧ m < 64*t+28 := by
  have e1 : A (64 * t + 28) = 32 * t + 14 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 14, by simp only [AI, e1], by omega, by omega⟩

private theorem descend29 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+29) = m ∧ 1 ≤ m ∧ m < 64*t+29 := by
  have e1 : A (64 * t + 29) = 96 * t + 44 := by unfold A; split <;> omega
  have e2 : A (96 * t + 44) = 48 * t + 22 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 22, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend30 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+30) = m ∧ 1 ≤ m ∧ m < 64*t+30 := by
  have e1 : A (64 * t + 30) = 32 * t + 15 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 15, by simp only [AI, e1], by omega, by omega⟩

private theorem descend32 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+32) = m ∧ 1 ≤ m ∧ m < 64*t+32 := by
  have e1 : A (64 * t + 32) = 32 * t + 16 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 16, by simp only [AI, e1], by omega, by omega⟩

private theorem descend33 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+33) = m ∧ 1 ≤ m ∧ m < 64*t+33 := by
  have e1 : A (64 * t + 33) = 96 * t + 50 := by unfold A; split <;> omega
  have e2 : A (96 * t + 50) = 48 * t + 25 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 25, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend34 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+34) = m ∧ 1 ≤ m ∧ m < 64*t+34 := by
  have e1 : A (64 * t + 34) = 32 * t + 17 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 17, by simp only [AI, e1], by omega, by omega⟩

private theorem descend35 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+35) = m ∧ 1 ≤ m ∧ m < 64*t+35 := by
  have e1 : A (64 * t + 35) = 96 * t + 53 := by unfold A; split <;> omega
  have e2 : A (96 * t + 53) = 144 * t + 80 := by unfold A; split <;> omega
  have e3 : A (144 * t + 80) = 72 * t + 40 := by unfold A; split <;> omega
  have e4 : A (72 * t + 40) = 36 * t + 20 := by unfold A; split <;> omega
  exact ⟨4, 36 * t + 20, by simp only [AI, e1, e2, e3, e4], by omega, by omega⟩

private theorem descend36 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+36) = m ∧ 1 ≤ m ∧ m < 64*t+36 := by
  have e1 : A (64 * t + 36) = 32 * t + 18 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 18, by simp only [AI, e1], by omega, by omega⟩

private theorem descend37 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+37) = m ∧ 1 ≤ m ∧ m < 64*t+37 := by
  have e1 : A (64 * t + 37) = 96 * t + 56 := by unfold A; split <;> omega
  have e2 : A (96 * t + 56) = 48 * t + 28 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 28, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend38 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+38) = m ∧ 1 ≤ m ∧ m < 64*t+38 := by
  have e1 : A (64 * t + 38) = 32 * t + 19 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 19, by simp only [AI, e1], by omega, by omega⟩

private theorem descend40 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+40) = m ∧ 1 ≤ m ∧ m < 64*t+40 := by
  have e1 : A (64 * t + 40) = 32 * t + 20 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 20, by simp only [AI, e1], by omega, by omega⟩

private theorem descend41 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+41) = m ∧ 1 ≤ m ∧ m < 64*t+41 := by
  have e1 : A (64 * t + 41) = 96 * t + 62 := by unfold A; split <;> omega
  have e2 : A (96 * t + 62) = 48 * t + 31 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 31, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend42 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+42) = m ∧ 1 ≤ m ∧ m < 64*t+42 := by
  have e1 : A (64 * t + 42) = 32 * t + 21 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 21, by simp only [AI, e1], by omega, by omega⟩

private theorem descend43 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+43) = m ∧ 1 ≤ m ∧ m < 64*t+43 := by
  have e1 : A (64 * t + 43) = 96 * t + 65 := by unfold A; split <;> omega
  have e2 : A (96 * t + 65) = 144 * t + 98 := by unfold A; split <;> omega
  have e3 : A (144 * t + 98) = 72 * t + 49 := by unfold A; split <;> omega
  have e4 : A (72 * t + 49) = 108 * t + 74 := by unfold A; split <;> omega
  have e5 : A (108 * t + 74) = 54 * t + 37 := by unfold A; split <;> omega
  exact ⟨5, 54 * t + 37, by simp only [AI, e1, e2, e3, e4, e5], by omega, by omega⟩

private theorem descend44 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+44) = m ∧ 1 ≤ m ∧ m < 64*t+44 := by
  have e1 : A (64 * t + 44) = 32 * t + 22 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 22, by simp only [AI, e1], by omega, by omega⟩

private theorem descend45 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+45) = m ∧ 1 ≤ m ∧ m < 64*t+45 := by
  have e1 : A (64 * t + 45) = 96 * t + 68 := by unfold A; split <;> omega
  have e2 : A (96 * t + 68) = 48 * t + 34 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 34, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend46 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+46) = m ∧ 1 ≤ m ∧ m < 64*t+46 := by
  have e1 : A (64 * t + 46) = 32 * t + 23 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 23, by simp only [AI, e1], by omega, by omega⟩

private theorem descend48 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+48) = m ∧ 1 ≤ m ∧ m < 64*t+48 := by
  have e1 : A (64 * t + 48) = 32 * t + 24 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 24, by simp only [AI, e1], by omega, by omega⟩

private theorem descend49 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+49) = m ∧ 1 ≤ m ∧ m < 64*t+49 := by
  have e1 : A (64 * t + 49) = 96 * t + 74 := by unfold A; split <;> omega
  have e2 : A (96 * t + 74) = 48 * t + 37 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 37, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend50 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+50) = m ∧ 1 ≤ m ∧ m < 64*t+50 := by
  have e1 : A (64 * t + 50) = 32 * t + 25 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 25, by simp only [AI, e1], by omega, by omega⟩

private theorem descend51 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+51) = m ∧ 1 ≤ m ∧ m < 64*t+51 := by
  have e1 : A (64 * t + 51) = 96 * t + 77 := by unfold A; split <;> omega
  have e2 : A (96 * t + 77) = 144 * t + 116 := by unfold A; split <;> omega
  have e3 : A (144 * t + 116) = 72 * t + 58 := by unfold A; split <;> omega
  have e4 : A (72 * t + 58) = 36 * t + 29 := by unfold A; split <;> omega
  exact ⟨4, 36 * t + 29, by simp only [AI, e1, e2, e3, e4], by omega, by omega⟩

private theorem descend52 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+52) = m ∧ 1 ≤ m ∧ m < 64*t+52 := by
  have e1 : A (64 * t + 52) = 32 * t + 26 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 26, by simp only [AI, e1], by omega, by omega⟩

private theorem descend53 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+53) = m ∧ 1 ≤ m ∧ m < 64*t+53 := by
  have e1 : A (64 * t + 53) = 96 * t + 80 := by unfold A; split <;> omega
  have e2 : A (96 * t + 80) = 48 * t + 40 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 40, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend54 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+54) = m ∧ 1 ≤ m ∧ m < 64*t+54 := by
  have e1 : A (64 * t + 54) = 32 * t + 27 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 27, by simp only [AI, e1], by omega, by omega⟩

private theorem descend55 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+55) = m ∧ 1 ≤ m ∧ m < 64*t+55 := by
  have e1 : A (64 * t + 55) = 96 * t + 83 := by unfold A; split <;> omega
  have e2 : A (96 * t + 83) = 144 * t + 125 := by unfold A; split <;> omega
  have e3 : A (144 * t + 125) = 216 * t + 188 := by unfold A; split <;> omega
  have e4 : A (216 * t + 188) = 108 * t + 94 := by unfold A; split <;> omega
  have e5 : A (108 * t + 94) = 54 * t + 47 := by unfold A; split <;> omega
  exact ⟨5, 54 * t + 47, by simp only [AI, e1, e2, e3, e4, e5], by omega, by omega⟩

private theorem descend56 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+56) = m ∧ 1 ≤ m ∧ m < 64*t+56 := by
  have e1 : A (64 * t + 56) = 32 * t + 28 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 28, by simp only [AI, e1], by omega, by omega⟩

private theorem descend57 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+57) = m ∧ 1 ≤ m ∧ m < 64*t+57 := by
  have e1 : A (64 * t + 57) = 96 * t + 86 := by unfold A; split <;> omega
  have e2 : A (96 * t + 86) = 48 * t + 43 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 43, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend58 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+58) = m ∧ 1 ≤ m ∧ m < 64*t+58 := by
  have e1 : A (64 * t + 58) = 32 * t + 29 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 29, by simp only [AI, e1], by omega, by omega⟩

private theorem descend60 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+60) = m ∧ 1 ≤ m ∧ m < 64*t+60 := by
  have e1 : A (64 * t + 60) = 32 * t + 30 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 30, by simp only [AI, e1], by omega, by omega⟩

private theorem descend61 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+61) = m ∧ 1 ≤ m ∧ m < 64*t+61 := by
  have e1 : A (64 * t + 61) = 96 * t + 92 := by unfold A; split <;> omega
  have e2 : A (96 * t + 92) = 48 * t + 46 := by unfold A; split <;> omega
  exact ⟨2, 48 * t + 46, by simp only [AI, e1, e2], by omega, by omega⟩

private theorem descend62 (t : ℕ) (ht : 1 ≤ t) :
    ∃ k m : ℕ, AI k (64*t+62) = m ∧ 1 ≤ m ∧ m < 64*t+62 := by
  have e1 : A (64 * t + 62) = 32 * t + 31 := by unfold A; split <;> omega
  exact ⟨1, 32 * t + 31, by simp only [AI, e1], by omega, by omega⟩


private theorem descendOutside (n : ℕ) (hn : 64 < n)
    (h : n % 64 ∉ ([7, 15, 27, 31, 39, 47, 59, 63] : List ℕ)) :
    ∃ k m : ℕ, AI k n = m ∧ 1 ≤ m ∧ m < n := by
  let t := n / 64
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hr : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have hs : n = 64*t + n % 64 := by dsimp [t]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have branches : n % 64 = 0 ∨ n % 64 = 1 ∨ n % 64 = 2 ∨ n % 64 = 3 ∨ n % 64 = 4 ∨ n % 64 = 5 ∨ n % 64 = 6 ∨ n % 64 = 8 ∨ n % 64 = 9 ∨ n % 64 = 10 ∨ n % 64 = 11 ∨ n % 64 = 12 ∨ n % 64 = 13 ∨ n % 64 = 14 ∨ n % 64 = 16 ∨ n % 64 = 17 ∨ n % 64 = 18 ∨ n % 64 = 19 ∨ n % 64 = 20 ∨ n % 64 = 21 ∨ n % 64 = 22 ∨ n % 64 = 23 ∨ n % 64 = 24 ∨ n % 64 = 25 ∨ n % 64 = 26 ∨ n % 64 = 28 ∨ n % 64 = 29 ∨ n % 64 = 30 ∨ n % 64 = 32 ∨ n % 64 = 33 ∨ n % 64 = 34 ∨ n % 64 = 35 ∨ n % 64 = 36 ∨ n % 64 = 37 ∨ n % 64 = 38 ∨ n % 64 = 40 ∨ n % 64 = 41 ∨ n % 64 = 42 ∨ n % 64 = 43 ∨ n % 64 = 44 ∨ n % 64 = 45 ∨ n % 64 = 46 ∨ n % 64 = 48 ∨ n % 64 = 49 ∨ n % 64 = 50 ∨ n % 64 = 51 ∨ n % 64 = 52 ∨ n % 64 = 53 ∨ n % 64 = 54 ∨ n % 64 = 55 ∨ n % 64 = 56 ∨ n % 64 = 57 ∨ n % 64 = 58 ∨ n % 64 = 60 ∨ n % 64 = 61 ∨ n % 64 = 62 := by omega
  rcases branches with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr8 | hr9 | hr10 | hr11 | hr12 | hr13 | hr14 | hr16 | hr17 | hr18 | hr19 | hr20 | hr21 | hr22 | hr23 | hr24 | hr25 | hr26 | hr28 | hr29 | hr30 | hr32 | hr33 | hr34 | hr35 | hr36 | hr37 | hr38 | hr40 | hr41 | hr42 | hr43 | hr44 | hr45 | hr46 | hr48 | hr49 | hr50 | hr51 | hr52 | hr53 | hr54 | hr55 | hr56 | hr57 | hr58 | hr60 | hr61 | hr62
  · have e : n = 64*t+0 := by omega
    rw [e]
    exact descend0 t ht
  · have e : n = 64*t+1 := by omega
    rw [e]
    exact descend1 t ht
  · have e : n = 64*t+2 := by omega
    rw [e]
    exact descend2 t ht
  · have e : n = 64*t+3 := by omega
    rw [e]
    exact descend3 t ht
  · have e : n = 64*t+4 := by omega
    rw [e]
    exact descend4 t ht
  · have e : n = 64*t+5 := by omega
    rw [e]
    exact descend5 t ht
  · have e : n = 64*t+6 := by omega
    rw [e]
    exact descend6 t ht
  · have e : n = 64*t+8 := by omega
    rw [e]
    exact descend8 t ht
  · have e : n = 64*t+9 := by omega
    rw [e]
    exact descend9 t ht
  · have e : n = 64*t+10 := by omega
    rw [e]
    exact descend10 t ht
  · have e : n = 64*t+11 := by omega
    rw [e]
    exact descend11 t ht
  · have e : n = 64*t+12 := by omega
    rw [e]
    exact descend12 t ht
  · have e : n = 64*t+13 := by omega
    rw [e]
    exact descend13 t ht
  · have e : n = 64*t+14 := by omega
    rw [e]
    exact descend14 t ht
  · have e : n = 64*t+16 := by omega
    rw [e]
    exact descend16 t ht
  · have e : n = 64*t+17 := by omega
    rw [e]
    exact descend17 t ht
  · have e : n = 64*t+18 := by omega
    rw [e]
    exact descend18 t ht
  · have e : n = 64*t+19 := by omega
    rw [e]
    exact descend19 t ht
  · have e : n = 64*t+20 := by omega
    rw [e]
    exact descend20 t ht
  · have e : n = 64*t+21 := by omega
    rw [e]
    exact descend21 t ht
  · have e : n = 64*t+22 := by omega
    rw [e]
    exact descend22 t ht
  · have e : n = 64*t+23 := by omega
    rw [e]
    exact descend23 t ht
  · have e : n = 64*t+24 := by omega
    rw [e]
    exact descend24 t ht
  · have e : n = 64*t+25 := by omega
    rw [e]
    exact descend25 t ht
  · have e : n = 64*t+26 := by omega
    rw [e]
    exact descend26 t ht
  · have e : n = 64*t+28 := by omega
    rw [e]
    exact descend28 t ht
  · have e : n = 64*t+29 := by omega
    rw [e]
    exact descend29 t ht
  · have e : n = 64*t+30 := by omega
    rw [e]
    exact descend30 t ht
  · have e : n = 64*t+32 := by omega
    rw [e]
    exact descend32 t ht
  · have e : n = 64*t+33 := by omega
    rw [e]
    exact descend33 t ht
  · have e : n = 64*t+34 := by omega
    rw [e]
    exact descend34 t ht
  · have e : n = 64*t+35 := by omega
    rw [e]
    exact descend35 t ht
  · have e : n = 64*t+36 := by omega
    rw [e]
    exact descend36 t ht
  · have e : n = 64*t+37 := by omega
    rw [e]
    exact descend37 t ht
  · have e : n = 64*t+38 := by omega
    rw [e]
    exact descend38 t ht
  · have e : n = 64*t+40 := by omega
    rw [e]
    exact descend40 t ht
  · have e : n = 64*t+41 := by omega
    rw [e]
    exact descend41 t ht
  · have e : n = 64*t+42 := by omega
    rw [e]
    exact descend42 t ht
  · have e : n = 64*t+43 := by omega
    rw [e]
    exact descend43 t ht
  · have e : n = 64*t+44 := by omega
    rw [e]
    exact descend44 t ht
  · have e : n = 64*t+45 := by omega
    rw [e]
    exact descend45 t ht
  · have e : n = 64*t+46 := by omega
    rw [e]
    exact descend46 t ht
  · have e : n = 64*t+48 := by omega
    rw [e]
    exact descend48 t ht
  · have e : n = 64*t+49 := by omega
    rw [e]
    exact descend49 t ht
  · have e : n = 64*t+50 := by omega
    rw [e]
    exact descend50 t ht
  · have e : n = 64*t+51 := by omega
    rw [e]
    exact descend51 t ht
  · have e : n = 64*t+52 := by omega
    rw [e]
    exact descend52 t ht
  · have e : n = 64*t+53 := by omega
    rw [e]
    exact descend53 t ht
  · have e : n = 64*t+54 := by omega
    rw [e]
    exact descend54 t ht
  · have e : n = 64*t+55 := by omega
    rw [e]
    exact descend55 t ht
  · have e : n = 64*t+56 := by omega
    rw [e]
    exact descend56 t ht
  · have e : n = 64*t+57 := by omega
    rw [e]
    exact descend57 t ht
  · have e : n = 64*t+58 := by omega
    rw [e]
    exact descend58 t ht
  · have e : n = 64*t+60 := by omega
    rw [e]
    exact descend60 t ht
  · have e : n = 64*t+61 := by omega
    rw [e]
    exact descend61 t ht
  · have e : n = 64*t+62 := by omega
    rw [e]
    exact descend62 t ht

/-- The unresolved inputs divisible by three among the surviving classes modulo 64. -/
def H1 : Prop := ∀ n : ℕ, 64 < n → n % 3 = 0 →
  n % 64 ∈ ([7, 15, 27, 31, 39, 47, 59, 63] : List ℕ) → ∃ k : ℕ, I k n = 1

/-- The unresolved inputs in the other two surviving classes modulo nine. -/
def H2 : Prop := ∀ n : ℕ, 64 < n → (n % 9 = 1 ∨ n % 9 = 7) →
  n % 64 ∈ ([7, 15, 27, 31, 39, 47, 59, 63] : List ℕ) → ∃ k : ℕ, I k n = 1

/-- Forward and reverse checks constrain any least counterexample to these two hypotheses. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256598.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases le_or_gt n 64 with hs | hl
    · exact checkedSmall n hn hs
    by_cases hrev : n % 3 = 2 ∨ n % 9 = 4
    · exact reverse9 n hl hrev ih
    by_cases hfwd : n % 64 ∈ ([7, 15, 27, 31, 39, 47, 59, 63] : List ℕ)
    · by_cases h3 : n % 3 = 0
      · exact h₁ n hl h3 hfwd
      · exact h₂ n hl (by omega) hfwd
    · obtain ⟨k, m, hkm, hm, hmn⟩ := descendOutside n hl hfwd
      apply (acceleratedIter k n).mp
      rw [hkm]
      exact ih m hmn hm

end OMA.R_oeis_a256598_R1
