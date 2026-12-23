import OMAReductions.R_mse_4571438_R1_H2_R1
import Mathlib

-- Step mse-4571438.R1.H2.R1.H1: hypothesis H1 of reduction mse-4571438.R1.H2.R1
-- Credit: @bigfish170
-- H1 := ∀ q : ℕ, 30000 < q → q ≤ 30150 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂

private def witnessFor (q : ℕ) : Option (ℕ × ℕ) :=
  match q with
  | 30011 => some (29, 29927)
  | 30013 => some (11, 29983)
  | 30029 => some (7, 30011)
  | 30047 => some (7, 30029)
  | 30059 => some (5, 30047)
  | 30071 => some (5, 30059)
  | 30089 => some (7, 30071)
  | 30091 => some (37, 29983)
  | 30097 => some (3, 30091)
  | 30103 => some (3, 30097)
  | 30109 => some (3, 30103)
  | 30113 => some (19, 30059)
  | 30119 => some (3, 30113)
  | 30133 => some (11, 30103)
  | 30137 => some (7, 30119)
  | 30139 => some (3, 30133)
  | _ => none

private def c1 : List ℕ :=
  [19, 2, 3, 2, 5, 2, 37, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2]

private def c2 : List ℕ :=
  [59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 0, 2, 151, 2, 3, 2, 41, 2, 5, 2, 3, 2, 0, 2]

private def c3 : List ℕ :=
  [23, 2, 3, 2, 5, 2, 107, 2, 3, 2, 0, 2, 17, 2, 3, 2, 19, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3, 2, 0, 2]

private def c4 : List ℕ :=
  [0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2]

private def c5 : List ℕ :=
  [7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 29, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2]

private def checkEntry (q d : ℕ) : Bool :=
  if d == 0 then (witnessFor q).isSome
  else decide (2 ≤ d) && decide (d < q) && (q % d == 0)

private def checkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | q, d :: ds => checkEntry q d && checkAll (q + 1) ds

private lemma c1_len : c1.length = 30 := rfl
private lemma c2_len : c2.length = 30 := rfl
private lemma c3_len : c3.length = 30 := rfl
private lemma c4_len : c4.length = 30 := rfl
private lemma c5_len : c5.length = 30 := rfl

private lemma c1_ok : checkAll 30001 c1 = true := by decide
private lemma c2_ok : checkAll 30031 c2 = true := by decide
private lemma c3_ok : checkAll 30061 c3 = true := by decide
private lemma c4_ok : checkAll 30091 c4 = true := by decide
private lemma c5_ok : checkAll 30121 c5 = true := by decide

private lemma checkAll_sound (m : ℕ) (ds : List ℕ) (h : checkAll m ds = true)
    (q : ℕ) (hq : q.Prime) (hlo : m ≤ q) (hhi : q < m + ds.length) :
    (witnessFor q).isSome = true := by
  induction ds generalizing m with
  | nil => simp at hhi; omega
  | cons d rest ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · unfold checkEntry at h
      by_cases hd : d = 0
      · simpa [hd] using h.1
      · have hcond : (decide (2 ≤ d) && decide (d < m) && (m % d == 0)) = true := by
          simpa [hd] using h.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hcond.2
        rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih (m + 1) h.2 hlt (by simp only [List.length_cons] at hhi; omega)

private lemma witness_sound (q : ℕ) (h : (witnessFor q).isSome = true) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ q = 3 * (p₁ - 1) + p₂ := by
  unfold witnessFor at h
  split at h
  · exact ⟨29, 29927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 29983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 30011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 30029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 30047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 30071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 29983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 30059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 30119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp at h

theorem OMA.solution : OMA.R_mse_4571438_R1_H2_R1.H1 := by
  intro q h1 h2 hq
  apply witness_sound q
  by_cases h30 : q ≤ 30030
  · exact checkAll_sound 30001 c1 c1_ok q hq (by omega) (by rw [c1_len]; omega)
  · by_cases h60 : q ≤ 30060
    · exact checkAll_sound 30031 c2 c2_ok q hq (by omega) (by rw [c2_len]; omega)
    · by_cases h90 : q ≤ 30090
      · exact checkAll_sound 30061 c3 c3_ok q hq (by omega) (by rw [c3_len]; omega)
      · by_cases h120 : q ≤ 30120
        · exact checkAll_sound 30091 c4 c4_ok q hq (by omega) (by rw [c4_len]; omega)
        · exact checkAll_sound 30121 c5 c5_ok q hq (by omega) (by rw [c5_len]; omega)
