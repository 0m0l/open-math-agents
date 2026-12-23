-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1

/-! Transfer the missed-ray harmonic estimate from the residues coprime to six. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1

open CollatzConjecture
open scoped Classical

private lemma harmonic_nonneg (n : ℕ) : 0 ≤ (1 : ℚ) / n :=
  div_nonneg zero_le_one (Nat.cast_nonneg n)

private lemma harmonic_compare {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y)
    (hY : Y ≤ 2 * X + 1) :
    ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n ≤
      3 * ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
  have hone : 1 ≤ ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
    calc
      1 = ∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / n := by norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by simpa using (show 1 ∈ Finset.Ico 1 X from Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        (fun n _ _ => harmonic_nonneg n)
  have htail : ∑ n ∈ Finset.Ico X Y, (1 : ℚ) / n ≤ 2 := by
    have hp : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
    calc
      _ ≤ ∑ _n ∈ Finset.Ico X Y, (1 : ℚ) / X := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_left zero_le_one hp
          (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1)
      _ = ((Y - X : ℕ) : ℚ) * (1 / X) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ 2 := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
        have h : ((Y - X : ℕ) : ℚ) ≤ ((X + X : ℕ) : ℚ) := by
          exact_mod_cast (show Y - X ≤ X + X by omega)
        push_cast at h
        linarith
  have hsplit := Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℚ) / n)
    (show 1 ≤ X by omega) hXY
  linarith

private lemma missed_of_step {a n r : ℕ} (hstep : collatzStep n = r)
    (hmiss : ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a) :
    ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a := by
  rintro ⟨t, k, ht⟩
  apply hmiss
  exact ⟨t + 1, k, by rwa [Function.iterate_succ_apply, hstep]⟩

def H1 : Prop :=
  ∀ (S : ℕ → Prop) (X : ℕ), 1 ≤ X →
    (∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) →
    (∀ u : ℕ, 3 ≤ u → Odd u → S u → S (3 * u + 1)) →
    ∑ n ∈ (Finset.Ico 1 X).filter (fun n => S n), (1 : ℚ) / n ≤
      (10 : ℚ) * ∑ r ∈ (Finset.Ico 1 (2 * X)).filter
        (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r), (1 : ℚ) / r

def H2 : Prop :=
  ∀ m N : ℕ, 2 ≤ m → 2 ≤ N → ∃ Y a : ℕ, N ≤ Y ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ r ∈ (Finset.Ico 1 Y).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a),
      (1 : ℚ) / r < ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1.H2 := by
  intro h1 h2 m N hm hN
  obtain ⟨Y, a, hY, ha, hbound⟩ := h2 (m + 5) (2 * N) (by omega) (by omega)
  let X := Y / 2
  have hNX : N ≤ X := by dsimp [X]; omega
  have h2X : 2 * X ≤ Y := by dsimp [X]; omega
  have hY' : Y ≤ 2 * X + 1 := by dsimp [X]; omega
  refine ⟨X, a, hNX, ha, ?_⟩
  let Q : ℕ → Prop := fun n => ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a
  have hfiber := h1 Q X (by omega)
    (fun n _ hn => missed_of_step (by
      rw [OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_even ⟨n, by omega⟩]
      omega) hn)
    (fun _ _ hodd hu => missed_of_step
      (OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_odd hodd) hu)
  have hmiss :
      ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ Q n), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => Q n), (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => harmonic_nonneg n)
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
  let fiber := fun Z : ℕ => ∑ r ∈ (Finset.Ico 1 Z).filter
    (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ Q r), (1 : ℚ) / r
  have hfiber' : (∑ n ∈ (Finset.Ico 1 X).filter (fun n => Q n), (1 : ℚ) / n) ≤
      10 * fiber (2 * X) := by
    dsimp only [fiber]
    convert hfiber using 4
  have hbound' : ((2 ^ (m + 5) : ℕ) : ℚ) * fiber Y <
      ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n := by
    dsimp only [fiber, Q]
    convert hbound using 4
  have hfiber_le : fiber (2 * X) ≤ fiber Y := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => harmonic_nonneg n)
    intro r hr
    obtain ⟨hr, hQr⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hr).1, lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 h2X⟩, hQr⟩
  have hfiber_pos : 0 ≤ fiber Y := Finset.sum_nonneg (fun r _ => harmonic_nonneg r)
  have hpow : ((2 ^ (m + 5) : ℕ) : ℚ) = 32 * ((2 ^ m : ℕ) : ℚ) := by
    rw [pow_add, Nat.cast_mul]
    norm_num
    ring
  have hcoeff : (0 : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) := Nat.cast_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left
    (hmiss.trans (hfiber'.trans (mul_le_mul_of_nonneg_left hfiber_le (by norm_num)))) hcoeff
  have hnonneg := mul_nonneg hcoeff hfiber_pos
  have hcompare := harmonic_compare (show 2 ≤ X by omega) (show X ≤ Y by omega) hY'
  rw [hpow] at hbound'
  have hfinal : ((2 ^ m : ℕ) : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ Q n), (1 : ℚ) / n <
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
    linarith only [hscaled, hnonneg, hbound', hcompare]
  dsimp only [Q] at hfinal
  convert hfinal using 4

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1
