-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R2

/-! Transfer the finite parity count from each residue to its entire congruence class. -/

open Finset

private def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma halve {a b m : ℕ} (h : a ≡ b [MOD 2 * m]) :
    a / 2 ≡ b / 2 [MOD m] := by
  unfold Nat.ModEq at *
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun x : ℕ => x / 2) h

private lemma step_congr {a b m : ℕ} (h : a ≡ b [MOD 2 * m]) :
    step a ≡ step b [MOD m] := by
  have hp : a % 2 = b % 2 := h.of_dvd ⟨m, rfl⟩
  unfold step
  rw [hp]
  split
  · exact halve h
  · exact halve ((h.mul_left 3).add (Nat.ModEq.refl 1))

private lemma parity_congr (i a b : ℕ) (h : a ≡ b [MOD 2 ^ (i + 1)]) :
    step^[i] a % 2 = step^[i] b % 2 := by
  induction i generalizing a b with
  | zero => exact h
  | succ i ih =>
    simp only [Function.iterate_succ_apply]
    apply ih
    apply step_congr
    simpa only [pow_succ'] using h

private def survivors : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

private def countOdd (n k : ℕ) := ((range k).filter fun i => step^[i] n % 2 = 1).card

set_option maxRecDepth 8192 in
private lemma checkElim45 : ∀ r : Fin 256, r.val % 4 = 3 → r.val ∉ survivors →
    ∃ k : Fin 9, 1 ≤ k.val ∧ 27 * countOdd r.val k.val ≤ 17 * k.val := by decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R2.H1 := by
  intro n hr hm
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  have hr4 : r.val % 4 = 3 := by dsimp [r]; omega
  obtain ⟨k, hk, hs⟩ := checkElim45 r hr4 hm
  have h8 : k.val ≤ 8 := by have := k.isLt; omega
  refine ⟨k.val, hk, h8, ?_⟩
  change 27 * countOdd n k.val ≤ 17 * k.val
  suffices he : countOdd n k.val = countOdd r.val k.val by rw [he]; exact hs
  unfold countOdd
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have hi8 : i + 1 ≤ 8 := by have := mem_range.mp hi; omega
  have hd : 2 ^ (i + 1) ∣ (256 : ℕ) := pow_dvd_pow 2 hi8
  rw [parity_congr i n r.val ((Nat.mod_modEq n 256).symm.of_dvd hd)]
