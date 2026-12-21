import OMAStatements.S_mo_423016
import Mathlib

open OMA.S_mo_423016

private def bits : ℕ := 0x39ce49ce724e7392724e49ce724e7392739c9392724e7392739c939ce49c9392739c9392724e7392724e49ce724e7392739c9392724e7392739c939ce49c9392739c939ce49ce724e49c939ce49c9392739c9392724e7392739c939ce49c9392739c939ce49ce724e49c939ce49ce724e7392724e49ce724e49c939ce49c9392739c939ce49ce724e49c939ce49c9392739c9392724e7392739c939ce49c9392739c9392724e7392724e49ce724e7392739c9392724e7392739c939ce49c9392739c939ce49ce724e49c939ce49c9392739c9392724e7392739c939ce49c9392739c939

private def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + pc k (n / 2)

private def value (i : ℕ) : ℕ := pc i bits

private def blockOK (b : ℕ) : Bool :=
  (List.range 32).all fun j =>
    let i := b * 32 + j
    if 3 ≤ i ∧ i ≤ 1820 then
      decide (value i + value (value (i - 1)) + value (value (i - 2)) = i)
    else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem blocksOK (b : Fin 57) : blockOK b = true := by
  fin_cases b <;> decide +kernel

private theorem table_step (i : ℕ) (h3 : 3 ≤ i) (hi : i ≤ 1820) :
    value i + value (value (i - 1)) + value (value (i - 2)) = i := by
  let b : Fin 57 := ⟨i / 32, by omega⟩
  have h := List.all_eq_true.mp (blocksOK b) (i % 32) (List.mem_range.mpr (by omega))
  change (if 3 ≤ b.val * 32 + i % 32 ∧ b.val * 32 + i % 32 ≤ 1820 then
    decide (value (b.val * 32 + i % 32) +
      value (value (b.val * 32 + i % 32 - 1)) +
      value (value (b.val * 32 + i % 32 - 2)) = b.val * 32 + i % 32)
    else true) = true at h
  have he : b.val * 32 + i % 32 = i := by dsimp [b]; omega
  rw [he, if_pos ⟨h3, hi⟩] at h
  exact of_decide_eq_true h

private theorem agrees (d : ℕ → ℕ) (h0 : d 0 = 0) (h1 : d 1 = 1) (h2 : d 2 = 1)
    (hstep : ∀ n : ℕ, 3 ≤ n → d n + d (d (n - 1)) + d (d (n - 2)) = n)
    (i : ℕ) (hi : i ≤ 1820) : value i = d i := by
  have hbound (j : ℕ) : d j ≤ j := by
    by_cases h : 3 ≤ j
    · have h := hstep j h
      omega
    · interval_cases j <;> simp [h0, h1, h2]
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h3 : 3 ≤ i
    · have hc := table_step i h3 hi
      rw [ih (i - 1) (by omega) (by omega), ih (i - 2) (by omega) (by omega),
        ih (d (i - 1)) (by have h := hbound (i - 1); omega)
          (by have h := hbound (i - 1); omega),
        ih (d (i - 2)) (by have h := hbound (i - 2); omega)
          (by have h := hbound (i - 2); omega)] at hc
      have hs := hstep i h3
      omega
    · interval_cases i <;> simp only [h0, h1, h2] <;> decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423016.main) := by
  rintro ⟨d, h0, h1, h2, hstep, h⟩
  have hvalue := agrees d h0 h1 h2 hstep 1820 (by decide)
  have hv : value 1820 = 912 := by decide +kernel
  rw [hv] at hvalue
  have hleft : odious (6 * 910 + 1) ∧ odious (6 * 910 + 2) := by
    unfold odious
    decide +kernel
  have hright := (h 910 (by decide)).mp hleft
  change d 1820 = 910 at hright
  omega
