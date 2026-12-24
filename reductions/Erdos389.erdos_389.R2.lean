import FormalConjectures.ErdosProblems.«389»
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # A bounded-case reduction for Erdős Problem 389

Credit: @bigdegenenergy.
-/
namespace OMA.R_Erdos389_erdos_389_R2

open scoped BigOperators

/-- The bounded part, for starting points from 1 through 11. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
    ∃ k : ℕ, 1 ≤ k ∧ (∏ i ∈ Finset.range k, (n + i)) ∣
      (∏ i ∈ Finset.range k, (n + k + i))

/-- The open remainder: starting points at least 12. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ (∏ i ∈ Finset.range k, (n + i)) ∣
      (∏ i ∈ Finset.range k, (n + k + i))

/-- Multiply complete chunks before handling the final partial chunk. -/
lemma chunk_product (n b q : ℕ) :
    ((List.range q).map (fun j => (n + j * b).ascFactorial b)).prod =
      n.ascFactorial (q * b) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.prod_range_succ, ih, Nat.ascFactorial_mul_ascFactorial, Nat.succ_mul]

lemma block_product (n k : ℕ) :
    ((List.range (k / 4096)).map (fun j => (n + j * 4096).ascFactorial 4096)).prod *
      (n + k / 4096 * 4096).ascFactorial (k % 4096) =
      ∏ i ∈ Finset.range k, (n + i) := by
  rw [chunk_product, Nat.ascFactorial_mul_ascFactorial]
  have hk : k / 4096 * 4096 + k % 4096 = k := by omega
  rw [hk, Nat.ascFactorial_eq_prod_range]

lemma of_mod_zero (n k : ℕ)
    (h : let p := fun a : ℕ =>
      ((List.range (k / 4096)).map (fun j => (a + j * 4096).ascFactorial 4096)).prod *
        (a + k / 4096 * 4096).ascFactorial (k % 4096)
      p (n + k) % p n = 0) :
    (∏ i ∈ Finset.range k, (n + i)) ∣ (∏ i ∈ Finset.range k, (n + k + i)) := by
  simpa only [block_product] using (Nat.dvd_of_mod_eq_zero h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounded : H1 := by
  intro n hn hle
  interval_cases n
  · exact ⟨1, by decide, of_mod_zero 1 1 (by rfl)⟩
  · exact ⟨5, by decide, of_mod_zero 2 5 (by rfl)⟩
  · exact ⟨4, by decide, of_mod_zero 3 4 (by rfl)⟩
  · exact ⟨207, by decide, of_mod_zero 4 207 (by rfl)⟩
  · exact ⟨206, by decide, of_mod_zero 5 206 (by rfl)⟩
  · exact ⟨2475, by decide, of_mod_zero 6 2475 (by rfl)⟩
  · exact ⟨984, by decide, of_mod_zero 7 984 (by rfl)⟩
  · exact ⟨8171, by decide, of_mod_zero 8 8171 (by rfl)⟩
  · exact ⟨8170, by decide, of_mod_zero 9 8170 (by rfl)⟩
  · exact ⟨45144, by decide, of_mod_zero 10 45144 (by rfl)⟩
  · exact ⟨45143, by decide, of_mod_zero 11 45143 (by rfl)⟩

theorem main : H1 → H2 → type_of% @Erdos389.erdos_389 := by
  intro hsmall hlarge n hn
  by_cases h : n ≤ 11
  · exact hsmall n hn h
  · exact hlarge n (by omega)

end OMA.R_Erdos389_erdos_389_R2
