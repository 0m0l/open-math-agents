import OMAStatements.S_mo_460862
import Mathlib

/-!
# Reduction R1 for `mo-460862`

Sparse unimodular integer matrices as short products of bounded transvections.

We split `OMA.S_mo_460862.main` by matrix size:

* `H1`: the bounded case `1 ≤ n ≤ 1` (only size-one matrices).
* `H2`: the remaining general case `2 ≤ n`.

The size-one case is elementary: a `1 × 1` integer matrix has determinant equal to its only
entry, so `M.det = 1` forces `M` to be the identity, which is the empty product of
transvections. The whole difficulty of the problem lives in `H2`.
-/

namespace OMA.R_mo_460862_R1

open OMA.S_mo_460862

/-- Bounded case `1 ≤ n ≤ 1`: size-one matrices. -/
def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ), 1 ≤ n → n ≤ 1 →
      ∀ (M : Matrix (Fin n) (Fin n) ℤ), M.det = 1 →
        ((Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 ≠ 0).card : ℝ) ≤ A * n →
        (∀ i j, (|M i j| : ℝ) < B) →
        ∃ l : List (Fin n × Fin n × ℤ), (l.length : ℝ) ≤ C * n ∧
          (∀ t ∈ l, t.1 ≠ t.2.1 ∧ (|t.2.2| : ℝ) < D) ∧
          M = (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod

/-- Remaining general case `2 ≤ n`. -/
def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Matrix (Fin n) (Fin n) ℤ), M.det = 1 →
        ((Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 ≠ 0).card : ℝ) ≤ A * n →
        (∀ i j, (|M i j| : ℝ) < B) →
        ∃ l : List (Fin n × Fin n × ℤ), (l.length : ℝ) ≤ C * n ∧
          (∀ t ∈ l, t.1 ≠ t.2.1 ∧ (|t.2.2| : ℝ) < D) ∧
          M = (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod

theorem main : H1 → H2 → type_of% @OMA.S_mo_460862.main := by
  intro h1 h2 A B hA hB
  obtain ⟨C1, D1, hC1, hD1, hb1⟩ := h1 A B hA hB
  obtain ⟨C2, D2, hC2, hD2, hb2⟩ := h2 A B hA hB
  refine ⟨max C1 C2, max D1 D2, lt_of_lt_of_le hC1 (le_max_left _ _),
    lt_of_lt_of_le hD1 (le_max_left _ _), ?_⟩
  intro n M hn1 hdet hcount hentry
  by_cases hle : n ≤ 1
  · obtain ⟨l, hlen, hprop, hM⟩ := hb1 n hn1 hle M hdet hcount hentry
    exact ⟨l, le_trans hlen (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun t ht => ⟨(hprop t ht).1, lt_of_lt_of_le (hprop t ht).2 (le_max_left _ _)⟩, hM⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨l, hlen, hprop, hM⟩ := hb2 n hn2 M hdet hcount hentry
    exact ⟨l, le_trans hlen (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      fun t ht => ⟨(hprop t ht).1, lt_of_lt_of_le (hprop t ht).2 (le_max_right _ _)⟩, hM⟩

lemma h1_proof : H1 := by
  intro A B hA hB
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro n hn1 hnle M hdet hcount hentry
  have hn : n = 1 := by omega
  subst n
  refine ⟨[], ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [List.map_nil, List.prod_nil]
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.det_fin_one] at hdet
    simpa using hdet

end OMA.R_mo_460862_R1
