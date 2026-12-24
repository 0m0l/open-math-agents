import OMAReductions.R_Green97_green_97_variants_simkin_R3
import Mathlib

/-! Credit: @bigdegenenergy.
The entropy estimate is needed only for nearly complete boards with a supply of
absorbing queens at every cell. The second step is a finite counting statement:
a completion step replaces one queen by two, and the two inserted cells encode
the reverse step. Neither step requires estimates in the opposite direction.
-/

open Filter Green97
open scoped BigOperators

namespace OMA.R_Green97_green_97_variants_simkin_R3_H2_R1

/-- The partial-placement counting estimate, with a negligible deficit and
at least `9*k` possible absorbers at every cell. -/
def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) → (∀ i, ∑ j, p i j = 1) → (∀ j, ∑ i, p i j = 1) →
    (∀ i j, p i (Fin.rev j) = p i j) → (∀ k, 0 < d k) →
    let c := 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let clear := fun (a b : Fin n × Fin n) =>
        (a.2.val : ℤ) + a.1.val ≠ (b.2.val : ℤ) + b.1.val ∧
        (a.2.val : ℤ) - a.1.val ≠ (b.2.val : ℤ) - b.1.val
      ∃ (k : ℕ) (A : Finset (Finset (Fin n × Fin n))),
        4 * (k : ℝ) * Real.log n ≤ ε * n ∧
        Real.exp ((n : ℝ) * (Real.log n - c - ε)) ≤ (A.card : ℝ) ∧
        ∀ B ∈ A, B.card + k = n ∧
          (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ clear a b) ∧
          ∀ u : Fin n × Fin n, ∃ S : Finset (Fin n × Fin n),
            S ⊆ B ∧ 9*k ≤ S.card ∧ ∀ q ∈ S,
              clear (u.1, q.2) (q.1, u.2) ∧
              ∀ b ∈ B, clear (u.1, q.2) b ∧ clear (q.1, u.2) b

/-- A reverse completion record costs at most four coordinates per hole. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (A : Finset (Finset (Fin n × Fin n))),
    let clear := fun (a b : Fin n × Fin n) =>
      (a.2.val : ℤ) + a.1.val ≠ (b.2.val : ℤ) + b.1.val ∧
      (a.2.val : ℤ) - a.1.val ≠ (b.2.val : ℤ) - b.1.val
    (∀ B ∈ A, B.card + k = n ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ clear a b) ∧
      ∀ u : Fin n × Fin n, ∃ S : Finset (Fin n × Fin n),
        S ⊆ B ∧ 9*k ≤ S.card ∧ ∀ q ∈ S,
          clear (u.1, q.2) (q.1, u.2) ∧
          ∀ b ∈ B, clear (u.1, q.2) b ∧ clear (q.1, u.2) b) →
    A.card ≤ numQueens n * n^(4*k)

private lemma log_bound {n k : ℕ} {c δ : ℝ} (hn : 0 < n)
    (hk : 4 * (k : ℝ) * Real.log n ≤ δ * n)
    (hcount : Real.exp ((n : ℝ) * (Real.log n - c - δ)) ≤
      (numQueens n : ℝ) * (n : ℝ)^(4*k)) :
    Real.log n - Real.log (numQueens n) / n ≤ c + 2*δ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ)^(4*k) := pow_pos hnR _
  have hq : (numQueens n : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hcount
    exact (Real.exp_pos _).not_ge hcount
  have hlog := Real.log_le_log (Real.exp_pos _) hcount
  rw [Real.log_exp, Real.log_mul hq hpow.ne', Real.log_pow] at hlog
  push_cast at hlog
  rw [sub_le_comm, le_div_iff₀ hnR]
  linarith only [hlog, hk]

theorem main : H1 → H2 → OMA.R_Green97_green_97_variants_simkin_R3.H2 := by
  intro hpartial hcomplete
  intro c hc ε hε
  obtain ⟨m, hm, p, hp, hr, hcol, hsym, hd, rfl⟩ := hc
  have h := hpartial m hm p hp hr hcol hsym hd (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with n hn hA
  obtain ⟨k, A, hk, hcard, hgood⟩ := hA
  have hNat := hcomplete n k A hgood
  have hReal : (A.card : ℝ) ≤ (numQueens n : ℝ) * (n : ℝ)^(4*k) := by
    exact_mod_cast hNat
  have hbound := log_bound hn hk (hcard.trans hReal)
  convert hbound using 1 <;> ring

end OMA.R_Green97_green_97_variants_simkin_R3_H2_R1
