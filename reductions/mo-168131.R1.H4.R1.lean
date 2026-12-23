import OMAReductions.R_mo_168131_R1

/-!
The scalar sum is one minus twice the trace of a row-scaled Cauchy
matrix, up to a global sign. Its desired estimate follows from an
alternating ordering of the signed eigenvalues.
-/

namespace OMA.R_mo_168131_R1_H4_R1

open Finset Polynomial

/-- Diagonal factors from inverting the initial Cauchy block. -/
def H1 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  ∀ l i : ℕ, i < l →
    (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) =
      (-1 : ℝ)^i * c l (i+1) / 2

/-- Diagonal factors from eliminating the final Cauchy block. -/
def H2 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  ∀ n j k : ℕ, k ≤ j → j ≤ n →
    (∏ h ∈ Ico j n, ((h : ℝ)+1-k) / ((h : ℝ)+1+k)) = c j k / c n k

/-- Alternating real spectrum with decreasing moduli bounds the trace. -/
def H3 : Prop :=
  ∀ (l : ℕ) (M : Matrix (Fin l) (Fin l) ℝ) (s : ℕ → ℝ),
    (∀ i < l, 0 ≤ s i) → s 0 ≤ 1 → Antitone s →
    M.charpoly = ∏ i ∈ range l, (X - C ((-1 : ℝ)^i * s i)) →
    0 ≤ M.trace ∧ M.trace ≤ 1

/-- Spectral factorization for the two separated blocks of consecutive rates.
The square is similar to a compression of an orthogonal projection.
For signs one can vary the common shift of the rates down to zero. -/
def H4 : Prop :=
  ∀ n j l : ℕ, l ≤ j → j ≤ n →
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    let M : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.of fun i h => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1))
    ∃ s : ℕ → ℝ, (∀ i < l, 0 ≤ s i) ∧ s 0 ≤ 1 ∧ Antitone s ∧
      M.charpoly = ∏ i ∈ range l, (X - C ((-1 : ℝ)^i * s i))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_168131_R1.H4 := by
  intro ha hb ht hs
  unfold OMA.R_mo_168131_R1.H4
  intro c u n j l hj hl
  let f := fun j l k : ℕ => (-1 : ℝ)^k * c j k * c l k / c n k
  have bound (j l : ℕ) (h : l ≤ j) (hn : j ≤ n) :
      |∑ k ∈ range (n+1), f j l k| ≤ 1 := by
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    let M : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.of fun i h => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1))
    obtain ⟨s,hp,ho,hm,he⟩ := hs n j l h hn
    obtain ⟨hlo,hhi⟩ := ht l M s hp ho hm he
    have tr : M.trace = ∑ i ∈ range l, d i := by
      rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      change d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(i.val+1)) = d i
      field_simp
      <;> ring
    have eq : ∑ k ∈ range n, f j l (k+1) = -2 * M.trace := by
      rw [tr, mul_sum]
      refine Eq.trans (sum_subset (range_mono (h.trans hn)) ?_).symm ?_
      · intro i _ hi
        have hlt : l < i+1 := by simp at hi; omega
        simp [f,c,Nat.choose_eq_zero_of_lt hlt]
      refine sum_congr rfl fun i hi => ?_
      have hil := mem_range.mp hi
      unfold d f
      have b := hb n j (i+1) (by omega) hn
      rw [Nat.cast_add,Nat.cast_one] at b
      rw [ha l i hil,b,pow_succ]
      unfold c
      ring
    rw [sum_range_succ',eq,show f j l 0 = 1 by simp [f,c]]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have key : |∑ k ∈ range (n+1), f j l k| ≤ 1 := by
    rcases le_total l j with h|h
    · exact bound j l h hj
    have eq : f j l = f l j := by funext k; unfold f; ring
    rw [eq]
    exact bound l j h hl
  have eq : (∑ k ∈ range (n+1), u n j l k) =
      (-1 : ℝ)^(n+j+l) * ∑ k ∈ range (n+1), f j l k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold u f
    rw [pow_add]
    ring
  rw [eq]
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_neg_one_pow, one_mul]
  exact key

end OMA.R_mo_168131_R1_H4_R1
