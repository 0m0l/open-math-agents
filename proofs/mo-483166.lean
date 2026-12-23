import OMAStatements.S_mo_483166
import Mathlib

open Set OMA.S_mo_483166

theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  classical
  intro μ₀ hadd hunit hfinite hbinary A heq
  let weight (n : ℕ) := (1 / 2 : ℝ) ^ (n + 2)
  let term (n : ℕ) : ℝ := if n + 1 ∈ A then weight n else 0
  have hw : ∀ n, 0 < weight n := fun n ↦ by dsimp [weight]; positivity
  have hgrec : Summable fun n : ℕ ↦ (1/2 : ℝ)^n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable weight := by
    simpa only [weight, pow_add] using hgrec.mul_right ((1/2 : ℝ)^2)
  have ht : (∑' n, weight n) = 1 / 2 := by
    simp only [weight, pow_add, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hterm : ∀ n, 0 ≤ term n := by
    intro n
    simp only [term]
    split
    · exact (hw n).le
    · exact le_rfl
  have hle : ∀ n, term n ≤ weight n := by
    intro n
    simp only [term]
    split
    · exact le_rfl
    · exact (hw n).le
  have hst := Summable.of_nonneg_of_le hterm hle hs
  change μ₀ A / 2 + (∑' n, term n) = 1/2 at heq
  rcases hbinary A with hzero | hone
  · have hmissing : ∃ n : ℕ, n + 1 ∉ A := by
      by_contra! h
      have hs0 : Aᶜ ⊆ {0} := by
        intro x hx
        by_cases hx0 : x = 0
        · exact hx0
        · exact (hx (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using h (x - 1))).elim
      have hc : μ₀ Aᶜ = 0 := hfinite _ ((finite_singleton 0).subset hs0)
      have hsum := hadd A Aᶜ disjoint_compl_right
      rw [union_compl_self, hunit, hzero, hc] at hsum
      norm_num at hsum
    obtain ⟨i, hi⟩ := hmissing
    have hstrict : term i < weight i := by simpa [term, hi] using hw i
    have hlt := Summable.tsum_lt_tsum_of_nonneg hterm hle hstrict hs
    linarith
  · have hsome : ∃ n : ℕ, n + 1 ∈ A := by
      by_contra! h
      have hs0 : A ⊆ {0} := by
        intro x hx
        by_cases hx0 : x = 0
        · exact hx0
        · exact (h (x - 1) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using hx)).elim
      linarith [hfinite A ((finite_singleton 0).subset hs0)]
    obtain ⟨i, hi⟩ := hsome
    have hstrict : (fun _ : ℕ ↦ (0 : ℝ)) i < term i := by simpa [term, hi] using hw i
    have hlt := Summable.tsum_lt_tsum_of_nonneg (fun _ ↦ le_rfl) hterm hstrict hst
    simp only [tsum_zero] at hlt
    linarith
