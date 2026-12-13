import OMAStatements.S_oeis_a295339

/-!
# Locating a possible misalignment of the inner and outer Theodorus spirals

The question and angle comparison are due to Wolfdieter Lang (OEIS A295339).
The original Lean statement records the reflected-angle convention. @i-kacba
tested the short intervals numerically. Reduction and unconditional bracketing
proof by @follperson with OpenAI Codex.

H1 places the two crossing indices within one position of the claimed alignment.
H2 tests only the single step that first takes the outer angle strictly above
the sheet boundary. Its two endpoints are finite sums for any given k.
-/
namespace OMA.R_oeis_a295339_R1
open OMA.S_oeis_a295339

/-- The only possible extra offset places the sheet boundary in a specific interval. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  let i := a n + 1
  let T := theodorus n
  let x := 2 * (n : ℝ) * Real.pi
  i+1 ≤ T ∧ T ≤ i+2 ∧ (T = i+2 →
    (∑ j ∈ Finset.Icc 1 (i+1), alpha j) ≤ x ∧
    x < (∑ j ∈ Finset.Icc 1 (i+2), alpha j) ∧ x ≤ phihat i)

/-- At the last outer partial sum at or below a positive sheet boundary, the
remaining angular gap exceeds the difference of successive turning angles. -/
def H2 : Prop := ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
  let s := ∑ j ∈ Finset.Icc 1 (k+1), alpha j
  let x := 2 * (n : ℝ) * Real.pi
  s ≤ x → x < (∑ j ∈ Finset.Icc 1 (k+2), alpha j) →
    alpha k - alpha (k+1) < x-s

private theorem mirror_difference (k : ℕ) (hk : 1 ≤ k) :
    phihat k = (∑ j ∈ Finset.Icc 1 (k+1), alpha j) + (alpha k-alpha (k+1)) := by
  have eqsets : Finset.Ico 1 k = Finset.Icc 1 (k-1) := by
    ext j
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  have step : (∑ j ∈ Finset.Icc 1 k, alpha j) =
      (∑ j ∈ Finset.Icc 1 (k-1), alpha j) + alpha k := by
    simpa only [Nat.sub_add_cancel hk] using
      (Finset.sum_Icc_succ_top (f := alpha) (a := 1) (b := k-1) (by omega))
  rw [phihat,eqsets,Finset.sum_Icc_succ_top (by omega),step]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295339.main := by
  intro bounds separation n hn
  obtain ⟨lo,hi,exception⟩ := bounds n hn
  by_contra wrong
  have extra : theodorus n = a n+1+2 := by omega
  obtain ⟨left,right,inner⟩ := exception extra
  have apart := separation (a n+1) n (by omega) hn left right
  rw [mirror_difference (a n+1) (by omega)] at inner
  linarith

end OMA.R_oeis_a295339_R1
