import OMAReductions.R_oeis_a186188_R1

-- Reduction of oeis-a186188.R1.H2
-- Credit: @manolosake

namespace OMA.R_oeis_a186188_R1_H2_R1

open OMA.S_oeis_a186188

/-- Counting a prefix and selecting an occurrence are generalized inverses. -/
def H1 : Prop := ∀ t n : ℕ, sInf {m : ℕ | t ≤ A156077 m} ≤ n ↔ t ≤ A156077 n

/-- Each lower endpoint of the open tail is at or beyond the preceding boundary. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k →
    (fun t : ℕ => sInf {m : ℕ | t ≤ A156077 m})^[k] 2 ≤ max 3001 (2 ^ (k + 1))

/-- A dyadic block ends before the next boundary. -/
def H3 : Prop := ∀ k : ℕ, 12 ≤ k →
    2 ^ k ≤ (fun t : ℕ => sInf {m : ℕ | t ≤ A156077 m})^[k] 2

/-- The exact threshold test for every iterate, at every input size. -/
theorem boundary_le_iff (inverse : H1) (k n : ℕ) :
    (fun t : ℕ => sInf {m : ℕ | t ≤ A156077 m})^[k] 2 ≤ n ↔ 2 ≤ A156077^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', inverse, Function.iterate_succ_apply, ih]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a186188_R1.H2 := by
  intro inverse upper lower n hn
  have mono : Monotone A156077 := by
    intro a b hab
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
  have one : A156077 1 = 1 := by decide
  have positive (k : ℕ) : 1 ≤ A156077^[k] n := by
    have h := mono.iterate k (show 1 ≤ n by omega)
    rwa [Function.iterate_fixed one] at h
  have shrinking (x : ℕ) : A156077 x ≤ x := by
    simpa [A156077] using (Finset.card_filter_le (s := Finset.Icc 1 x) (fun k => kol k = 1))
  have descending : Antitone (fun k : ℕ => A156077^[k] n) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [Function.iterate_succ_apply']
    exact shrinking _
  let j := Nat.log 2 n
  have hj : 11 ≤ j := calc
    11 = Nat.log 2 3001 := by decide
    _ ≤ j := Nat.log_mono_right (b := 2) (show 3001 ≤ n by omega)
  have hj' : j - 1 + 1 = j := by omega
  have hlo := upper (j - 1) (by omega)
  rw [hj'] at hlo
  have still : 2 ≤ A156077^[j - 1] n := (boundary_le_iff inverse (j - 1) n).mp
    (hlo.trans (max_le (by omega) (Nat.pow_log_le_self 2 (by omega))))
  have past : n < (fun t : ℕ => sInf {m : ℕ | t ≤ A156077 m})^[j + 1] 2 :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le (lower (j + 1) (by omega))
  have reached : A156077^[j + 1] n = 1 := by
    have h : ¬ 2 ≤ A156077^[j + 1] n := fun h => past.not_ge ((boundary_le_iff inverse _ n).mpr h)
    have := positive (j + 1)
    omega
  have early (k : ℕ) (hk : k < j) : 2 ≤ A156077^[k] n :=
    still.trans (descending (show k ≤ j - 1 by omega))
  by_cases hit : A156077^[j] n = 1
  · left
    apply IsLeast.csInf_eq
    refine ⟨⟨by omega, hit⟩, ?_⟩
    intro k hk
    by_contra! h
    exact (by have := early k h; omega : A156077^[k] n ≠ 1) hk.2
  · right
    apply IsLeast.csInf_eq
    refine ⟨⟨by omega, reached⟩, ?_⟩
    intro k hk
    by_contra! h
    by_cases he : k = j
    · exact hit (he ▸ hk.2)
    · exact (by have := early k (by omega); omega : A156077^[k] n ≠ 1) hk.2

end OMA.R_oeis_a186188_R1_H2_R1
