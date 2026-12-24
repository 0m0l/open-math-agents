import OMAReductions.R_oeis_a260577_R1

/-! Bounded range `6 ≤ x ≤ 25` of A260577: the first twenty-five terms are identified through
`Nat.nth_count` (each listed value is a term and has the right number of smaller terms), and the
majority count of multiples of `3` is then a kernel-checked table. -/

namespace OMA.P_oeis_a260577_R1_H1

open OMA.S_oeis_a260577

instance decP : DecidablePred P := fun n => by unfold P; infer_instance

/-- The first twenty-five terms of A260577. -/
def tl : List ℕ := [4, 15, 16, 20, 21, 24, 27, 28, 30, 32, 33, 36, 39, 42, 45, 48, 52, 54, 55, 56,
  57, 63, 64, 66, 68]

theorem tl_spec : ∀ i ∈ Finset.range 25, P (tl.getD i 0) ∧ Nat.count P (tl.getD i 0) = i := by
  decide +kernel

theorem nth_eq {i : ℕ} (hi : i < 25) : Nat.nth P i = tl.getD i 0 := by
  obtain ⟨hp, hc⟩ := tl_spec i (Finset.mem_range.2 hi)
  have := Nat.nth_count hp
  rwa [hc] at this

theorem table : ∀ x ∈ Finset.Icc 6 25,
    x ≤ 2 * ((Finset.range x).filter fun i => 3 ∣ tl.getD i 0).card := by
  decide +kernel

end OMA.P_oeis_a260577_R1_H1

open OMA.S_oeis_a260577 OMA.P_oeis_a260577_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a260577_R1.H1 := by
  intro x hx hx'
  have hf : ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i) =
      ((Finset.range x).filter fun i => 3 ∣ tl.getD i 0) := by
    apply Finset.filter_congr
    intro i hi
    rw [nth_eq (by simp at hi; omega)]
  rw [hf]
  exact table x (Finset.mem_Icc.2 ⟨hx, hx'⟩)
