import OMAStatements.S_mo_42484
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_42484.main := by
  intro R _ f g n
  refine ⟨Finset.sum_range_sub f n, ?_, ?_, ?_⟩
  · intro G hG
    have hsum : ∑ k ∈ Finset.range n, f k = G n - G 0 := by
      have hcongr : ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range n, (G (k + 1) - G k) :=
        Finset.sum_congr rfl fun k _ => (hG k).symm
      rw [hcongr, Finset.sum_range_sub]
    rw [hsum]
    ring
  · have hprod : ∑ k ∈ Finset.range n, (f (k + 1) * g (k + 1) - f k * g k) =
        f n * g n - f 0 * g 0 :=
      Finset.sum_range_sub (fun k => f k * g k) n
    have hsplit : ∑ k ∈ Finset.range n, (f (k + 1) * g (k + 1) - f k * g k) =
        (∑ k ∈ Finset.range n, f k * (g (k + 1) - g k)) +
          ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsplit] at hprod
    calc ∑ k ∈ Finset.range n, f k * (g (k + 1) - g k)
        = (∑ k ∈ Finset.range n, f k * (g (k + 1) - g k) +
            ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1)) -
            ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1) := by ring
      _ = f n * g n - f 0 * g 0 -
            ∑ k ∈ Finset.range n, (f (k + 1) - f k) * g (k + 1) := by rw [hprod]
  · intro G hG
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hG k, ih, Finset.prod_range_succ, mul_assoc]
