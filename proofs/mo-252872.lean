import OMAStatements.S_mo_252872
import Mathlib.Tactic.Ring

open OMA.S_mo_252872 MeasureTheory

private lemma pathwise_ito {R : Type*} [CommRing R] (X : ℕ → R) (n : ℕ) :
    X n ^ 2 - X 0 ^ 2 =
      2 * ∑ k ∈ Finset.range n, X k * (X (k + 1) - X k) +
        ∑ k ∈ Finset.range n, (X (k + 1) - X k) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : X (k + 1) ^ 2 - X k ^ 2 =
        2 * (X k * (X (k + 1) - X k)) + (X (k + 1) - X k) ^ 2 := by ring
    calc
      X (k + 1) ^ 2 - X 0 ^ 2 = (X k ^ 2 - X 0 ^ 2) + (X (k + 1) ^ 2 - X k ^ 2) := by ring
      _ = (2 * ∑ i ∈ Finset.range k, X i * (X (i + 1) - X i) +
            ∑ i ∈ Finset.range k, (X (i + 1) - X i) ^ 2) +
          (2 * (X k * (X (k + 1) - X k)) + (X (k + 1) - X k) ^ 2) := by rw [ih, hstep]
      _ = 2 * (∑ i ∈ Finset.range k, X i * (X (i + 1) - X i) + X k * (X (k + 1) - X k)) +
          (∑ i ∈ Finset.range k, (X (i + 1) - X i) ^ 2 + (X (k + 1) - X k) ^ 2) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_252872.main := by
  refine ⟨fun X n => pathwise_ito X n, ?_⟩
  intro Ω _ μ X n hX2 hcross hinc2 horth
  have hfun : (fun ω => (X n ω) ^ 2 - (X 0 ω) ^ 2) =
      fun ω =>
        2 * ∑ k ∈ Finset.range n, X k ω * (X (k + 1) ω - X k ω) +
          ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2 := by
    ext ω
    exact pathwise_ito (fun k => X k ω) n
  have hint_cross : Integrable (fun ω => ∑ k ∈ Finset.range n, X k ω * (X (k + 1) ω - X k ω)) μ :=
    integrable_finset_sum _ fun k _ => hcross k
  have hint_inc : Integrable (fun ω => ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2) μ :=
    integrable_finset_sum _ fun k _ => hinc2 k
  rw [hfun, integral_add (hint_cross.const_mul 2) hint_inc, integral_const_mul,
    integral_finset_sum _ fun k _ => hcross k]
  simp [horth]
