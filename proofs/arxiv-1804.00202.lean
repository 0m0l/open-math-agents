import OMAStatements.S_arxiv_1804_00202
import Mathlib

open OMA.S_arxiv_1804_00202

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00202.main := by
  intro α β s hα hβ hs hsab z hz
  set p := 1 + α * β - 2 * s with hp
  have hidx : ∀ n, 0 < index n := fun n => by unfold index; positivity
  have hsum_p : Summable (fun n => index n ^ (-p)) := by
    have h := Real.summable_nat_rpow.2 (show -p < -1 by linarith)
    have h2 := (summable_nat_add_iff 1).2 h
    refine h2.congr (fun n => ?_)
    simp [index]
  set u : ℕ → ℝ := fun n => index n ^ (-p) with hu
  set v : ℕ → ℝ := fun n => bathWeight s n * z n ^ 2 with hv
  have hu0 : ∀ n, 0 ≤ u n := fun n => (Real.rpow_pos_of_pos (hidx n) _).le
  have hv0 : ∀ n, 0 ≤ v n := fun n => mul_nonneg (Real.rpow_pos_of_pos (hidx n) _).le (sq_nonneg _)
  have habs : ∀ n, |coupling α β n * z n| = Real.sqrt (u n) * Real.sqrt (v n) := by
    intro n
    rw [← Real.sqrt_mul (hu0 n), ← Real.sqrt_sq_eq_abs]
    congr 1
    simp only [hu, hv]
    unfold bathWeight coupling
    rw [mul_pow, Real.sq_sqrt (Real.rpow_pos_of_pos (hidx n) _).le, ← mul_assoc,
      ← Real.rpow_add (hidx n)]
    congr 2
    ring
  have hamgm : ∀ n, |coupling α β n * z n| ≤ (u n + v n) / 2 := by
    intro n
    rw [habs]
    have h1 := Real.sq_sqrt (hu0 n)
    have h2 := Real.sq_sqrt (hv0 n)
    nlinarith [sq_nonneg (Real.sqrt (u n) - Real.sqrt (v n))]
  have hsabs : Summable (fun n => |coupling α β n * z n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hamgm ((hsum_p.add hz).div_const 2)
  refine ⟨hsum_p, hsabs, ?_⟩
  have hs1 : Summable (fun n => coupling α β n * z n) := hsabs.of_abs
  have hfin : ∀ N, (∑ n ∈ Finset.range N, coupling α β n * z n) ^ 2 ≤ (∑' n, u n) * (∑' n, v n) := by
    intro N
    calc (∑ n ∈ Finset.range N, coupling α β n * z n) ^ 2
        ≤ (∑ n ∈ Finset.range N, |coupling α β n * z n|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      _ = (∑ n ∈ Finset.range N, Real.sqrt (u n) * Real.sqrt (v n)) ^ 2 := by
          rw [Finset.sum_congr rfl (fun n _ => habs n)]
      _ ≤ (∑ n ∈ Finset.range N, Real.sqrt (u n) ^ 2) * (∑ n ∈ Finset.range N, Real.sqrt (v n) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ n ∈ Finset.range N, u n) * (∑ n ∈ Finset.range N, v n) := by
          rw [Finset.sum_congr rfl (fun n _ => Real.sq_sqrt (hu0 n)),
            Finset.sum_congr rfl (fun n _ => Real.sq_sqrt (hv0 n))]
      _ ≤ (∑' n, u n) * (∑' n, v n) :=
          mul_le_mul (hsum_p.sum_le_tsum _ (fun n _ => hu0 n)) (hz.sum_le_tsum _ (fun n _ => hv0 n))
            (Finset.sum_nonneg (fun n _ => hv0 n)) (tsum_nonneg hu0)
  exact le_of_tendsto' (hs1.hasSum.tendsto_sum_nat.pow 2) hfin
