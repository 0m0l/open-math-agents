import OMAReductions.R_arxiv_2002_06221_R2_H4_R1
import Mathlib
open Finset

private def fits {k : ℕ} (A B D E : Fin k → ℝ) (N R : ℝ) : Prop :=
  ∃ i, A i ≤ N*R ∧ B i ≤ R ∧ D i ≤ N ∧ E i ≤ 1

private def input {k : ℕ} (A B D E : Fin k → ℝ) (δ N U K : ℝ) : Prop :=
  0 < δ ∧ 0 < N ∧ 0 < U ∧ 0 ≤ K ∧ K*U^2 ≤ 1 ∧
  fits A B D E N U ∧ ¬ fits A B D E N δ ∧
  (∀ i, B i ≤ U → D i ≤ N → E i ≤ 1 → 1 ≤ A i ∧ D i ≤ K*B i)

private def chosen {k : ℕ} (A B D E : Fin k → ℝ) (δ N U R T : ℝ) : Prop :=
  0 < R ∧ 0 < T ∧ δ < R ∧ R ≤ U ∧ T ≤ N ∧ 1 ≤ T*R ∧
  (∀ r, fits A B D E N r → R ≤ r) ∧
  ∃ i, A i = T*R ∧ B i ≤ R ∧ D i ≤ T ∧ E i ≤ 1

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2_H4_R1.H2 := by
  intro k A B D E a b d e δ N U R T σ n u r t h early late order same dp hp ds
  change chosen A B D E δ N U R T at early
  change chosen a b d e σ n u r t at late
  obtain ⟨rp,tp,_,_,tn,_,first,_⟩ := early
  obtain ⟨sp,up,_,_,_,_,_,i,ai,bi,di,ei⟩ := late
  have bound : R ≤ 4*r := by
    by_cases small : t ≤ N
    · have hfit : fits A B D E N r := by
        obtain ⟨ha,hb,hd,he⟩ := order i
        refine ⟨i,ha.trans ?_,hb.trans bi,hd.trans (di.trans small),he.trans ei⟩
        rw [ai]
        exact mul_le_mul_of_nonneg_right small sp.le
      linarith [first r hfit]
    · have l : T ≤ t := tn.trans (le_of_not_ge small)
      rw [← mul_div_assoc] at same
      have z := (div_le_div_iff₀ tp up).mp same
      exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left l sp.le]) up
  rw [ds,← mul_div_assoc,div_le_div_iff₀ sp rp]
  calc
    _ ≤ h*δ*(4*r) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring
