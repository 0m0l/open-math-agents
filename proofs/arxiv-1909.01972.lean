import OMAStatements.S_arxiv_1909_01972
import Mathlib

open MeasureTheory OMA.S_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hr hc hi hp hv
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have r : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    unfold green
    rw [← integral_finsetSum _ (fun y _ => hi x y)]
    simp [Finset.sum_sub_distrib, hr, hn]
  have c : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    unfold green
    rw [← integral_finsetSum _ (fun x _ => hi x y)]
    simp [Finset.sum_sub_distrib, hc, hn]
  refine ⟨r, c, ?_⟩
  let F := fun ω => ∑ x, ∑ y, φ x ω * φ y ω
  have he (ω) : F ω = (∑ x, φ x ω)^2 := by simp [F, sq, Finset.sum_mul_sum]
  have h1 (x : V) : Integrable (fun ω => ∑ y, φ x ω * φ y ω) μ := by fun_prop
  have h2 : Integrable F μ := by unfold F; fun_prop
  have hz : ∫ ω, F ω ∂μ = 0 := by
    unfold F
    rw [integral_finsetSum _ (fun x _ => h1 x)]
    simp_rw [integral_finsetSum _ (fun y _ => hp _ y), hv, r]
    simp
  have ha := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => (he ω).symm ▸ sq_nonneg (∑ x, φ x ω))) h2).mp hz
  filter_upwards [ha] with ω h
  change F ω = 0 at h
  rw [he, sq_eq_zero_iff] at h
  simp [h]
