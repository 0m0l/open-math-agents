import OMAReductions.R_arxiv_2506_17118_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1.H2 := by
  intro n k hn hk T hT P hp hc W hw S
  have hs : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  have hi {I} (h : I ∈ S) : I.card = k := (mem_powersetCard.mp h).2
  obtain ⟨I,hI⟩ := hs
  obtain ⟨π,hπ,_⟩ := hc I I (hi hI) (hi hI)
  let w (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n)) :=
    if (I.image σ ∩ J).card = k * k / n then W I J else 0
  let Z (σ) := ∑ I ∈ S, ∑ J ∈ S, w σ I J
  let M := ∑ I ∈ S, ∑ J ∈ S, W I J
  have nn (σ I J) : 0 ≤ w σ I J := by unfold w; split; exact (hw _ _).le; exact le_rfl
  have total : M ≤ ∑ σ ∈ P, Z σ := by
    unfold Z M
    rw [sum_comm (s := P)]
    apply sum_le_sum
    intro I hI
    rw [sum_comm (s := P)]
    apply sum_le_sum
    intro J hJ
    obtain ⟨σ,hσ,eq⟩ := hc I J (hi hI) (hi hJ)
    have h := single_le_sum (f := fun τ => w τ I J) (fun τ _ => nn τ I J) hσ
    exact (show W I J = w σ I J by exact (if_pos eq).symm).le.trans h
  obtain ⟨σ,hσ,hmax⟩ := P.exists_max_image Z ⟨π,hπ⟩
  have hs : S.Nonempty := ⟨I,hI⟩
  have nz : 0 < M := sum_pos (fun _ _ => sum_pos (fun _ _ => hw _ _) hs) hs
  have zs : Z σ ≤ M := by
    apply sum_le_sum
    intro I _
    apply sum_le_sum
    intro J _
    unfold w
    split
    · exact le_rfl
    · exact (hw _ _).le
  have nns : 0 ≤ Z σ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _
  let N := (n : ℝ) * (n + 1)
  have hN : 0 < N := by unfold N; positivity
  have upper : M ≤ N * Z σ := by
    have h := total.trans (sum_le_card_nsmul P Z (Z σ) hmax)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast hp) nns)
  have zp : 0 < Z σ := pos_of_mul_pos_right (nz.trans_le upper) hN.le
  refine ⟨σ,hσ,?_⟩
  change |T / (n:ℝ) * Real.log M - T / (n:ℝ) * Real.log (Z σ)| ≤ T / (n:ℝ) * Real.log N
  rw [← mul_sub,abs_of_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.log_le_log zp zs)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.log_le_log nz upper
  rw [Real.log_mul hN.ne' zp.ne'] at h
  exact sub_le_iff_le_add.mpr h
