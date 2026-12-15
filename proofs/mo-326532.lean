import OMAStatements.S_mo_326532
import Mathlib
open MeasureTheory Real
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326532.main) := by
  classical
  rintro ⟨A, hA, h⟩
  obtain ⟨s, hs⟩ := hA 0 (fun _ => rfl) intervalIntegrable_const
  let g (x : ℝ) := if (x : AddCircle (2 * π)) ∈ s.image (↑) then (0 : ℝ) else 3
  have hae : g =ᵐ[volume] fun _ => 3 := by
    refine ((s.countable_toSet.biUnion fun a _ => Set.countable_range fun n : ℤ => a + n • (2 * π)).ae_notMem volume).mono ?_
    intro x hx
    contrapose! hx
    simp only [g, Finset.mem_image] at hx
    split_ifs at hx with k
    · obtain ⟨a, ha, e⟩ := k
      obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 e
      exact Set.mem_biUnion ha ⟨n, by simp at hn ⊢; linarith⟩
    · simp at hx
  have hgi : IntervalIntegrable g volume (-π) π := intervalIntegrable_const.congr_ae (ae_restrict_of_ae hae.symm)
  have h0 := h 0 (fun _ => rfl) intervalIntegrable_const 0
  have h1 := h g (fun x => by simp [g]) hgi 0
  rw [hs g (fun x => by simp [g]) hgi fun x hx => by simp [g]; exact ⟨x, hx, rfl⟩] at h1
  simp [intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ => hx)] at h0 h1
  linarith [(abs_le.mp h0).2, (abs_le.mp h1).1, pi_gt_three]
