import OMAStatements.S_mo_394119

namespace OMA.P_mo_394119
open OMA.S_mo_394119

theorem pull_bij (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  refine ⟨fun a b h => ?_, fun s => ⟨s.left 0, ?_⟩⟩
  · have := congrArg (fun s : PSections A => s.left 0) h
    simpa [pull] using this
  · obtain ⟨l, r, hn, hp, ha⟩ := s
    have hl : ∀ j, (if j = 0 then l 0 else 0) = l j := by
      intro j
      by_cases h0 : j = 0
      · subst h0; simp
      · rw [if_neg h0]
        rcases lt_or_gt_of_ne h0 with h1 | h1
        · exact (hn j h1).symm
        · rw [ha j]; exact (hp j h1).symm
    have hr : ∀ j, (if j = 0 then l 0 else 0) = r j := fun j => (hl j).trans (ha j)
    simp only [pull]
    congr 1
    · funext j; exact hl j
    · funext j; exact hr j

end OMA.P_mo_394119

open OMA.S_mo_394119 OMA.P_mo_394119 in
/-- Discriminant -432 ≠ 0; pull is bijective since sections are supported at 0; the
y-component of the j = -1 coefficient is 0 on the left but 1 for eta. -/
theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  have htw : ∀ (A : Type) [Zero A], Function.Bijective (twice (A := A)) := fun A _ =>
    (pull_bij (PSections A)).comp (pull_bij A)
  refine ⟨?_, by norm_num, pull_bij, htw, ?_⟩
  · refine ⟨?_⟩
    rw [isUnit_iff_ne_zero]
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · rintro ⟨u, v, h⟩
    have h1 := (htw (ℚ × ℚ)).1 (h (-1))
    have h2 := congrArg Prod.snd h1
    simp [infinityChart, finiteChart, eta] at h2
