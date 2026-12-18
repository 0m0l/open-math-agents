import OMAStatements.S_mo_394119

namespace OMA.S_mo_394119

private lemma psections_ext {A : Type} [Zero A] {s t : PSections A}
    (h : ∀ j, s.left j = t.left j) : s = t := by
  cases s with
  | mk sl sr sneg spos sagree =>
    cases t with
    | mk tl tr tneg tpos tagree =>
      have hl : sl = tl := funext h
      have hr : sr = tr := funext fun j => (sagree j).symm.trans ((h j).trans (tagree j))
      subst hl; subst hr; rfl

private lemma pull_bijective (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  constructor
  · intro a b hab
    have h0 := congrArg (fun s => s.left 0) hab
    simpa [pull] using h0
  · intro s
    refine ⟨s.left 0, psections_ext fun j => ?_⟩
    by_cases hj : j = 0
    · subst hj; simp [pull]
    · simp only [pull, if_neg hj]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact (s.neg j hlt).symm
      · exact ((s.agree j).trans (s.pos j hgt)).symm

private lemma twice_bijective (A : Type) [Zero A] : Function.Bijective (twice (A := A)) :=
  (pull_bijective (PSections A)).comp (pull_bijective A)

private lemma curve_isElliptic : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  change IsUnit (curve.Δ)
  have hΔ : curve.Δ = -432 := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma no_coboundary :
    ¬ ∃ u v : PSections (PSections Chart), ∀ j : ℤ,
      twice (infinityChart ((v.left 0).left 0) j -
        finiteChart ((u.left 0).left 0) j) = twice (eta j) := by
  rintro ⟨u, v, h⟩
  have h1 := (twice_bijective (ℚ × ℚ)).1 (h (-1))
  have h2 := congrArg Prod.snd h1
  simp [infinityChart, finiteChart, eta] at h2

end OMA.S_mo_394119

theorem OMA.solution : type_of% @OMA.S_mo_394119.main :=
  ⟨OMA.S_mo_394119.curve_isElliptic, by decide,
   OMA.S_mo_394119.pull_bijective,
   OMA.S_mo_394119.twice_bijective,
   OMA.S_mo_394119.no_coboundary⟩
