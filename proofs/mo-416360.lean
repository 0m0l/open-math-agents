import OMAStatements.S_mo_416360

open Set Metric OMA.S_mo_416360

private theorem hull_eval_lt {n : ℕ} {L : Set (Point n)} (hL : IsCompact L)
    {z : Point n} (hz : z ∈ hull L) (p : MvPolynomial (Fin n) ℂ) {r : ℝ}
    (hp : ∀ x ∈ L, ‖MvPolynomial.eval x p‖ < r) : ‖MvPolynomial.eval z p‖ < r := by
  have hne : L.Nonempty := by
    by_contra he
    have h := hz 0 (-1) (fun x hx ↦ (he ⟨x, hx⟩).elim)
    norm_num at h
  obtain ⟨x, hx, hmax⟩ := hL.exists_isMaxOn hne (MvPolynomial.continuous_eval p).norm.continuousOn
  exact (hz p _ (isMaxOn_iff.mp hmax)).trans_lt (hp x hx)

theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  classical
  intro n K hK
  constructor
  · intro hHull V hV hKV
    obtain ⟨R, hR, hKB⟩ := hK.isBounded.subset_ball_lt 0 (0 : Point n)
    let admissible : Set (MvPolynomial (Fin n) ℂ × ℝ) :=
      {q | ∀ x ∈ K, ‖MvPolynomial.eval x q.1‖ < q.2}
    let exclude (q : MvPolynomial (Fin n) ℂ × ℝ) : Set (Point n) :=
      {z | q.2 < ‖MvPolynomial.eval z q.1‖}
    have hcover : closedBall (0 : Point n) R \ V ⊆ ⋃ q ∈ admissible, exclude q := by
      intro z hz
      have hsep : z ∉ hull K := fun hh ↦ hz.2 (hKV (hHull ▸ hh))
      change ¬ ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
        (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z p‖ ≤ r at hsep
      push Not at hsep
      obtain ⟨p, r, hrK, hrz⟩ := hsep
      obtain ⟨s, hrs, hsz⟩ := exists_between hrz
      exact mem_iUnion₂.mpr ⟨(p, s), fun x hx ↦ (hrK x hx).trans_lt hrs, hsz⟩
    obtain ⟨Q, hQ, hQfin, hQcover⟩ := ((isCompact_closedBall _ _).diff hV).elim_finite_subcover_image
      (c := exclude) (fun q _ ↦ isOpen_lt continuous_const (MvPolynomial.continuous_eval q.1).norm)
      hcover
    let sublevel (q : MvPolynomial (Fin n) ℂ × ℝ) : Set (Point n) :=
      {z | ‖MvPolynomial.eval z q.1‖ < q.2}
    let U := ball (0 : Point n) R ∩ ⋂ q ∈ Q, sublevel q
    have hU : RungeStein U := by
      refine ⟨isOpen_ball.inter (hQfin.isOpen_biInter fun q _ ↦
        isOpen_lt (MvPolynomial.continuous_eval q.1).norm continuous_const), ?_⟩
      intro L hLU hL z hz
      refine ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hR).mpr fun i ↦ ?_), mem_iInter₂.mpr ?_⟩
      · simpa only [MvPolynomial.eval_X] using hull_eval_lt hL hz (MvPolynomial.X i) (r := R)
          (fun x hx ↦ by
            rw [MvPolynomial.eval_X]
            exact (pi_norm_lt_iff hR).mp (mem_ball_zero_iff.mp (hLU hx).1) i)
      · intro q hq
        exact hull_eval_lt hL hz q.1 (fun x hx ↦ mem_iInter₂.mp (hLU hx).2 q hq)
    refine ⟨U, hU, ?_, ?_⟩
    · intro x hx
      exact ⟨hKB hx, mem_iInter₂.mpr fun q hq ↦ hQ hq x hx⟩
    · intro z hz
      by_contra hzV
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp (hQcover ⟨ball_subset_closedBall hz.1, hzV⟩)
      have hzlt : ‖MvPolynomial.eval z q.1‖ < q.2 := mem_iInter₂.mp hz.2 q hq
      exact hzlt.asymm hzq
  · intro hBasis
    refine Subset.antisymm ?_ (fun _ hx _ _ hp ↦ hp _ hx)
    intro z hz
    by_contra hzK
    have hKV : K ⊆ {z}ᶜ := by
      intro x hx hxe
      exact hzK ((mem_singleton_iff.mp hxe) ▸ hx)
    obtain ⟨U, hU, hKU, hUz⟩ := hBasis {z}ᶜ isClosed_singleton.isOpen_compl hKV
    exact (hUz (hU.2 K hKU hK hz)) (mem_singleton z)
