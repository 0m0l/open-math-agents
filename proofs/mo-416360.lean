import OMAStatements.S_mo_416360
import Mathlib

/-! (⇐) If `z ∈ hull K \ K`, a Runge-Stein `U` with `K ⊆ U ⊆ {z}ᶜ` would contain `hull K`.
(⇒) Polynomial polyhedra `{z | ‖p_i z‖ < s_i}` are Runge-Stein (a compact subset has
`max ‖p_i‖ < s_i`). Given `V ⊇ K`, every point of the compact `closedBall 0 R \ V` is
separated from `K` by a polynomial; a finite subcover gives a polyhedron inside `V`. -/

namespace OMA.X416360

open OMA.S_mo_416360 MvPolynomial

theorem poly_RS {n : ℕ} {ι : Type} (t : Finset ι) (P : ι → MvPolynomial (Fin n) ℂ) (S : ι → ℝ) :
    RungeStein {z : Point n | ∀ i ∈ t, ‖eval z (P i)‖ < S i} := by
  constructor
  · have : {z : Point n | ∀ i ∈ t, ‖eval z (P i)‖ < S i} =
        ⋂ i ∈ t, {z : Point n | ‖eval z (P i)‖ < S i} := by
      ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ =>
      isOpen_lt (MvPolynomial.continuous_eval (P i)).norm continuous_const
  · intro L hLU hL z hz i hi
    by_cases hLe : L.Nonempty
    · obtain ⟨x0, hx0, hmax⟩ := hL.exists_isMaxOn hLe
        (MvPolynomial.continuous_eval (P i)).norm.continuousOn
      have h1 := hz (P i) (‖eval x0 (P i)‖) (fun x hx => hmax hx)
      exact lt_of_le_of_lt h1 (hLU hx0 i hi)
    · have hL0 : L = ∅ := Set.not_nonempty_iff_eq_empty.mp hLe
      have h1 := hz 1 0 (by simp [hL0])
      norm_num at h1

theorem inter_RS {n : ℕ} {U1 U2 : Set (Point n)} (h1 : RungeStein U1) (h2 : RungeStein U2) :
    RungeStein (U1 ∩ U2) :=
  ⟨h1.1.inter h2.1, fun L hL hLc z hz =>
    ⟨h1.2 L (hL.trans Set.inter_subset_left) hLc hz,
      h2.2 L (hL.trans Set.inter_subset_right) hLc hz⟩⟩

end OMA.X416360

open OMA.X416360 OMA.S_mo_416360 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  intro n K hK
  have Ksub : K ⊆ hull K := fun x hx p r h => h x hx
  constructor
  · intro hKh V hV hKV
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_ball (0 : Point n)
    set R := max R0 1 with hRdef
    have hR : K ⊆ Metric.ball 0 R := hR0.trans (Metric.ball_subset_ball (le_max_left _ _))
    have hRpos : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
    set L := Metric.closedBall (0 : Point n) R \ V with hLdef
    have hLc : IsCompact L := (isCompact_closedBall 0 R).diff hV
    have sep : ∀ w : L, ∃ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
        (∀ x ∈ K, ‖eval x p‖ ≤ r) ∧ r < ‖eval (w : Point n) p‖ := by
      intro w
      have hwK : (w : Point n) ∉ hull K := by
        rw [hKh]; intro hw; exact w.2.2 (hKV hw)
      simp only [hull, Set.mem_setOf_eq, not_forall, not_le] at hwK
      obtain ⟨p, r, h1, h2⟩ := hwK
      exact ⟨p, r, h1, h2⟩
    choose p r hp hr using sep
    let s : L → ℝ := fun w => (r w + ‖eval (w : Point n) (p w)‖) / 2
    have cover : L ⊆ ⋃ w : L, {z : Point n | s w < ‖eval z (p w)‖} := by
      intro w hw
      refine Set.mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩
      show s ⟨w, hw⟩ < _
      have := hr ⟨w, hw⟩
      simp only [s]; linarith
    obtain ⟨t, ht⟩ := hLc.elim_finite_subcover (fun w : L => {z : Point n | s w < ‖eval z (p w)‖})
      (fun w => isOpen_lt continuous_const (MvPolynomial.continuous_eval (p w)).norm) cover
    refine ⟨{z : Point n | ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖eval z (X j)‖ < (fun _ => R) j} ∩
      {z : Point n | ∀ w ∈ t, ‖eval z (p w)‖ < s w}, inter_RS (poly_RS _ _ _) (poly_RS _ _ _), ?_, ?_⟩
    · intro x hx
      refine ⟨fun j _ => ?_, fun w _ => ?_⟩
      · rw [eval_X]
        have h1 := hR hx
        rw [Metric.mem_ball, dist_zero_right] at h1
        exact lt_of_le_of_lt (norm_le_pi_norm x j) h1
      · have h1 := hp w x hx
        have h2 := hr w
        simp only [s]; linarith
    · rintro z ⟨h1, h2⟩
      by_contra hzV
      have hzL : z ∈ L := by
        refine ⟨?_, hzV⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg hRpos).mpr fun j => ?_
        have := h1 j (Finset.mem_univ _)
        rw [eval_X] at this
        exact this.le
      obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (ht hzL)
      exact absurd (h2 w hw) (not_lt.mpr (le_of_lt hzw))
  · intro h
    apply Set.Subset.antisymm _ Ksub
    intro z hz
    by_contra hzK
    obtain ⟨U, hU, hKU, hUV⟩ := h ({z}ᶜ) isOpen_compl_singleton
      (fun x hx => by rintro rfl; exact hzK hx)
    exact hUV (hU.2 K hKU hK hz) rfl
