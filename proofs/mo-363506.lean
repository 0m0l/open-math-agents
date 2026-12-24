import OMAStatements.S_mo_363506
import Mathlib.Analysis.Complex.Liouville

open Set Filter Topology

namespace DiskProof

private theorem eq_of_bounded (F : Finset ℂ) (g : ℂ → ℂ) (C : ℝ)
    (hd : DifferentiableOn ℂ g (F : Set ℂ)ᶜ)
    (hb : ∀ z ∉ F, ‖g z‖ ≤ C)
    (x y : ℂ) (hx : x ∉ F) (hy : y ∉ F) : g x = g y := by
  classical
  induction F using Finset.induction_on generalizing g C with
  | empty =>
    have h : Differentiable ℂ g := by simpa [differentiableOn_univ] using hd
    apply h.apply_eq_apply_of_bounded
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hb z (by simp)
  | @insert a F ha ih =>
    have hs : (↑(insert a F) : Set ℂ)ᶜ = (F : Set ℂ)ᶜ \ {a} := by
      ext z
      simp [and_comm]
    rw [hs] at hd
    have hn : (F : Set ℂ)ᶜ ∈ 𝓝 a :=
      F.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
    have hB : BddAbove ((norm ∘ g) '' ((F : Set ℂ)ᶜ \ {a})) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hb
      change z ∈ (↑(insert a F) : Set ℂ)ᶜ
      rwa [hs]
    have hu := Complex.differentiableOn_update_limUnder_of_bddAbove hn hd hB
    simp only [Finset.mem_insert, not_or] at hx hy
    have he := ih _ (max C ‖limUnder (𝓝[≠] a) g‖) hu (by
      intro z hz
      by_cases h : z = a
      · subst z
        rw [Function.update_self]
        exact le_max_right _ _
      · rw [Function.update_of_ne h]
        exact le_max_of_le_left (hb z (by simp [h, hz]))) hx.2 hy.2
    rwa [Function.update_of_ne hx.1, Function.update_of_ne hy.1] at he

end DiskProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363506.main) := by
  rintro ⟨F, g, hd, hb, hs⟩
  obtain ⟨x, hx, hzero⟩ := hs 0 (by simp)
  obtain ⟨y, hy, hhalf⟩ := hs (2⁻¹ : ℂ) (by
    simp only [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_ofNat]
    norm_num)
  have he := DiskProof.eq_of_bounded F g 1 hd (fun z hz => by
    simpa [Metric.mem_ball] using (Metric.mem_ball.mp (hb z hz)).le) x y hx hy
  rw [hzero, hhalf] at he
  norm_num at he
