import OMAStatements.S_mo_481624
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace OMA.P_mo_481624

open Metric Set Filter

private lemma cauchy_estimate (c : ℂ) (R M : ℝ) (f : ℂ → ℂ) (n : ℕ)
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ (n.factorial : ℝ) * M / R ^ n := by
  have hdiff : DiffContOnCl ℂ f (ball c R) := by
    refine ⟨hf.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hf.continuousOn
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff hM

private lemma exists_compact_collar {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (R : ℝ) (L : Set ℂ), 0 < R ∧ IsCompact L ∧ L ⊆ U ∧ ∀ x ∈ K, closedBall x R ⊆ L := by
  by_cases hKempty : K = ∅
  · subst hKempty
    exact ⟨1, ∅, one_pos, isCompact_empty, empty_subset U, fun _ hx => hx.elim⟩
  · have hpos : ∀ x : ℂ, x ∈ K → ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ U := by
      intro x hx
      rcases Metric.isOpen_iff.mp hU x (hKU hx) with ⟨ε, hε, hball⟩
      refine ⟨ε / 3, by linarith, ?_⟩
      intro y hy
      apply hball
      rw [mem_closedBall] at hy
      rw [mem_ball]
      linarith
    choose r hr_pos hr_sub using hpos
    have hcov : K ⊆ ⋃ x : K, ball x.1 (r x.1 x.2) := by
      intro x hx
      rw [mem_iUnion]
      exact ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
    rcases hK.elim_finite_subcover (fun x : K => ball x.1 (r x.1 x.2))
        (fun _ => isOpen_ball) hcov with ⟨t, ht⟩
    have ht_ne : t.Nonempty := by
      rcases nonempty_iff_ne_empty.mpr hKempty with ⟨x, hx⟩
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let R : ℝ := t.inf' ht_ne (fun x => r x.1 x.2)
    have hR_pos : 0 < R := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => hr_pos x.1 x.2
    let L : Set ℂ := ⋃ x ∈ t, closedBall x.1 (2 * r x.1 x.2)
    refine ⟨R, L, hR_pos, ?_, ?_, ?_⟩
    · exact t.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (2 * r x.1 x.2)
    · intro y hy
      simp only [L, mem_iUnion, exists_prop] at hy
      rcases hy with ⟨x, _, hxy⟩
      exact hr_sub x.1 x.2 hxy
    · intro x hx y hy
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨z, hz, hxz⟩
      simp only [L, mem_iUnion, exists_prop]
      refine ⟨z, hz, ?_⟩
      have hRz : R ≤ r z.1 z.2 := Finset.inf'_le (fun w : K => r w.1 w.2) hz
      rw [mem_closedBall] at hy ⊢
      rw [mem_ball] at hxz
      calc dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
        _ ≤ R + r z.1 z.2 := add_le_add hy (le_of_lt hxz)
        _ ≤ 2 * r z.1 z.2 := by linarith

end OMA.P_mo_481624

theorem OMA.solution : type_of% @OMA.S_mo_481624.main := by
  open Metric Set Filter in
  refine ⟨OMA.P_mo_481624.cauchy_estimate, ?_⟩
  intro U f g hU hf hg hconv n K hK hKU
  rcases OMA.P_mo_481624.exists_compact_collar hU hK hKU with ⟨R, L, hR, hL, hLU, hcollar⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := ε * R ^ n / (2 * (n.factorial : ℝ))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hM_pos : 0 < M := by positivity
  have hev := (Metric.tendstoUniformlyOn_iff.mp (hconv L hL hLU)) M hM_pos
  filter_upwards [hev] with k hk x hx
  have hball_sub : closedBall x R ⊆ U := (hcollar x hx).trans hLU
  have hdiff_sub : DifferentiableOn ℂ (fun z => g z - f k z) (closedBall x R) :=
    (hg.mono hball_sub).sub ((hf k).mono hball_sub)
  have hbound : ∀ z ∈ sphere x R, ‖g z - f k z‖ ≤ M := by
    intro z hz
    have hzL : z ∈ L := hcollar x hx (sphere_subset_closedBall hz)
    have hlt := hk z hzL
    rw [dist_eq_norm] at hlt
    exact le_of_lt hlt
  have hest := OMA.P_mo_481624.cauchy_estimate x R M (fun z => g z - f k z) n hR hdiff_sub hbound
  have hcd_g : ContDiffAt ℂ n g x :=
    (hg.contDiffOn hU).contDiffAt (hU.mem_nhds (hKU hx))
  have hcd_f : ContDiffAt ℂ n (f k) x :=
    ((hf k).contDiffOn hU).contDiffAt (hU.mem_nhds (hKU hx))
  have hsub_eq : iteratedDeriv n (fun z => g z - f k z) x =
      iteratedDeriv n g x - iteratedDeriv n (f k) x :=
    iteratedDeriv_sub hcd_g hcd_f
  rw [dist_eq_norm, ← hsub_eq]
  calc ‖iteratedDeriv n (fun z => g z - f k z) x‖
      ≤ (n.factorial : ℝ) * M / R ^ n := hest
    _ = ε / 2 := by
        dsimp [M]
        field_simp [ne_of_gt hR, ne_of_gt hfac_pos]
    _ < ε := by linarith
