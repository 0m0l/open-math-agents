import OMAStatements.S_mo_64417
import Mathlib

/-!
The normalised eigenvector gives lam in the numerical range W, and every point of W has modulus
at most the operator norm. For δ > 0 write lam = |lam| u with |u| = 1 and set
p = lam + r u with r = ‖A‖ - |lam| + δ ≥ 0; then |p| = ‖A‖ + δ, so p is not in W. The segment
from lam to p is connected and meets W and its complement, so it meets the frontier of W at a
point q with dist lam q ≤ r. Letting δ → 0 gives the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A lam hx
  obtain ⟨x, hx0, hAx⟩ := hx
  have hbound : ∀ z ∈ OMA.S_mo_64417.numericalRange A, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨y, hy, rfl⟩
    have h1 := norm_inner_le_norm (𝕜 := ℂ) y (A y)
    have h2 := A.le_opNorm y
    rw [hy] at h1 h2
    linarith
  have hmem : lam ∈ OMA.S_mo_64417.numericalRange A := by
    obtain ⟨y, hy1, hAy⟩ : ∃ y, ‖y‖ = 1 ∧ A y = lam • y :=
      ⟨_, norm_smul_inv_norm (𝕜 := ℂ) hx0, by rw [map_smul, hAx, smul_comm]⟩
    refine ⟨y, hy1, ?_⟩
    rw [hAy, inner_smul_right, inner_self_eq_norm_sq_to_K, hy1]
    simp
  have hlam := hbound _ hmem
  refine _root_.le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A‖ - ‖lam‖ + δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨u, hu1, hlu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖lam‖ : ℂ) * u = lam :=
    ⟨_, Complex.norm_exp_ofReal_mul_I _, Complex.norm_mul_exp_arg_mul_I lam⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = lam + (r : ℂ) * u := ⟨_, rfl⟩
  have hpn : ‖p‖ = ‖lam‖ + r := by
    have hp' : p = ((‖lam‖ + r : ℝ) : ℂ) * u := by
      rw [hp, Complex.ofReal_add]
      linear_combination -hlu
    rw [hp', norm_mul, hu1, mul_one, Complex.norm_of_nonneg (by linarith [norm_nonneg lam])]
  have hpW : p ∉ OMA.S_mo_64417.numericalRange A := fun h => by
    have := hbound _ h
    linarith
  have hdist : dist lam p = r := by
    rw [dist_eq_norm, hp, show lam - (lam + (r : ℂ) * u) = -((r : ℂ) * u) by ring, norm_neg,
      norm_mul, hu1, mul_one, Complex.norm_of_nonneg hr0]
  obtain ⟨q, hqS, hqF⟩ : ∃ q ∈ segment ℝ lam p,
      q ∈ frontier (OMA.S_mo_64417.numericalRange A) := by
    by_contra hcon
    have hsub : segment ℝ lam p ⊆ interior (OMA.S_mo_64417.numericalRange A) ∪
        (closure (OMA.S_mo_64417.numericalRange A))ᶜ := by
      intro z hz
      by_cases h1 : z ∈ closure (OMA.S_mo_64417.numericalRange A)
      · left
        by_contra h2
        exact hcon ⟨z, hz, (Set.mem_sdiff z).2 ⟨h1, h2⟩⟩
      · right
        exact h1
    rcases (convex_segment lam p).isPreconnected.subset_or_subset isOpen_interior
      isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 interior_subset_closure) hsub with h | h
    · exact hpW (interior_subset (h (right_mem_segment ℝ lam p)))
    · exact h (left_mem_segment ℝ lam p) (subset_closure hmem)
  have hqball : q ∈ Metric.closedBall lam r :=
    (convex_closedBall lam r).segment_subset (Metric.mem_closedBall_self hr0)
      (Metric.mem_closedBall.2 (le_of_eq (by rw [dist_comm, hdist]))) hqS
  calc Metric.infDist lam (frontier (OMA.S_mo_64417.numericalRange A)) ≤ dist lam q :=
        Metric.infDist_le_dist_of_mem hqF
    _ ≤ r := by
        rw [dist_comm]
        exact Metric.mem_closedBall.1 hqball
    _ = ‖A‖ - ‖lam‖ + δ := hr
