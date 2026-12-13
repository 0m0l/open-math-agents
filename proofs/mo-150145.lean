import OMAStatements.S_mo_150145
import Mathlib

namespace OMA.H150145
open OMA.S_mo_150145 Set

variable {n : ℕ}

lemma B_cont (M : Matrix (Fin n) (Fin n) ℝ) : Continuous fun z : State n => B M z z := by
  unfold B; fun_prop

lemma B_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (z : State n) :
    B M (c • z) (c • z) = c ^ 2 * B M z z := by
  simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma B_zero (M : Matrix (Fin n) (Fin n) ℝ) : B M 0 0 = 0 := by simp [B]

lemma hasDeriv_V (M : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → State n) (u : State n) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => x s i) (u i) t) :
    HasDerivAt (fun s => B M (x s) (x s)) (B M u (x t) + B M (x t) u) t := by
  have hij : ∀ i j, HasDerivAt (fun s => x s i * M i j * x s j)
      (u i * M i j * x t j + x t i * M i j * u j) t := by
    intro i j
    exact (((h i).mul_const (M i j)).mul (h j)).congr_deriv (by ring)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hij i j
  unfold B
  refine h2.congr_deriv ?_
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]

lemma lower (M : Matrix (Fin n) (Fin n) ℝ) [NeZero n] (hpos : ∀ x ≠ 0, 0 < B M x x) :
    ∃ l : ℝ, 0 < l ∧ ∀ z : State n, l * ‖z‖ ^ 2 ≤ B M z z := by
  have hK : IsCompact (Metric.sphere (0 : State n) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : State n) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, pi_norm_const]; simp
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (B_cont M).continuousOn
  have hz0ne : z0 ≠ 0 := by
    intro e; rw [e, mem_sphere_zero_iff_norm, norm_zero] at hz0; exact zero_ne_one hz0
  refine ⟨B M z0 z0, hpos z0 hz0ne, fun z => ?_⟩
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, B_zero, norm_zero]; simp
  · have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
    set u := ‖z‖⁻¹ • z with hu
    have hus : u ∈ Metric.sphere (0 : State n) 1 := by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz.ne']
    have hzu : z = ‖z‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]
    have hm : B M z0 z0 ≤ B M u u := hmin hus
    rw [hzu, B_smul, norm_smul, norm_norm, (show ‖u‖ = 1 from mem_sphere_zero_iff_norm.1 hus), mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg ‖z‖)]

end OMA.H150145

open OMA.H150145 OMA.S_mo_150145 Set in
theorem OMA.solution : type_of% @OMA.S_mo_150145.main := by
  intro n _ M A R hR hsym hpos hder ε hε
  obtain ⟨l, hl, hlow⟩ := lower M hpos
  set ρ := min ε R / 2 with hρ
  have hm : 0 < min ε R := lt_min hε hR
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hρε : ρ < ε := by rw [hρ]; linarith [min_le_left ε R]
  have hρR : ρ < R := by rw [hρ]; linarith [min_le_right ε R]
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1 (B_cont M).continuousAt (l * ρ ^ 2) (by positivity)
  refine ⟨δ, hδ, fun T x hT hcont hx hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  set S := Icc 0 T ∩ x ⁻¹' {z | ρ ≤ ‖z‖} with hS
  have hSc : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le continuous_const continuous_norm)
  have hTS : T ∈ S := ⟨⟨hT, le_rfl⟩, by show ρ ≤ ‖x T‖; linarith⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem ⟨T, hTS⟩ hbdd
  have hτT : τ ≤ T := csInf_le hbdd hTS
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hbefore : ∀ t, 0 ≤ t → t < τ → ‖x t‖ < ρ := by
    intro t h0 ht
    by_contra hh
    push Not at hh
    have hmem : t ∈ S := ⟨⟨h0, by linarith⟩, hh⟩
    have := csInf_le hbdd hmem
    linarith
  have hanti : AntitoneOn (fun s => B M (x s) (x s)) (Icc 0 τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (f' := fun t => B M ((A (x t)).mulVec (x t)) (x t) + B M (x t) ((A (x t)).mulVec (x t)))
    · exact (B_cont M).comp_continuousOn (hcont.mono (Icc_subset_Icc le_rfl hτT))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDeriv_V M x _ t (hx t ⟨ht.1, lt_of_lt_of_le ht.2 hτT⟩)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hn : ‖x t‖ < R := by linarith [hbefore t ht.1.le ht.2]
      rcases eq_or_ne (x t) 0 with h0 | h0
      · simp only [h0, Matrix.mulVec_zero, B_zero, add_zero, le_refl]
      · exact (hder (x t) hn (x t) h0).le
  have h1 : B M (x τ) (x τ) ≤ B M (x 0) (x 0) := hanti ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  have h2 : B M (x 0) (x 0) < l * ρ ^ 2 := by
    have := hδV (x := x 0) (by rwa [dist_zero_right])
    rw [B_zero, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have h3 : l * ρ ^ 2 ≤ B M (x τ) (x τ) := by
    have := hlow (x τ)
    have hρτ : ρ ≤ ‖x τ‖ := hτS.2
    have hsq := pow_le_pow_left₀ hρpos.le hρτ 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hl.le]
  linarith
