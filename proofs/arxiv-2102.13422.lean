import OMAStatements.S_arxiv_2102_13422
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422.main := by
  intro p μ f hp2 hp6 hμ hf _ hf2 hf3
  refine ⟨hμ, ?_, hp6⟩
  set F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, f s with hFdef
  have hFd : ∀ u, HasDerivAt F (f u) u := fun u =>
    (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hμ0 : 0 < μ := by linarith
  -- g u = F u * u ^ (-μ) is monotone on [1, ∞)
  have hgd : ∀ u : ℝ, 0 < u → HasDerivAt (fun x => F x * x ^ (-μ))
      (f u * u ^ (-μ) + F u * (-μ * u ^ (-μ - 1))) u := by
    intro u hu
    exact (hFd u).mul (Real.hasDerivAt_rpow_const (Or.inl hu.ne'))
  have hmono : MonotoneOn (fun x => F x * x ^ (-μ)) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hgd x (by simp at hx; linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hgd x (by simp at hx; linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by simp at hx; linarith
      rw [(hgd x hx0).deriv]
      have h1 : x ^ (-μ) = x * x ^ (-μ - 1) := by
        rw [show -μ = 1 + (-μ - 1) by ring, Real.rpow_add hx0, Real.rpow_one]
        ring_nf
      have h3 := (hf3 x hx0.ne').1
      have hpos : 0 < x ^ (-μ - 1) := Real.rpow_pos_of_pos hx0 _
      rw [h1]
      have : 0 ≤ x ^ (-μ - 1) * (x * f x - μ * F x) :=
        mul_nonneg hpos.le (by simp only [hFdef]; linarith)
      linarith [this]
  have hF1 : 0 < F 1 := by
    have := (hf3 1 one_ne_zero).2
    exact pos_of_mul_pos_right this hμ0.le
  -- lower bound F 1 * u^μ ≤ F u for u ≥ 1
  have hlow : ∀ u : ℝ, 1 ≤ u → F 1 * u ^ μ ≤ F u := by
    intro u hu
    have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp only [Real.one_rpow, mul_one] at h
    have hu0 : 0 < u := by linarith
    have : F u * u ^ (-μ) * u ^ μ = F u := by
      rw [mul_assoc, ← Real.rpow_add hu0]; simp
    calc F 1 * u ^ μ ≤ F u * u ^ (-μ) * u ^ μ :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hu0.le _)
      _ = F u := this
  -- upper bound from (f2)
  obtain ⟨C, hC⟩ := hf2
  rw [eventually_map, cocompact_eq_atBot_atTop, eventually_sup] at hC
  obtain ⟨R, hR⟩ := eventually_atTop.1 hC.2
  have hup : ∀ u : ℝ, max R 1 ≤ u → μ * F u ≤ C * u ^ p := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
    have hu0 : 0 < u := by linarith
    have hb := hR u (le_trans (le_max_left _ _) hu)
    rw [abs_of_pos hu0] at hb
    have hpp : 0 < u ^ (p - 1) := Real.rpow_pos_of_pos hu0 _
    rw [div_le_iff₀ hpp] at hb
    have h3 := (hf3 u hu0.ne').1
    have : u * f u ≤ u * (C * u ^ (p - 1)) :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hu0.le)
        (mul_le_mul_of_nonneg_left hb hu0.le)
    have he : u * (C * u ^ (p - 1)) = C * u ^ p := by
      rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu0, Real.rpow_one]
      ring_nf
    simp only [hFdef] at h3 ⊢
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have hd : 0 < μ - p := by linarith
  have ht := tendsto_rpow_atTop hd
  obtain ⟨u, hu1, hu2⟩ :=
    ((ht.eventually_gt_atTop (C / (μ * F 1))).and (eventually_ge_atTop (max R 1))).exists
  have hu0 : 0 < u := by linarith [le_max_right R 1]
  have hA := hlow u (le_trans (le_max_right _ _) hu2)
  have hB := hup u hu2
  have hpu : 0 < u ^ p := Real.rpow_pos_of_pos hu0 _
  have hsplit : u ^ μ = u ^ (μ - p) * u ^ p := by
    rw [← Real.rpow_add hu0]; ring_nf
  have hk : 0 < μ * F 1 := mul_pos hμ0 hF1
  rw [div_lt_iff₀ hk] at hu1
  have : μ * (F 1 * u ^ μ) ≤ C * u ^ p := le_trans (mul_le_mul_of_nonneg_left hA hμ0.le) hB
  rw [hsplit] at this
  nlinarith [mul_lt_mul_of_pos_right hu1 hpu]
