import OMAStatements.S_mo_458640
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_458640.main := by
  intro n m r Ω A B hΩ hK _hmr hcoef f hf x hx
  obtain ⟨hcont, hdiff, hbd, heq⟩ := hf
  set g : (Fin n → ℝ) → ℝ := fun y => ∑ k, f y k * f y k with hgdef
  have hgc : ContinuousOn g (closure Ω) := by
    have hk : ∀ k, ContinuousOn (fun y => f y k) (closure Ω) := fun k =>
      (continuousOn_pi.1 hcont) k
    exact continuousOn_finsetSum _ (fun k _ => (hk k).mul (hk k))
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hgc
  have hgnn : ∀ y, 0 ≤ g y := fun y =>
    Finset.sum_nonneg (fun k _ => mul_self_nonneg (f y k))
  have hg0 : g x0 = 0 := by
    by_cases hfr : x0 ∈ frontier Ω
    · simp [hgdef, hbd x0 hfr]
    have hx0Ω : x0 ∈ Ω := by
      have : x0 ∈ interior Ω := by
        by_contra h
        exact hfr ⟨hx0, h⟩
      rwa [hΩ.interior_eq] at this
    have hdx : DifferentiableAt ℝ f x0 := hdiff.differentiableAt (hΩ.mem_nhds hx0Ω)
    have hdk : ∀ k, DifferentiableAt ℝ (fun y => f y k) x0 := fun k =>
      differentiableAt_pi.1 hdx k
    have hgd : HasFDerivAt g (∑ k, (f x0 k • fderiv ℝ (fun y => f y k) x0 +
        f x0 k • fderiv ℝ (fun y => f y k) x0)) x0 := by
      apply HasFDerivAt.fun_sum
      intro k _
      exact (hdk k).hasFDerivAt.mul (hdk k).hasFDerivAt
    have hlm : IsLocalMax g x0 := by
      filter_upwards [hΩ.mem_nhds hx0Ω] with y hy
      exact hmax (subset_closure hy)
    have hz := hlm.hasFDerivAt_eq_zero hgd
    set D : Fin n → Fin m → ℝ := fun j k => fderiv ℝ (fun y => f y k) x0 (Pi.single j 1)
      with hD
    have hzj : ∀ j, ∑ k, f x0 k * D j k = 0 := by
      intro j
      have := congrArg (fun T => T (Pi.single j 1)) hz
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.zero_apply] at this
      have h2 : ∑ k, f x0 k * D j k = (1/2) * ∑ k, (f x0 k * D j k + f x0 k * D j k) := by
        rw [Finset.sum_add_distrib]; ring
      rw [h2]
      simp only [hD]
      rw [this]; ring
    obtain ⟨L, a, hL, hpos⟩ := hcoef x0 hx0Ω
    have hE : ∀ i, (∑ j, ∑ k, A x0 i j k * D j k) + ∑ k, B x0 i k * f x0 k = 0 :=
      fun i => heq x0 hx0Ω i
    have h1 : ∀ l, ∑ j, a j * D j l + ∑ k, (∑ i, L l i * B x0 i k) * f x0 k = 0 := by
      intro l
      have h0 : ∑ i, L l i * ((∑ j, ∑ k, A x0 i j k * D j k) + ∑ k, B x0 i k * f x0 k)
          = 0 := by simp [hE]
      rw [← h0]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        have hk : ∀ k, ∑ i, L l i * (A x0 i j k * D j k) =
            (if l = k then a j else 0) * D j k := by
          intro k
          rw [← hL l j k, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        simp [hk]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact Finset.sum_congr rfl (fun i _ => by ring)
    have hS : ∑ l, f x0 l * ∑ j, a j * D j l = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ l, f x0 l * (a j * D j l) = a j * ∑ l, f x0 l * D j l := by
        intro j; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
      simp [this, hzj]
    have hQ : ∑ l, ∑ k, f x0 l * (∑ i, L l i * B x0 i k) * f x0 k = 0 := by
      have : ∀ l, ∑ k, f x0 l * (∑ i, L l i * B x0 i k) * f x0 k =
          - (f x0 l * ∑ j, a j * D j l) := by
        intro l
        have := h1 l
        have e : ∑ k, (∑ i, L l i * B x0 i k) * f x0 k = - ∑ j, a j * D j l := by linarith
        rw [neg_mul_eq_mul_neg, ← e, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      simp only [this, Finset.sum_neg_distrib, hS, neg_zero]
    by_contra hne
    have hf0 : f x0 ≠ 0 := by
      intro h; apply hne; simp [hgdef, h]
    have := hpos (f x0) hf0
    linarith
  have hgx : g x = 0 := le_antisymm (hg0 ▸ hmax hx) (hgnn x)
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (f x k))).1 hgx k
    (Finset.mem_univ _)
  simpa using this
