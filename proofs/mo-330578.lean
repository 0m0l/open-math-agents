import OMAStatements.S_mo_330578
import Mathlib

/-!
# Proof for MathOverflow 330578: Constrained dynamical system counterexample

Proves all seven conjuncts of `OMA.S_mo_330578.main` for the planar ODE
`x' = -x`, `y' = -y - x²` with constraint manifold `M = {p | p.2 = 0}`:
1. Initial condition `orbit 0 p = p` and explicit `HasDerivAt` along `field`.
2. Global convergence `orbit t p → (0, 0)` as `t → ∞`.
3. Every equilibrium and every forward-invariant compact set lies in `M`
   (by bounding `|q.1|` and `|q.2 - q.1²|` on `K` and letting `t → ∞`).
4. No `M`-valued decoder can reproduce `orbit t (1, 0)` for `t > 0`, since
   `(orbit 1 (1, 0)).2 = exp (-1) * (exp (-1) - 1) < 0`.
-/

open OMA.S_mo_330578

/-- Verifies the ODE trajectories, invariant-set containment, and non-decodability onto `M`. -/
theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ext <;> simp [orbit]
  · intro p t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have he0 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      exact he0.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ => (orbit s p).1) ((field (orbit t p)).1) t :=
      (he.mul_const p.1).congr_deriv (by simp [field, orbit])
    have h2 : HasDerivAt (fun s : ℝ => (orbit s p).2) ((field (orbit t p)).2) t :=
      ((he.mul_const (p.2 - p.1 ^ 2)).add ((he.mul_const p.1).pow 2)).congr_deriv
        (by simp only [field, orbit]; ring)
    exact h1.prodMk h2
  · intro p
    have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have h1 : Filter.Tendsto (fun t : ℝ => (orbit t p).1) Filter.atTop (nhds 0) := by
      simpa [orbit] using h0.mul_const p.1
    have h2 : Filter.Tendsto (fun t : ℝ => (orbit t p).2) Filter.atTop (nhds 0) := by
      simpa [orbit] using (h0.mul_const (p.2 - p.1 ^ 2)).add ((h0.mul_const p.1).pow 2)
    exact h1.prodMk_nhds h2
  · rfl
  · intro p hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [field, Prod.fst_zero, Prod.snd_zero] at h1 h2
    change p.2 = 0
    have hp1 : p.1 = 0 := by linarith
    rw [hp1] at h2
    linarith
  · intro K hKcomp hKinv p hpK
    let φ : Plane → ℝ := fun q => |q.1| + |q.2 - q.1 ^ 2|
    have hφ : Continuous φ :=
      continuous_abs.comp continuous_fst |>.add
        (continuous_abs.comp (continuous_snd.sub (continuous_fst.pow 2)))
    obtain ⟨q₀, _, hq₀max⟩ := hKcomp.exists_isMaxOn ⟨p, hpK⟩ hφ.continuousOn
    let R : ℝ := φ q₀
    have hbound1 : ∀ t : ℝ, 0 ≤ t → |p.1| ≤ Real.exp (-t) * R := by
      intro t ht
      have hpin : p ∈ orbit t '' K := (hKinv t ht).symm ▸ hpK
      obtain ⟨q, hqK, rfl⟩ := hpin
      have hqR : |q.1| ≤ R := le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hq₀max hqK)
      calc
        |(orbit t q).1| = Real.exp (-t) * |q.1| := by
          simp [orbit, abs_mul, abs_of_pos (Real.exp_pos (-t))]
        _ ≤ Real.exp (-t) * R := mul_le_mul_of_nonneg_left hqR (Real.exp_pos (-t)).le
    have hbound2 : ∀ t : ℝ, 0 ≤ t → |p.2 - p.1 ^ 2| ≤ Real.exp (-t) * R := by
      intro t ht
      have hpin : p ∈ orbit t '' K := (hKinv t ht).symm ▸ hpK
      obtain ⟨q, hqK, rfl⟩ := hpin
      have hqR : |q.2 - q.1 ^ 2| ≤ R :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hq₀max hqK)
      have hdiff : (orbit t q).2 - (orbit t q).1 ^ 2 = Real.exp (-t) * (q.2 - q.1 ^ 2) := by
        simp [orbit]
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      exact mul_le_mul_of_nonneg_left hqR (Real.exp_pos (-t)).le
    have h0R : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * R) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const R
    have hp1_le : |p.1| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h0R (Filter.eventually_atTop.mpr ⟨0, hbound1⟩)
    have hp2_le : |p.2 - p.1 ^ 2| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h0R (Filter.eventually_atTop.mpr ⟨0, hbound2⟩)
    have hp1 : p.1 = 0 := abs_nonpos_iff.mp hp1_le
    have hp2' : p.2 - p.1 ^ 2 = 0 := abs_nonpos_iff.mp hp2_le
    change p.2 = 0
    rw [hp1] at hp2'
    linarith
  · rintro ⟨decode, init, evolve, hdec, horb⟩
    have hM := hdec (evolve 1 (init (1, 0)))
    rw [horb (1, 0) rfl 1 zero_le_one] at hM
    change (orbit 1 (1, 0)).2 = 0 at hM
    dsimp only [orbit] at hM
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
