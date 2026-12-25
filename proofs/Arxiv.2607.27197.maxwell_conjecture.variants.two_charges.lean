import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! Shorter proof that two nonzero point charges in `ℝ³` have at most one equilibrium. -/

open InnerProductSpace Arxiv.«2607.27197»
open scoped RealInnerProductSpace Gradient

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma hasGrad (q : ℝ) (a x : E3) (h : x ≠ a) :
    HasGradientAt (fun y : E3 => q / dist y a) ((-q / ‖x - a‖ ^ 3) • (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hd : HasFDerivAt (fun y : E3 => ‖y - a‖) (‖x - a‖⁻¹ • innerSL ℝ (x - a)) x := by
    convert! (by simpa using ((hasFDerivAt_id x).sub_const a).norm_sq :
      HasFDerivAt (fun y : E3 => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x).sqrt
      (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; field_simp; norm_num
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  ext v; simp [div_eq_mul_inv]; field_simp [hn]

private lemma eq_bal (q : Fin 2 → ℝ) (a : Fin 2 → E3) {x : E3} (hx : x ∈ equilibria q a) :
    (q 0 / ‖x - a 0‖ ^ 3) • (x - a 0) + (q 1 / ‖x - a 1‖ ^ 3) • (x - a 1) = 0 := by
  have h0 := hasGrad (q 0) (a 0) x fun h => hx.1 ⟨0, h.symm⟩
  have h1 := hasGrad (q 1) (a 1) x fun h => hx.1 ⟨1, h.symm⟩
  have hf : potential q a = (fun y => q 0 / dist y (a 0)) + (fun y => q 1 / dist y (a 1)) := by
    funext y; exact Fin.sum_univ_two _
  have hd : HasGradientAt (potential q a)
      ((-q 0 / ‖x - a 0‖ ^ 3) • (x - a 0) + (-q 1 / ‖x - a 1‖ ^ 3) • (x - a 1)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (by rw [hf, map_add]; exact h0.hasFDerivAt.add h1.hasFDerivAt)
  simpa only [neg_div, neg_smul, ← neg_add, neg_eq_zero] using hd.gradient.symm.trans hx.2

theorem OMA.solution : type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges := by
  intro q a ha hq
  rw [Set.encard_le_one_iff]
  intro x y hx hy
  have ne0 : ∀ {z}, z ∈ equilibria q a → ∀ j, ‖z - a j‖ ≠ 0 := fun hz j =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz.1 ⟨j, h.symm⟩)
  have ratio : ∀ {z}, z ∈ equilibria q a → (‖z - a 1‖ / ‖z - a 0‖) ^ 2 = |q 1| / |q 0| := by
    intro z hz
    have h0 := ne0 hz 0; have h1 := ne0 hz 1
    have hn := congrArg norm (eq_neg_iff_add_eq_zero.mpr (eq_bal q a hz))
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_div, abs_pow, abs_norm] at hn
    have hq0 : |q 0| ≠ 0 := abs_ne_zero.mpr (hq 0)
    field_simp [h0, h1, hq0] at hn ⊢
    nlinarith only [hn]
  have hr : ‖x - a 1‖ / ‖x - a 0‖ = ‖y - a 1‖ / ‖y - a 0‖ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp ((ratio hx).trans (ratio hy).symm)
  have lin : ∀ {z}, z ∈ equilibria q a →
      z - a 1 = (-(q 0 / q 1) * (‖z - a 1‖ / ‖z - a 0‖) ^ 3) • (z - a 0) := by
    intro z hz
    have h0 := ne0 hz 0; have h1 := ne0 hz 1
    have ht : q 1 / ‖z - a 1‖ ^ 3 ≠ 0 := div_ne_zero (hq 1) (pow_ne_zero 3 h1)
    have h1eq : (q 1 / ‖z - a 1‖ ^ 3) • (z - a 1) = -((q 0 / ‖z - a 0‖ ^ 3) • (z - a 0)) :=
      eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using eq_bal q a hz)
    have h' := congrArg (fun u : E3 => (q 1 / ‖z - a 1‖ ^ 3)⁻¹ • u) h1eq
    simp only [smul_smul, inv_mul_cancel₀ ht, one_smul, ← neg_smul] at h'
    exact h'.trans (congrArg (· • (z - a 0)) (by field_simp [h0, h1, hq 1]))
  let k := -(q 0 / q 1) * (‖x - a 1‖ / ‖x - a 0‖) ^ 3
  have hxv : x - a 1 = k • (x - a 0) := lin hx
  have hyv : y - a 1 = k • (y - a 0) := by dsimp [k]; rw [hr]; exact lin hy
  have hk1 : 1 - k ≠ 0 := sub_ne_zero.mpr fun h =>
    ha.ne (by decide : (0 : Fin 2) ≠ 1) (by simpa [← h] using hxv : a 1 = a 0).symm
  have hz : (1 - k) • (x - y) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    calc x - y = (x - a 1) - (y - a 1) := by abel
      _ = k • (x - a 0) - k • (y - a 0) := by rw [hxv, hyv]
      _ = k • (x - y) := by rw [← smul_sub]; congr 1; abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hk1)
