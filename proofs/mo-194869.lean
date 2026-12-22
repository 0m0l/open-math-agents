import OMAStatements.S_mo_194869
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_194869
open Set
namespace Proof_S_mo_194869
variable {n : ℕ} {f : E n → ℝ} {a : E n}

private lemma rises (h : Growth f a) {x : E n} (hx : x ≠ a) : f a < f x := by
  have h1 := h.2 (x-a) (sub_ne_zero.mpr hx) (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show (1:ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one) zero_lt_one
  simpa [add_comm a] using h1

private noncomputable def rad (f : E n → ℝ) (a x : E n) : E n :=
  ((f x - f a) / ‖x-a‖) • (x-a)

private lemma height (h : Growth f a) (x : E n) : ‖rad f a x‖ = f x - f a := by
  by_cases hx : x = a
  · simp [rad, hx]
  have hx0 := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hfx := sub_pos.mpr (rises h hx)
  rw [rad, norm_smul, Real.norm_of_nonneg (div_pos hfx hx0).le,
    div_mul_cancel₀ _ hx0.ne']

private lemma chartCont (h : Growth f a) : Continuous (rad f a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hf := h.1.continuous
  by_cases hx : x = a
  · subst x
    rw [ContinuousAt, show rad f a a = 0 by simp [rad], tendsto_zero_iff_norm_tendsto_zero]
    simpa [height h] using (hf.continuousAt (x := a)).tendsto.sub_const (f a)
  exact ((hf.continuousAt.sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const).norm
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))).smul (continuousAt_id.sub continuousAt_const)

private lemma inject (h : Growth f a) : Function.Injective (rad f a) := by
  intro x y e
  have he := congrArg norm e
  rw [height h, height h] at he
  have hf := sub_left_inj.mp he
  by_cases hx : x = a
  · subst x
    exact (by_contradiction fun ha => (rises h (Ne.symm ha)).ne hf)
  by_cases hy : y = a
  · subst y
    exact False.elim ((rises h hx).ne hf.symm)
  let u := (f x - f a) / ‖x-a‖
  let v := (f y - f a) / ‖y-a‖
  have hu : 0 < u := div_pos (sub_pos.mpr (rises h hx)) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hv : 0 < v := div_pos (sub_pos.mpr (rises h hy)) (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have ht : a + (u/v) • (x-a) = y := by
    rw [div_eq_inv_mul, mul_smul, show u • (x-a) = v • (y-a) from e,
      inv_smul_smul₀ hv.ne', add_comm, sub_add_cancel]
  have hi : u/v = 1 := by
    apply (h.2 (x-a) (sub_ne_zero.mpr hx)).injOn (show u/v ∈ Ici 0 from (div_pos hu hv).le)
      (show (1:ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one)
    simpa only [ht, one_smul, add_comm a (x-a), sub_add_cancel] using hf.symm
  rw [hi, one_smul, add_comm, sub_add_cancel] at ht
  exact ht

private lemma onto (h : Growth f a) : Function.Surjective (rad f a) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨a, by simp [rad, hy]⟩
  have hy0 := norm_pos_iff.mpr hy
  let L := f a + ‖y‖
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall a).mp
    (h.1.isCompact_preimage (isCompact_Icc (a := f a) (b := L))).isBounded
  let t := (|R| + 1) / ‖y‖
  have ht : 0 < t := div_pos (by positivity) hy0
  have hL : L ≤ f (a + t • y) := by
    by_contra! hc
    have hlow := h.2 y hy (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show t ∈ Ici 0 from ht.le) ht
    simp only [zero_smul, add_zero] at hlow
    have hdist := Metric.mem_closedBall.mp (hR (show a + t • y ∈ f ⁻¹' Icc (f a) L
      from ⟨hlow.le, hc.le⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      show t * ‖y‖ = |R| + 1 from div_mul_cancel₀ _ hy0.ne'] at hdist
    linarith [le_abs_self R]
  have hc : Continuous (fun s : ℝ => f (a + s • y)) :=
    h.1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨s, hs, hsL⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show L ∈ Icc (f (a + (0:ℝ) • y)) (f (a + t • y)) from
      ⟨by simp [L], hL⟩)
  change f (a + s • y) = f a + ‖y‖ at hsL
  have hs0 : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    simp only [zero_smul, add_zero] at hsL
    linarith)
  refine ⟨a + s • y, ?_⟩
  rw [rad, hsL, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hs0.le, smul_smul,
    show ‖y‖ / (s * ‖y‖) * s = 1 by field_simp, one_smul]

private lemma normal (h : Growth f a) :
    ∃ e : E n ≃ₜ E n, ∀ x, ‖e x‖ = f x - f a := by
  have hc := chartCont h
  have hp : IsProperMap (rad f a) := by
    apply isProperMap_of_comp_of_t2 hc (continuous_norm.add (continuous_const (y := f a)))
    have eq : (fun z : E n => ‖z‖ + f a) ∘ rad f a = f := by
      funext x
      simp [height h]
    change IsProperMap ((fun z : E n => ‖z‖ + f a) ∘ rad f a)
    rw [eq]
    exact h.1
  exact ⟨(Equiv.ofBijective _ ⟨inject h, onto h⟩).toHomeomorphOfContinuousClosed
    hc hp.isClosedMap, height h⟩

/-- In the two radial coordinates match the distinguished point by a reflection. -/
private lemma align {T : E n → ℝ} {b p : E n} {c : ℝ} (hf : Growth f a)
    (ht : Growth T b) (hc : 0 < c) (he : f p - f a = c * (T p - T b)) :
    ∃ φ : E n ≃ₜ E n, φ p = p ∧ ∀ x, f x - f a = c * (T (φ x) - T b) := by
  obtain ⟨e, hE⟩ := normal hf
  obtain ⟨g, hG⟩ := normal ht
  let D := g.trans (Homeomorph.smulOfNeZero c hc.ne')
  have hD (x : E n) : ‖D x‖ = c * (T x - T b) := by
    change ‖c • g x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hc.le, hG]
  have hp : ‖e p‖ = ‖D p‖ := by rw [hE, hD, he]
  let R := (ℝ ∙ (e p - D p))ᗮ.reflection
  have hR : R (e p) = D p := Submodule.reflection_sub hp
  refine ⟨(e.trans R.toHomeomorph).trans D.symm, ?_, ?_⟩
  · change D.symm (R (e p)) = p
    rw [hR, D.symm_apply_apply]
  · intro x
    change f x - f a = c * (T (D.symm (R (e x))) - T b)
    rw [← hD, D.apply_symm_apply, R.norm_map, hE]

private lemma vertical (r s : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ψ : ℝ ≃ₜ ℝ, ∀ z, ψ z = c * (z - s) + r := by
  refine ⟨((Homeomorph.addRight s).symm.trans
    (Homeomorph.smulOfNeZero c hc.ne')).trans (Homeomorph.addRight r), ?_⟩
  intro z
  change c * (z + -s) + r = _
  rw [sub_eq_add_neg]

end Proof_S_mo_194869
open Proof_S_mo_194869

theorem OMA.solution : type_of% @OMA.S_mo_194869.main := by
  constructor
  · intro n f a _ hf h p
    obtain ⟨k, b, ht, hmin⟩ := h p
    let T := jet f p k
    have ratio : ∃ c : ℝ, 0 < c ∧ f p - f a = c * (T p - T b) := by
      by_cases ha : p = a
      · have hb := hmin.mp ha
        exact ⟨1, zero_lt_one, by rw [← ha, ← hb, sub_self, sub_self, mul_zero]⟩
      · have hf0 := sub_pos.mpr (rises hf ha)
        have ht0 : 0 < T p - T b := sub_pos.mpr (rises ht (mt hmin.mpr ha))
        exact ⟨_, div_pos hf0 ht0, (div_mul_cancel₀ _ ht0.ne').symm⟩
    obtain ⟨c, hc, he⟩ := ratio
    obtain ⟨φ, hp, hφ⟩ := align hf ht hc he
    obtain ⟨ψ, hψ⟩ := vertical (f a) (T b) hc
    refine ⟨k, φ, ψ, hp, fun x => ?_⟩
    rw [hψ, ← hφ, sub_add_cancel]
  · intro n U f _ _ _ h p hp
    obtain ⟨k, F, a, b, c, S, hF, ht, hc, he, hS, hm, hband, hlocal⟩ := h p hp
    obtain ⟨φ, hφp, hφ⟩ := align hF ht hc he
    obtain ⟨ψ, hψ⟩ := vertical (F a) (jet f p k b) hc
    let V := {x | F x - F a ∈ S}
    have ho : IsOpen V := hS.preimage (hF.1.continuous.sub continuous_const)
    have hs : V ⊆ U := fun x hx => (hlocal x hx).1
    have hv (x : E n) : x ∈ V ↔ φ x ∈ V := by
      change F x - F a ∈ S ↔ F (φ x) - F a ∈ S
      rw [hband (φ x), hφ]
    let Φ : V ≃ₜ V := φ.subtype (p := (· ∈ V)) (q := (· ∈ V)) hv
    refine ⟨k, V, ho, hm, hs, Φ, ψ, Subtype.ext hφp, ?_⟩
    intro x
    change f x = ψ (jet f p k (φ x))
    rw [← (hlocal x x.property).2, hψ, ← hφ, sub_add_cancel]
