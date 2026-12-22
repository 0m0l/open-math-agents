import OMAStatements.S_mo_384321
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Interval.Set.Infinite

-- Credit: @NotAnonymous33

/-!
# A finite number of corner faces cannot account for independent evaluations

Source: Somnath Basu, https://mathoverflow.net/questions/384321.

At the constant zero map, every point evaluation is minimized. A
two-sided variation tangent to all the faces therefore has derivative
zero under every evaluation. But k+1 nonnegative polynomial rays
distinguish k+1 prescribed points of the interval independently.
The first derivatives of their lifts would give k+1 linearly
independent vectors in the space of k face coordinates.
-/

namespace Obstruction

open OMA.S_mo_384321 Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {p : ℝ≥0∞} {l : Fin k → E →L[ℝ] ℝ} {f : E → I → ℝ}

set_option maxHeartbeats 700000 in
lemma admissible (p : ℝ≥0∞) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hb : ∀ x : I, u x.val ∈ Set.Icc (0 : ℝ) 1) : (fun x : I => u x.val) ∈ maps p := by
  refine ⟨hb, deriv u, ?_, ?_⟩
  · have hc := hu.continuous_deriv_one
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    apply MemLp.mono_exponent _ (show p ≤ ⊤ from le_top)
    apply memLp_top_of_bound hc.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx using hC x hx
  · intro x
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := x.val) (f := u) (f' := deriv u)
      (fun y _ => (hu.differentiable one_ne_zero y).hasDerivAt)
      (hu.continuous_deriv_one.intervalIntegrable _ _)
    change u x.val = u 0 + _
    rw [eq]
    ring

def test {m : ℕ} (a : Fin m ↪ I) (i : Fin m) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (t - (a j).val)^2

set_option maxHeartbeats 700000 in
lemma tests (p : ℝ≥0∞) {m : ℕ} (a : Fin m ↪ I) (i : Fin m) :
    (fun x : I => test a i x.val) ∈ maps p ∧ test a i (a i).val ≠ 0 ∧
    ∀ j, j ≠ i → test a i (a j).val = 0 := by
  refine ⟨admissible p _ ?_ ?_, ?_, ?_⟩
  · unfold test
    apply contDiff_prod
    intro j _
    fun_prop
  · intro x
    refine ⟨Finset.prod_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    apply Finset.prod_le_one (fun _ _ => sq_nonneg _)
    intro j _
    have h := x.property
    have g := (a j).property
    have h₁ : 0 ≤ 1 - (x.val - (a j).val) := by linarith [h.2,g.1]
    have h₂ : 0 ≤ 1 + (x.val - (a j).val) := by linarith [g.2,h.1]
    nlinarith [mul_nonneg h₁ h₂]
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he =>
      (Finset.mem_erase.mp hj).1 (a.injective (Subtype.ext he.symm))))
  · intro j hj
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    simp

def diff (f : E → I → ℝ) (x : I) := fderiv ℝ (fun z => f z x) 0

set_option maxHeartbeats 700000 in
lemma invisible (h₀ : f 0 = 0) (hf : ∀ x, DifferentiableAt ℝ (fun z => f z x) 0)
    (hm : ∀ᶠ z in 𝓝 (0 : E), z ∈ corner l → f z ∈ maps p)
    (v : E) (hv : ∀ j, l j v = 0) (x : I) : diff f x v = 0 := by
  let c : ℝ → E := fun t => t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hz : c 0 = 0 := zero_smul _ _
  have hd : HasDerivAt (fun t => f (c t) x) (diff f x v) 0 :=
    (hf x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hz.symm
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  have h : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [hz] using hc.continuousAt.tendsto
  filter_upwards [h.eventually hm] with t ht
  have hct : c t ∈ corner l := by
    intro j
    simp [c,hv]
  change f (c 0) x ≤ f (c t) x
  rw [hz,h₀]
  exact ((ht hct).1 x).1

set_option maxHeartbeats 700000 in
lemma visible (hf : ∀ x, DifferentiableAt ℝ (fun z => f z x) 0)
    {u : I → ℝ} {c : ℝ → E} {v : E} (hz : c 0 = 0)
    (hc : HasDerivWithinAt c v (Set.Ici 0) 0)
    (he : ∀ᶠ s in 𝓝[≥] 0, c s ∈ corner l ∧ ∀ x, f (c s) x = s * u x)
    (x : I) : diff f x v = u x := by
  have hd : HasDerivWithinAt (fun s => f (c s) x) (diff f x v) (Set.Ici 0) 0 :=
    (hf x).hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hc hz.symm
  have h : HasDerivWithinAt (fun s : ℝ => s * u x) (diff f x v) (Set.Ici 0) 0 := by
    apply hd.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
    filter_upwards [he] with s hs using (hs.2 x).symm
  have ht : HasDerivAt (fun s : ℝ => s * u x) (u x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u x)
  exact (h.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (ht.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

set_option maxHeartbeats 700000 in
lemma obstruction (h₀ : f 0 = 0)
    (hf : ∀ x, DifferentiableAt ℝ (fun z => f z x) 0)
    (hm : ∀ᶠ z in 𝓝 (0 : E), z ∈ corner l → f z ∈ maps p)
    (lift : ∀ u ∈ maps p, ∃ (c : ℝ → E) (v : E), c 0 = 0 ∧
      HasDerivWithinAt c v (Set.Ici 0) 0 ∧
      ∀ᶠ s in 𝓝[≥] 0, c s ∈ corner l ∧ ∀ x, f (c s) x = s * u x) : False := by
  have : Infinite I := Set.Icc.infinite (show (0:ℝ) < 1 from zero_lt_one)
  let a : Fin (k+1) ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  have hits (i : Fin (k+1)) : ∃ v : E, ∀ x : I, diff f x v = test a i x.val := by
    obtain ⟨c,v,hz,hc,he⟩ := lift _ (tests p a i).1
    exact ⟨v, visible hf hz hc he⟩
  choose v hv using hits
  let W : Fin (k+1) → Fin k → ℝ := fun i j => l j (v i)
  have hind : LinearIndependent ℝ W := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb m
    let y := ∑ i, b i • v i
    have hy : ∀ j, l j y = 0 := by
      intro j
      have eq := congrFun hb j
      simpa [y, W, Finset.sum_apply] using eq
    have hz := invisible h₀ hf hm y hy (a m)
    change diff f (a m) (∑ i, b i • v i) = 0 at hz
    rw [map_sum, Finset.sum_eq_single m] at hz
    · rw [map_smul, hv, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right (tests p a m).2.1
    · intro j _ hne
      rw [map_smul, hv, (tests p a j).2.2 m (Ne.symm hne), smul_zero]
    · simp
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

end
end Obstruction

theorem OMA.solution : type_of% @OMA.S_mo_384321.main := by
  intro p _ E _ _ k l f h₀ hf hm lift
  exact Obstruction.obstruction h₀ hf hm lift
