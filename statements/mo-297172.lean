import Mathlib

/-!
# What are the possible $L^{\infty}$ closures of an integration-invariant linear subspace of $C([0,1],\mathbb{R})$?

Source: https://mathoverflow.net/questions/297172
Credit: @bufoproover

Let S be a real linear subspace of the continuous real-valued functions on
[0,1], not assumed closed. Suppose that S is invariant under integration from
0: if g belongs to S, then so does Tg, where (Tg)(x) is the integral of g from
0 to x. The integral is taken with respect to Lebesgue measure. To use the
interval integral on ℝ, extend g constantly beyond each endpoint; this does
not change the integral for any x in [0,1].

The real polynomial functions give an example whose closure is the whole
space, by the Weierstrass approximation theorem. Are there any closures other
than the spaces of continuous functions that vanish pointwise on some initial
segment I = [0,a) or I = [0,a], with 0 ≤ a ≤ 1? The answer stated here is no.
The initial segments are taken in [0,1]: at a = 0 the first form is empty and
the second is the singleton {0}. Closure is taken in the uniform topology,
since the uniform norm and the Lebesgue essential-supremum norm agree on
continuous functions on [0,1].
-/

namespace OMA.S_mo_297172

open MeasureTheory

abbrev IntervalMap := ContinuousMap unitInterval ℝ

noncomputable def T (g : IntervalMap) : IntervalMap := by
  letI : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let h : ContinuousMap ℝ ℝ :=
    ContinuousMap.IccExtendCM (a := (0 : ℝ)) (b := 1) g
  have hh (a b : ℝ) : IntervalIntegrable (fun t : ℝ => h t) volume a b :=
    h.continuous.intervalIntegrable a b
  exact
    { toFun := fun x => ∫ t in (0 : ℝ)..(x : ℝ), h t
      continuous_toFun :=
        (intervalIntegral.continuous_primitive hh 0).comp continuous_subtype_val }

theorem main : ∀ (S : Submodule ℝ IntervalMap),
    (∀ g ∈ S, T g ∈ S) →
    ∃ (a : unitInterval) (I : Set unitInterval),
      (I = Set.Iio a ∨ I = Set.Iic a) ∧
        closure (S : Set IntervalMap) = {f | ∀ x ∈ I, f x = 0} := by
  sorry

end OMA.S_mo_297172
