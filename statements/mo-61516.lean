import Mathlib

/-!
# Real points of the line bundles O(m) on the projective line
Source: https://mathoverflow.net/questions/61516

The asker considers the real realization functor (real points with the Euclidean topology)
and asks whether it sends algebraic vector bundles to real topological vector bundles; then,
for X = ℙ¹, whether the line bundles O(m) are sent to the trivial line bundle when m is even
and to the Möbius bundle when m is odd.

We prove that this is the case, as a statement about honest topological vector bundles.

* The real projective line ℙ¹(ℝ) is Mathlib's `OnePoint ℝ` (the one-point compactification of
  ℝ); `OnePoint.equivProjectivization` identifies the point t with [t : 1] and ∞ with [1 : 0].
* The real realization of O(m) is the real line bundle given by the standard algebraic gluing
  of O(m): on U₁ = {x₁ ≠ 0} (the points t ≠ ∞, affine coordinate t = x₀/x₁) the sheaf O(m) is
  free on x₁^m, on U₀ = {x₀ ≠ 0} (the points ≠ 0, including ∞) it is free on x₀^m, and
  x₀^m = t^m x₁^m on the overlap. A fibre coordinate z₀ relative to x₀^m therefore becomes
  z₁ = t^m z₀ relative to x₁^m. Taking real points gives the Mathlib `VectorBundleCore` `O m`
  below (chart `true` is U₁, chart `false` is U₀, transition functions `trans m`); its total
  space carries Mathlib's vector bundle topology.
* The Möbius bundle is the tautological line bundle of ℝℙ¹:
  `Mob = {(x, v) ∈ ℙ¹(ℝ) × ℝ² | v lies on the line x}`, with the subspace topology.
* `IsTrivial m`: there is a homeomorphism of the total space of `O m` onto ℙ¹(ℝ) × ℝ, over
  ℙ¹(ℝ) and linear on fibres. `IsMobius m`: the same with target `Mob`.

Main theorem: for every integer m, the real realization of O(m) is trivial if and only if m is
even, and it is isomorphic to the Möbius bundle if and only if m is odd.
-/

namespace OMA.S_mo_61516

open Bundle

/-- Transition factor of `O(m)` from the frame of chart `i` to the frame of chart `j`
(chart `true`: the points t ≠ ∞, frame x₁^m; chart `false`: the points t ≠ 0, frame x₀^m). -/
noncomputable def trans (m : ℤ) : Bool → Bool → OnePoint ℝ → ℝ
  | false, true, x => x.elim 1 (fun t => t ^ m)
  | true, false, x => x.elim 1 (fun t => t ^ (-m))
  | _, _, _ => 1

/-- The two affine charts of ℙ¹(ℝ). -/
def chart : Bool → Set (OnePoint ℝ)
  | true => {OnePoint.infty}ᶜ
  | false => {((0 : ℝ) : OnePoint ℝ)}ᶜ

/-- The real realization of the line bundle O(m) on ℙ¹, as a Mathlib vector bundle core. -/
noncomputable def O (m : ℤ) : VectorBundleCore ℝ (OnePoint ℝ) ℝ Bool where
  baseSet := chart
  isOpen_baseSet i := by cases i <;> exact isOpen_compl_singleton
  indexAt x := x.elim false (fun _ => true)
  mem_baseSet_at x := by
    induction x using OnePoint.rec with
    | infty => simp [chart]
    | coe t => simp [chart]
  coordChange i j x := trans m i j x • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by cases i <;> simp [trans]
  continuousOn_coordChange i j := by
    refine ContinuousOn.smul (f := fun x => trans m i j x)
      (g := fun _ => ContinuousLinearMap.id ℝ ℝ) ?_ continuousOn_const
    cases i <;> cases j
    · show ContinuousOn (fun _ => (1 : ℝ)) _
      exact continuousOn_const
    · intro x hx
      apply ContinuousAt.continuousWithinAt
      induction x using OnePoint.rec with
      | infty => simp [chart] at hx
      | coe t =>
        have ht : t ≠ 0 := by simp_all [chart]
        rw [OnePoint.continuousAt_coe]
        exact continuousAt_zpow₀ t m (Or.inl ht)
    · intro x hx
      apply ContinuousAt.continuousWithinAt
      induction x using OnePoint.rec with
      | infty => simp [chart] at hx
      | coe t =>
        have ht : t ≠ 0 := by simp_all [chart]
        rw [OnePoint.continuousAt_coe]
        exact continuousAt_zpow₀ t (-m) (Or.inl ht)
    · show ContinuousOn (fun _ => (1 : ℝ)) _
      exact continuousOn_const
  coordChange_comp i j k x hx v := by
    change trans m j k x * (trans m i j x * v) = trans m i k x * v
    induction x using OnePoint.rec with
    | infty => cases i <;> cases j <;> cases k <;> simp_all [trans, chart]
    | coe t =>
      cases i <;> cases j <;> cases k <;> simp_all [trans, chart, zpow_neg]
      · rw [inv_mul_cancel_left₀ (zpow_ne_zero m hx)]
      · rw [mul_inv_cancel_left₀ (zpow_ne_zero m hx)]

/-- Total space of the tautological line bundle of ℝℙ¹, i.e. of the Möbius bundle. -/
def Mob : Set (OnePoint ℝ × (Fin 2 → ℝ)) :=
  {p | p.2 ∈ (OnePoint.equivProjectivization ℝ p.1).submodule}

/-- The real realization of O(m) is isomorphic to the trivial line bundle. -/
def IsTrivial (m : ℤ) : Prop :=
  ∃ Φ : (O m).TotalSpace ≃ₜ OnePoint ℝ × ℝ,
    (∀ p, (Φ p).1 = p.proj) ∧ ∀ x : OnePoint ℝ, IsLinearMap ℝ (fun v : ℝ => (Φ ⟨x, v⟩).2)

/-- The real realization of O(m) is isomorphic to the Möbius bundle. -/
def IsMobius (m : ℤ) : Prop :=
  ∃ Φ : (O m).TotalSpace ≃ₜ Mob,
    (∀ p, (Φ p).1.1 = p.proj) ∧ ∀ x : OnePoint ℝ, IsLinearMap ℝ (fun v : ℝ => (Φ ⟨x, v⟩).1.2)

theorem main : ∀ m : ℤ, (IsTrivial m ↔ Even m) ∧ (IsMobius m ↔ Odd m) := by
  sorry

end OMA.S_mo_61516
