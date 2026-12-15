import Mathlib

/-!
# Bi-exact groups and amenable actions on their compactifications

Source: https://mathoverflow.net/questions/397982 (Changying Ding, 21 July 2021)
Credit: @sobrien032

Question. "This might turn out to be trivial but I wonder if this is equivalent to requiring
the action $\Gamma\curvearrowright\bar\Gamma$ to be amenable."
Concerning the proposed pasting by Dirac masses, the question also asks:
"However, it's unclear to me whether the resulting maps $\mu_n: \bar\Gamma\to{\rm Prob}(\Gamma)$
is continuous or not."

`main` states that bi-exactness is equivalent to amenability on the full compactification,
and that the proposed pasting of a continuous boundary map is continuous exactly for finite groups.

* The group is countable and carries the discrete topology. The right translate of a function
  at `x` is its value at `x * t`. The bound variable in the definition is `t`.
  Vanishing at infinity means tending to zero along the cofinite filter.
* `Slow` is the complex algebra of bounded functions with all right-translation differences
  vanishing at infinity. `Bar` is its character space. `Boundary` realizes the character
  space of the quotient by the ideal of functions vanishing at infinity, as the characters
  that annihilate that ideal, with the subspace topology. The left action on characters
  precomposes with the pullback along left multiplication by `s`, so evaluation at `t`
  is sent to evaluation at `s * t`.
* `Prob` consists of nonnegative real vectors of total mass one in Mathlib's real ℓ¹ space
  with its norm topology. The left translate has coefficient at `t` equal to the old
  coefficient at `s⁻¹ * t`. The finite-set test in `Amenable` asks for a continuous
  probability map with uniformly small error for every element of the test set. It is
  equivalent to a sequence of such maps because the group is countable.
* The pasting assertion specifies the restrictions of a continuous map to the group and to
  the boundary, using the Dirac probability at each group point. These two restrictions
  determine any pasted map. For finite groups the boundary is empty. The proposed proof
  strategy is represented by the continuity assertion for each map in the sequence.
  The bibliographic introduction and the aside about the easy direction provide context.
-/

namespace OMA.S_mo_397982

open Filter Set BoundedContinuousFunction
open scoped Topology ZeroAtInfty

section Compactification

variable (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Bounded complex-valued functions on the discrete group. -/
abbrev Bounded := G →ᵇ ℂ

/-- Complex right-translation differences vanish at infinity. -/
noncomputable def Slow : Subalgebra ℂ (Bounded G) where
  carrier := {f | ∀ t : G, Tendsto (fun x => f x - f (x * t)) cofinite (𝓝 0)}
  zero_mem' := fun _ => by simpa using (tendsto_const_nhds : Tendsto (fun _ : G => (0 : ℂ)) cofinite (𝓝 0))
  one_mem' := fun _ => by simpa using (tendsto_const_nhds : Tendsto (fun _ : G => (0 : ℂ)) cofinite (𝓝 0))
  add_mem' := by
    intro f g hf hg t
    convert (hf t).add (hg t) using 1
    · ext x
      change f x + g x - (f (x * t) + g (x * t)) = _
      abel
    · simp
  mul_mem' := by
    intro f g hf hg t
    have h₁ := (hf t).zero_mul_isBoundedUnder_le
      (g := fun x => g x) (isBoundedUnder_of_eventually_le (Eventually.of_forall g.norm_coe_le_norm))
    have h₂ := Filter.isBoundedUnder_le_mul_tendsto_zero
      (f := fun x => f (x * t)) (isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => f.norm_coe_le_norm (x * t)))
      (hg t)
    convert h₁.add h₂ using 1
    · ext x
      change f x * g x - f (x * t) * g (x * t) = _
      ring
    · simp
  algebraMap_mem' := fun c t => by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : G => (0 : ℂ)) cofinite (𝓝 0))

/-- The closed algebra of slowly varying functions is complete in the supremum norm. -/
abbrev slowComplete : CompleteSpace (Slow G) := by
  refine IsComplete.completeSpace_coe (s := (Slow G : Set (Bounded G))) (IsClosed.isComplete ?_)
  change IsClosed {f : Bounded G | ∀ t : G, Tendsto (fun x => f x - f (x * t)) cofinite (𝓝 0)}
  let D (t : G) := ContinuousLinearMap.id ℂ (Bounded G) -
    BoundedContinuousFunction.compContinuousCLM ℂ ℂ
      (⟨fun x => x * t, continuous_of_discreteTopology⟩ : C(G, G))
  have h (t : G) :
      {f : Bounded G | Tendsto (fun x => f x - f (x * t)) cofinite (𝓝 0)} =
        D t ⁻¹' range (ZeroAtInftyContinuousMap.toBCF : C₀(G, ℂ) → Bounded G) := by
    ext f
    change Tendsto (D t f) cofinite (𝓝 0) ↔ D t f ∈ range _
    rw [← Filter.cocompact_eq_cofinite]
    constructor
    · intro hf
      exact ⟨⟨(D t f).toContinuousMap, hf⟩, rfl⟩
    · rintro ⟨g, hg⟩
      rw [← hg]
      exact zero_at_infty g
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun t => by
    rw [h t]
    exact ZeroAtInftyContinuousMap.isClosed_range_toBCF.preimage (D t).continuous

/-- The compactification of the question. -/
abbrev Bar := WeakDual.characterSpace ℂ (Slow G)

/-- The ideal of slowly varying functions that vanish at infinity. -/
noncomputable def vanishingIdeal : Ideal (Slow G) where
  carrier := {f | Tendsto (fun t => (f : Bounded G) t) cofinite (𝓝 0)}
  zero_mem' := by
    exact tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto (fun t => (f : Bounded G) t + (g : Bounded G) t) cofinite (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro f g hg
    exact Filter.isBoundedUnder_le_mul_tendsto_zero
      (f := fun t => (f : Bounded G) t)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (f : Bounded G).norm_coe_le_norm))
      hg

/-- Characters of the quotient, realized by annihilating the ideal of vanishing functions. -/
def boundarySet : Set (Bar G) :=
  {x | ∀ f ∈ vanishingIdeal G, x f = 0}

abbrev Boundary := ↥(boundarySet G)

/-- Pullback along left multiplication by a group element. -/
noncomputable def leftPull (s : G) : Slow G →ₐ[ℂ] Slow G where
  toFun f := ⟨(f : Bounded G).compContinuous
    ⟨fun x => s * x, continuous_of_discreteTopology⟩, by
      intro t
      have ht := f.property t
      change Tendsto (fun x => (f : Bounded G) x - (f : Bounded G) (x * t)) cofinite (𝓝 0) at ht
      change Tendsto (fun x => (f : Bounded G) (s * x) - (f : Bounded G) (s * (x * t)))
        cofinite (𝓝 0)
      simpa only [Function.comp_def, Equiv.coe_mulLeft, mul_assoc] using
        ht.comp (Equiv.mulLeft s).injective.tendsto_cofinite⟩
  map_one' := by rfl
  map_zero' := by rfl
  map_add' := by intros; rfl
  map_mul' := by intros; rfl
  commutes' := by intros; rfl

/-- The left action on the compactification. -/
noncomputable def onBar (s : G) (x : Bar G) : Bar G :=
  letI := slowComplete G
  WeakDual.CharacterSpace.equivAlgHom.symm ((WeakDual.CharacterSpace.toAlgHom x).comp (leftPull G s))

/-- The restriction of the left action to the quotient spectrum. -/
noncomputable def onBoundary (s : G) (x : Boundary G) : Boundary G :=
  ⟨onBar G s x.val, by
    intro f hf
    change x.val (leftPull G s f) = 0
    exact x.property (leftPull G s f) (hf.comp (Equiv.mulLeft s).injective.tendsto_cofinite)⟩

/-- The point of the compactification defined by evaluation at a group element. -/
noncomputable def point (t : G) : Bar G :=
  letI := slowComplete G
  WeakDual.CharacterSpace.equivAlgHom.symm {
    toFun := fun f => (f : Bounded G) t
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }

end Compactification

abbrev L1 (G : Type*) := lp (fun _ : G => ℝ) 1

/-- Probability distributions on the discrete group, with the ℓ¹ topology. -/
def probabilitySet (G : Type*) : Set (L1 G) :=
  {p | (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1}

abbrev Prob (G : Type*) := ↥(probabilitySet G)

open Classical in
/-- The Dirac probability at a given group element. -/
noncomputable def dirac {G : Type*} (t : G) : Prob G :=
  ⟨lp.single 1 t 1, by
    change (∀ i, 0 ≤ lp.single (E := fun _ : G => ℝ) 1 t 1 i) ∧ HasSum (fun i => lp.single (E := fun _ : G => ℝ) 1 t 1 i) 1
    constructor
    · intro i
      by_cases hi : i = t
      · subst i
        simp
      · rw [lp.single_apply_ne _ _ _ hi]
    · have h := hasSum_single (f := fun i => lp.single (E := fun _ : G => ℝ) 1 t 1 i) t
          (fun i hi => lp.single_apply_ne _ _ _ hi)
      simpa only [lp.single_apply_self] using h⟩

/-- Left translation of ℓ¹ vectors by permuting the coordinates. -/
noncomputable def onL1 {G : Type*} [Group G] (s : G) : L1 G →ₗᵢ[ℝ] L1 G where
  toFun p := ⟨fun t => p (s⁻¹ * t), by
    apply memℓp_gen
    exact (Equiv.mulLeft s⁻¹).summable_iff.mpr ((lp.memℓp p).summable (by simp))⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  norm_map' p := by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < ENNReal.toReal 1),
      lp.norm_eq_tsum_rpow (by simp : 0 < ENNReal.toReal 1)]
    simp only [ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one]
    exact (Equiv.mulLeft s⁻¹).tsum_eq (fun t => ‖p t‖)

/-- Uniform approximate equivariance on each finite subset of the acting group. -/
def Amenable {G X : Type*} [Group G] [TopologicalSpace X] (act : G → X → X) : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ μ : C(X, Prob G), ∀ s ∈ F, ∀ x : X,
      ‖onL1 s (μ x).val - (μ (act s x)).val‖ < ε

theorem main : ∀ (G : Type*) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G],
    (Amenable (onBoundary G) ↔ Amenable (onBar G)) ∧
    ∀ μ : C(Boundary G, Prob G),
      (∃ v : C(Bar G, Prob G), (∀ t : G, v (point G t) = dirac t) ∧
        (∀ x : Boundary G, v x.val = μ x)) ↔ Finite G := by
  sorry

end OMA.S_mo_397982
