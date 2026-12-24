import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Connected components of gauge groups of principal bundles over generalized flag manifolds

Source: https://mathoverflow.net/questions/269209

For topological groups `H` and `G`, a subgroup `K ≤ H`, and a continuous homomorphism
`ρ : K →* G`, consider the associated principal `G`-bundle `P = H ×_K G` over `H / K`
(the quotient of `H × G` by `(h, g) ~ (h k⁻¹, ρ(k) g)` for `k ∈ K`), with right `G`-action
`[h, g] · g' = [h, g g']`. Its gauge group (continuous `G`-equivariant maps `f : P → G`
satisfying `f(p · g') = (g')⁻¹ f(p) g'`, under pointwise multiplication) is isomorphic as a
group to the `K`-invariant continuous maps `C(H, G)^K` under the induced conjugation action
`(k · α)(h) = ρ(k) α(h k) ρ(k)⁻¹`, as proved in the comment on the question.
-/

namespace OMA.S_mo_269209

/-- The equivalence relation on `H × G` defining the associated principal bundle `H ×_K G`:
`(h₁, g₁) ~ (h₂, g₂)` iff there exists `k : K` with `h₂ = h₁ * k⁻¹` and `g₂ = ρ k * g₁`. -/
def bundleSetoid {H G : Type} [Group H] [Group G] (K : Subgroup H) (ρ : K →* G) :
    Setoid (H × G) where
  r x y := ∃ k : K, y.1 = x.1 * (k : H)⁻¹ ∧ y.2 = ρ k * x.2
  iseqv :=
    { refl := fun x => ⟨1, by simp, by simp⟩
      symm := fun {x y} ⟨k, h1, h2⟩ =>
        ⟨k⁻¹, by simp [h1, mul_assoc], by simp [h2, ← mul_assoc]⟩
      trans := fun {x y z} ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ =>
        ⟨k₂ * k₁, by simp [h3, h1, mul_assoc], by simp [h4, h2, mul_assoc]⟩ }

/-- The total space `P = H ×_K G` equipped with the quotient topology. -/
abbrev AssociatedBundle {H G : Type} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (K : Subgroup H) (ρ : K →* G) : Type :=
  Quotient (bundleSetoid K ρ)

/-- The right `G`-action on `P = H ×_K G` induced by `(h, g) · g' = (h, g * g')`. -/
def rightAct {H G : Type} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (K : Subgroup H) (ρ : K →* G)
    (p : AssociatedBundle K ρ) (g' : G) : AssociatedBundle K ρ :=
  Quotient.liftOn p (fun x => Quotient.mk (bundleSetoid K ρ) (x.1, x.2 * g'))
    (fun _ _ ⟨k, h1, h2⟩ => Quotient.sound ⟨k, h1, by simp [h2, mul_assoc]⟩)

/-- The gauge group of `P = H ×_K G`, realized as the subgroup of `C(P, G)` consisting of
continuous maps `f : P → G` satisfying `f (p · g') = g'⁻¹ * f p * g'`. -/
def gaugeGroup {H G : Type} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup H) (ρ : K →* G) : Subgroup C(AssociatedBundle K ρ, G) where
  carrier := {f | ∀ (p : AssociatedBundle K ρ) (g' : G),
    f (rightAct K ρ p g') = g'⁻¹ * f p * g'}
  mul_mem' := fun {f₁ f₂} hf₁ hf₂ p g' => by
    change f₁ (rightAct K ρ p g') * f₂ (rightAct K ρ p g') =
      g'⁻¹ * (f₁ p * f₂ p) * g'
    rw [hf₁ p g', hf₂ p g']
    simp [mul_assoc]
  one_mem' := fun p g' => by
    change (1 : G) = g'⁻¹ * 1 * g'
    simp
  inv_mem' := fun {f} hf p g' => by
    change (f (rightAct K ρ p g'))⁻¹ = g'⁻¹ * (f p)⁻¹ * g'
    rw [hf p g']
    simp [mul_assoc]

/-- The subgroup of `K`-invariant continuous maps `C(H, G)^K`, where `k ∈ K` acts on `α : C(H, G)`
by `(k · α)(h) = ρ k * α (h * k) * (ρ k)⁻¹` (so invariance is `α (h * k) = (ρ k)⁻¹ * α h * ρ k`). -/
def kInvariantMaps {H G : Type} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup H) (ρ : K →* G) : Subgroup C(H, G) where
  carrier := {α | ∀ (h : H) (k : K), α (h * (k : H)) = (ρ k)⁻¹ * α h * ρ k}
  mul_mem' := fun {α β} hα hβ h k => by
    change α (h * (k : H)) * β (h * (k : H)) = (ρ k)⁻¹ * (α h * β h) * ρ k
    rw [hα h k, hβ h k]
    simp [mul_assoc]
  one_mem' := fun h k => by
    change (1 : G) = (ρ k)⁻¹ * 1 * ρ k
    simp
  inv_mem' := fun {α} hα h k => by
    change (α (h * (k : H)))⁻¹ = (ρ k)⁻¹ * (α h)⁻¹ * ρ k
    rw [hα h k]
    simp [mul_assoc]

/-- The gauge group of the associated principal bundle `H ×_K G` is isomorphic as a group
to the subgroup `C(H, G)^K` of `K`-invariant continuous maps `H → G`. -/
theorem main :
    ∀ (H G : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (K : Subgroup H) (ρ : K →* G),
      Nonempty (gaugeGroup K ρ ≃* kInvariantMaps K ρ) := by
  sorry

end OMA.S_mo_269209
