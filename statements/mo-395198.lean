import Mathlib

/-!
# Grouplike elements in the augmentation-ideal completion of `K[G]`

Source: https://mathoverflow.net/questions/395198

Let `G` be a derived `p`-complete abelian group (for a prime `p`) and `K` a field.
Let `K[G]^∧ = lim_n K[G] / I^n` be the completion of the group ring `K[G]` at the
augmentation ideal `I = ker(ε : K[G] → K)`, equipped with its completed comultiplication.

We give the complete classification of the group of grouplike elements of `K[G]^∧` across
all characteristics of `K`:
1. If `char K = p`, the grouplike elements are canonically isomorphic to the classical
   `p`-adic completion `lim_n (G / p^n G)` (independent of `K`).
2. If `char K = ℓ` for a prime `ℓ ≠ p`, the only grouplike element is `1` (because `G`
   is uniquely `ℓ`-divisible, so `I = I^2` and `K[G]^∧ ≅ K`).
3. If `char K = 0`, the grouplike elements are canonically isomorphic (via `exp`) to the
   additive group `G ⊗_ℤ K`.
4. Sharpness in characteristic `p`: there exists a derived `p`-complete abelian group `G`
   for which the canonical map `G → K[G]^∧` is not injective, confirming that the
   grouplike elements in characteristic `p` recover the classical `p`-adic completion
   `lim_n (G / p^n G)` rather than `G` itself.
-/

namespace OMA.S_mo_395198

open scoped TensorProduct

universe u v

/-- An abelian group `G` is derived `p`-complete when the shift-difference operator
`(y_n)_n ↦ (y_n - p • y_{n+1})_n` on `ℕ → G` is bijective (equivalently
`Hom_ℤ(ℤ[1/p], G) = 0` and `Ext¹_ℤ(ℤ[1/p], G) = 0`, Stacks Project Tag 091R). -/
def IsDerivedPComplete (p : ℕ) (G : Type u) [AddCommGroup G] : Prop :=
  Function.Bijective (fun (y : ℕ → G) (n : ℕ) => y n - p • y (n + 1))

/-- The subgroup `p^n G ⊆ G`. -/
def pPowSubgroup (p n : ℕ) (G : Type u) [AddCommGroup G] : AddSubgroup G :=
  AddMonoidHom.range (nsmulAddMonoidHom (p ^ n) : G →+ G)

/-- Transition map `G / p^{n+1} G → G / p^n G`. -/
def pQuotTransition (p n : ℕ) (G : Type u) [AddCommGroup G] :
    (G ⧸ pPowSubgroup p (n + 1) G) →+ (G ⧸ pPowSubgroup p n G) :=
  QuotientAddGroup.lift (pPowSubgroup p (n + 1) G)
    (QuotientAddGroup.mk' (pPowSubgroup p n G))
    (fun _x hx =>
      (QuotientAddGroup.eq_zero_iff _).2
        (Exists.elim hx (fun g hg =>
          ⟨p • g, (mul_nsmul' g (p ^ n) p).symm.trans
            ((congrArg (· • g) (pow_succ p n).symm).trans hg)⟩)))

/-- The classical `p`-adic completion `lim_n (G / p^n G)` as an additive subgroup of the
product `∏_n (G / p^n G)`. -/
def ClassicalPCompletion (p : ℕ) (G : Type u) [AddCommGroup G] :
    AddSubgroup ((n : ℕ) → G ⧸ pPowSubgroup p n G) where
  carrier := { x | ∀ n : ℕ, pQuotTransition p n G (x (n + 1)) = x n }
  zero_mem' n := map_zero (pQuotTransition p n G)
  add_mem' ha hb n :=
    (map_add (pQuotTransition p n G) _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
  neg_mem' ha n := (map_neg (pQuotTransition p n G) _).trans (congrArg Neg.neg (ha n))

/-- The canonical homomorphism `G → lim_n (G / p^n G)`. -/
def toClassicalPCompletion (p : ℕ) (G : Type u) [AddCommGroup G] :
    G →+ ClassicalPCompletion p G where
  toFun g := ⟨fun _ => QuotientAddGroup.mk g, fun _ => rfl⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

/-- The augmentation homomorphism `ε : K[G] → K`, sending each group element to `1`. -/
noncomputable def augmentation (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    AddMonoidAlgebra K G →ₐ[K] K :=
  AddMonoidAlgebra.lift K K G (1 : Multiplicative G →* K)

/-- The augmentation ideal `I = ker(ε : K[G] → K)`. -/
noncomputable def augIdeal (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    Ideal (AddMonoidAlgebra K G) :=
  RingHom.ker (augmentation K G).toRingHom

/-- Transition map `K[G] / I^{n+1} → K[G] / I^n`. -/
noncomputable def quotTransition (K : Type v) [Field K] (G : Type u) [AddCommGroup G]
    (n : ℕ) :
    (AddMonoidAlgebra K G ⧸ augIdeal K G ^ (n + 1)) →ₐ[K]
      (AddMonoidAlgebra K G ⧸ augIdeal K G ^ n) :=
  Ideal.Quotient.liftₐ (augIdeal K G ^ (n + 1))
    (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
    (fun _a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.pow_le_pow_right (Nat.le_succ n) ha))

/-- The `I`-adic completion `K[G]^∧ = lim_n (K[G] / I^n)` as a `K`-subalgebra of the
product `∏_n (K[G] / I^n)`. -/
noncomputable def AugCompletion (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    Subalgebra K ((n : ℕ) → AddMonoidAlgebra K G ⧸ augIdeal K G ^ n) where
  carrier := { u | ∀ n : ℕ, quotTransition K G n (u (n + 1)) = u n }
  mul_mem' ha hb n :=
    (map_mul (quotTransition K G n) _ _).trans (congrArg₂ (· * ·) (ha n) (hb n))
  add_mem' ha hb n :=
    (map_add (quotTransition K G n) _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
  algebraMap_mem' c n := AlgHom.commutes (quotTransition K G n) c

/-- The standard group-ring comultiplication `Δ : K[G] → K[G] ⊗_K K[G]`, `g ↦ g ⊗ g`. -/
noncomputable def groupComul (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    AddMonoidAlgebra K G →ₐ[K] (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) :=
  AddMonoidAlgebra.lift K (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) G
    { toFun := fun g =>
        AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : K) ⊗ₜ[K]
          AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : K)
      map_one' := rfl
      map_mul' := fun x y =>
        let h : AddMonoidAlgebra.single (Multiplicative.toAdd x + Multiplicative.toAdd y) (1 : K) =
            AddMonoidAlgebra.single (Multiplicative.toAdd x) (1 : K) *
              AddMonoidAlgebra.single (Multiplicative.toAdd y) (1 : K) :=
          (congrArg (AddMonoidAlgebra.single (Multiplicative.toAdd x + Multiplicative.toAdd y))
            (mul_one (1 : K)).symm).trans
            (AddMonoidAlgebra.single_mul_single (Multiplicative.toAdd x) (Multiplicative.toAdd y)
              (1 : K) (1 : K)).symm
        (congrArg₂ (· ⊗ₜ[K] ·) h h).trans
          (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm }

/-- An element `u ∈ K[G]^∧` is grouplike when `ε^(u) = 1` and `Δ^(u) = u ⊗^ u` in
`K[G]^∧ ⊗^_K K[G]^∧ = lim_n ((K[G]/I^n) ⊗_K (K[G]/I^n))`. -/
def IsGrouplike {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    (u : AugCompletion K G) : Prop :=
  (∀ a : AddMonoidAlgebra K G,
    Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 → augmentation K G a = 1) ∧
  ∀ (n : ℕ) (a : AddMonoidAlgebra K G),
    Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) a = u.1 (2 * n) →
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (groupComul K G a) = u.1 n ⊗ₜ[K] u.1 n

/-- The canonical map `G → K[G]^∧` sending `g` to the image of `single g 1`. -/
noncomputable def canonicalGrouplike (K : Type v) [Field K] (G : Type u) [AddCommGroup G]
    (g : G) : AugCompletion K G :=
  ⟨fun n => Ideal.Quotient.mk (augIdeal K G ^ n) (AddMonoidAlgebra.single g (1 : K)),
    fun _ => rfl⟩

/-- Complete classification of the grouplike elements of `K[G]^∧` for every derived
`p`-complete abelian group `G` and every field `K`, together with the sharpness witness in
characteristic `p`. -/
theorem main :
    (∀ (p : ℕ), p.Prime →
      ∀ (G : Type u) [AddCommGroup G], IsDerivedPComplete p G →
      ∀ (K : Type v) [Field K],
        (IsGrouplike (1 : AugCompletion K G) ∧
          (∀ u v : AugCompletion K G, IsGrouplike u → IsGrouplike v → IsGrouplike (u * v)) ∧
          (∀ u : AugCompletion K G, IsGrouplike u →
            ∃ v : AugCompletion K G, IsGrouplike v ∧ u * v = 1) ∧
          (∀ g : G, IsGrouplike (canonicalGrouplike K G g))) ∧
        (CharP K p →
          ∃ e : ClassicalPCompletion p G ≃ { u : AugCompletion K G // IsGrouplike u },
            (e 0).1 = 1 ∧
            (∀ x y, (e (x + y)).1 = (e x).1 * (e y).1) ∧
            (∀ g : G, (e (toClassicalPCompletion p G g)).1 = canonicalGrouplike K G g)) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → CharP K ℓ →
          ∀ u : AugCompletion K G, IsGrouplike u ↔ u = 1) ∧
        (CharZero K →
          ∃ e : (G ⊗[ℤ] K) ≃ { u : AugCompletion K G // IsGrouplike u },
            (e 0).1 = 1 ∧
            (∀ x y, (e (x + y)).1 = (e x).1 * (e y).1) ∧
            (∀ g : G, (e (g ⊗ₜ[ℤ] (1 : K))).1 = canonicalGrouplike K G g))) ∧
    (∀ (p : ℕ), p.Prime → ∀ (K : Type v) [Field K], CharP K p →
      ∃ (G : Type) (_ : AddCommGroup G),
        IsDerivedPComplete p G ∧ ¬ Function.Injective (canonicalGrouplike K G)) := by
  sorry

end OMA.S_mo_395198
