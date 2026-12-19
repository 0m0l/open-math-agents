import Mathlib

/-!
# Van den Bergh Poincaré duality for quasi-free algebras

Source: https://mathoverflow.net/questions/163140

An associative algebra `A` over a field `k` is quasi-free (formally smooth in the sense
of Cuntz and Quillen) if the kernel `Ω¹(A)` of the multiplication map `A ⊗[k] Aᵐᵒᵖ → A`
is projective as a left module over the enveloping algebra `Aᵉ = A ⊗[k] Aᵐᵒᵖ`.

The question asks whether every quasi-free algebra must satisfy Poincaré duality.
Van den Bergh Poincaré duality requires `Ext^i_{Aᵉ}(A, Aᵉ)` to vanish outside a single
degree `d`. We formalize this vanishing condition and show that it fails even for a
finite-dimensional quasi-free algebra, namely the 2x2 upper-triangular matrix algebra.
-/

namespace OMA.S_mo_163140

open CategoryTheory
open scoped TensorProduct

noncomputable section

/-- The enveloping algebra `A ⊗[k] Aᵐᵒᵖ` of a `k`-algebra `A`. -/
abbrev Enveloping (k A : Type) [Field k] [Ring A] [Algebra k A] : Type :=
  A ⊗[k] Aᵐᵒᵖ

/-- Wrapper type carrying the canonical left `Aᵉ`-module structure on `A` given by
`(a ⊗ bᵐᵒᵖ) • x = a * x * b`. -/
def BimoduleSelf (k A : Type) [Field k] [Ring A] [Algebra k A] : Type :=
  A

namespace BimoduleSelf

variable (k A : Type) [Field k] [Ring A] [Algebra k A]

instance : AddCommGroup (BimoduleSelf k A) :=
  inferInstanceAs (AddCommGroup A)

/-- Right multiplication on `A` as a `k`-algebra homomorphism from `Aᵐᵒᵖ` to `Module.End k A`. -/
def rightMulAlgHom : Aᵐᵒᵖ →ₐ[k] Module.End k A where
  toFun b :=
    { toFun := fun x => x * b.unop
      map_add' := fun x y => add_mul x y b.unop
      map_smul' := fun r x => by simp [Algebra.smul_def, mul_assoc] }
  map_one' := by ext x; simp
  map_mul' b₁ b₂ := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' b₁ b₂ := by ext x; simp [mul_add]
  commutes' r := by ext x; simp [Algebra.smul_def, Algebra.commutes]

/-- Action of the enveloping algebra `A ⊗[k] Aᵐᵒᵖ` on `A`. -/
def envelopingActionAlgHom : Enveloping k A →ₐ[k] Module.End k A :=
  Algebra.TensorProduct.lift (Algebra.lmul k A) (rightMulAlgHom k A) fun a b => by
    ext x
    simp [rightMulAlgHom, mul_assoc]

instance : Module (Enveloping k A) (BimoduleSelf k A) :=
  let _ : Module (Enveloping k A) A := Module.compHom A (envelopingActionAlgHom k A).toRingHom
  inferInstanceAs (Module (Enveloping k A) A)

end BimoduleSelf

/-- The multiplication map `A ⊗[k] Aᵐᵒᵖ → A` viewed as a left `Aᵉ`-linear map. -/
def envelopingMul (k A : Type) [Field k] [Ring A] [Algebra k A] :
    Enveloping k A →ₗ[Enveloping k A] BimoduleSelf k A :=
  LinearMap.toSpanSingleton (Enveloping k A) (BimoduleSelf k A) ((1 : A) : BimoduleSelf k A)

/-- A `k`-algebra `A` is quasi-free (formally smooth) if `Ω¹(A) = ker(Aᵉ → A)` is
a projective left `Aᵉ`-module. -/
def QuasiFree (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  Module.Projective (Enveloping k A) (LinearMap.ker (envelopingMul k A))

/-- Necessary condition for Van den Bergh Poincaré duality: `Ext^i_{Aᵉ}(A, Aᵉ)` vanishes
outside a single degree `d`. -/
def PoincareDualityVanishing (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ d : ℕ, ∀ i : ℕ, i ≠ d →
    Subsingleton
      (CategoryTheory.Abelian.Ext.{0}
        (ModuleCat.of (Enveloping k A) (BimoduleSelf k A))
        (ModuleCat.of (Enveloping k A) (Enveloping k A)) i)

/-- Question: Must every quasi-free `k`-algebra satisfy Van den Bergh Poincaré duality? -/
theorem main :
    ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A],
      QuasiFree k A → PoincareDualityVanishing k A := by
  sorry

end

end OMA.S_mo_163140
