import Mathlib

/-!
# The proposed Lie cohomology decomposition for noncommutative algebras

Source: https://mathoverflow.net/questions/460148/lie-algebra-cohomology-of-the-space-of-vector-fields

For the rational matrix algebra of size two, the coefficient module `HH0` is the
algebra modulo its linear span of commutators. Its derivation action is trivial.
For a trivial module, the degree-one Chevalley–Eilenberg cocycles are exactly the
linear maps vanishing on Lie brackets, and the coboundaries are zero. The
proposed decomposition cannot hold for this algebra, even with an arbitrary
vector space in place of its degree-one Karoubi–de Rham summand.
-/

namespace OMA.S_mo_460148

open scoped TensorProduct

noncomputable section

variable (A : Type*) [Ring A] [Algebra ℚ A]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def Commutators : Submodule ℚ A :=
  Submodule.span ℚ {z | ∃ x y : A, z = x * y - y * x}

abbrev HH0 := A ⧸ Commutators A

def Der : Submodule ℚ (Module.End ℚ A) where
  carrier := {d | ∀ x y : A, d (x * y) = d x * y + x * d y}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he x y
    simp only [LinearMap.add_apply, hd x y, he x y, add_mul, mul_add]
    abel
  smul_mem' := by
    intro r d hd x y
    simp [hd x y, smul_add]

def bracket {A : Type*} [Ring A] [Algebra ℚ A] (x y : Der A) : Der A :=
  ⟨x.val.comp y.val - y.val.comp x.val, fun a b => by
    change x.val (y.val (a * b)) - y.val (x.val (a * b)) =
      (x.val (y.val a) - y.val (x.val a)) * b +
        a * (x.val (y.val b) - y.val (x.val b))
    rw [x.property a b, y.property a b, map_add, map_add,
      x.property (y.val a) b, x.property a (y.val b),
      y.property (x.val a) b, y.property a (x.val b)]
    noncomm_ring⟩

def ActsTrivially : Prop := ∀ (d : Der A) (x : A), d.val x ∈ Commutators A

/-- In degree one, Lie cohomology with trivial coefficients consists of linear
maps vanishing on brackets. -/
def trivialH1 : Submodule ℚ (Der A →ₗ[ℚ] HH0 A) where
  carrier := {f | ∀ x y, f (bracket x y) = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x y; simp [hf x y, hg x y]
  smul_mem' := by intro r f hf x y; simp [hf x y]

/-- Universal first forms are the kernel of tensor multiplication. -/
def formsOne : Submodule ℚ (A ⊗[ℚ] A) :=
  LinearMap.ker (TensorProduct.lift (LinearMap.mul ℚ A))

/-- The linear span of commutators of degree-zero elements and universal first forms. -/
def formCommutators : Submodule ℚ (A ⊗[ℚ] A) :=
  Submodule.span ℚ {z | ∃ (a : A) (w : formsOne A), z =
    TensorProduct.map (LinearMap.mulLeft ℚ a) LinearMap.id w.val -
      TensorProduct.map LinearMap.id (LinearMap.mulRight ℚ a) w.val}

/-- The universal differential `d a = 1 ⊗ a - a ⊗ 1`. -/
def universalD : A →ₗ[ℚ] A ⊗[ℚ] A :=
  TensorProduct.mk ℚ A A 1 - (TensorProduct.mk ℚ A A).flip 1

/-- The degree-zero differential modulo commutators of first forms. The ambient
quotient uses the tensor product. On universal first forms its kernel is
exactly the same as the quotient taken inside the universal first forms. -/
def karoubiD : HH0 A →ₗ[ℚ] (A ⊗[ℚ] A) ⧸ formCommutators A :=
  (Commutators A).liftQ ((formCommutators A).mkQ.comp (universalD A)) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    let form (c : A) : formsOne A := ⟨universalD A c, by
      simp [formsOne, universalD]⟩
    let comm (c e : A) :=
      TensorProduct.map (LinearMap.mulLeft ℚ c) LinearMap.id (form e).val -
        TensorProduct.map LinearMap.id (LinearMap.mulRight ℚ c) (form e).val
    have hcomm (c e : A) : comm c e ∈ formCommutators A :=
      Submodule.subset_span ⟨c, form e, rfl⟩
    have heq : universalD A (a * b - b * a) = comm a b - comm b a := by
      simp [comm, form, universalD, TensorProduct.map_tmul, TensorProduct.tmul_sub]
      abel
    change (formCommutators A).mkQ (universalD A (a * b - b * a)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, heq]
    exact Submodule.sub_mem _ (hcomm a b) (hcomm b a))

abbrev KaroubiH0 := LinearMap.ker (karoubiD A)

/-- The proposed isomorphism fails for the unital finite-dimensional algebra
`M₂(ℚ)`, which satisfies the degree-zero hypothesis. -/
theorem main : Nonempty (KaroubiH0 Mat ≃ₗ[ℚ] ℚ) ∧ ActsTrivially Mat ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
      IsEmpty ((trivialH1 Mat) ≃ₗ[ℚ] (V × ℚ)) := by
  sorry

end

end OMA.S_mo_460148
