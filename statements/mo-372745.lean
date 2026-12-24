import Mathlib

/-!
# Contractibility of the Category of Superpoints under Smooth Real Homotopy

Source: https://mathoverflow.net/q/372745 (comments on the question)
Credit: @yhay81

The question asks whether localizing sheaves on the site of supermanifolds at the
projections `ℝ^{p|q} → ℝ^{0|q}` recovers more than ordinary `∞`-groupoids. In the
comments, participants identify the category of superpoints (objects `ℝ^{0|q}`)
as the opposite of finite-dimensional `ℤ/2`-graded exterior algebras over `ℝ`,
observe that `ℝ^{0|0}` is a zero object, point out that continuous/smooth maps
`h : ℝ → ℝ` induce homotopies between `ε ↦ h(0) ε` and `ε ↦ h(1) ε` on `ℝ^{0|1}`,
and remark that if all `ℝ^{1|0}`-homotopies are identified, then every two morphisms
between superpoints become homotopic, every morphism is inverted, and every
homotopy-invariant presheaf descends to the terminal object `ℝ^{0|0}`.

Conventions in Mathlib:
- `ExtAlg q := ExteriorAlgebra ℝ (Fin q → ℝ)`, equipped with its `ℤ/2`-grading
  involution `parity q : ExtAlg q →ₐ[ℝ] ExtAlg q` sending each generator `ι v` to
  `-ι v`.
- `SuperPoint` has objects `dim : ℕ` (representing `ℝ^{0|dim}`) and morphisms
  `p ⟶ q` given by `ℤ/2`-graded `ℝ`-algebra homomorphisms `ExtAlg q →ₐ[ℝ] ExtAlg p`
  (opposite to `ℤ/2`-graded exterior algebras).
- `SmoothFun` is the `ℝ`-subalgebra of `ℝ → ℝ` consisting of smooth (`C^∞`) functions.
- A smooth `ℝ^{1|0}`-homotopy between `f, g : p ⟶ q` is a `ℤ/2`-graded `ℝ`-algebra
  homomorphism `H : ExtAlg q →ₐ[ℝ] (SmoothFun ⊗[ℝ] ExtAlg p)` evaluating to `f` at
  `0 : ℝ` and to `g` at `1 : ℝ`.
- `theorem main` asserts:
  1. `⟨0⟩` is a zero object of `SuperPoint` (both initial and terminal).
  2. Every two morphisms `f, g : p ⟶ q` in `SuperPoint` are smoothly `ℝ^{1|0}`-homotopic.
  3. Every functor `F : SuperPointᵒᵖ ⥤ C` (into any category `C`) that identifies
     smoothly `ℝ^{1|0}`-homotopic morphisms sends every morphism in `SuperPointᵒᵖ`
     to an isomorphism and is naturally isomorphic to the constant functor at
     `F.obj (Opposite.op ⟨0⟩)`.

We do not formalize the full site `sMan` of supermanifolds, `∞`-categories, or
whether localizing strictly at the projections `ℝ^{p|q} → ℝ^{0|q}` agrees with
the nLab definition of super-`∞`-groupoids.
-/

open CategoryTheory TensorProduct

namespace OMA.S_mo_372745

/-- The exterior algebra `Λ(ℝ^q)` over `ℝ`, dual to the superpoint `ℝ^{0|q}`. -/
abbrev ExtAlg (q : ℕ) : Type := ExteriorAlgebra ℝ (Fin q → ℝ)

/-- The `ℤ/2`-grading parity involution on `ExtAlg q`, mapping `ι v ↦ -ι v`. -/
noncomputable def parity (q : ℕ) : ExtAlg q →ₐ[ℝ] ExtAlg q :=
  ExteriorAlgebra.lift ℝ
    ⟨-(ExteriorAlgebra.ι ℝ), fun v => by simp⟩

/-- The `ℝ`-subalgebra of smooth (`C^∞`) real-valued functions on `ℝ`. -/
def SmoothFun : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  mul_mem' hf hg := by change ContDiff ℝ (⊤ : ℕ∞) (_ * _); exact ContDiff.mul hf hg
  one_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ => (1 : ℝ)); exact contDiff_const
  add_mem' hf hg := by change ContDiff ℝ (⊤ : ℕ∞) (_ + _); exact ContDiff.add hf hg
  zero_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ => (0 : ℝ)); exact contDiff_const
  algebraMap_mem' r := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ => r); exact contDiff_const

/-- Evaluation at `t : ℝ` on the cylinder algebra `SmoothFun ⊗[ℝ] ExtAlg p`. -/
noncomputable def evalCyl (p : ℕ) (t : ℝ) :
    SmoothFun ⊗[ℝ] ExtAlg p →ₐ[ℝ] ExtAlg p :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId ℝ (ExtAlg p)).comp
      ((Pi.evalAlgHom ℝ (fun _ : ℝ => ℝ) t).comp SmoothFun.val))
    (AlgHom.id ℝ (ExtAlg p))
    (fun a b => by
      change Commute (algebraMap ℝ (ExtAlg p) (a.1 t)) b
      exact Algebra.commute_algebraMap_left _ _)

/-- The parity involution on the cylinder algebra `SmoothFun ⊗[ℝ] ExtAlg p`. -/
noncomputable def parityCyl (p : ℕ) :
    SmoothFun ⊗[ℝ] ExtAlg p →ₐ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p :=
  Algebra.TensorProduct.map (AlgHom.id ℝ SmoothFun) (parity p)

/-- The category of superpoints, opposite to finite-dimensional `ℤ/2`-graded
exterior algebras over `ℝ`. -/
structure SuperPoint where
  dim : ℕ

/-- A morphism `p ⟶ q` of superpoints is a `ℤ/2`-graded `ℝ`-algebra homomorphism
`ExtAlg q →ₐ[ℝ] ExtAlg p`. -/
structure SuperPointHom (p q : SuperPoint) where
  toAlgHom : ExtAlg q.dim →ₐ[ℝ] ExtAlg p.dim
  map_parity : ∀ x, toAlgHom (parity q.dim x) = parity p.dim (toAlgHom x)

instance instCategorySuperPoint : Category.{0} SuperPoint where
  Hom := SuperPointHom
  id p := ⟨AlgHom.id ℝ (ExtAlg p.dim), fun _ => rfl⟩
  comp f g := ⟨f.toAlgHom.comp g.toAlgHom, fun x => by
    simp only [AlgHom.comp_apply, g.map_parity, f.map_parity]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Two morphisms `f, g : p ⟶ q` are smoothly `ℝ^{1|0}`-homotopic if there is a
`ℤ/2`-graded `ℝ`-algebra homomorphism `H : ExtAlg q →ₐ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p`
evaluating to `f` at `0` and to `g` at `1`. -/
def SmoothHomotopic {p q : SuperPoint} (f g : p ⟶ q) : Prop :=
  ∃ H : ExtAlg q.dim →ₐ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p.dim,
    (∀ x, H (parity q.dim x) = parityCyl p.dim (H x)) ∧
    (∀ x, evalCyl p.dim 0 (H x) = f.toAlgHom x) ∧
    (∀ x, evalCyl p.dim 1 (H x) = g.toAlgHom x)

theorem main : ∀ {C : Type*} [Category C] (F : SuperPointᵒᵖ ⥤ C), CategoryTheory.Limits.IsZero (⟨0⟩ : SuperPoint) ∧ (∀ (p q : SuperPoint) (f g : p ⟶ q), SmoothHomotopic f g) ∧ ((∀ (p q : SuperPoint) (f g : p ⟶ q), SmoothHomotopic f g → F.map f.op = F.map g.op) → (∀ (p q : SuperPoint) (f : p ⟶ q), IsIso (F.map f.op)) ∧ Nonempty (F ≅ (Functor.const SuperPointᵒᵖ).obj (F.obj (Opposite.op ⟨0⟩)))) := by sorry

end OMA.S_mo_372745
