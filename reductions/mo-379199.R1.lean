import OMAStatements.S_mo_379199

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379199_R1

open CategoryTheory MulOpposite TensorProduct
open OMA.S_mo_379199 (DualBimodule diagBimodule dualBimodule)

/-- The split matrix case admits a cyclic functional with nondegenerate product pairing,
without any assumption on Hochschild (co)homology. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 0 < n →
    ∃ t : Module.Dual K (Matrix (Fin n) (Fin n) K),
      (∀ X Y : Matrix (Fin n) (Fin n) K, t (X * Y) = t (Y * X)) ∧
      (∀ X : Matrix (Fin n) (Fin n) K, (∀ Y : Matrix (Fin n) (Fin n) K, t (Y * X) = 0) → X = 0)

/-- The open remainder: connected algebras that are not full matrix algebras over `K`. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] [Nontrivial A],
    (¬ ∃ n : ℕ, 0 < n ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K)) →
    (∀ e ∈ Subalgebra.center K A, IsIdempotentElem e → e = 0 ∨ e = 1) →
    (∀ n : ℕ, Nonempty (Abelian.Ext (diagBimodule K A) (diagBimodule K A) n ≃ₗ[K]
      Abelian.Ext (diagBimodule K A) (dualBimodule K A) n)) →
    Nonempty (diagBimodule K A ≅ dualBimodule K A)

/-- Matrix units detect individual entries, even when the characteristic divides `n`. -/
theorem matrix_trace_case : H1 := by
  intro K _ n _
  refine ⟨Matrix.traceLinearMap (Fin n) K K, Matrix.trace_mul_comm, ?_⟩
  intro X h
  ext i j
  simpa [Matrix.traceLinearMap, Matrix.trace_single_mul] using h (Matrix.single j i (1 : K))

/-- A cyclic functional with nondegenerate product pairing identifies the regular
bimodule with its dual. -/
private theorem symmetric_of_pairing {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (t : Module.Dual K A)
    (cyclic : ∀ x y, t (x * y) = t (y * x))
    (nondeg : ∀ x, (∀ y, t (y * x) = 0) → x = 0) :
    Nonempty (diagBimodule K A ≅ dualBimodule K A) := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  let g : A →ₗ[K] Module.Dual K A :=
    { toFun := fun x => t.comp (LinearMap.mulRight K x)
      map_add' := by
        intro x y
        ext z
        simp [mul_add]
      map_smul' := by
        intro c x
        ext z
        simp }
  have g_apply (x y : A) : g x y = t (y * x) := rfl
  have inj : Function.Injective g := by
    intro x x' h
    apply sub_eq_zero.mp
    apply nondeg
    intro y
    rw [← g_apply, map_sub, h, sub_self]
    rfl
  have surj : Function.Surjective g :=
    (g.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  let f : A →ₗ[A ⊗[K] Aᵐᵒᵖ] DualBimodule K A :=
    { toFun := fun x => DualBimodule.ofDual (g x)
      map_add' := g.map_add
      map_smul' := by
        intro s x
        change DualBimodule.ofDual (g (s • x)) = s • DualBimodule.ofDual (g x)
        induction s with
        | zero =>
            rw [zero_smul (A ⊗[K] Aᵐᵒᵖ) x, g.map_zero,
              zero_smul (A ⊗[K] Aᵐᵒᵖ) (DualBimodule.ofDual (g x))]
            rfl
        | tmul a b =>
            rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def]
            change g (a * (x * b.unop)) =
              (g x).comp (LinearMap.mulLeft K b.unop) ∘ₗ LinearMap.mulRight K a
            ext y
            change g (a * (x * b.unop)) y = g x (b.unop * (y * a))
            rw [g_apply, g_apply]
            simpa only [mul_assoc] using cyclic (y * a * x) b.unop
        | add s s' hs hs' =>
            rw [add_smul, g.map_add, add_smul]
            exact congrArg₂ (· + ·) hs hs' }
  have bij : Function.Bijective f := ⟨inj, surj⟩
  exact ⟨(LinearEquiv.ofBijective f bij).toModuleIso⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_379199.main := by
  intro hMatrix hOther K A _ _ _ _ _ hConnected hExt
  classical
  by_cases h : ∃ n : ℕ, 0 < n ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K)
  · obtain ⟨n, hn, ⟨e⟩⟩ := h
    obtain ⟨t, cyclic, nondeg⟩ := hMatrix K n hn
    apply symmetric_of_pairing (t.comp e.toLinearEquiv.toLinearMap)
    · intro x y
      change t (e (x * y)) = t (e (y * x))
      simpa only [map_mul] using cyclic (e x) (e y)
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply nondeg
      intro Y
      obtain ⟨y, rfl⟩ := e.surjective Y
      have hy := hx y
      change t (e (y * x)) = 0 at hy
      simpa only [map_mul] using hy
  · exact hOther K A h hConnected hExt

end OMA.R_mo_379199_R1
