import OMAStatements.S_mo_273523

open OMA.S_mo_273523
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

namespace OMA.P_mo_273523

variable {F K : Type*} [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K]
variable [Algebra F K] [IsScalarTower ℂ F K]

lemma extend_deriv [FiniteDimensional F K] (D : Derivation ℂ F F) :
    ∃ E : Derivation ℂ K K, ∀ x : F, E (algebraMap F K x) = algebraMap F K (D x) := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : Differential F := ⟨D.restrictScalars ℤ⟩
  letI : Differential K := Differential.differentialFiniteDimensional F K
  letI : DifferentialAlgebra F K := Differential.differentialAlgebraFiniteDimensional
  let δ : Derivation ℤ K K := Differential.deriv
  have hδ (x : F) : δ (algebraMap F K x) = algebraMap F K (D x) :=
    deriv_algebraMap x
  have hc (c : ℂ) : δ (algebraMap ℂ K c) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ F K, hδ, Derivation.map_algebraMap, map_zero]
  let E : Derivation ℂ K K :=
    { toLinearMap := {
        toFun := δ
        map_add' := map_add δ
        map_smul' := fun c x => by
          change δ (c • x) = c • δ x
          rw [Algebra.smul_def, δ.leibniz, hc]
          simp [Algebra.smul_def] }
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  exact ⟨E, hδ⟩

lemma regular_map {d m : ℕ} {D : Fin d → Derivation ℂ F F}
    {E : Fin d → Derivation ℂ K K}
    (hE : ∀ i x, E i (algebraMap F K x) = algebraMap F K (D i x))
    {a : F} (ha : IsRegular D m a) :
    IsRegular E m (algebraMap F K a) := by
  classical
  intro V hV
  let f := algebraMap F K
  let W := V.comap f
  have hw (c : ℂ) : algebraMap ℂ F c ∈ W := by
    change algebraMap F K (algebraMap ℂ F c) ∈ V
    rw [← IsScalarTower.algebraMap_apply ℂ F K]
    exact hV c
  have h := ha W hw
  clear ha
  unfold regularCoefficients at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨xs, rfl⟩ := hx
    apply Submodule.subset_span
    let ys : Fin m → Fin d → V := fun k j => ⟨f (xs k j : F), (xs k j).property⟩
    use ys
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro k hk
    calc
      _ = Matrix.det (f.mapMatrix (fun i j => D i (xs k j : F) : Matrix (Fin d) (Fin d) F)) := by
        apply congrArg Matrix.det
        ext i j
        exact hE i (xs k j : F)
      _ = _ := (f.map_det _).symm
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
    let c' : V := ⟨f (c : F), c.property⟩
    have heq : f (c • x) = c' • f x := by
      change f ((c : F) * x) = f (c : F) * f x
      exact map_mul _ _ _
    rw [heq]
    exact Submodule.smul_mem _ c' ih

lemma nonnegativeKodaira_of_regular [FiniteDimensional F K]
    {d : ℕ} (t : Fin d → F) (D : Fin d → Derivation ℂ F F)
    (ht : IsTranscendenceBasis ℂ t)
    (hD : ∀ i j, D i (t j) = if i = j then 1 else 0)
    {m : ℕ} (hm : 0 < m) {a : F} (ha : a ≠ 0) (hra : IsRegular D m a) :
    HasNonnegativeKodairaDimension K := by
  classical
  choose E hE using fun i => extend_deriv (K := K) (D i)
  let f := algebraMap F K
  refine ⟨d, f ∘ t, E, ht.algebraMap_comp, ?_, m, hm, f a, ?_, regular_map hE hra⟩
  · intro i j
    change E i (f (t j)) = _
    rw [hE, hD]
    split <;> simp
  · exact fun hz => ha (f.injective (hz.trans (map_zero f).symm))

end OMA.P_mo_273523

open OMA.P_mo_273523

theorem OMA.solution : type_of% @OMA.S_mo_273523.main := by
  intro X Y _ _ sX sY f _ _ _ _ _ _ hCY hf _
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  obtain ⟨fField, _, hfin⟩ := hf
  letI := fField.toRingHom.toAlgebra
  letI : IsScalarTower ℂ Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => (fField.commutes c).symm
  letI : FiniteDimensional Y.functionField X.functionField := hfin
  obtain ⟨t, D, ht, hD, a, ha, hra, _⟩ := hCY
  exact nonnegativeKodaira_of_regular t D ht hD Nat.one_pos ha hra
