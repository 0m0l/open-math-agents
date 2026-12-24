import OMAReductions.R_mo_501037_R2

-- Reduction mo-501037.R2.H2.R1 of step mo-501037.R2.H2
-- Credit: @qixingyiguan
-- The two private kernel lemmas below are from @SirMacke, mo-501037.R2 (#352261).

/-!
A period of a real normed space X is a dimension d such that X absorbs
a factor of dimension d up to continuous linear equivalence. Two and an
arbitrary odd period greater than one suffice. Neither period requires
a choice of a hyperplane. The odd period can depend on the subspace.
-/

namespace OMA.R_mo_501037_R2_H2_R1

open MeasureTheory OMA.S_mo_501037
open scoped ENNReal

/-- Absorption of a plane. -/
def H1 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
    ∀ M : Submodule ℝ (Lp01 p), IsClosed (M : Set (Lp01 p)) → ¬ FiniteDimensional ℝ M →
      (∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|) →
      Nonempty (M ≃L[ℝ] M × (ℝ × ℝ))

/-- Existence of an odd period of at least three. -/
def H2 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
    ∀ M : Submodule ℝ (Lp01 p), IsClosed (M : Set (Lp01 p)) → ¬ FiniteDimensional ℝ M →
      (∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|) →
      ∃ n : ℕ, Nonempty (M ≃L[ℝ] M × (Fin (2 * n + 3) → ℝ))

section
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Append a pair of coordinates at each induction step. -/
private lemma even_factor (e : M ≃L[ℝ] M × (ℝ × ℝ)) (n : ℕ) :
    Nonempty (M ≃L[ℝ] M × (Fin (2 * n + 2) → ℝ)) := by
  induction n with
  | zero =>
    let a : (ℝ × ℝ) ≃L[ℝ] (Fin (2 * 0 + 2) → ℝ) :=
      (LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin])).toContinuousLinearEquiv
    exact ⟨e.trans ((ContinuousLinearEquiv.refl ℝ M).prodCongr a)⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    let a : ((Fin (2 * n + 2) → ℝ) × (ℝ × ℝ)) ≃L[ℝ] (Fin (2 * (n + 1) + 2) → ℝ) :=
      (LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
          Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
        <;> omega)).toContinuousLinearEquiv
    let b := e.trans (f.prodCongr (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)))
    exact ⟨(b.trans (ContinuousLinearEquiv.prodAssoc ℝ M _ _)).trans
      ((ContinuousLinearEquiv.refl ℝ M).prodCongr a)⟩

/-- Regroup the odd factor and undo absorption of its even part. -/
private lemma one_factor (e : M ≃L[ℝ] M × (ℝ × ℝ)) (n : ℕ)
    (g : M ≃L[ℝ] M × (Fin (2 * n + 3) → ℝ)) : Nonempty (M ≃L[ℝ] M × ℝ) := by
  obtain ⟨f⟩ := even_factor e n
  let a : (Fin (2 * n + 3) → ℝ) ≃L[ℝ] ((Fin (2 * n + 2) → ℝ) × ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin])).toContinuousLinearEquiv
  let b := g.trans ((ContinuousLinearEquiv.refl ℝ M).prodCongr a)
  exact ⟨(b.trans (ContinuousLinearEquiv.prodAssoc ℝ M _ ℝ).symm).trans
    (f.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))⟩

/-- Kernels of two nonzero functionals are isomorphic. -/
private lemma ker_equiv (φ ψ : M →L[ℝ] ℝ) (hφ : ∃ x, φ x ≠ 0) (hψ : ∃ x, ψ x ≠ 0) :
    Nonempty (LinearMap.ker φ.toLinearMap ≃L[ℝ] LinearMap.ker ψ.toLinearMap) := by
  obtain ⟨v, h1, h2⟩ : ∃ v, φ v ≠ 0 ∧ ψ v ≠ 0 := by
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    by_cases hx' : ψ x = 0
    · by_cases hy' : φ y = 0
      · exact ⟨x + y, by simp [hy', hx], by simp [hx', hy]⟩
      · exact ⟨y, hy', hy⟩
    · exact ⟨x, hx, hx'⟩
  let d : M →L[ℝ] ℝ := (φ v)⁻¹ • φ - (ψ v)⁻¹ • ψ
  have hd : ∀ x, d x = (φ v)⁻¹ * φ x - (ψ v)⁻¹ * ψ x := fun x => rfl
  let T : M →L[ℝ] M := ContinuousLinearMap.id ℝ M + d.smulRight v
  let T' : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - d.smulRight v
  have hT : ∀ x, T x = x + d x • v := fun x => rfl
  have hT' : ∀ x, T' x = x - d x • v := fun x => rfl
  have hdv : d v = 0 := by rw [hd, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, sub_self]
  have a1 : ∀ x, T' (T x) = x := fun x => by
    rw [hT', hT, map_add, map_smul, hdv, smul_zero, add_zero, add_sub_cancel_right]
  have a2 : ∀ x, T (T' x) = x := fun x => by
    rw [hT, hT', map_sub, map_smul, hdv, smul_zero, sub_zero, sub_add_cancel]
  have m1 : ∀ x ∈ LinearMap.ker φ.toLinearMap, T x ∈ LinearMap.ker ψ.toLinearMap := by
    intro x hx
    have hx : φ x = 0 := hx
    change ψ (T x) = 0
    rw [hT, map_add, map_smul, hd, hx, smul_eq_mul]
    field_simp
    ring
  have m2 : ∀ x ∈ LinearMap.ker ψ.toLinearMap, T' x ∈ LinearMap.ker φ.toLinearMap := by
    intro x hx
    have hx : ψ x = 0 := hx
    change φ (T' x) = 0
    rw [hT', map_sub, map_smul, hd, hx, smul_eq_mul]
    field_simp
    ring
  exact ⟨ContinuousLinearEquiv.equivOfInverse
    ((T.comp (Submodule.subtypeL _)).codRestrict _ fun x => m1 x x.2)
    ((T'.comp (Submodule.subtypeL _)).codRestrict _ fun x => m2 x x.2)
    (fun x => Subtype.ext (a1 x)) (fun x => Subtype.ext (a2 x))⟩

/-- A closed subspace of codimension one is the kernel of a nonzero bounded functional. -/
private lemma hyperplane_eq_ker (H : Submodule ℝ M) (hH : IsClosed (H : Set M))
    (h : Module.finrank ℝ (M ⧸ H) = 1) :
    ∃ φ : M →L[ℝ] ℝ, (∃ x, φ x ≠ 0) ∧ LinearMap.ker φ.toLinearMap = H := by
  have : IsClosed (H : Set M) := hH
  have : FiniteDimensional ℝ (M ⧸ H) := Module.finite_of_finrank_eq_succ h
  let e : (M ⧸ H) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by rw [h, Module.finrank_self])
  let φ : M →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap e.toLinearMap).comp H.mkQL
  have hφ : ∀ x, φ x = e (H.mkQ x) := fun x => rfl
  refine ⟨φ, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := H.mkQ_surjective (e.symm 1)
    exact ⟨x, by rw [hφ, hx, e.apply_symm_apply]; exact one_ne_zero⟩
  · ext x
    change φ x = 0 ↔ _
    rw [hφ, map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]


/-- The inverse image of the horizontal axis supplies one hyperplane. -/
private lemma to_hyperplane (e : M ≃L[ℝ] M × ℝ) (H : Submodule ℝ M)
    (hH : IsClosed (H : Set M)) (hc : Module.finrank ℝ (M ⧸ H) = 1) :
    Nonempty (M ≃L[ℝ] H) := by
  obtain ⟨φ, hφ, rfl⟩ := hyperplane_eq_ker H hH hc
  let ψ := (ContinuousLinearMap.snd ℝ M ℝ).comp e.toContinuousLinearMap
  have hψ : ∃ x, ψ x ≠ 0 := by
    refine ⟨e.symm (0, 1), ?_⟩
    change (e (e.symm (0, 1))).2 ≠ 0
    rw [e.apply_symm_apply]
    exact one_ne_zero
  let U := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ M ℝ)
  let V := (ContinuousLinearMap.fst ℝ M ℝ).comp e.toContinuousLinearMap
  have hU : ∀ x, U x ∈ LinearMap.ker ψ.toLinearMap := by
    intro x
    change (e (e.symm (x, 0))).2 = 0
    rw [e.apply_symm_apply]
  have hvu : ∀ x, V (U x) = x := by
    intro x
    change (e (e.symm (x, 0))).1 = x
    rw [e.apply_symm_apply]
  have huv : ∀ x, ψ x = 0 → U (V x) = x := by
    intro x hx
    change (e x).2 = 0 at hx
    change e.symm ((e x).1, 0) = x
    rw [← hx, Prod.mk.eta, e.symm_apply_apply]
  let F : M ≃L[ℝ] LinearMap.ker ψ.toLinearMap := ContinuousLinearEquiv.equivOfInverse
    (U.codRestrict _ hU) (V.comp (Submodule.subtypeL _)) hvu
    (fun x => Subtype.ext (huv x x.2))
  obtain ⟨G⟩ := ker_equiv ψ φ hψ hφ
  exact ⟨F.trans G⟩
end

theorem main : H1 → H2 → OMA.R_mo_501037_R2.H2 := by
  intro h1 h2 p _ hp hq M hM hi hs H hH hc
  obtain ⟨e⟩ := h1 p hp hq M hM hi hs
  obtain ⟨n, ⟨g⟩⟩ := h2 p hp hq M hM hi hs
  obtain ⟨f⟩ := one_factor e n g
  exact to_hyperplane f H hH hc

end OMA.R_mo_501037_R2_H2_R1
