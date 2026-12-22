import OMAStatements.S_mo_141951
import Mathlib

/-!
Take g = [[1, X], [X, 1 + X^2]] and h = [[1, 1], [X^2, 1 + X^2]]: both have determinant one and
the same trace, hence the same (nonzero) discriminant X^2 (4 + X^2). When the entry b is 1 the
relations are exactly the kernel of the surjective form (a - d) w + y + c z, so the cotangent
module is free of rank one and torsion free: defect h = 0. For g all relations have second
coordinate with zero constant coefficient, while X kills the class of (0, 1, -1); this class is a
nonzero torsion element, so defect g is nonzero.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_141951.main := by
  have hfree : ∀ M : OMA.S_mo_141951.Matrix₂, M.b = 1 → OMA.S_mo_141951.defect M = 0 := by
    intro M hb
    have key : ∀ v ∈ OMA.S_mo_141951.relations M,
        (M.a - M.d) * v.1 + v.2.1 + M.c * v.2.2 = 0 := by
      intro v hv
      rw [OMA.S_mo_141951.relations] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [OMA.S_mo_141951.relation₁, hb]; ring
        · simp only [OMA.S_mo_141951.relation₂, hb]; ring
        · simp only [OMA.S_mo_141951.relation₃]; ring
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Prod.fst_add, Prod.snd_add]; linear_combination hx + hy
      | smul r x _ hx =>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination r * hx
    have hsub : ∀ v : OMA.S_mo_141951.LinearForms,
        (M.a - M.d) * v.1 + v.2.1 + M.c * v.2.2 = 0 → v ∈ OMA.S_mo_141951.relations M := by
      intro v hv
      have e : v = v.1 • OMA.S_mo_141951.relation₂ M + (-v.2.2) • OMA.S_mo_141951.relation₁ M := by
        obtain ⟨w, y, z⟩ := v
        simp only [OMA.S_mo_141951.relation₁, OMA.S_mo_141951.relation₂, hb] at hv ⊢
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
        exact ⟨by ring, by linear_combination hv, by ring⟩
      rw [e, OMA.S_mo_141951.relations]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hz : ∀ x : Submodule.torsion (PowerSeries ℂ) (OMA.S_mo_141951.Cotangent M),
        (x : OMA.S_mo_141951.Cotangent M) = 0 := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_torsion_iff] at hx
      obtain ⟨⟨r, hr⟩, hrx⟩ := hx
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change r • (Submodule.Quotient.mk v : OMA.S_mo_141951.Cotangent M) = 0 at hrx
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrx
      have h1 := key _ hrx
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
      have h2 : r * ((M.a - M.d) * v.1 + v.2.1 + M.c * v.2.2) = 0 := by
        linear_combination h1
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      have h3 := (mul_eq_zero.mp h2).resolve_left hr0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hsub v h3)
    rw [OMA.S_mo_141951.defect, Module.length_eq_zero_iff]
    exact ⟨fun x y => Subtype.ext (by rw [hz x, hz y])⟩
  have hg : ∀ M : OMA.S_mo_141951.Matrix₂, M.b = X → M.c = X →
      constantCoeff (M.d - M.a) = 0 → OMA.S_mo_141951.defect M ≠ 0 := by
    intro M hb hc hda
    have key : ∀ v ∈ OMA.S_mo_141951.relations M, constantCoeff v.2.1 = 0 := by
      intro v hv
      rw [OMA.S_mo_141951.relations] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · simp [OMA.S_mo_141951.relation₁, hc]
        · simpa [OMA.S_mo_141951.relation₂] using hda
        · simp [OMA.S_mo_141951.relation₃]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    have hx0 : (Submodule.Quotient.mk ((0, 1, -1) : OMA.S_mo_141951.LinearForms) :
        OMA.S_mo_141951.Cotangent M) ∈
        Submodule.torsion (PowerSeries ℂ) (OMA.S_mo_141951.Cotangent M) := by
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩, ?_⟩
      change (X : PowerSeries ℂ) • (Submodule.Quotient.mk ((0, 1, -1) : OMA.S_mo_141951.LinearForms) :
        OMA.S_mo_141951.Cotangent M) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have e : (X : PowerSeries ℂ) • ((0, 1, -1) : OMA.S_mo_141951.LinearForms) =
          OMA.S_mo_141951.relation₁ M := by
        simp only [OMA.S_mo_141951.relation₁, hb, hc, Prod.smul_mk, smul_eq_mul, mul_zero,
          mul_one, mul_neg]
      rw [e, OMA.S_mo_141951.relations]
      exact Submodule.subset_span (by simp)
    rw [OMA.S_mo_141951.defect, Ne, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial]
    refine ⟨⟨⟨_, hx0⟩, 0, ?_⟩⟩
    intro e
    have e2 : (Submodule.Quotient.mk ((0, 1, -1) : OMA.S_mo_141951.LinearForms) :
        OMA.S_mo_141951.Cotangent M) = 0 := congrArg Subtype.val e
    rw [Submodule.Quotient.mk_eq_zero] at e2
    have := key _ e2
    simp at this
  have h4 : (4 + X ^ 2 : PowerSeries ℂ) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    have h4' : constantCoeff (4 : PowerSeries ℂ) = 4 := map_ofNat constantCoeff 4
    simp only [map_add, map_pow, constantCoeff_X, h4', map_zero] at this
    norm_num at this
  have hdisc : ((1 : PowerSeries ℂ) + (1 + X ^ 2)) ^ 2 - 4 ≠ 0 := by
    rw [show ((1 : PowerSeries ℂ) + (1 + X ^ 2)) ^ 2 - 4 = X ^ 2 * (4 + X ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) h4
  refine ⟨⟨1, X, X, 1 + X ^ 2⟩, ⟨1, 1, X ^ 2, 1 + X ^ 2⟩, ?_, ?_, hdisc, hdisc, rfl, ?_⟩
  · show (1 : PowerSeries ℂ) * (1 + X ^ 2) - X * X = 1
    ring
  · show (1 : PowerSeries ℂ) * (1 + X ^ 2) - 1 * X ^ 2 = 1
    ring
  · rw [hfree ⟨1, 1, X ^ 2, 1 + X ^ 2⟩ rfl]
    exact hg _ rfl rfl (by simp)
