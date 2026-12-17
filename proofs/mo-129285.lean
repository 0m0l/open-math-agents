import OMAStatements.S_mo_129285

-- Universal enveloping algebras and commutator subalgebras (MO 129285, sife).
-- Credit: @science-prince (shorter disproof via two projections).
-- Original statement and first merged disproof: @AndrewG179 (#173392), shortened by
-- @theopavlove (#251615, #258149) and filed by @gabriellignelli (#261106).
-- Related 3×3 argument on a different statement file: @bufoproover (#185601).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/173392
-- SPDX-License-Identifier: Apache-2.0

open OMA.S_mo_129285 UniversalEnvelopingAlgebra

namespace OMA.P_mo_129285

-- On a square and a primitive the Hopf commutator is a double Lie bracket.
set_option maxHeartbeats 1000000 in
private lemma doubleLie {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (x y : L) :
    hopfComm k L (ι k x ^ 2) (ι k y) = ι k ⁅x, ⁅x, y⁆⁆ := by
  let _ : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
  rw [LieHom.map_lie, LieHom.map_lie]
  simp [hopfComm, sq, comul, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    hopfCommTensor, antipode, antipodeAlgHomOp, LieRing.of_associative_ring_bracket]
  noncomm_ring

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ

end OMA.P_mo_129285
open OMA.P_mo_129285

set_option maxHeartbeats 1800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129285.main) := by
  intro h
  let _ : LieRing M := LieRing.ofAssociativeRing
  let L := M × M
  let line (t : L) : LieSubalgebra ℚ L := ⟨ℚ ∙ t, by
    intro u v hu hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show u ∈ ℚ ∙ t from hu)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ ℚ ∙ t from hv)
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact (ℚ ∙ t).zero_mem⟩
  have mem (t : L) : ι ℚ t ∈ ueaSubalg ℚ (line t) := by
    refine ⟨ι ℚ (⟨t, Submodule.mem_span_singleton_self t⟩ : line t), ?_⟩
    simp
  let e : M := !![0, 1; 0, 0]
  let f : M := !![0, 0; 1, 0]
  let x : L := (e, -e)
  let y : L := (f, -f)
  let C := lieComm ℚ (line x) (line y)
  have hc : C ≤ line ⁅x, y⁆ := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show u ∈ ℚ ∙ x from hu)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ ℚ ∙ y from hv)
    exact Submodule.mem_span_singleton.mpr ⟨a * b, by rw [smul_lie, lie_smul, mul_smul]⟩
  -- Both projections agree on C, hence on the image of its enveloping algebra.
  let p := lift ℚ (LieHom.fst ℚ M M)
  let q := lift ℚ (LieHom.snd ℚ M M)
  let _ : LieRing (UniversalEnvelopingAlgebra ℚ L) := LieRing.ofAssociativeRing
  let i := lift ℚ ((ι ℚ).comp C.incl)
  have hi : p.comp i = q.comp i := by
    apply hom_ext
    apply LieHom.ext
    intro z
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show z.val ∈ ℚ ∙ ⁅x, y⁆ from hc z.property)
    have diag : z.val.1 = z.val.2 := by
      rw [← ha]
      change a • ⁅e, f⁆ = a • ⁅-e, -f⁆
      rw [neg_lie, lie_neg, neg_neg]
    change p (i (ι ℚ z)) = q (i (ι ℚ z))
    have hi' : i (ι ℚ z) = ι ℚ z.val := lift_ι_apply ℚ ((ι ℚ).comp C.incl) z
    rw [hi']
    exact (lift_ι_apply ℚ (LieHom.fst ℚ M M) z.val).trans
      (diag.trans (lift_ι_apply ℚ (LieHom.snd ℚ M M) z.val).symm)
  have hz : ι ℚ ⁅x, ⁅x, y⁆⁆ ∈ ueaSubalg ℚ C := by
    rw [← doubleLie, h ℚ L (line x) (line y), hopfSubalgebraGenerated, Algebra.mem_sInf]
    rintro K ⟨_, hK⟩
    exact hK ⟨_, pow_mem (mem x) 2, _, mem y, rfl⟩
  obtain ⟨w, hw⟩ := hz
  change i w = _ at hw
  have eq := AlgHom.congr_fun hi w
  simp only [AlgHom.comp_apply, hw, p, q, lift_ι_apply] at eq
  have bad := congrArg (fun z : M => z 0 1) eq
  change (⁅e, ⁅e, f⁆⁆ : M) 0 1 = (⁅-e, ⁅-e, -f⁆⁆ : M) 0 1 at bad
  norm_num [e, f, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two] at bad
