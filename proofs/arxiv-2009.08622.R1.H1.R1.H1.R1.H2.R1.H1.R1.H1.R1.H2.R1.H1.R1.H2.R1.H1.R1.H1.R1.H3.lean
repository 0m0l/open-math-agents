import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Trace.Basic

-- Credit: @bigdegenenergy

open Polynomial IntermediateField
open scoped Classical

noncomputable section

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

private abbrev GeometricField (L : Type) [Field L] [CharZero L] :=
  IntermediateField.adjoin L (algebraicClosure ℚ (AlgebraicClosure L) : Set (AlgebraicClosure L))

-- The trace pairing detects a nonzero coefficient from the constant field.
-- Each conjugate of the square root differs from it by a sign, so the
-- trace expression multiplied by the square root is an algebraic constant.
set_option maxHeartbeats 150000 in
private theorem trace_descent {L E Ω : Type} [Field L] [CharZero L] [Field E] [CharZero E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra L E] [Algebra E Ω] [Algebra L Ω]
    [IsScalarTower L E Ω] [FiniteDimensional L E]
    (b : E) (hb : b ≠ 0) (x : L) (hx : b ^ 2 = algebraMap L E x)
    (hspan : b ∈ Submodule.span L (algebraicClosure ℚ E : Set E)) :
    ∃ a : L, a ≠ 0 ∧ IsIntegral ℚ (x * a ^ 2) := by
  have : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower ℚ L Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let i := algebraMap E Ω
  let tr : E →ₗ[L] L :=
    { toFun := fun c => Algebra.trace L E (c / b)
      map_add' := fun c d => by rw [add_div, map_add]
      map_smul' := fun r c => by rw [smul_div_assoc, map_smul]; rfl }
  have htr (c : E) : tr c = Algebra.trace L E (c / b) := rfl
  have htrb : tr b ≠ 0 := by
    rw [htr, div_self hb, ← (algebraMap L E).map_one, Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ algebraicClosure ℚ E, tr c ≠ 0 := by
    by_contra! hn
    apply htrb
    have hle : Submodule.span L (algebraicClosure ℚ E : Set E) ≤ tr.ker :=
      Submodule.span_le.mpr (fun c hc => LinearMap.mem_ker.mpr (hn c hc))
    exact LinearMap.mem_ker.mp (hle hspan)
  have hbc : IsIntegral ℚ (i b * algebraMap L Ω (tr c)) := by
    rw [htr, trace_eq_sum_embeddings Ω, Finset.mul_sum]
    apply IsIntegral.sum
    intro σ _
    have hs : σ b ^ 2 = i b ^ 2 := by
      rw [← map_pow, hx, AlgHom.commutes, ← map_pow, hx, ← IsScalarTower.algebraMap_apply]
    have hc' : IsIntegral ℚ (σ c) :=
      (mem_algebraicClosure_iff'.mp hc).map (σ.restrictScalars ℚ)
    have hbn : i b ≠ 0 := fun he => hb (i.injective (he.trans (map_zero i).symm))
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
    · rw [map_div₀, h, mul_comm, div_mul_cancel₀ _ hbn]
      exact hc'
    · rw [map_div₀, h, div_neg, mul_neg, mul_comm (i b), div_mul_cancel₀ _ hbn]
      exact hc'.neg
  have hsq : (i b * algebraMap L Ω (tr c)) ^ 2 =
      algebraMap L Ω (x * (tr c) ^ 2) := by
    rw [mul_pow, ← map_pow, hx, ← IsScalarTower.algebraMap_apply, map_mul, map_pow]
  refine ⟨tr c, hcs, (isIntegral_algebraMap_iff (algebraMap L Ω).injective).mp ?_⟩
  rw [← hsq]
  exact hbc.pow 2

set_option maxHeartbeats 180000 in
private theorem descent_in_closure (L Ω : Type) [Field L] [CharZero L] [Field Ω] [CharZero Ω]
    [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] (x : Lˣ) (y : Ω)
    (hy : y ∈ adjoin L (algebraicClosure ℚ Ω : Set Ω))
    (hΩ : algebraMap L Ω (x : L) = y ^ 2) :
    ∃ c z : Lˣ, IsIntegral ℚ (c : L) ∧ x = c * z ^ 2 := by
  obtain ⟨T, hT, hyT⟩ := exists_finset_of_mem_adjoin hy
  let E := adjoin L (T : Set Ω)
  let b : E := ⟨y, hyT⟩
  have hb : b ≠ 0 := by
    intro he
    have hy0 : y = 0 := congrArg (fun z : E => (z : Ω)) he
    exact x.ne_zero ((algebraMap L Ω).injective (by rw [hΩ, hy0]; simp))
  have hx : b ^ 2 = algebraMap L E (x : L) := Subtype.ext hΩ.symm
  have : FiniteDimensional L E := finiteDimensional_adjoin
    (fun c _ => Algebra.IsIntegral.isIntegral c)
  have : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let C := algebraicClosure ℚ E
  have htop : Algebra.adjoin L (C : Set E) = ⊤ := by
    apply (Subalgebra.map_injective E.val.injective)
    rw [← Algebra.adjoin_image, Algebra.map_top, IntermediateField.range_val]
    rw [adjoin_toSubalgebra]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨c, _, rfl⟩
      rw [← adjoin_toSubalgebra]
      exact c.property
    · apply Algebra.adjoin_mono
      intro u hu
      refine ⟨⟨u, subset_adjoin L _ hu⟩, ?_, rfl⟩
      apply mem_algebraicClosure_iff'.mpr
      exact (isIntegral_algebraMap_iff E.val.injective).mp
        (mem_algebraicClosure_iff'.mp (hT hu))
  have hspan : b ∈ Submodule.span L (C : Set E) := by
    have hbtop : b ∈ (Algebra.adjoin L (C : Set E)).toSubmodule := by simp [htop]
    rw [Algebra.adjoin_eq_span, show Submonoid.closure (C : Set E) = C.toSubmonoid from
      Submonoid.closure_eq C.toSubmonoid] at hbtop
    exact hbtop
  obtain ⟨a, ha, hI⟩ := trace_descent (Ω := Ω) b hb (x : L) hx hspan
  let u := Units.mk0 a ha
  let c := x * u ^ 2
  refine ⟨c, u⁻¹, hI, ?_⟩
  dsimp [c]
  group

private theorem descent (L : Type) [Field L] [CharZero L] (x : Lˣ)
    (h : IsSquare (Units.map (algebraMap L (GeometricField L)).toMonoidHom x)) :
    ∃ c z : Lˣ, IsIntegral ℚ (c : L) ∧ x = c * z ^ 2 := by
  obtain ⟨y, hy⟩ := h.exists_sq
  let β : GeometricField L := y
  exact descent_in_closure L (AlgebraicClosure L) x β β.property
    (congrArg (fun u : (GeometricField L)ˣ => ((u : GeometricField L) : AlgebraicClosure L)) hy)

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro L _ _ x M hx
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.descent L x hx
