import OMAStatements.S_mo_196098

open OMA.S_mo_196098
open scoped ENat
open Algebra

namespace OMA_Helpers

theorem trdeg_adjoin_eq (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [FiniteDimensional k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (s : Set L) :
    trdeg K (adjoin K s) = trdeg k (adjoin k s) := by
  let A := adjoin k s
  let B := adjoin K s
  have h : A ≤ B.restrictScalars k := adjoin_le (subset_adjoin (R := K) (s := s))
  let : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Subalgebra.inclusion_injective h)
  have : Algebra.IsIntegral A B := by
    constructor
    rintro ⟨x, hx⟩
    refine adjoin_induction (R := K) (s := s)
      (p := fun y hy => IsIntegral A (⟨y, hy⟩ : B)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact isIntegral_algebraMap (A := B) (x := (⟨y, subset_adjoin (R := k) hy⟩ : A))
    · intro r
      exact ((Algebra.IsIntegral.isIntegral (R := k) r).algebraMap (B := B)).tower_top
    · intro y z hy hz iy iz
      exact iy.add iz
    · intro y z hy hz iy iz
      exact iy.mul iz
  have h₁ := trdeg_add_eq k K (A := B)
  have h₂ := trdeg_add_eq k A (A := B)
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k K), zero_add] at h₁
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic A B), add_zero] at h₂
  exact h₁.trans h₂.symm

variable {k : Type} [Field k] {n : ℕ} (I : Equations k n)
    (x : Mat n (LaurentSeries k))

noncomputable def piece (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra k L] :
    WithBot ℕ∞ :=
  let y := x.map (fun a => HahnSeries.map a (algebraMap k L))
  ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
    ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
      (↑(Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K
        {a : L | ∃ i j m, ((g * h) i j).coeff m = a}))) : WithBot ℕ∞)

theorem piece_eq (K L : Type) [Field K] [Field L] [Algebra k K] [FiniteDimensional k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    piece I x K L = piece I x k L := by
  unfold piece
  simp only [trdeg_adjoin_eq k K L]

noncomputable def term (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra K L] :
    WithBot ℕ∞ :=
  letI := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  piece I x K L

theorem term_eq (K L : Type) [Field K] [Field L] [Algebra k K] [FiniteDimensional k K]
    [b : Algebra K L] [a : Algebra k L] [IsScalarTower k K L] :
    term I x K L = piece I x k L := by
  have e : ((algebraMap K L).comp (algebraMap k K)).toAlgebra = a :=
    Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply k K L r).symm
  unfold term
  rw [e]
  exact piece_eq I x K L

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_196098.main := by
  intro k _ _ n I _ x _ K _ _ _
  change (⨆ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L), term I x K L) =
    (⨆ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L), term I x k L)
  apply iSup_congr
  intro L
  apply iSup_congr
  intro f
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun c => ?_
    let a : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine le_iSup_of_le a (le_iSup_of_le c ?_)
    rw [term_eq I x K L, term_eq I x k L]
  · refine iSup_le fun a => iSup_le fun c => ?_
    let φ : K →ₐ[k] L := IsAlgClosed.lift
    let b : Algebra K L := φ.toRingHom.toAlgebra
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
    refine le_iSup_of_le b (le_iSup_of_le c ?_)
    rw [term_eq I x K L, term_eq I x k L]
