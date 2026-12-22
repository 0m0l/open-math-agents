import OMAStatements.S_mo_196098

open OMA.S_mo_196098

namespace OMA.P_mo_196098

theorem trdeg_eq (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic k K] (S : Set L) :
    Algebra.trdeg K (Algebra.adjoin K S) = Algebra.trdeg k (Algebra.adjoin k S) := by
  set A := Algebra.adjoin k S
  set B := Algebra.adjoin K S
  have le : A ≤ B.restrictScalars k := Algebra.adjoin_le (Algebra.subset_adjoin (R := K))
  letI : Algebra A B := (Subalgebra.inclusion le).toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (Subalgebra.inclusion_injective le)
  have hAL : ∀ b : L, b ∈ B → IsAlgebraic A b := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      exact isAlgebraic_algebraMap (R := A) (A := L) (⟨x, Algebra.subset_adjoin hx⟩ : A)
    | algebraMap r =>
      have h1 : IsAlgebraic k r := Algebra.IsAlgebraic.isAlgebraic r
      have h2 : IsAlgebraic k (algebraMap K L r) := h1.algHom (IsScalarTower.toAlgHom k K L)
      exact h2.extendScalars (R := k) (S := A) (algebraMap k A).injective
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  haveI : Algebra.IsAlgebraic A B := ⟨fun b => by
    have := hAL (b : L) b.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A B L) Subtype.val_injective).mp this⟩
  have e1 := trdeg_add_eq (R := k) (S := A) (A := B)
  have e2 := trdeg_add_eq (R := k) (S := K) (A := B)
  rw [trdeg_eq_zero (R := A) (A := B), add_zero] at e1
  rw [trdeg_eq_zero (R := k) (A := K), zero_add] at e2
  rw [e2, e1]

noncomputable def val {k : Type} [Field k] {n : ℕ} (I : Equations k n)
    (x : Mat n (LaurentSeries k)) (K : Type) [Field K] (L : Type) [Field L]
    (iKL : Algebra K L) (ikL : Algebra k L) : WithBot ℕ∞ :=
  let y := x.map (fun a => HahnSeries.map a (algebraMap k L))
  ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
      ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
        (↑(Cardinal.toENat (Algebra.trdeg K (Algebra.adjoin K
          {a : L | ∃ i j m, ((g * h) i j).coeff m = a}))) : WithBot ℕ∞)

theorem fd_eq {k : Type} [Field k] {n : ℕ} (I : Equations k n)
    (x : Mat n (LaurentSeries k)) (K : Type) [Field K] [Algebra k K] :
    fiberDim I x K = ⨆ (L : Type) (_ : Field L) (iKL : Algebra K L) (_ : IsAlgClosed L),
      val I x K L iKL ((algebraMap K L).comp (algebraMap k K)).toAlgebra := rfl

theorem val_eq {k : Type} [Field k] {n : ℕ} (I : Equations k n)
    (x : Mat n (LaurentSeries k)) (K : Type) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (L : Type) [Field L] (iKL : Algebra K L) (ikL : Algebra k L)
    (hs : ∀ r : k, algebraMap k L r = algebraMap K L (algebraMap k K r)) :
    val I x K L iKL ikL = val I x k L ikL ikL := by
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq hs
  unfold val
  simp only [trdeg_eq k K L]

theorem comp_id {k : Type} [Field k] (L : Type) [Field L] (ikL : Algebra k L) :
    ((algebraMap k L).comp (algebraMap k k)).toAlgebra = ikL :=
  Algebra.algebra_ext _ _ fun _ => rfl

end OMA.P_mo_196098

open OMA.P_mo_196098 in
theorem OMA.solution : type_of% @OMA.S_mo_196098.main := by
  intro k _ _ n I _ x _ K _ _ _
  rw [fd_eq, fd_eq]
  apply le_antisymm
  · refine iSup_le fun L => iSup_le fun _ => iSup_le fun iKL => iSup_le fun _ => ?_
    rw [val_eq I x K L iKL _ (fun _ => rfl)]
    refine le_iSup_of_le L (le_iSup_of_le ‹_› (le_iSup_of_le
      ((algebraMap K L).comp (algebraMap k K)).toAlgebra (le_iSup_of_le ‹_› ?_)))
    rw [comp_id]
  · refine iSup_le fun L => iSup_le fun _ => iSup_le fun ikL => iSup_le fun _ => ?_
    let f : K →ₐ[k] L := IsAlgClosed.lift
    letI iKL : Algebra K L := f.toRingHom.toAlgebra
    have hc : ((algebraMap K L).comp (algebraMap k K)).toAlgebra = ikL :=
      Algebra.algebra_ext _ _ fun r => f.commutes r
    refine le_iSup_of_le L (le_iSup_of_le ‹_› (le_iSup_of_le iKL (le_iSup_of_le ‹_› ?_)))
    rw [hc, val_eq I x K L iKL ikL (fun r => (f.commutes r).symm), comp_id]
