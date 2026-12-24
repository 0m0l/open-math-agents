import OMAReductions.R_mo_306718_R1
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.Ideal

/- The reduction to this principal-open case is credited to @bigdegenenergy. -/

open scoped ENat
open OMA.S_mo_306718 (DepthAtLeast IsCohenMacaulay)

private theorem localization_principal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsPrincipalIdealRing R] (M : Submonoid R) [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  constructor
  intro J
  let I : Ideal R := J.comap (algebraMap R S)
  let x := Submodule.IsPrincipal.generator I
  have hI : Ideal.span ({x} : Set R) = I := Ideal.span_singleton_generator I
  have hJ : I.map (algebraMap R S) = J := IsLocalization.map_under M S J
  refine ⟨⟨algebraMap R S x, ?_⟩⟩
  change J = Ideal.span ({algebraMap R S x} : Set S)
  rw [← hJ, ← hI, Ideal.map_span, Set.image_singleton]

private theorem local_depth_of_dim_le_one (R : Type*) [CommRing R] [IsLocalRing R]
    [IsDomain R] (hd : ringKrullDim R ≤ 1) (n : ℕ)
    (hn : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R) : DepthAtLeast R n := by
  have hn' : n ≤ 1 := by
    have h : ((n : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := hn.trans hd
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with rfl | rfl
  · exact ⟨[], rfl, by simp, RingTheory.Sequence.IsRegular.nil R R⟩
  · have hf : ¬ IsField R := by
      intro hfield
      rw [ringKrullDim_eq_zero_of_isField hfield] at hn
      have h : (1 : ℕ) ≤ 0 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hn)
      exact (by decide : ¬ (1 : ℕ) ≤ 0) h
    have hm : IsLocalRing.maximalIdeal R ≠ ⊥ :=
      fun h => hf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have hmem : ∀ y ∈ [x], y ∈ IsLocalRing.maximalIdeal R := by simpa using hx
    refine ⟨[x], rfl, hmem, ?_⟩
    apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
    · exact hmem
    · exact (RingTheory.Sequence.isWeaklyRegular_singleton_iff R x).mpr
        (fun _ _ he => mul_left_cancel₀ hx0 he)

theorem OMA.solution : OMA.R_mo_306718_R1.H1 := by
  intro f hf
  let _ : IsDomain (Localization.Away f) := Localization.Away.isDomain hf
  let _ : IsPrincipalIdealRing (Localization.Away f) := localization_principal (Submonoid.powers f)
  intro P hP n hn
  let _ : IsPrincipalIdealRing (Localization.AtPrime P) := localization_principal P.primeCompl
  have hd : ringKrullDim (Localization.AtPrime P) ≤ 1 :=
    (Ring.krullDimLE_iff (R := Localization.AtPrime P)).mp inferInstance
  exact local_depth_of_dim_le_one _ hd n hn
