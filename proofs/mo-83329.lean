import OMAStatements.S_mo_83329
import Mathlib

-- Problem: mo-83329
-- Upstream: https://mathoverflow.net/questions/83329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_83329
namespace OMA.Aux_mo_83329

variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ}

lemma detCriterion (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔ IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h => Matrix.mulVec_surjective_iff_isUnit.mp h.2,
    fun h => ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩⟩

lemma specCriterion (A : Matrix (Fin g) (Fin g) R) (s : R →+* S) :
    Function.Bijective (hwLinearMap (hwSpec s A)) ↔ IsUnit (s A.det) := by
  rw [detCriterion, s.map_det]
  rfl

lemma closedCriterion (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        Function.Bijective (hwLinearMap (hwSpec (Ideal.Quotient.mk m) A)) := by
  rw [detCriterion]
  constructor
  · exact fun h m _ => (specCriterion A _).mpr (h.map _)
  intro h
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {A.det})
    (mt Ideal.span_singleton_eq_top.mp hn)
  have hu := (specCriterion A _).mp (h m)
  have hz : Ideal.Quotient.mk m A.det = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  exact hu.ne_zero hz

lemma point (t : ZMod 3) (ht : t ^ 2 + 1 ≠ 0) :
    ∃ s : SmoothBaseF3 →+* ZMod 3, s paramSmooth = t := by
  have hu : IsUnit (Polynomial.evalRingHom t (Polynomial.X ^ 2 + 1)) := by
    simpa using ht
  refine ⟨IsLocalization.Away.lift _ hu, ?_⟩
  unfold paramSmooth
  rw [IsLocalization.Away.lift_eq _ hu]
  simp

end OMA.Aux_mo_83329
open OMA.Aux_mo_83329

theorem OMA.solution : type_of% @OMA.S_mo_83329.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R inst hc g A
    refine ⟨?_, ?_, detCriterion A, closedCriterion A, ?_⟩
    · intro v w
      simp only [hwFrobOp, Pi.add_apply, add_pow_char]
      exact Matrix.mulVec_add _ _ _
    · intro r v
      simp only [hwFrobOp, Pi.smul_apply, smul_eq_mul, mul_pow]
      exact Matrix.mulVec_smul A (r ^ p) (fun i => v i ^ p)
    · constructor
      · exact fun h K _ s => (specCriterion A s).mpr (((detCriterion A).mp h).map s)
      intro h
      apply (closedCriterion A).mpr
      intro m hm
      let _ := Ideal.Quotient.field m
      exact h _ (Ideal.Quotient.mk m)
  · intro p hp K inst hc g A
    have hi : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A) := by
      rw [detCriterion, ← Matrix.isUnit_iff_isUnit_det]
      exact Matrix.mulVec_injective_iff_isUnit.symm
    let F : (Fin g → K) → Fin g → K := fun v i => v i ^ p
    have fi : Function.Injective F := by
      intro v w h
      exact funext fun i => frobenius_inj K p (congrFun h i)
    have forward : Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A) :=
      fun h => h.1.comp fi
    refine ⟨(detCriterion A).trans isUnit_iff_ne_zero, hi, forward, ?_⟩
    intro perfect
    have fs : Function.Surjective F := by
      intro v
      choose w hw using fun i => perfect (v i)
      exact ⟨w, funext hw⟩
    have back : Function.Injective (hwFrobOp p A) → Function.Bijective (hwLinearMap A) := by
      intro h
      apply hi.mpr
      intro v w e
      obtain ⟨x, rfl⟩ := fs v
      obtain ⟨y, rfl⟩ := fs w
      exact congrArg F (h (a₁ := x) (a₂ := y) e)
    have hb : Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A) :=
      ⟨fun h => h.comp (show Function.Bijective F from ⟨fi, fs⟩), fun h => back h.1⟩
    exact ⟨⟨forward, back⟩, hb, fun h => (hb.mp h).iterate, fun h => hb.mpr (h 1)⟩
  · intro p hp R inst hc
    constructor
    · rw [detCriterion, Matrix.det_fin_one]
      exact isUnit_one
    intro v
    funext i
    fin_cases i
    simp [hwFrobOp, hwMat1, Matrix.mulVec, dotProduct]
  · intro R inst hc a b c x y z hy hx
    calc
      _ = y * (x ^ 3 + a * x ^ 2 + b * x + c) * z ^ 3 := by rw [← hy]; ring
      _ = y * (x*z)^3 + a * (y*z) * (x*z)^2 + b * (y*z^2) * (x*z) + c * (y*z^3) := by ring
      _ = _ := by simp [hx]
  · obtain ⟨s, hs⟩ := point 0 (by decide)
    obtain ⟨t, ht⟩ := point 1 (by decide)
    have hu := IsLocalization.Away.algebraMap_isUnit (S := OrdinaryBaseF3)
      (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial (ZMod 3))
    rw [map_mul, map_add, map_pow, map_one, IsUnit.mul_iff] at hu
    refine ⟨?_, ⟨s, hs, ?_⟩, ⟨t, ht, ?_⟩, ?_, hu.2, ?_⟩
    · have h := IsLocalization.Away.algebraMap_isUnit (S := SmoothBaseF3)
        (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))
      rwa [map_add, map_pow, map_one] at h
    · rw [IsFiberOrdinary, specCriterion, Matrix.det_fin_one]
      change ¬ IsUnit (s paramSmooth)
      simp [hs]
    · rw [IsFiberOrdinary, specCriterion, Matrix.det_fin_one]
      change IsUnit (t paramSmooth)
      simp [ht]
    · rw [detCriterion, Matrix.det_fin_one]
      exact fun h => (h.map s).ne_zero hs
    · rw [detCriterion, Matrix.det_fin_one]
      exact hu.1
