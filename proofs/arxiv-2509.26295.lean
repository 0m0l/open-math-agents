import OMAStatements.S_arxiv_2509_26295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_26295.main := by
  intro K _ _ r A₀ hA p m hm R
  set L : Module.End K (Matrix (Fin r) (Fin r) K) :=
    LinearMap.mulLeft K A₀ - p • LinearMap.mulRight K A₀ with hL
  have hl : IsNilpotent (LinearMap.mulLeft K A₀) := by
    rwa [LinearMap.isNilpotent_mulLeft_iff]
  have hr : IsNilpotent (p • LinearMap.mulRight K A₀) := by
    have : IsNilpotent (LinearMap.mulRight K A₀) := by
      rwa [LinearMap.isNilpotent_mulRight_iff]
    exact this.smul p
  have hc : Commute (LinearMap.mulLeft K A₀) (p • LinearMap.mulRight K A₀) :=
    (LinearMap.commute_mulLeft_right A₀ A₀).smul_right p
  have hLn : IsNilpotent L := Commute.isNilpotent_sub hc hl hr
  have hmK : (m : K) ≠ 0 := by exact_mod_cast hm
  have hu : IsUnit ((m : K) • (1 : Module.End K (Matrix (Fin r) (Fin r) K))) := by
    have : IsUnit (algebraMap K (Module.End K (Matrix (Fin r) (Fin r) K)) (m : K)) :=
      (IsUnit.mk0 _ hmK).map _
    rwa [Algebra.algebraMap_eq_smul_one] at this
  have hcomm : Commute L ((m : K) • (1 : Module.End K (Matrix (Fin r) (Fin r) K))) :=
    (Commute.one_right L).smul_right _
  have hT := hLn.isUnit_add_left_of_commute hu hcomm
  rw [Module.End.isUnit_iff] at hT
  have key : ∀ X, ((m : K) • (1 : Module.End K (Matrix (Fin r) (Fin r) K)) + L) X =
      (m : K) • X + A₀ * X - p • (X * A₀) := by
    intro X
    simp [hL, add_sub_assoc]
  simp_rw [← key]
  exact hT.existsUnique R
