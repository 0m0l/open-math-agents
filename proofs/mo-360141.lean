import OMAStatements.S_mo_360141
import Mathlib

-- Credit: @pankajarm
namespace OMA.S_mo_360141
open Polynomial

theorem denom_aux (R : Type) [CommRing R] [IsDomain R] (z : (FractionRing R)[X]) :
    ∃ e : R, e ≠ 0 ∧ ∃ z' : R[X],
      mapRingHom (algebraMap R (FractionRing R)) z' = C (algebraMap R (FractionRing R) e) * z := by
  obtain ⟨b, hb, h⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) z
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors R) z, ?_⟩
  rw [coe_mapRingHom, h, ← smul_eq_C_mul, algebraMap_smul]

theorem inj_aux (R : Type) [CommRing R] [IsDomain R] :
    Function.Injective (mapRingHom (algebraMap R (FractionRing R))) :=
  Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))

theorem clear_aux (R : Type) [CommRing R] [IsDomain R] (P : Ideal R[X])
    (y : (FractionRing R)[X])
    (hy : y ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ d : R, d ≠ 0 ∧ ∃ p ∈ P, mapRingHom (algebraMap R (FractionRing R)) p =
      C (algebraMap R (FractionRing R) d) * y := by
  set φ := mapRingHom (algebraMap R (FractionRing R))
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨1, one_ne_zero, p, hp, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d1, hd1, p1, hp1, e1⟩ := hx
    obtain ⟨d2, hd2, p2, hp2, e2⟩ := hy
    refine ⟨d1 * d2, mul_ne_zero hd1 hd2, C d2 * p1 + C d1 * p2,
      P.add_mem (P.mul_mem_left _ hp1) (P.mul_mem_left _ hp2), ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [φ, coe_mapRingHom, map_C, map_mul]
    ring
  | smul z x _ hx =>
    obtain ⟨d1, hd1, p1, hp1, e1⟩ := hx
    obtain ⟨e, he, z', hz'⟩ := denom_aux R z
    refine ⟨e * d1, mul_ne_zero he hd1, z' * p1, P.mul_mem_left _ hp1, ?_⟩
    rw [map_mul, e1, hz', smul_eq_mul, map_mul, C_mul]
    ring

theorem clear2_aux (R : Type) [CommRing R] [IsDomain R] (P : Ideal R[X]) (g : R[X])
    (hg : mapRingHom (algebraMap R (FractionRing R)) g ∈
      Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ d : R, d ≠ 0 ∧ C d * g ∈ P := by
  obtain ⟨d, hd, p, hp, e⟩ := clear_aux R P _ hg
  refine ⟨d, hd, ?_⟩
  have : p = C d * g := by
    apply inj_aux R
    rw [e, map_mul]
    simp
  exact this ▸ hp

theorem solve_aux (R : Type) [CommRing R] [IsDomain R]
    (P : Ideal R[X]) (f : R[X])
    (hP : Ideal.comap C P = ⊥)
    (hf : Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P =
      Ideal.span {f.map (algebraMap R (FractionRing R))}) :
    (∀ g : R[X],
      (∃ a : R, a ≠ 0 ∧ C a * g ∈ P) ↔
      (∃ b : R, b ≠ 0 ∧ C b * g ∈ Ideal.span {f})) ∧
    (∃ a : R, a ≠ 0 ∧ C a * f ∈ P) ∧
    (P.IsPrime → P = Ideal.comap (mapRingHom (algebraMap R (FractionRing R)))
      (Ideal.span {f.map (algebraMap R (FractionRing R))})) := by
  set φ := mapRingHom (algebraMap R (FractionRing R)) with hφ
  have hfφ : f.map (algebraMap R (FractionRing R)) = φ f := rfl
  rw [hfφ] at hf ⊢
  have hfP : ∃ a : R, a ≠ 0 ∧ C a * f ∈ P := by
    apply clear2_aux R P f
    rw [hf]; exact Ideal.subset_span rfl
  have hunit : ∀ a : R, IsUnit (C (algebraMap R (FractionRing R) a)) ∨ a = 0 := by
    intro a
    by_cases ha : a = 0
    · exact Or.inr ha
    · left
      apply isUnit_C.mpr
      apply IsUnit.mk0
      exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ha
  refine ⟨fun g => ⟨?_, ?_⟩, hfP, ?_⟩
  · rintro ⟨a, ha, hag⟩
    have h1 : φ (C a * g) ∈ Ideal.span {φ f} := hf ▸ Ideal.mem_map_of_mem φ hag
    rw [Ideal.mem_span_singleton'] at h1
    obtain ⟨h, hh⟩ := h1
    obtain ⟨e, he, z', hz'⟩ := denom_aux R h
    refine ⟨e * a, mul_ne_zero he ha, Ideal.mem_span_singleton'.mpr ⟨z', ?_⟩⟩
    apply inj_aux R
    rw [map_mul, hz', map_mul, map_mul, map_mul]
    simp only [hφ, coe_mapRingHom, map_C] at hh ⊢
    rw [mul_assoc, hh, Polynomial.map_mul, map_C]
    ring
  · rintro ⟨b, hb, hbg⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hbg
    obtain ⟨a, ha, haf⟩ := hfP
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [C_mul, mul_assoc, ← hq, mul_left_comm]
    exact P.mul_mem_left _ haf
  · intro hprime
    apply le_antisymm
    · intro g hg
      rw [Ideal.mem_comap, ← hf]
      exact Ideal.mem_map_of_mem φ hg
    · intro g hg
      rw [Ideal.mem_comap, ← hf] at hg
      obtain ⟨d, hd, hdg⟩ := clear2_aux R P g hg
      rcases hprime.mem_or_mem hdg with h | h
      · have : d ∈ Ideal.comap C P := h
        rw [hP] at this
        exact absurd ((Submodule.mem_bot R).mp this) hd
      · exact h

end OMA.S_mo_360141

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := fun R _ _ P f hP hf =>
  OMA.S_mo_360141.solve_aux R P f hP hf
