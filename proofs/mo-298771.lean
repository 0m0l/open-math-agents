import OMAStatements.S_mo_298771
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_298771.main := by
  classical
  intro K F E _ _ _ _ _ _ _ hr hc x hx
  let p := minpoly F x
  obtain ⟨σ, hs, ht⟩ := hc (p.support.image p.coeff)
  choose f hf using ht
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  let g : K →+* F := { toFun := f, map_one' := hinj (by rw [← hf]; simp), map_zero' := hinj (by rw [← hf]; simp), map_add' := fun a b => hinj (by simp only [map_add, ← hf]), map_mul' := fun a b => hinj (by simp only [map_mul, ← hf]) }
  have hgf (b : K) : algebraMap F E (g b) = σ (algebraMap K E b) := (hf b).symm
  have hp : ∃ q : Polynomial K, q.map g = p := by
    have h (i : ℕ) (hi : i ∈ p.support) : ∃ b, g b = p.coeff i := by
      obtain ⟨b,hb⟩ := hs _ (Finset.mem_image_of_mem _ hi)
      exact ⟨b, hinj ((hgf b).trans hb)⟩
    let c (i : ℕ) := if hi : i ∈ p.support then (h i hi).choose else 0
    refine ⟨∑ i ∈ p.support, monomial i (c i), ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [← p.sum_monomial_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_monomial, c, dif_pos hi, (h i hi).choose_spec]  
  obtain ⟨q,hq⟩ := hp
  have hroot : p.eval₂ (algebraMap F E) x = 0 := minpoly.aeval F x
  have hcomp : (algebraMap F E).comp g = σ.toRingHom.comp (algebraMap K E) := RingHom.ext hgf
  have hr' := hroot
  rw [← hq, eval₂_map, hcomp] at hr'
  have hrq : q.eval₂ (algebraMap K E) (σ.symm x) = 0 := by
    apply σ.injective
    rw [map_zero]
    change σ.toRingHom _ = 0
    rw [Polynomial.hom_eval₂]
    simpa using hr'
  obtain ⟨b,hb⟩ := hr q ⟨_, hrq⟩
  have hz : p.eval (g b) = 0 := by
    have hh := congrArg g hb
    change g (q.eval₂ (RingHom.id K) b) = g 0 at hh
    rw [Polynomial.hom_eval₂, map_zero] at hh
    simpa [← hq, eval_map] using hh
  have hd := minpoly.irreducible hx.isIntegral
  have he := (dvd_iff_isRoot.mpr hz)
  have hass := (irreducible_X_sub_C (g b)).associated_of_dvd hd he
  have heq := Polynomial.eq_of_monic_of_associated (minpoly.monic hx.isIntegral) (monic_X_sub_C _) hass.symm
  refine ⟨g b, ?_⟩
  change p = _ at heq
  rw [heq] at hroot
  exact (sub_eq_zero.mp (by simpa using hroot : x - algebraMap F E (g b) = 0)).symm
