import OMAStatements.S_mo_475605

noncomputable section

namespace OMA.P_mo_475605

open OMA.S_mo_475605 QuadraticAlgebra Polynomial

private theorem no_rational_root (a : ℤ) (ha : a ≠ 2) (ha' : a ≠ -2) (t : ℚ) :
    t ^ 2 ≠ -1 + (a : ℚ) * t := by
  intro ht
  let p : ℤ[X] := X ^ 2 + (C (-a) * X + C 1)
  have hp : p.Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt
      (degree_add_le_of_degree_le (degree_C_mul_X_le _) (degree_C_le.trans (by norm_num)))
      (by norm_num)
  have hroot : aeval t p = 0 := by
    simp [p]
    linarith
  obtain ⟨n, hn, hd⟩ := exists_integer_of_is_root_of_monic hp hroot
  have hnd : n ∣ (1 : ℤ) := by simpa [p, coeff_X_pow] using hd
  have hnq : t = (n : ℚ) := hn
  have hn1 : n = 1 ∨ n = -1 := by
    obtain ⟨m, hm⟩ := hnd
    have hm' : n * m = 1 := hm.symm
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm').imp And.left And.left
  rcases hn1 with rfl | rfl <;> rw [hnq] at ht <;> norm_num at ht
  · apply ha
    exact_mod_cast (show (a : ℚ) = 2 by linarith)
  · apply ha'
    exact_mod_cast (show (a : ℚ) = -2 by linarith)

private theorem generic_nonsplit (a : ℤ) (ha : a ≠ 2) (ha' : a ≠ -2) :
    ¬ Nonempty (Quad ℚ (a : ℚ) →ₐ[ℚ] ℚ) := by
  rintro ⟨f⟩
  let r : Quad ℚ (a : ℚ) := QuadraticAlgebra.omega
  have h : r * r = algebraMap ℚ _ (-1) + algebraMap ℚ _ (a : ℚ) * r :=
    QuadraticAlgebra.omega_mul_omega_eq_algebraMap
  have hf := congrArg f h
  simp only [map_mul, map_add, AlgHom.commutes] at hf
  exact no_rational_root a ha ha' (f r) (by simpa [pow_two] using hf)

private theorem split_norm {R : Type} [CommRing R] (a : R)
    (hd : IsUnit (a ^ 2 - 4)) : SplitNorm a := by
  let S := Quad R a
  letI : CommRing S := inferInstanceAs (CommRing (Quad R a))
  let A : S := algebraMap R S a
  let r : S := QuadraticAlgebra.omega
  let s : S := A - r
  have hr : r ^ 2 = A * r - 1 := by
    change (QuadraticAlgebra.omega : Quad R a) ^ 2 =
      algebraMap R (Quad R a) a * QuadraticAlgebra.omega - 1
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [sub_eq_add_neg, add_comm]
  have hs : s ^ 2 = A * s - 1 := by
    dsimp only [s]
    linear_combination hr
  have hsum : r + s = A := by dsimp only [s]; ring
  have hprod : r * s = 1 := by dsimp only [s]; linear_combination -hr
  have hdisc : (r - s) * (r - s) = algebraMap R S (a ^ 2 - 4) := by
    rw [map_sub, map_pow, map_ofNat]
    change (r - s) * (r - s) = A ^ 2 - 4
    dsimp only [s]
    linear_combination 4 * hr
  have hu : IsUnit (r - s) :=
    isUnit_of_mul_isUnit_left (hdisc ▸ hd.map (algebraMap R S))
  obtain ⟨d, hd⟩ := hu
  let k : S := (↑(d⁻¹) : S)
  have hk : k * (r - s) = 1 := by rw [← hd]; exact d.inv_val
  let e : Quad S A ≃ₐ[S] S × S :=
    { toFun := fun z => (z.re + r * z.im, z.re + s * z.im)
      invFun := fun w =>
        ⟨w.1 - r * (k * (w.1 - w.2)), k * (w.1 - w.2)⟩
      left_inv := by
        intro z
        apply QuadraticAlgebra.ext
        · change z.re + r * z.im - r * (k * ((z.re + r * z.im) -
              (z.re + s * z.im))) = z.re
          linear_combination (-r * z.im) * hk
        · change k * ((z.re + r * z.im) - (z.re + s * z.im)) = z.im
          linear_combination z.im * hk
      right_inv := by
        intro w
        apply Prod.ext
        · change w.1 - r * (k * (w.1 - w.2)) + r * (k * (w.1 - w.2)) = w.1
          ring
        · change w.1 - r * (k * (w.1 - w.2)) + s * (k * (w.1 - w.2)) = w.2
          linear_combination (w.2 - w.1) * hk
      map_mul' := by
        intro z w
        apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
        · linear_combination (-z.im * w.im) * hr
        · linear_combination (-z.im * w.im) * hs
      map_add' := by
        intro z w
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;> ring
      commutes' := by intro x; apply Prod.ext <;> simp }
  refine ⟨e, ?_, ?_⟩
  · intro z
    change (z.re + r * z.im) * (z.re + s * z.im) = z.norm
    rw [norm_def]
    linear_combination (z.re * z.im) * hsum + (z.im * z.im) * hprod
  · intro z
    have hrs : star s = r := by
      change star (algebraMap R (Quad R a) a - QuadraticAlgebra.omega) =
        QuadraticAlgebra.omega
      apply QuadraticAlgebra.ext <;> simp
    change star z.re + r * star z.im = star (z.re + s * z.im)
    rw [star_add, star_mul, hrs, mul_comm r]

private def translate {R : Type} [CommRing R] {a c : R} (z₀ : Conic a c)
    (u : NormOne a) : Conic a c :=
  ⟨z₀.val * (u : Quad R a), by
    rw [map_mul, z₀.property, norm_eq_one u.property, mul_one]⟩

private theorem translate_product {R : Type} [CommRing R] {a c : R}
    (z₀ : Conic a c) (u v : NormOne a) :
    (translate z₀ (u * v)).val * z₀.val = (translate z₀ u).val * (translate z₀ v).val := by
  change z₀.val * ((u : Quad R a) * (v : Quad R a)) * z₀.val =
    (z₀.val * (u : Quad R a)) * (z₀.val * (v : Quad R a))
  ring

private theorem translated {R : Type} [CommRing R] {a c : R}
    (z₀ : Conic a c) (hc : IsUnit c) : Translated z₀ := by
  obtain ⟨d, hd⟩ := isUnit_iff_norm_isUnit.mpr (z₀.property.symm ▸ hc)
  have hd' : QuadraticAlgebra.norm (↑d : Quad R a) = c := hd ▸ z₀.property
  refine ⟨Equiv.ofBijective (translate z₀) ⟨?_, ?_⟩, fun _ => rfl, translate_product z₀⟩
  · intro u v h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    change z₀.val * (u : Quad R a) = z₀.val * (v : Quad R a) at hh
    rw [← hd] at hh
    exact d.mul_right_inj.mp hh
  · intro z
    have hh : QuadraticAlgebra.norm ((↑d⁻¹ : Quad R a) * z.val) = 1 := by
      rw [map_mul, z.property, ← hd', ← map_mul, d.inv_mul, map_one]
    refine ⟨⟨_, mem_unitary hh⟩, Subtype.ext ?_⟩
    change z₀.val * ((↑d⁻¹ : Quad R a) * z.val) = z.val
    rw [← hd, ← mul_assoc, d.mul_inv, one_mul]

private theorem localized (a b : ℤ) : LocalizedConclusion a b := by
  let R := Base a b
  have h : IsUnit (algebraMap ℤ R b * ((algebraMap ℤ R a) ^ 2 - 4)) := by
    have h' := IsLocalization.Away.algebraMap_isUnit (S := R) (b * (a ^ 2 - 4))
    rw [map_mul, map_sub, map_pow, map_ofNat] at h'
    exact h'
  have hb := isUnit_of_mul_isUnit_left h
  have hd := isUnit_of_mul_isUnit_right h
  refine ⟨hb, hd, inferInstance, inferInstance, ?_, split_norm _ hd, ?_⟩
  · intro hR
    letI : Nontrivial R := hR
    exact inferInstanceAs (Module.FaithfullyFlat R (Quad R (algebraMap ℤ R a)))
  · intro A _ _ z₀
    apply translated z₀
    exact hb.neg.map (algebraMap R A)

private theorem integral_subgroup (a b : ℤ) (hb : b ≠ 0) : IntegralSubgroup a b := by
  intro z₀
  have hz : z₀.val ∈ nonZeroDivisors (Quad ℤ a) := by
    rw [← norm_mem_nonZeroDivisors_iff, z₀.property, mem_nonZeroDivisors_iff_ne_zero]
    exact neg_ne_zero.mpr hb
  rw [mem_nonZeroDivisors_iff_right] at hz
  refine ⟨⟨translate z₀, ?_⟩, fun _ => rfl, translate_product z₀, ?_⟩
  · intro u v huv
    apply Subtype.ext
    have h := congrArg Subtype.val huv
    change z₀.val * (u : Quad ℤ a) = z₀.val * (v : Quad ℤ a) at h
    have h' : ((u : Quad ℤ a) - (v : Quad ℤ a)) * z₀.val = 0 := by
      rw [sub_mul, mul_comm _ z₀.val, mul_comm (v : Quad ℤ a) z₀.val, h, sub_self]
    exact sub_eq_zero.mp (hz _ h')
  · let u : NormOne a := ⟨-1, mem_unitary (by simp)⟩
    refine ⟨u, fun h => ?_⟩
    have h' : z₀.val * (-1 : Quad ℤ a) = z₀.val := congrArg Subtype.val h
    have h'' : ((-1 : Quad ℤ a) - 1) * z₀.val = 0 := by
      rw [sub_mul, one_mul, mul_comm, h', sub_self]
    have hzero := congrArg QuadraticAlgebra.re (hz _ h'')
    norm_num at hzero

private theorem zero_fiber (a : ℤ) (ha : a ≠ 2) (ha' : a ≠ -2) :
    Subsingleton (Base a 0) ∧ ∀ z : Conic a 0, z.val = 0 := by
  constructor
  · have h : IsUnit (algebraMap ℤ (Base a 0) 0) := (localized a 0).1
    exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (by simpa only [map_zero] using h))
  · intro z
    letI : Fact (∀ t : ℚ, t ^ 2 ≠ -1 + (a : ℚ) * t) := ⟨no_rational_root a ha ha'⟩
    let w : Quad ℚ (a : ℚ) := ⟨z.val.re, z.val.im⟩
    have hNorm : w.norm = 0 := by
      have hz := z.property
      simp only [norm_def] at hz ⊢
      change (z.val.re : ℚ) * z.val.re + (a : ℚ) * z.val.re * z.val.im -
        (-1 : ℚ) * z.val.im * z.val.im = 0
      exact_mod_cast hz
    have hw : w = 0 := norm_eq_zero_iff_eq_zero.mp hNorm
    apply QuadraticAlgebra.ext
    · exact_mod_cast (show (z.val.re : ℚ) = 0 from congrArg QuadraticAlgebra.re hw)
    · exact_mod_cast (show (z.val.im : ℚ) = 0 from congrArg QuadraticAlgebra.im hw)

private theorem smooth_counterexample : SmoothCounterexample := by
  let z₀ : Conic (1 : ℤ) 7 := ⟨⟨2, 1⟩, by norm_num [norm_def]⟩
  let z : Conic (1 : ℤ) 7 := ⟨⟨3, -1⟩, by norm_num [norm_def]⟩
  refine ⟨z₀, z, ⟨1, -1, by norm_num [z₀]⟩, ⟨0, 1, by norm_num [z]⟩, ?_⟩
  rintro ⟨⟨x, y⟩, h⟩
  have h₁ := congrArg QuadraticAlgebra.re h
  have h₂ := congrArg QuadraticAlgebra.im h
  simp [z₀, z] at h₁ h₂
  omega

end OMA.P_mo_475605

theorem OMA.solution : type_of% @OMA.S_mo_475605.main := by
  exact ⟨OMA.P_mo_475605.generic_nonsplit, OMA.P_mo_475605.localized,
    OMA.P_mo_475605.integral_subgroup, OMA.P_mo_475605.zero_fiber,
    OMA.P_mo_475605.smooth_counterexample⟩
