import OMAStatements.S_mo_475605

open OMA.S_mo_475605

namespace OMA.P_mo_475605
open QuadraticAlgebra Polynomial

lemma noRoot (a : ℤ) (h₁ : a ≠ 2) (h₂ : a ≠ -2) (q : ℚ) :
    q*q ≠ -1 + (a : ℚ)*q := by
  intro h
  let p : ℤ[X] := X^2 + (C (-a) * X + C 1)
  have hp : p.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_le _).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hr : aeval q p = 0 := by
    simp [p]
    linarith [h]
  obtain ⟨k,hk,hd⟩ := exists_integer_of_is_root_of_monic hp hr
  have hd' : k ∣ (1 : ℤ) := by simpa [p] using hd
  have hh : k*k = -1 + a*k := by
    rw [hk] at h
    change (k : ℚ)*(k : ℚ) = -1 + (a : ℚ)*(k : ℚ) at h
    exact_mod_cast h
  have hu : k = 1 ∨ k = -1 := by
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd')
  rcases hu with rfl | rfl <;> norm_num at hh <;> omega

lemma split {R : Type} [CommRing R] (a : R) (h : IsUnit (a^2-4)) : SplitNorm a := by
  let S := Quad R a
  let A : S := algebraMap R S a
  let r : S := ⟨0,1⟩
  let s : S := star r
  have hs : r+s = A := by
    apply QuadraticAlgebra.ext
    · change (0:R)+(0+a*1)=a
      ring
    · change (1:R)+ -1=0
      ring
  have hp : r*s = 1 := by
    apply QuadraticAlgebra.ext
    · change (0:R)*(0+a*1)+(-1)*1*(-1)=1
      ring
    · change (0:R)*(-1)+1*(0+a*1)+a*1*(-1)=0
      ring
  have hd : (r-s)^2 = algebraMap R S (a^2-4) := by
    rw [map_sub,map_pow,map_ofNat]
    change (r-s)^2 = A^2-4
    rw [← hs]
    linear_combination -4 * hp
  have hu : IsUnit (r-s) := by
    have h' := h.map (algebraMap R S)
    rw [← hd, pow_two] at h'
    exact isUnit_of_mul_isUnit_left h'
  obtain ⟨d,hd'⟩ := isUnit_iff_exists_inv.mp hu
  have hr : r*r = -1+A*r := by rw [← hs, ← hp]; ring
  have hsr : s*s = -1+A*s := by rw [← hs, ← hp]; ring
  let f : Quad S A →ₐ[S] S × S :=
    QuadraticAlgebra.lift ⟨(r,s), by
      ext <;> simp [hr, hsr, Algebra.smul_def]⟩
  have hf (z : Quad S A) : f z = (z.re + z.im*r, z.re + z.im*s) := by
    change (z.re • (1 : S × S) + z.im • (r,s)) = _
    ext <;> simp [Algebra.smul_def]
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rw [hf,hf] at hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      have he : x.im * (r-s) = y.im * (r-s) := by
        simpa [mul_sub] using congrArg₂ (· - ·) h1 h2
      have hi := hu.mul_left_inj.mp he
      apply QuadraticAlgebra.ext
      · simpa [hi] using h1
      · exact hi
    · rintro ⟨x,y⟩
      let t := (x-y)*d
      have ht : t*(r-s) = x-y := by
        dsimp [t]
        rw [mul_assoc, mul_comm d, hd', mul_one]
      refine ⟨⟨x-t*r,t⟩, ?_⟩
      rw [hf]
      apply Prod.ext
      · simp
      · change x-t*r+t*s = y
        linear_combination -ht
  refine ⟨AlgEquiv.ofBijective f hbij, ?_, ?_⟩
  · intro z
    change (f z).1 * (f z).2 = z.norm
    rw [hf, norm_def]
    change (z.re+z.im*r)*(z.re+z.im*s) = z.re*z.re+A*z.re*z.im-(-1)*z.im*z.im
    linear_combination z.im^2 * hp + z.re*z.im * hs
  · intro z
    change (f ⟨star z.re,star z.im⟩).1 = star (f z).2
    rw [hf,hf]
    change star z.re + star z.im*r = star (z.re+z.im*star r)
    rw [star_add,star_mul,star_star,mul_comm r]

lemma trans {R : Type} [CommRing R] {a c : R} (z₀ : Conic a c) (hc : IsUnit c) :
    Translated z₀ := by
  have hz : IsUnit z₀.val := by
    apply isUnit_iff_norm_isUnit.mpr
    rw [z₀.property]
    exact hc
  let f : NormOne a → Conic a c := fun u =>
    ⟨z₀.val * u.val, by rw [map_mul,z₀.property,norm_eq_one u.property,mul_one]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      apply Subtype.ext
      exact hz.mul_left_cancel (congrArg Subtype.val huv)
    · intro z
      obtain ⟨w,hw⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hz).2 z.val
      change z₀.val * w = z.val at hw
      have hn' : c * w.norm = c := by
        calc
          c * w.norm = (z₀.val * w).norm := by rw [map_mul,z₀.property]
          _ = c := by rw [hw,z.property]
      have hw' : w.norm = 1 := hc.mul_left_cancel (hn'.trans (mul_one c).symm)
      exact ⟨⟨w,mem_unitary hw'⟩,Subtype.ext hw⟩
  refine ⟨Equiv.ofBijective f hf, fun _ => rfl, ?_⟩
  intro u v
  change (z₀.val*(u.val*v.val))*z₀.val = (z₀.val*u.val)*(z₀.val*v.val)
  ring

end OMA.P_mo_475605
open OMA.P_mo_475605 QuadraticAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_475605.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a h₁ h₂ ⟨f⟩
    have hh : (⟨0,1⟩ : Quad ℚ (a : ℚ)) * ⟨0,1⟩ =
        algebraMap ℚ (Quad ℚ (a : ℚ)) (-1) + algebraMap ℚ (Quad ℚ (a : ℚ)) (a : ℚ) * ⟨0,1⟩ := by
      ext <;> simp
    have hf := congrArg f hh
    simp only [map_mul,map_add,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply] at hf
    exact noRoot a h₁ h₂ (f ⟨0,1⟩) hf
  · intro a b
    dsimp [LocalizedConclusion]
    have h := IsLocalization.Away.algebraMap_isUnit (S := Base a b) (b*(a^2-4))
    rw [map_mul,map_sub,map_pow,map_ofNat] at h
    obtain ⟨hb,hd⟩ := IsUnit.mul_iff.mp h
    refine ⟨hb,hd,inferInstance,inferInstance,fun _ => inferInstance,split _ hd,?_⟩
    intro A _ _ z₀
    exact trans z₀ (hb.neg.map (algebraMap (Base a b) A))
  · intro a b hb z₀
    have hz : z₀.val ∈ nonZeroDivisors (Quad ℤ a) := by
      apply norm_mem_nonZeroDivisors_iff.mp
      rw [z₀.property,mem_nonZeroDivisors_iff_ne_zero]
      omega
    let f : NormOne a ↪ Conic a (-b) :=
      ⟨fun u => ⟨z₀.val*u.val,by rw [map_mul,z₀.property,norm_eq_one u.property,mul_one]⟩,
        fun u v h => Subtype.ext ((mul_cancel_left_mem_nonZeroDivisors hz).mp (congrArg Subtype.val h))⟩
    refine ⟨f,fun _ => rfl,?_ ,?_⟩
    · intro u v
      change (z₀.val*(u.val*v.val))*z₀.val = (z₀.val*u.val)*(z₀.val*v.val)
      ring
    · refine ⟨⟨-1,mem_unitary (by simp)⟩,?_⟩
      intro h
      have hh : z₀.val * (-1) = z₀.val * 1 := by
        have hh := congrArg Subtype.val h
        change z₀.val * (-1) = z₀.val at hh
        simpa only [mul_one] using hh
      have he := (mul_cancel_left_mem_nonZeroDivisors hz).mp hh
      have := congrArg QuadraticAlgebra.re he
      norm_num at this
  · intro a h₁ h₂
    constructor
    · apply subsingleton_of_zero_eq_one
      apply isUnit_zero_iff.mp
      have h := IsLocalization.Away.algebraMap_isUnit (S := Base a 0) ((0 : ℤ)*(a^2-4))
      simpa using h
    · intro z
      have hn := z.property
      rw [norm_def] at hn
      by_cases hi : z.val.im = 0
      · ext <;> simp [hi] at hn ⊢ <;> nlinarith
      · exfalso
        have h' : (z.val.re : ℚ)*(z.val.re : ℚ) + (a : ℚ)*(z.val.re : ℚ)*(z.val.im : ℚ) + (z.val.im : ℚ)*(z.val.im : ℚ) = 0 := by
          exact_mod_cast (show z.val.re*z.val.re+a*z.val.re*z.val.im+z.val.im*z.val.im = 0 by linarith [hn])
        apply noRoot a h₁ h₂ (-(z.val.re : ℚ)/(z.val.im : ℚ))
        have hi' : (z.val.im : ℚ) ≠ 0 := by exact_mod_cast hi
        field_simp
        nlinarith
  · refine ⟨⟨⟨2,1⟩,by decide⟩,⟨⟨1,2⟩,by decide⟩,?_,?_,?_⟩
    · exact ⟨1,-1,by decide⟩
    · exact ⟨-1,1,by decide⟩
    · rintro ⟨w,hw⟩
      have h1 := congrArg QuadraticAlgebra.re hw
      have h2 := congrArg QuadraticAlgebra.im hw
      change w.re*2+(-1)*w.im*1 = (1:ℤ)*1+(-1)*2*2 at h1
      change w.re*1+w.im*2+1*w.im*1 = (1:ℤ)*2+2*1+1*2*2 at h2
      omega
