import OMAStatements.S_mo_458008
import Mathlib
-- Credit: @pankajarm

noncomputable section

namespace OMA.X283w1P458008

open MvPolynomial OMA.S_mo_458008

theorem z_unit : IsUnit (algebraMap B A z) := IsLocalization.Away.algebraMap_isUnit z

theorem eval_z {T : Type} [CommRing T] [Algebra ℂ T] (p : A →ₐ[ℂ] T) :
    p (algebraMap B A z) = 1 + p a * p b := by
  simp [z, a, b]

theorem hom_ext' {T : Type} [CommRing T] [Algebra ℂ T] (p q : A →ₐ[ℂ] T)
    (ha : p a = q a) (hb : p b = q b) : p = q := by
  have h1 : p.comp (IsScalarTower.toAlgHom ℂ B A) = q.comp (IsScalarTower.toAlgHom ℂ B A) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · exact ha
    · exact hb
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers z) ?_
  exact congrArg AlgHom.toRingHom h1

theorem exists_lift {T : Type} [CommRing T] [Algebra ℂ T] (x y : T) (h : IsUnit (1 + x * y)) :
    ∃ p : A →ₐ[ℂ] T, p a = x ∧ p b = y := by
  let φ : B →ₐ[ℂ] T := MvPolynomial.aeval (fun i : Bool => if i then y else x)
  have hφ : IsUnit (φ z) := by simpa [φ, z] using h
  refine ⟨IsLocalization.Away.liftAlgHom (S := A) z hφ, ?_, ?_⟩
  · simp [a, φ]
  · simp [b, φ]

theorem part1 (T : Type) [CommRing T] [Algebra ℂ T] (x y : T) :
    (fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y) ∧
      (∀ g : Tˣ, (g : T) * x * (↑g⁻¹ : T) = x ∧ (g : T) * y * (↑g⁻¹ : T) = y) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · obtain ⟨p, hpa, hpb⟩ := exists_lift x y h.1
    refine ⟨p, ⟨hpa, hpb⟩, fun q hq => hom_ext' q p (hq.1.trans hpa.symm) (hq.2.trans hpb.symm)⟩
  · obtain ⟨p, ⟨hpa, hpb⟩, _⟩ := h
    have hu := z_unit.map p
    rw [eval_z, hpa, hpb] at hu
    exact ⟨hu, by rwa [mul_comm], by rw [mul_comm]⟩
  · rw [mul_comm (g : T) x, mul_assoc, Units.mul_inv, mul_one]
  · rw [mul_comm (g : T) y, mul_assoc, Units.mul_inv, mul_one]

theorem smooth : Algebra.Smooth ℂ A := by
  have : Algebra.Smooth ℂ B := {}
  have : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
  exact Algebra.Smooth.comp ℂ B A

theorem no_center : ¬ commonCenter := by
  rintro ⟨c, hc⟩
  have key : ∀ s : ℂ, s ≠ 0 → 1 + s * s ≠ 0 → (s ≠ c a ∨ s ≠ c b) → False := by
    intro s hs0 hs1 hsc
    obtain ⟨p, hpa, hpb⟩ := exists_lift s s (Ne.isUnit hs1)
    obtain ⟨f, hf⟩ := hc p
    have hu := z_unit.map f
    rw [eval_z] at hu
    have hd : (f a * f b).natDegree = 0 := by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have e : 1 + f a * f b = f a * f b + Polynomial.C 1 := by simp [add_comm]
      rw [e, Polynomial.natDegree_add_C] at h0
      exact h0
    have ea0 := (hf a).1
    have ea1 := (hf a).2
    have eb0 := (hf b).1
    have eb1 := (hf b).2
    rw [hpa] at ea1
    rw [hpb] at eb1
    by_cases hP : f a = 0
    · rw [hP, Polynomial.eval_zero] at ea1
      exact hs0 ea1.symm
    by_cases hQ : f b = 0
    · rw [hQ, Polynomial.eval_zero] at eb1
      exact hs0 eb1.symm
    rw [Polynomial.natDegree_mul hP hQ] at hd
    have hP0 : (f a).natDegree = 0 := by omega
    have hQ0 : (f b).natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.eval_C] at ea0 ea1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.eval_C] at eb0 eb1
    rcases hsc with h | h
    · exact h (ea1.symm.trans ea0)
    · exact h (eb1.symm.trans eb0)
  by_cases h : c a = 1 ∧ c b = 1
  · exact key 2 (by norm_num) (by norm_num) (Or.inl (by rw [h.1]; norm_num))
  · refine key 1 (by norm_num) (by norm_num) ?_
    by_contra hh
    push Not at hh
    exact h ⟨hh.1.symm, hh.2.symm⟩

theorem solve :
    (∀ (T : Type) [CommRing T] [Algebra ℂ T] (x y : T),
      (fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y) ∧
      (∀ g : Tˣ, (g : T) * x * (↑g⁻¹ : T) = x ∧ (g : T) * y * (↑g⁻¹ : T) = y)) ∧
    Algebra.Smooth ℂ A ∧ ¬ commonCenter :=
  ⟨fun T _ _ x y => part1 T x y, smooth, no_center⟩

end OMA.X283w1P458008

end

theorem OMA.solution : type_of% @OMA.S_mo_458008.main := OMA.X283w1P458008.solve
