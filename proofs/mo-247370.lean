import OMAStatements.S_mo_247370
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_247370
variable (k : Type) [Field k]

noncomputable def psi (c : k) : R3 k →ₐ[k] DualNumber (Polynomial k) :=
  aeval ![DualNumber.eps, TrivSqZeroExt.inl (Polynomial.C c) * DualNumber.eps, TrivSqZeroExt.inl Polynomial.X]

noncomputable def chi : R3 k →ₐ[k] Polynomial k := aeval ![0, 0, Polynomial.X]

lemma fst_psi (c : k) (p : R3 k) : (psi k c p).fst = chi k p := by
  have : (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).comp (psi k c) = chi k := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [psi, chi]
  exact DFunLike.congr_fun this p

lemma ker_chi : RingHom.ker (chi k) = linePrime k := by
  apply le_antisymm
  · intro p hp
    have h : (Polynomial.aeval (Ideal.Quotient.mkₐ k (linePrime k) (X 2))).comp (chi k)
        = Ideal.Quotient.mkₐ k (linePrime k) := by
      apply MvPolynomial.algHom_ext
      intro i
      have h0 : Ideal.Quotient.mk (linePrime k) (X 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      have h1 : Ideal.Quotient.mk (linePrime k) (X 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      fin_cases i <;> simp [chi, h0, h1]
    have := DFunLike.congr_fun h p
    rw [RingHom.mem_ker] at hp
    simp [hp] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · rw [linePrime, Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl <;> simp [chi]

lemma ker_psi (c : k) : RingHom.ker (psi k c) = doubleLine k c := by
  apply le_antisymm
  · intro p hp
    let q := Ideal.Quotient.mkₐ k (doubleLine k c)
    have hx : q (X 0) * q (X 0) = 0 := by
      rw [← map_mul, ← pow_two]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    have hy : q (X 1) = q (C c) * q (X 0) := by
      rw [← map_mul]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span (by simp))
    let f : Polynomial k →ₐ[k] R3 k ⧸ doubleLine k c := Polynomial.aeval (q (X 2))
    let g := DualNumber.lift (R := k) ⟨(f, q (X 0)), hx, fun a => Commute.all _ _⟩
    have h : g.comp (psi k c) = q := by
      apply MvPolynomial.algHom_ext
      intro i
      have hC : f (Polynomial.C c) = q (C c) := by
        simp only [f, Polynomial.aeval_C]
        exact (q.commutes c).symm
      fin_cases i <;> simp [g, psi, hC, hy, DualNumber.lift_apply_apply, f]
    have := DFunLike.congr_fun h p
    rw [RingHom.mem_ker] at hp
    simp [hp] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · rw [doubleLine, Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl
    · simp [psi, pow_two, DualNumber.eps_mul_eps]
    · simp [psi, ← TrivSqZeroExt.algebraMap_eq_inl, IsScalarTower.algebraMap_apply k (Polynomial k) (DualNumber (Polynomial k))]

lemma mem_I (c : k) (p : R3 k) : p ∈ doubleLine k c ↔ psi k c p = 0 := by
  rw [← ker_psi]; rfl
lemma mem_P (p : R3 k) : p ∈ linePrime k ↔ chi k p = 0 := by
  rw [← ker_chi]; rfl

lemma surj (c : k) : Function.Surjective (psi k c) := by
  intro w
  refine ⟨Polynomial.aeval (X 2) w.fst + Polynomial.aeval (X 2) w.snd * X 0, ?_⟩
  have h : ∀ a : Polynomial k, psi k c (Polynomial.aeval (X 2) a) = TrivSqZeroExt.inl a := by
    intro a
    have : (psi k c).comp (Polynomial.aeval (X 2)) = TrivSqZeroExt.inlAlgHom k (Polynomial k) (Polynomial k) := by
      apply Polynomial.algHom_ext
      simp [psi]
    exact DFunLike.congr_fun this a
  have hx : psi k c (X 0) = DualNumber.eps := by simp [psi]
  rw [map_add, map_mul, h, h, hx]
  ext <;> simp

end OMA_H_S

open OMA_H_S OMA.S_mo_247370 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_247370.main := by
  have hP : ∀ (k : Type) [Field k], (linePrime k).IsPrime := by
    intro k _
    rw [← ker_chi]
    exact RingHom.ker_isPrime _
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · intro k _ c
    have h2 : linePrime k ^ 2 ≤ doubleLine k c := by
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      rw [mem_P, ← fst_psi k c] at ha hb
      rw [mem_I, map_mul]
      ext1 <;> simp [ha, hb]
    have hle : doubleLine k c ≤ linePrime k := by
      intro p hp
      rw [mem_I] at hp
      rw [mem_P, ← fst_psi k c, hp]
      rfl
    have hx : (X 0 : R3 k) ∉ doubleLine k c := by
      rw [mem_I]
      intro h
      have := congrArg TrivSqZeroExt.snd h
      simp [psi] at this
    have hxP : (X 0 : R3 k) ∈ linePrime k := Ideal.subset_span (by simp)
    have hx2 : (X 0 : R3 k) ^ 2 ∈ doubleLine k c := Ideal.subset_span (by simp)
    have hrad : (doubleLine k c).radical = linePrime k := by
      apply le_antisymm
      · exact (hP k).radical_le_iff.2 hle
      · intro p hp
        exact ⟨2, h2 (Ideal.pow_mem_pow hp 2)⟩
    refine ⟨h2, lt_of_le_of_ne hle (fun h => hx (h ▸ hxP)), hrad, ?_, ?_, ?_⟩
    · rw [Ideal.isPrimary_iff]
      refine ⟨fun h => hx (h ▸ Submodule.mem_top), ?_⟩
      intro a b hab
      rw [hrad, mem_I, mem_P, ← fst_psi k c b]
      rw [mem_I, map_mul] at hab
      by_cases hb : (psi k c b).fst = 0
      · exact Or.inr hb
      left
      have h0 := congrArg TrivSqZeroExt.fst hab
      have h1 := congrArg TrivSqZeroExt.snd hab
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero] at h0
      have ha0 : (psi k c a).fst = 0 := (mul_eq_zero.1 h0).resolve_right hb
      rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, ha0, zero_mul, zero_add] at h1
      have ha1 : (psi k c a).snd = 0 := (mul_eq_zero.1 h1).resolve_right hb
      ext1
      · simpa using ha0
      · simpa using ha1
    · intro h
      exact hx (h.mem_of_pow_mem 2 hx2)
    · intro h
      exact hx (h ⟨2, hx2⟩)
  · intro k _ c1 c2
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have : (X 1 - C c1 * X 0 : R3 k) ∈ doubleLine k c2 := h ▸ Ideal.subset_span (by simp)
    rw [mem_I] at this
    have := congrArg TrivSqZeroExt.snd this
    have hC : psi k c2 (C c1) = TrivSqZeroExt.inl (Polynomial.C c1) := by
      rw [psi, aeval_C]; rfl
    rw [map_sub, map_mul, hC] at this
    simp [psi, sub_eq_zero] at this
    exact this.symm
  · intro k _ c
    let e1 : (R3 k ⧸ doubleLine k c) ≃ₐ[k] DualNumber (Polynomial k) :=
      (Ideal.quotientEquivAlgOfEq k (ker_psi k c).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (surj k c))
    let e2 : DualNumber (Polynomial k) ≃ₗ[k] Polynomial k × Polynomial k :=
      { toFun := fun w => (w.fst, w.snd)
        invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun w => TrivSqZeroExt.inl_fst_add_inr_snd_eq w
        right_inv := fun p => by ext1 <;> simp }
    have hz : e1 (Ideal.Quotient.mk (doubleLine k c) (X 2)) = TrivSqZeroExt.inl Polynomial.X := by
      change psi k c (X 2) = _
      simp [psi]
    have key : ∀ u, (e1.toLinearEquiv.trans e2) (Ideal.Quotient.mk (doubleLine k c) (X 2) * u)
        = (Polynomial.X * ((e1.toLinearEquiv.trans e2) u).1, Polynomial.X * ((e1.toLinearEquiv.trans e2) u).2) := by
      intro u
      change e2 (e1 (_ * u)) = (Polynomial.X * (e2 (e1 u)).1, Polynomial.X * (e2 (e1 u)).2)
      rw [map_mul, hz]
      refine Prod.ext ?_ ?_
      · exact TrivSqZeroExt.fst_mul _ _
      · exact (DualNumber.snd_mul _ _).trans (by simp; rfl)
    refine ⟨e1.toLinearEquiv.trans e2, key, fun u hu => ?_⟩
    have h := key u
    rw [hu, map_zero] at h
    apply (e1.toLinearEquiv.trans e2).injective
    rw [map_zero]
    have h1 := (mul_eq_zero.1 (congrArg Prod.fst h).symm).resolve_left Polynomial.X_ne_zero
    have h2 := (mul_eq_zero.1 (congrArg Prod.snd h).symm).resolve_left Polynomial.X_ne_zero
    exact Prod.ext h1 h2
  · intro R _ I _ hr h
    rwa [h.radical] at hr
