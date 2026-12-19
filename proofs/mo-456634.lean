import OMAStatements.S_mo_456634
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_456634 MvPolynomial

namespace OMA.P_mo_456634

private noncomputable def mkFirstHom (a b : ZMod 3)
    (ha : a * a = 1) (hb : b * b = 1) (hab : (1 - a) * (1 - b) = 0) :
    FirstRing 2 →+* ZMod 3 :=
  let φ : MvPolynomial (Fin 2 × Bool) ℤ →+* ZMod 3 :=
    eval₂Hom (Int.castRingHom (ZMod 3)) fun p => if p.1 = 0 then a else b
  Ideal.Quotient.lift (firstIdeal 2) φ fun p hp => by
    have hle : firstIdeal 2 ≤ RingHom.ker φ := by
      refine Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.range_subset_iff.2 fun i => ?_⟩)
      · change φ (∏ i : Fin 2, (1 - X (i, false))) = 0
        simp [φ, Fin.prod_univ_two, hab]
      · change φ (X (i, false) * X (i, true) - 1) = 0
        fin_cases i <;> simp [φ, ha, hb]
    exact RingHom.mem_ker.1 (hle hp)

private lemma mkFirstHom_eval_zero (a b : ZMod 3)
    (ha : a * a = 1) (hb : b * b = 1) (hab : (1 - a) * (1 - b) = 0) :
    mkFirstHom a b ha hb hab (Ideal.Quotient.mk _ (X (0, false))) = a := by
  simp [mkFirstHom]

private lemma mkFirstHom_eval_one (a b : ZMod 3)
    (ha : a * a = 1) (hb : b * b = 1) (hab : (1 - a) * (1 - b) = 0) :
    mkFirstHom a b ha hb hab (Ideal.Quotient.mk _ (X (1, false))) = b := by
  simp [mkFirstHom]

private lemma zmod3_mul_eq_one {x y : ZMod 3} (h : x * y = 1) :
    (x = 1 ∨ x = 2) ∧ y = x := by
  revert x y h
  decide

private lemma zmod3_sq_eq {x z : ZMod 3} (hx : x = 1 ∨ x = 2) (hz : z = 1 ∨ z = 2)
    (h : (1 - x * z) * (1 - x * z) = 0) : z = x := by
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> revert h <;> decide

private lemma secondHom_val_eq (g : SecondRing 2 →+* ZMod 3) (p : Option (Fin 2) × Bool) :
    g (Ideal.Quotient.mk _ (X p)) = g (Ideal.Quotient.mk _ (X (some 0, false))) := by
  have hinv : ∀ v : Option (Fin 2),
      g (Ideal.Quotient.mk _ (X (v, false))) * g (Ideal.Quotient.mk _ (X (v, true))) = 1 := by
    intro v
    have hm : X (v, false) * X (v, true) - 1 ∈ secondIdeal 2 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
    have hz := congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 hm)
    simpa [map_sub, map_mul, map_one, sub_eq_zero] using hz
  have hprod : g (Ideal.Quotient.mk _ (X (some 0, false))) *
      g (Ideal.Quotient.mk _ (X (some 1, false))) = 1 := by
    have hm : 1 - ∏ i : Fin 2, X (some i, false) ∈ secondIdeal 2 :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hz := congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 hm)
    have hz' : (1 : ZMod 3) - g (Ideal.Quotient.mk _ (X (some 0, false))) *
        g (Ideal.Quotient.mk _ (X (some 1, false))) = 0 := by
      simpa [Fin.prod_univ_two, map_sub, map_mul, map_one] using hz
    exact (sub_eq_zero.1 hz').symm
  have hchi : (1 - g (Ideal.Quotient.mk _ (X (some 0, false))) *
        g (Ideal.Quotient.mk _ (X (none, false)))) *
      (1 - g (Ideal.Quotient.mk _ (X (some 1, false))) *
        g (Ideal.Quotient.mk _ (X (none, false)))) = 0 := by
    have hm : ∏ i : Fin 2, (1 - X (some i, false) * X (none, false)) ∈ secondIdeal 2 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hz := congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 hm)
    simpa [Fin.prod_univ_two, map_sub, map_mul, map_one] using hz
  have ht0 := zmod3_mul_eq_one (hinv (some 0))
  have ht1 := zmod3_mul_eq_one (hinv (some 1))
  have hzn := zmod3_mul_eq_one (hinv none)
  have h01 : g (Ideal.Quotient.mk _ (X (some 1, false))) =
      g (Ideal.Quotient.mk _ (X (some 0, false))) :=
    (zmod3_mul_eq_one hprod).2
  rw [h01] at hchi
  have hz0 : g (Ideal.Quotient.mk _ (X (none, false))) =
      g (Ideal.Quotient.mk _ (X (some 0, false))) :=
    zmod3_sq_eq ht0.1 hzn.1 hchi
  rcases p with ⟨v, b⟩
  rcases v with _ | i
  · cases b
    · exact hz0
    · rw [hzn.2, hz0]
  · fin_cases i
    · cases b
      · rfl
      · exact ht0.2
    · cases b
      · simpa using h01
      · simpa [ht1.2] using h01

private lemma secondHom_ext {g₁ g₂ : SecondRing 2 →+* ZMod 3}
    (h : g₁ (Ideal.Quotient.mk _ (X (some 0, false))) =
      g₂ (Ideal.Quotient.mk _ (X (some 0, false)))) : g₁ = g₂ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro p
    change g₁ (Ideal.Quotient.mk _ (X p)) = g₂ (Ideal.Quotient.mk _ (X p))
    rw [secondHom_val_eq g₁ p, secondHom_val_eq g₂ p, h]

private lemma secondHom_mem_one_two (g : SecondRing 2 →+* ZMod 3) :
    g (Ideal.Quotient.mk _ (X (some 0, false))) = 1 ∨
    g (Ideal.Quotient.mk _ (X (some 0, false))) = 2 := by
  have hm : X (some 0, false) * X (some 0, true) - 1 ∈ secondIdeal 2 :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨some 0, rfl⟩))
  have hz := congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 hm)
  have hmul : g (Ideal.Quotient.mk _ (X (some 0, false))) *
      g (Ideal.Quotient.mk _ (X (some 0, true))) = 1 := by
    simpa [map_sub, map_mul, map_one, sub_eq_zero] using hz
  exact (zmod3_mul_eq_one hmul).1

end OMA.P_mo_456634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456634.main) := by
  intro h
  obtain ⟨e⟩ := h 2 (le_refl 2)
  let f₁ := OMA.P_mo_456634.mkFirstHom 1 1 (by decide) (by decide) (by decide)
  let f₂ := OMA.P_mo_456634.mkFirstHom 1 2 (by decide) (by decide) (by decide)
  let f₃ := OMA.P_mo_456634.mkFirstHom 2 1 (by decide) (by decide) (by decide)
  have h12 : f₁ ≠ f₂ := by
    intro heq
    have hv := congrArg (fun f : FirstRing 2 →+* ZMod 3 => f (Ideal.Quotient.mk _ (X (1, false)))) heq
    rw [OMA.P_mo_456634.mkFirstHom_eval_one, OMA.P_mo_456634.mkFirstHom_eval_one] at hv
    revert hv; decide
  have h13 : f₁ ≠ f₃ := by
    intro heq
    have hv := congrArg (fun f : FirstRing 2 →+* ZMod 3 => f (Ideal.Quotient.mk _ (X (0, false)))) heq
    rw [OMA.P_mo_456634.mkFirstHom_eval_zero, OMA.P_mo_456634.mkFirstHom_eval_zero] at hv
    revert hv; decide
  have h23 : f₂ ≠ f₃ := by
    intro heq
    have hv := congrArg (fun f : FirstRing 2 →+* ZMod 3 => f (Ideal.Quotient.mk _ (X (0, false)))) heq
    rw [OMA.P_mo_456634.mkFirstHom_eval_zero, OMA.P_mo_456634.mkFirstHom_eval_zero] at hv
    revert hv; decide
  let g₁ := f₁.comp e.symm.toRingHom
  let g₂ := f₂.comp e.symm.toRingHom
  let g₃ := f₃.comp e.symm.toRingHom
  have comp_cancel : ∀ {i j : FirstRing 2 →+* ZMod 3},
      i.comp e.symm.toRingHom = j.comp e.symm.toRingHom → i = j := by
    intro i j hij
    exact RingHom.ext fun x => by
      simpa using congrArg (fun g : SecondRing 2 →+* ZMod 3 => g (e x)) hij
  rcases OMA.P_mo_456634.secondHom_mem_one_two g₁ with hg₁ | hg₁ <;>
  rcases OMA.P_mo_456634.secondHom_mem_one_two g₂ with hg₂ | hg₂ <;>
  rcases OMA.P_mo_456634.secondHom_mem_one_two g₃ with hg₃ | hg₃
  · exact h12 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₂.symm)))
  · exact h12 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₂.symm)))
  · exact h13 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₃.symm)))
  · exact h23 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₂.trans hg₃.symm)))
  · exact h23 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₂.trans hg₃.symm)))
  · exact h13 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₃.symm)))
  · exact h12 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₂.symm)))
  · exact h12 (comp_cancel (OMA.P_mo_456634.secondHom_ext (hg₁.trans hg₂.symm)))
