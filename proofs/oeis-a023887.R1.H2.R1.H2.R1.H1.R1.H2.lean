import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

-- Credit: @longvvy
-- Aurifeuillean factorization proof adapted from the upstream proof of oeis-a023887.R1.H2.R1.H2.R1.H1.
-- Credit: @dicksonsam
-- Aurifeuillean factorization of Phi_q(q^(q^(q-1))) for primes q = 1 (mod 4)

namespace OMA.Proof_oeis_a023887_R1_H2_R1_H2_R1_H1

open Finset Polynomial

section PrimeMod4

variable (q : ℕ) [Fact q.Prime]

private lemma ringChar_zmod_ne_two (hq4 : q % 4 = 1) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n q]
  omega

private noncomputable def zeta : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

private lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q (Fact.out : q.Prime).ne_zero

private noncomputable def psi : AddChar (ZMod q) ℂ :=
  AddChar.zmodChar q (isPrimitiveRoot_zeta q).pow_eq_one

private lemma psi_isPrimitive : (psi q).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root q (isPrimitiveRoot_zeta q)

private lemma psi_ne_one : psi q ≠ 1 := by
  have hprim := psi_isPrimitive q (a := (1 : ZMod q)) one_ne_zero
  intro h
  apply hprim
  ext a
  simp [h]

private lemma psi_injective : Function.Injective (psi q) := by
  intro a b hab
  have hζ := isPrimitiveRoot_zeta q
  have hval : a.val = b.val := by
    apply hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b)
    simpa [psi, AddChar.zmodChar_apply] using hab
  exact (ZMod.val_injective q) hval

private lemma norm_psi (a : ZMod q) : ‖psi q a‖ = 1 := by
  have hζnorm : ‖zeta q‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (q : ℂ)) =
        ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [zeta, harg]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [psi, AddChar.zmodChar_apply, norm_pow, hζnorm, one_pow]

private noncomputable def chiC : MulChar (ZMod q) ℂ :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

private noncomputable def tau : ℂ :=
  gaussSum (chiC q) (psi q)

private lemma tau_sq (hq4 : q % 4 = 1) : (tau q) ^ 2 = (q : ℂ) := by
  have hchar := ringChar_zmod_ne_two q hq4
  have hχ1 : chiC q ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
    have h1 : chiC q u = (1 : MulChar (ZMod q) ℂ) u := congrArg (fun f => f u) h
    simp only [chiC, MulChar.ringHomComp_apply, hu, map_neg, map_one,
      MulChar.one_apply u.isUnit] at h1
    norm_num at h1
  have hχ2 : (chiC q).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod q)).comp (Int.castRingHom ℂ)
  have hsq := gaussSum_sq hχ1 hχ2 (psi_isPrimitive q)
  have hneg1 : quadraticChar (ZMod q) (-1) = 1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card q, ZMod.χ₄_nat_eq_if_mod_four]
    have hq2 : q % 2 ≠ 0 := by omega
    simp [hq2, hq4]
  have hchi_neg1 : chiC q (-1) = 1 := by
    simp [chiC, hneg1]
  rw [tau, hsq, hchi_neg1, one_mul, ZMod.card q]

private noncomputable def Rset : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter fun a : ZMod q => a ≠ 0 ∧ IsSquare a

private noncomputable def Nset : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter fun a : ZMod q => a ≠ 0 ∧ ¬ IsSquare a

private lemma disjoint_Rset_Nset : Disjoint (Rset q) (Nset q) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Rset, Nset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hb.2 ha.2

private lemma Rset_union_Nset : Rset q ∪ Nset q = Finset.univ.erase (0 : ZMod q) := by
  classical
  ext a
  simp only [Rset, Nset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases h0 : a = 0
  · simp [h0]
  · by_cases hs : IsSquare a <;> simp [h0, hs]

private lemma card_Rset_add_Nset : (Rset q).card + (Nset q).card = q - 1 := by
  rw [← Finset.card_union_of_disjoint (disjoint_Rset_Nset q), Rset_union_Nset q,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card q]

private lemma sum_psi_Rset_add_Nset :
    (∑ a ∈ Rset q, psi q a) + (∑ b ∈ Nset q, psi q b) = -1 := by
  have htot : ∑ a : ZMod q, psi q a = 0 := AddChar.sum_eq_zero_of_ne_one (psi_ne_one q)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    ← Rset_union_Nset q, Finset.sum_union (disjoint_Rset_Nset q),
    AddChar.map_zero_eq_one] at htot
  linear_combination htot

private lemma tau_eq_sum_Rset_sub_Nset :
    tau q = (∑ a ∈ Rset q, psi q a) - (∑ b ∈ Nset q, psi q b) := by
  classical
  rw [tau, gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    chiC, MulChar.ringHomComp_apply, MulChar.map_zero, map_zero, zero_mul, zero_add,
    ← Rset_union_Nset q, Finset.sum_union (disjoint_Rset_Nset q)]
  have hR : ∑ a ∈ Rset q, (quadraticChar (ZMod q) a : ℂ) * psi q a = ∑ a ∈ Rset q, psi q a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [(quadraticChar_one_iff_isSquare ha.1).mpr ha.2]
    simp
  have hN : ∑ b ∈ Nset q, (quadraticChar (ZMod q) b : ℂ) * psi q b = -(∑ b ∈ Nset q, psi q b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hb.2]
    simp
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
  rw [hR, hN, sub_eq_add_neg]

private noncomputable def psiMonoidHom : Multiplicative (ZMod q) →* ℂ where
  toFun a := psi q (Multiplicative.toAdd a)
  map_one' := AddChar.map_zero_eq_one (psi q)
  map_mul' a b := AddChar.map_add_eq_mul (psi q) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

private noncomputable def evalPsi : AddMonoidAlgebra ℤ (ZMod q) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (ZMod q) (psiMonoidHom q)).toRingHom

private lemma evalPsi_single (a : ZMod q) (c : ℤ) :
    evalPsi q (AddMonoidAlgebra.single a c) = (c : ℂ) * psi q a := by
  rw [evalPsi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single,
    zsmul_eq_mul]
  rfl

private lemma evalPsi_apply (x : AddMonoidAlgebra ℤ (ZMod q)) :
    evalPsi q x = ∑ a : ZMod q, (x.coeff a : ℂ) * psi q a := by
  rw [evalPsi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply]
  change x.coeff.sum (fun a c => c • psi q a) = ∑ a : ZMod q, (x.coeff a : ℂ) * psi q a
  rw [Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro a _
    simp [zsmul_eq_mul]
  · intro a
    simp

private noncomputable def scaleHom (u : (ZMod q)ˣ) :
    AddMonoidAlgebra ℤ (ZMod q) →+* AddMonoidAlgebra ℤ (ZMod q) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (u : ZMod q))

private lemma scaleHom_single (u : (ZMod q)ˣ) (a : ZMod q) (c : ℤ) :
    scaleHom q u (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single ((u : ZMod q) * a) c := by
  simp [scaleHom, AddMonoidAlgebra.mapDomain_single]

private lemma scaleHom_coeff_mul (u : (ZMod q)ˣ) (x : AddMonoidAlgebra ℤ (ZMod q)) (a : ZMod q) :
    (scaleHom q u x).coeff ((u : ZMod q) * a) = x.coeff a := by
  have hinj : Function.Injective (AddMonoidHom.mulLeft (u : ZMod q)) := by
    intro b c hbc
    exact u.isUnit.mul_left_cancel hbc
  change (Finsupp.mapDomain (AddMonoidHom.mulLeft (u : ZMod q)) x.coeff)
    ((AddMonoidHom.mulLeft (u : ZMod q)) a) = x.coeff a
  exact Finsupp.mapDomain_apply hinj x.coeff a

private noncomputable def polyP : Polynomial (AddMonoidAlgebra ℤ (ZMod q)) :=
  (∏ a ∈ Rset q, (X - C (AddMonoidAlgebra.single a (1 : ℤ)))) *
  (∏ b ∈ Nset q, (X + C (AddMonoidAlgebra.single b (1 : ℤ))))

private noncomputable def polyQ : Polynomial (AddMonoidAlgebra ℤ (ZMod q)) :=
  (∏ a ∈ Rset q, (X + C (AddMonoidAlgebra.single a (1 : ℤ)))) *
  (∏ b ∈ Nset q, (X - C (AddMonoidAlgebra.single b (1 : ℤ))))

private lemma natDegree_prod_linear_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have h1 := Polynomial.natDegree_mul_le (p := f a) (q := ∏ i ∈ s, f i)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    omega

private lemma natDegree_polyP_le : (polyP q).natDegree ≤ q - 1 := by
  have h1 : (∏ a ∈ Rset q, (X - C (AddMonoidAlgebra.single a (1 : ℤ)))).natDegree ≤
      (Rset q).card :=
    natDegree_prod_linear_le (Rset q) _ fun a _ => natDegree_X_sub_C_le _
  have h2 : (∏ b ∈ Nset q, (X + C (AddMonoidAlgebra.single b (1 : ℤ)))).natDegree ≤
      (Nset q).card :=
    natDegree_prod_linear_le (Nset q) _ fun b _ =>
      le_trans (Polynomial.natDegree_add_le _ _) (by simp [Polynomial.natDegree_C])
  calc (polyP q).natDegree
      ≤ (∏ a ∈ Rset q, (X - C (AddMonoidAlgebra.single a (1 : ℤ)))).natDegree +
        (∏ b ∈ Nset q, (X + C (AddMonoidAlgebra.single b (1 : ℤ)))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (Rset q).card + (Nset q).card := Nat.add_le_add h1 h2
    _ = q - 1 := card_Rset_add_Nset q

private lemma isSquare_mul_iff_of_unit (u : (ZMod q)ˣ) {a : ZMod q}
    (ha : a ≠ 0) :
    IsSquare ((u : ZMod q) * a) ↔ (IsSquare (u : ZMod q) ↔ IsSquare a) := by
  have hu : (u : ZMod q) ≠ 0 := u.ne_zero
  have hua : (u : ZMod q) * a ≠ 0 := mul_ne_zero hu ha
  have hmul : quadraticChar (ZMod q) ((u : ZMod q) * a) =
      quadraticChar (ZMod q) (u : ZMod q) * quadraticChar (ZMod q) a := map_mul _ _ _
  have h1 := quadraticChar_one_iff_isSquare hua
  have h2 := quadraticChar_one_iff_isSquare hu
  have h3 := quadraticChar_one_iff_isSquare ha
  rcases quadraticChar_dichotomy hu with hcu | hcu <;>
    rcases quadraticChar_dichotomy ha with hca | hca <;>
    simp_all

private lemma isSquare_inv_unit {u : (ZMod q)ˣ} (hu : IsSquare (u : ZMod q)) :
    IsSquare ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  rcases hu with ⟨r, hr⟩
  refine ⟨r⁻¹, ?_⟩
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact u.ne_zero hr
  have h1 : (u : ZMod q) * (r⁻¹ * r⁻¹) = 1 := by
    rw [hr]; field_simp
  have h2 : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact u.isUnit.mul_left_cancel (h2.trans h1.symm)

private lemma map_polyP_of_isSquare (u : (ZMod q)ˣ)
    (hu : IsSquare (u : ZMod q)) :
    (polyP q).map (scaleHom q u) = polyP q := by
  classical
  have huinv : IsSquare ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := isSquare_inv_unit q hu
  have hmul_inv : ∀ y : ZMod q, (u : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y) = y := fun y => by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  simp only [polyP, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, scaleHom_single]
  congr 1
  · refine Finset.prod_nbij (fun a => (u : ZMod q) * a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨mul_ne_zero u.ne_zero ha.1,
        (isSquare_mul_iff_of_unit q u ha.1).mpr (iff_of_true hu ha.2)⟩
    · intro a _ b _ h; exact u.isUnit.mul_left_cancel h
    · intro y hy
      rw [Finset.mem_coe] at hy
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y, ?_, hmul_inv y⟩
      rw [Finset.mem_coe]
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mul_ne_zero u⁻¹.ne_zero hy.1,
        (isSquare_mul_iff_of_unit q u⁻¹ hy.1).mpr (iff_of_true huinv hy.2)⟩
    · intro _ _; rfl
  · refine Finset.prod_nbij (fun b => (u : ZMod q) * b) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨mul_ne_zero u.ne_zero hb.1,
        mt (isSquare_mul_iff_of_unit q u hb.1).mp (fun h => hb.2 (h.mp hu))⟩
    · intro a _ b _ h; exact u.isUnit.mul_left_cancel h
    · intro y hy
      rw [Finset.mem_coe] at hy
      simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y, ?_, hmul_inv y⟩
      rw [Finset.mem_coe]
      simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mul_ne_zero u⁻¹.ne_zero hy.1,
        mt (isSquare_mul_iff_of_unit q u⁻¹ hy.1).mp (fun h => hy.2 (h.mp huinv))⟩
    · intro _ _; rfl

private lemma map_polyP_of_not_isSquare (u : (ZMod q)ˣ)
    (hu : ¬ IsSquare (u : ZMod q)) :
    (polyP q).map (scaleHom q u) = polyQ q := by
  classical
  have huinv : ¬ IsSquare ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    intro h
    have h2 := isSquare_inv_unit q h
    rw [inv_inv] at h2
    exact hu h2
  have hmul_inv : ∀ y : ZMod q, (u : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y) = y := fun y => by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  simp only [polyP, polyQ, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, scaleHom_single]
  rw [mul_comm]
  congr 1
  · refine Finset.prod_nbij (fun b => (u : ZMod q) * b) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Nset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨mul_ne_zero u.ne_zero hb.1,
        (isSquare_mul_iff_of_unit q u hb.1).mpr (iff_of_false hu hb.2)⟩
    · intro a _ b _ h; exact u.isUnit.mul_left_cancel h
    · intro y hy
      rw [Finset.mem_coe] at hy
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y, ?_, hmul_inv y⟩
      rw [Finset.mem_coe]
      simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mul_ne_zero u⁻¹.ne_zero hy.1,
        mt (isSquare_mul_iff_of_unit q u⁻¹ hy.1).mp (fun h => huinv (h.mpr hy.2))⟩
    · intro _ _; rfl
  · refine Finset.prod_nbij (fun a => (u : ZMod q) * a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Rset, Nset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨mul_ne_zero u.ne_zero ha.1,
        mt (isSquare_mul_iff_of_unit q u ha.1).mp (fun h => hu (h.mpr ha.2))⟩
    · intro a _ b _ h; exact u.isUnit.mul_left_cancel h
    · intro y hy
      rw [Finset.mem_coe] at hy
      simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q) * y, ?_, hmul_inv y⟩
      rw [Finset.mem_coe]
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mul_ne_zero u⁻¹.ne_zero hy.1,
        (isSquare_mul_iff_of_unit q u⁻¹ hy.1).mpr (iff_of_false huinv hy.2)⟩
    · intro _ _; rfl

private lemma polyP_comp_neg_X (hq4 : q % 4 = 1) :
    (polyP q).comp (-X) = polyQ q := by
  have heven : Even (q - 1) := ⟨(q - 1) / 2, by omega⟩
  simp only [polyP, polyQ, Polynomial.mul_comp, Polynomial.prod_comp,
    Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have h1 : ∏ a ∈ Rset q, (-X - C (AddMonoidAlgebra.single a (1 : ℤ))) =
      (-1) ^ (Rset q).card * ∏ a ∈ Rset q, (X + C (AddMonoidAlgebra.single a (1 : ℤ))) := by
    have ha : ∏ a ∈ Rset q, (-X - C (AddMonoidAlgebra.single a (1 : ℤ))) =
        ∏ a ∈ Rset q, ((-1) * (X + C (AddMonoidAlgebra.single a (1 : ℤ)))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [ha, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : ∏ b ∈ Nset q, (-X + C (AddMonoidAlgebra.single b (1 : ℤ))) =
      (-1) ^ (Nset q).card * ∏ b ∈ Nset q, (X - C (AddMonoidAlgebra.single b (1 : ℤ))) := by
    have hb : ∏ b ∈ Nset q, (-X + C (AddMonoidAlgebra.single b (1 : ℤ))) =
        ∏ b ∈ Nset q, ((-1) * (X - C (AddMonoidAlgebra.single b (1 : ℤ)))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hb, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, h2]
  have hsign : (-1 : Polynomial (AddMonoidAlgebra ℤ (ZMod q))) ^ (Rset q).card *
      (-1) ^ (Nset q).card = 1 := by
    rw [← pow_add, card_Rset_add_Nset q]
    rcases heven with ⟨k, hk⟩
    have hsq : (-1 : Polynomial (AddMonoidAlgebra ℤ (ZMod q))) ^ 2 = 1 := by ring
    rw [hk, ← two_mul, pow_mul, hsq, one_pow]
  calc ((-1) ^ (Rset q).card * ∏ a ∈ Rset q, (X + C (AddMonoidAlgebra.single a (1 : ℤ)))) *
        ((-1) ^ (Nset q).card * ∏ b ∈ Nset q, (X - C (AddMonoidAlgebra.single b (1 : ℤ))))
      = ((-1) ^ (Rset q).card * (-1) ^ (Nset q).card) *
        ((∏ a ∈ Rset q, (X + C (AddMonoidAlgebra.single a (1 : ℤ)))) *
         (∏ b ∈ Nset q, (X - C (AddMonoidAlgebra.single b (1 : ℤ))))) := by ring
    _ = (∏ a ∈ Rset q, (X + C (AddMonoidAlgebra.single a (1 : ℤ)))) *
        (∏ b ∈ Nset q, (X - C (AddMonoidAlgebra.single b (1 : ℤ)))) := by rw [hsign, one_mul]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2, mul_add]
  | monomial n c =>
    have hmon : (Polynomial.monomial n c).comp (-X) = Polynomial.monomial n ((-1) ^ n * c) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow,
        show (-1 : Polynomial R) = C (-1) from (map_neg C 1).symm, ← map_pow C,
        ← mul_assoc, mul_comm (C c), ← map_mul C,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]

private lemma coeff_polyQ (hq4 : q % 4 = 1) (k : ℕ) :
    (polyQ q).coeff k = (-1 : AddMonoidAlgebra ℤ (ZMod q)) ^ k * (polyP q).coeff k := by
  rw [← polyP_comp_neg_X q hq4, coeff_comp_neg_X]

private lemma coeff_polyP_const_Rset (k : ℕ) {a : ZMod q}
    (ha : a ∈ Rset q) :
    ((polyP q).coeff k).coeff a = ((polyP q).coeff k).coeff 1 := by
  classical
  simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  let u : (ZMod q)ˣ := Units.mk0 a ha.1
  have hmap := map_polyP_of_isSquare q u ha.2
  have hcoeff : scaleHom q u ((polyP q).coeff k) = (polyP q).coeff k := by
    rw [← Polynomial.coeff_map, hmap]
  have hval := congrArg (fun f : AddMonoidAlgebra ℤ (ZMod q) => f.coeff ((u : ZMod q) * 1)) hcoeff
  rw [scaleHom_coeff_mul] at hval
  have hu1 : (u : ZMod q) * 1 = a := by simp [u]
  rw [hu1] at hval
  exact hval.symm

private lemma coeff_polyP_const_Nset (k : ℕ) (u0 : (ZMod q)ˣ)
    (hu0 : ¬ IsSquare (u0 : ZMod q)) {b : ZMod q} (hb : b ∈ Nset q) :
    ((polyP q).coeff k).coeff b = ((polyP q).coeff k).coeff (u0 : ZMod q) := by
  classical
  simp only [Nset, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  let u : (ZMod q)ˣ := Units.mk0 b hb.1 * u0⁻¹
  have hbu : (u : ZMod q) * (u0 : ZMod q) = b := by
    dsimp only [u]
    rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      Units.val_mk0]
  have hu_sq : IsSquare (u : ZMod q) := by
    have hiff := isSquare_mul_iff_of_unit q u u0.ne_zero
    rw [hbu] at hiff
    tauto
  have hmap := map_polyP_of_isSquare q u hu_sq
  have hcoeff : scaleHom q u ((polyP q).coeff k) = (polyP q).coeff k := by
    rw [← Polynomial.coeff_map, hmap]
  have hval := congrArg
    (fun f : AddMonoidAlgebra ℤ (ZMod q) => f.coeff ((u : ZMod q) * (u0 : ZMod q))) hcoeff
  rw [scaleHom_coeff_mul] at hval
  rw [hbu] at hval
  exact hval.symm

private lemma evalPsi_coeff_even (hq4 : q % 4 = 1) (j : ℕ) :
    evalPsi q ((polyP q).coeff (2 * j)) =
      ((((polyP q).coeff (2 * j)).coeff 0 - ((polyP q).coeff (2 * j)).coeff 1 : ℤ) : ℂ) := by
  classical
  obtain ⟨u0, hu0_chi⟩ := quadraticChar_exists_neg_one' (ringChar_zmod_ne_two q hq4)
  have hu0 : ¬ IsSquare (u0 : ZMod q) := quadraticChar_neg_one_iff_not_isSquare.mp hu0_chi
  have hQeq : (polyQ q).coeff (2 * j) = (polyP q).coeff (2 * j) := by
    rw [coeff_polyQ q hq4 (2 * j), Even.neg_one_pow (even_two_mul j), one_mul]
  have hmap := map_polyP_of_not_isSquare q u0 hu0
  have hcoeff : scaleHom q u0 ((polyP q).coeff (2 * j)) = (polyP q).coeff (2 * j) := by
    rw [← Polynomial.coeff_map, hmap, hQeq]
  have hu0_eq : ((polyP q).coeff (2 * j)).coeff (u0 : ZMod q) =
      ((polyP q).coeff (2 * j)).coeff 1 := by
    have hval := congrArg
      (fun f : AddMonoidAlgebra ℤ (ZMod q) => f.coeff ((u0 : ZMod q) * 1)) hcoeff
    rw [scaleHom_coeff_mul, mul_one] at hval
    exact hval.symm
  rw [evalPsi_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    ← Rset_union_Nset q, Finset.sum_union (disjoint_Rset_Nset q),
    AddChar.map_zero_eq_one, mul_one]
  have hR : ∑ a ∈ Rset q, ((((polyP q).coeff (2 * j)).coeff a : ℤ) : ℂ) * psi q a =
      ((((polyP q).coeff (2 * j)).coeff 1 : ℤ) : ℂ) * ∑ a ∈ Rset q, psi q a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [coeff_polyP_const_Rset q (2 * j) ha]
  have hN : ∑ b ∈ Nset q, ((((polyP q).coeff (2 * j)).coeff b : ℤ) : ℂ) * psi q b =
      ((((polyP q).coeff (2 * j)).coeff 1 : ℤ) : ℂ) * ∑ b ∈ Nset q, psi q b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [coeff_polyP_const_Nset q (2 * j) u0 hu0 hb, hu0_eq]
  rw [hR, hN, ← mul_add, sum_psi_Rset_add_Nset q]
  push_cast
  ring

private lemma evalPsi_coeff_odd (hq4 : q % 4 = 1) (j : ℕ) :
    evalPsi q ((polyP q).coeff (2 * j + 1)) =
      ((((polyP q).coeff (2 * j + 1)).coeff 1 : ℤ) : ℂ) * tau q := by
  classical
  obtain ⟨u0, hu0_chi⟩ := quadraticChar_exists_neg_one' (ringChar_zmod_ne_two q hq4)
  have hu0 : ¬ IsSquare (u0 : ZMod q) := quadraticChar_neg_one_iff_not_isSquare.mp hu0_chi
  have hQeq : (polyQ q).coeff (2 * j + 1) = -((polyP q).coeff (2 * j + 1)) := by
    rw [coeff_polyQ q hq4 (2 * j + 1), Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
  have hmap := map_polyP_of_not_isSquare q u0 hu0
  have hcoeff : scaleHom q u0 ((polyP q).coeff (2 * j + 1)) = -((polyP q).coeff (2 * j + 1)) := by
    rw [← Polynomial.coeff_map, hmap, hQeq]
  have h0_eq : ((polyP q).coeff (2 * j + 1)).coeff 0 = 0 := by
    have hval := congrArg
      (fun f : AddMonoidAlgebra ℤ (ZMod q) => f.coeff ((u0 : ZMod q) * 0)) hcoeff
    rw [scaleHom_coeff_mul, mul_zero] at hval
    have hneg : (-((polyP q).coeff (2 * j + 1))).coeff 0 =
        -(((polyP q).coeff (2 * j + 1)).coeff 0) := rfl
    rw [hneg] at hval
    omega
  have hu0_eq : ((polyP q).coeff (2 * j + 1)).coeff (u0 : ZMod q) =
      -(((polyP q).coeff (2 * j + 1)).coeff 1) := by
    have hval := congrArg
      (fun f : AddMonoidAlgebra ℤ (ZMod q) => f.coeff ((u0 : ZMod q) * 1)) hcoeff
    rw [scaleHom_coeff_mul, mul_one] at hval
    have hneg : (-((polyP q).coeff (2 * j + 1))).coeff (u0 : ZMod q) =
        -(((polyP q).coeff (2 * j + 1)).coeff (u0 : ZMod q)) := rfl
    rw [hneg] at hval
    omega
  rw [evalPsi_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    ← Rset_union_Nset q, Finset.sum_union (disjoint_Rset_Nset q),
    h0_eq, Int.cast_zero, zero_mul, zero_add]
  have hR : ∑ a ∈ Rset q, ((((polyP q).coeff (2 * j + 1)).coeff a : ℤ) : ℂ) * psi q a =
      ((((polyP q).coeff (2 * j + 1)).coeff 1 : ℤ) : ℂ) * ∑ a ∈ Rset q, psi q a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [coeff_polyP_const_Rset q (2 * j + 1) ha]
  have hN : ∑ b ∈ Nset q, ((((polyP q).coeff (2 * j + 1)).coeff b : ℤ) : ℂ) * psi q b =
      -(((((polyP q).coeff (2 * j + 1)).coeff 1 : ℤ) : ℂ) * ∑ b ∈ Nset q, psi q b) := by
    rw [← neg_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [coeff_polyP_const_Nset q (2 * j + 1) u0 hu0 hb, hu0_eq]
    simp
  rw [hR, hN, ← sub_eq_add_neg, ← mul_sub, tau_eq_sum_Rset_sub_Nset q]

private lemma prod_X_sub_psi :
    (∏ d : ZMod q, (X - C (psi q d) : Polynomial ℂ)) = X ^ q - 1 := by
  classical
  have hroot : ∀ d : ZMod q, (X ^ q - 1 : Polynomial ℂ).IsRoot (psi q d) := by
    intro d
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    rw [psi, AddChar.zmodChar_apply, ← pow_mul, mul_comm, pow_mul,
      (isPrimitiveRoot_zeta q).pow_eq_one, one_pow]
  have hdvd : ∀ s : Finset (ZMod q),
      (∏ d ∈ s, (X - C (psi q d) : Polynomial ℂ)) ∣ (X ^ q - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has]
      have hcop : IsCoprime (X - C (psi q a) : Polynomial ℂ)
          (∏ d ∈ s, (X - C (psi q d))) := by
        refine IsCoprime.prod_right fun d hd => ?_
        have hne : psi q a ≠ psi q d := fun h => has (psi_injective q h ▸ hd)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hroot a)) ih
  have hmon_lhs : (∏ d : ZMod q, (X - C (psi q d) : Polynomial ℂ)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hmon_rhs : (X ^ q - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Fact.out : q.Prime).ne_zero
  have hdeg_lhs : (∏ d : ZMod q, (X - C (psi q d) : Polynomial ℂ)).natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [ZMod.card q]
  have hdeg_rhs : (X ^ q - 1 : Polynomial ℂ).natDegree = q := by
    rw [show (1 : Polynomial ℂ) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨r, hr⟩ := hdvd Finset.univ
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact hmon_rhs.ne_zero hr
  have hrdeg : r.natDegree = 0 := by
    have hmul := congrArg Polynomial.natDegree hr
    rw [hdeg_rhs, Polynomial.natDegree_mul hmon_lhs.ne_zero hr0, hdeg_lhs] at hmul
    omega
  have hrmon : r.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hr
    rw [hmon_rhs.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_lhs.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hrmon hrdeg
  rw [hr, hr1, mul_one]

private lemma eval_polyP_eq (t : ℂ) :
    ((polyP q).map (evalPsi q)).eval t =
      (∏ a ∈ Rset q, (t - psi q a)) * (∏ b ∈ Nset q, (t + psi q b)) := by
  simp [polyP, Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul,
    Polynomial.eval_prod, evalPsi_single]

private lemma eval_polyQ_eq (t : ℂ) :
    ((polyQ q).map (evalPsi q)).eval t =
      (∏ a ∈ Rset q, (t + psi q a)) * (∏ b ∈ Nset q, (t - psi q b)) := by
  simp [polyQ, Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul,
    Polynomial.eval_prod, evalPsi_single]

private lemma eval_polyP_mul_polyQ (hq4 : q % 4 = 1) (t : ℂ) (ht : t ^ 2 ≠ 1) :
    ((polyP q).map (evalPsi q)).eval t * ((polyQ q).map (evalPsi q)).eval t =
      ∑ j ∈ Finset.range q, (t ^ 2) ^ j := by
  classical
  have hprod : ((polyP q).map (evalPsi q)).eval t * ((polyQ q).map (evalPsi q)).eval t =
      ∏ c ∈ Finset.univ.erase (0 : ZMod q), (t ^ 2 - psi q (2 * c)) := by
    rw [eval_polyP_eq q t, eval_polyQ_eq q t]
    have hR : (∏ a ∈ Rset q, (t - psi q a)) * (∏ a ∈ Rset q, (t + psi q a)) =
        ∏ a ∈ Rset q, (t ^ 2 - psi q (2 * a)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      have h2 : psi q (2 * a) = psi q a * psi q a := by
        rw [two_mul, AddChar.map_add_eq_mul]
      rw [h2]
      ring
    have hN : (∏ b ∈ Nset q, (t + psi q b)) * (∏ b ∈ Nset q, (t - psi q b)) =
        ∏ b ∈ Nset q, (t ^ 2 - psi q (2 * b)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro b _
      have h2 : psi q (2 * b) = psi q b * psi q b := by
        rw [two_mul, AddChar.map_add_eq_mul]
      rw [h2]
      ring
    calc ((∏ a ∈ Rset q, (t - psi q a)) * (∏ b ∈ Nset q, (t + psi q b))) *
          ((∏ a ∈ Rset q, (t + psi q a)) * (∏ b ∈ Nset q, (t - psi q b)))
        = ((∏ a ∈ Rset q, (t - psi q a)) * (∏ a ∈ Rset q, (t + psi q a))) *
          ((∏ b ∈ Nset q, (t + psi q b)) * (∏ b ∈ Nset q, (t - psi q b))) := by ring
      _ = (∏ a ∈ Rset q, (t ^ 2 - psi q (2 * a))) *
          (∏ b ∈ Nset q, (t ^ 2 - psi q (2 * b))) := by rw [hR, hN]
      _ = ∏ c ∈ Finset.univ.erase (0 : ZMod q), (t ^ 2 - psi q (2 * c)) := by
          rw [← Finset.prod_union (disjoint_Rset_Nset q), Rset_union_Nset q]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hq2 : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hqp : q.Prime := Fact.out
    have := hqp.two_le
    omega
  have hreindex : ∏ c ∈ Finset.univ.erase (0 : ZMod q), (t ^ 2 - psi q (2 * c)) =
      ∏ d ∈ Finset.univ.erase (0 : ZMod q), (t ^ 2 - psi q d) := by
    refine Finset.prod_nbij (fun c => (2 : ZMod q) * c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
      exact mul_ne_zero h2ne hc
    · intro a _ b _ h
      exact mul_left_cancel₀ h2ne h
    · intro d hd
      rw [Finset.mem_coe] at hd
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hd
      refine ⟨(2 : ZMod q)⁻¹ * d, ?_, by simp [h2ne]⟩
      rw [Finset.mem_coe]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact mul_ne_zero (inv_ne_zero h2ne) hd
    · intro _ _; rfl
  have hfull : (t ^ 2 - 1) * (∏ d ∈ Finset.univ.erase (0 : ZMod q), (t ^ 2 - psi q d)) =
      (t ^ 2) ^ q - 1 := by
    have h0 : t ^ 2 - 1 = t ^ 2 - psi q 0 := by simp [AddChar.map_zero_eq_one]
    rw [h0, Finset.mul_prod_erase Finset.univ (fun d => t ^ 2 - psi q d)
      (Finset.mem_univ (0 : ZMod q))]
    have hev := congrArg (Polynomial.eval (t ^ 2)) (prod_X_sub_psi q)
    simpa [Polynomial.eval_prod] using hev
  have hgeom : (∑ j ∈ Finset.range q, (t ^ 2) ^ j) * (t ^ 2 - 1) = (t ^ 2) ^ q - 1 :=
    geom_sum_mul (t ^ 2) q
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [hprod, hreindex, hfull, mul_comm (t ^ 2 - 1), hgeom]

private lemma not_prime_sigma_of_mod_four_eq_one (hq4 : q % 4 = 1) :
    ¬ (ArithmeticFunction.sigma (q ^ (q - 1)) (q ^ (q - 1))).Prime := by
  classical
  have hq : q.Prime := Fact.out
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    have hne2 : q ≠ 2 := by omega
    have hne3 : q ≠ 3 := by omega
    omega
  have hsigma : ArithmeticFunction.sigma (q ^ (q - 1)) (q ^ (q - 1)) =
      ∑ j ∈ Finset.range q, (q ^ (q ^ (q - 1))) ^ j := by
    have h := OMA.R_oeis_a023887_R1_H2_R1.sigma_eq_geom q (q - 1) hq
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  rw [hsigma]
  let b : ℕ := q ^ (q ^ (q - 1))
  have hb_gt : 9 < b := by
    have hexp : 2 ≤ q ^ (q - 1) := by
      have hpow : 5 ^ 4 ≤ q ^ (q - 1) :=
        le_trans (Nat.pow_le_pow_left hq5 4) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have h1 : 5 ^ 2 ≤ q ^ (q ^ (q - 1)) :=
      le_trans (Nat.pow_le_pow_left hq5 2) (Nat.pow_le_pow_right (by omega) hexp)
    dsimp only [b]
    omega
  have hodd_exp : Odd (q ^ (q - 1)) := Odd.pow (Nat.odd_iff.mpr (by omega))
  obtain ⟨m, hm⟩ := hodd_exp
  let s : ℤ := (q : ℤ) ^ (m + 1)
  have hs_sq : s ^ 2 = (q : ℤ) * (b : ℤ) := by
    dsimp only [s, b]
    rw [hm]
    push_cast
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  let t : ℝ := Real.sqrt (b : ℝ)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq_real : t ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have ht_sq : (t : ℂ) ^ 2 = (b : ℂ) := by exact_mod_cast ht_sq_real
  have ht_gt3 : (3 : ℝ) < t := by
    have h9 : (3 : ℝ) ^ 2 < (b : ℝ) := by
      norm_num
      exact_mod_cast hb_gt
    nlinarith [ht_sq_real, ht_nonneg]
  have ht_tau_sq : ((t : ℂ) * tau q) ^ 2 = (s : ℂ) ^ 2 := by
    rw [mul_pow, ht_sq, tau_sq q hq4]
    have h := congrArg (Int.cast : ℤ → ℂ) hs_sq
    push_cast at h
    rw [mul_comm (b : ℂ)]
    exact h.symm
  have hsign : (t : ℂ) * tau q = (s : ℂ) ∨ (t : ℂ) * tau q = -(s : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ht_tau_sq
  let cInt : ℤ := ∑ j ∈ Finset.range ((q + 1) / 2),
    (((polyP q).coeff (2 * j)).coeff 0 - ((polyP q).coeff (2 * j)).coeff 1) * (b : ℤ) ^ j
  let dInt : ℤ := ∑ j ∈ Finset.range ((q - 1) / 2),
    (((polyP q).coeff (2 * j + 1)).coeff 1) * (b : ℤ) ^ j
  have hsplit : ∀ (u : ℂ),
      ((polyP q).map (evalPsi q)).eval u =
        (∑ j ∈ Finset.range ((q + 1) / 2),
          evalPsi q ((polyP q).coeff (2 * j)) * u ^ (2 * j)) +
        (∑ j ∈ Finset.range ((q - 1) / 2),
          evalPsi q ((polyP q).coeff (2 * j + 1)) * u ^ (2 * j + 1)) := by
    intro u
    rw [Polynomial.eval_eq_sum_range' (n := q) (by
      have hd1 : ((polyP q).map (evalPsi q)).natDegree ≤ (polyP q).natDegree :=
        Polynomial.natDegree_map_le
      have hd2 := natDegree_polyP_le q
      omega)]
    have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
    have hq1_eq : (q + 1) / 2 = (q - 1) / 2 + 1 := by omega
    rw [hq1_eq]
    have hsum_split : ∀ (N : ℕ) (f : ℕ → ℂ),
        ∑ k ∈ Finset.range (2 * N + 1), f k =
          (∑ j ∈ Finset.range (N + 1), f (2 * j)) +
          (∑ j ∈ Finset.range N, f (2 * j + 1)) := by
      intro N f
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (fun j => f (2 * j)) (N + 1),
          Finset.sum_range_succ (fun j => f (2 * j + 1)) N]
        have h1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
        rw [h1]
        ring
    have hres := hsum_split ((q - 1) / 2) (fun k => ((polyP q).map (evalPsi q)).coeff k * u ^ k)
    rw [← hq_eq] at hres
    simpa [Polynomial.coeff_map] using hres
  have hP_eval : ((polyP q).map (evalPsi q)).eval (t : ℂ) =
      (cInt : ℂ) + ((t : ℂ) * tau q) * (dInt : ℂ) := by
    rw [hsplit (t : ℂ)]
    have hE : ∑ j ∈ Finset.range ((q + 1) / 2),
        evalPsi q ((polyP q).coeff (2 * j)) * (t : ℂ) ^ (2 * j) = (cInt : ℂ) := by
      dsimp only [cInt]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [evalPsi_coeff_even q hq4 j, pow_mul, ht_sq]
      push_cast
      ring
    have hO : ∑ j ∈ Finset.range ((q - 1) / 2),
        evalPsi q ((polyP q).coeff (2 * j + 1)) * (t : ℂ) ^ (2 * j + 1) =
        ((t : ℂ) * tau q) * (dInt : ℂ) := by
      dsimp only [dInt]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [evalPsi_coeff_odd q hq4 j, pow_succ, pow_mul, ht_sq]
      ring
    rw [hE, hO]
  have hQ_eval : ((polyQ q).map (evalPsi q)).eval (t : ℂ) =
      (cInt : ℂ) - ((t : ℂ) * tau q) * (dInt : ℂ) := by
    have hQcomp : (polyQ q).map (evalPsi q) = ((polyP q).map (evalPsi q)).comp (-X) := by
      rw [← polyP_comp_neg_X q hq4, Polynomial.map_comp]
      simp
    rw [hQcomp, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hsplit (-(t : ℂ))]
    have hE : ∑ j ∈ Finset.range ((q + 1) / 2),
        evalPsi q ((polyP q).coeff (2 * j)) * (-(t : ℂ)) ^ (2 * j) = (cInt : ℂ) := by
      dsimp only [cInt]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [evalPsi_coeff_even q hq4 j, Even.neg_pow (even_two_mul j), pow_mul, ht_sq]
      push_cast
      ring
    have hO : ∑ j ∈ Finset.range ((q - 1) / 2),
        evalPsi q ((polyP q).coeff (2 * j + 1)) * (-(t : ℂ)) ^ (2 * j + 1) =
        -(((t : ℂ) * tau q) * (dInt : ℂ)) := by
      dsimp only [dInt]
      push_cast
      rw [← neg_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [evalPsi_coeff_odd q hq4 j, Odd.neg_pow ⟨j, rfl⟩, pow_succ, pow_mul, ht_sq]
      ring
    rw [hE, hO, sub_eq_add_neg]
  have ht2_ne : (t : ℂ) ^ 2 ≠ 1 := by
    rw [ht_sq]
    intro h
    have hb1 : b = 1 := by exact_mod_cast h
    omega
  have hmul_C : (((cInt - s * dInt) * (cInt + s * dInt) : ℤ) : ℂ) =
      ((∑ j ∈ Finset.range q, b ^ j : ℕ) : ℂ) := by
    have hprod := eval_polyP_mul_polyQ q hq4 (t : ℂ) ht2_ne
    rw [hP_eval, hQ_eval, ht_sq] at hprod
    have hcast : ((∑ j ∈ Finset.range q, b ^ j : ℕ) : ℂ) = ∑ j ∈ Finset.range q, (b : ℂ) ^ j := by
      push_cast
      rfl
    rw [hcast, ← hprod]
    rcases hsign with hs1 | hs1
    · rw [hs1]; push_cast; ring
    · rw [hs1]; push_cast; ring
  have hmul_Z : (cInt - s * dInt) * (cInt + s * dInt) = (∑ j ∈ Finset.range q, b ^ j : ℕ) := by
    exact_mod_cast hmul_C
  have hterm_sub : ∀ a : ZMod q, (2 : ℝ) ≤ ‖(t : ℂ) - psi q a‖ := by
    intro a
    have htri := norm_sub_norm_le (t : ℂ) (psi q a)
    rw [Complex.norm_real, Real.norm_of_nonneg ht_nonneg, norm_psi q a] at htri
    linarith
  have hterm_add : ∀ a : ZMod q, (2 : ℝ) ≤ ‖(t : ℂ) + psi q a‖ := by
    intro a
    have htri := norm_sub_norm_le (t : ℂ) (-(psi q a))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_nonneg,
      norm_psi q a] at htri
    linarith
  have h2q : (1 : ℝ) < (2 : ℝ) ^ (q - 1) := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (q - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ q - 1)
    linarith
  have hnorm_P : (1 : ℝ) < ‖((polyP q).map (evalPsi q)).eval (t : ℂ)‖ := by
    rw [eval_polyP_eq q (t : ℂ), norm_mul, norm_prod, norm_prod]
    have h1 : (2 : ℝ) ^ (Rset q).card ≤ ∏ a ∈ Rset q, ‖(t : ℂ) - psi q a‖ := by
      calc (2 : ℝ) ^ (Rset q).card = ∏ _a ∈ Rset q, (2 : ℝ) := by simp
        _ ≤ ∏ a ∈ Rset q, ‖(t : ℂ) - psi q a‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun a _ => hterm_sub a)
    have h2 : (2 : ℝ) ^ (Nset q).card ≤ ∏ a ∈ Nset q, ‖(t : ℂ) + psi q a‖ := by
      calc (2 : ℝ) ^ (Nset q).card = ∏ _a ∈ Nset q, (2 : ℝ) := by simp
        _ ≤ ∏ a ∈ Nset q, ‖(t : ℂ) + psi q a‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun a _ => hterm_add a)
    have h12 : (2 : ℝ) ^ (q - 1) ≤
        (∏ a ∈ Rset q, ‖(t : ℂ) - psi q a‖) * (∏ a ∈ Nset q, ‖(t : ℂ) + psi q a‖) := by
      rw [← card_Rset_add_Nset q, pow_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hnorm_Q : (1 : ℝ) < ‖((polyQ q).map (evalPsi q)).eval (t : ℂ)‖ := by
    rw [eval_polyQ_eq q (t : ℂ), norm_mul, norm_prod, norm_prod]
    have h1 : (2 : ℝ) ^ (Rset q).card ≤ ∏ a ∈ Rset q, ‖(t : ℂ) + psi q a‖ := by
      calc (2 : ℝ) ^ (Rset q).card = ∏ _a ∈ Rset q, (2 : ℝ) := by simp
        _ ≤ ∏ a ∈ Rset q, ‖(t : ℂ) + psi q a‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun a _ => hterm_add a)
    have h2 : (2 : ℝ) ^ (Nset q).card ≤ ∏ a ∈ Nset q, ‖(t : ℂ) - psi q a‖ := by
      calc (2 : ℝ) ^ (Nset q).card = ∏ _a ∈ Nset q, (2 : ℝ) := by simp
        _ ≤ ∏ a ∈ Nset q, ‖(t : ℂ) - psi q a‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun a _ => hterm_sub a)
    have h12 : (2 : ℝ) ^ (q - 1) ≤
        (∏ a ∈ Rset q, ‖(t : ℂ) + psi q a‖) * (∏ a ∈ Nset q, ‖(t : ℂ) - psi q a‖) := by
      rw [← card_Rset_add_Nset q, pow_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hgt1_both : 1 < (cInt - s * dInt).natAbs ∧ 1 < (cInt + s * dInt).natAbs := by
    have hnorm_cast : ∀ z : ℤ, (1 : ℝ) < ‖(z : ℂ)‖ → 1 < z.natAbs := by
      intro z hz
      rw [Complex.norm_intCast] at hz
      have hcast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      have hlt : (1 : ℝ) < (z.natAbs : ℝ) := by linarith
      exact_mod_cast hlt
    rw [hP_eval] at hnorm_P
    rw [hQ_eval] at hnorm_Q
    rcases hsign with hs1 | hs1
    · rw [hs1] at hnorm_P hnorm_Q
      refine ⟨hnorm_cast _ ?_, hnorm_cast _ ?_⟩
      · simpa [sub_eq_add_neg] using hnorm_Q
      · simpa using hnorm_P
    · rw [hs1] at hnorm_P hnorm_Q
      refine ⟨hnorm_cast _ ?_, hnorm_cast _ ?_⟩
      · simpa [neg_mul, sub_eq_add_neg] using hnorm_P
      · simpa [neg_mul, sub_eq_add_neg] using hnorm_Q
  have hmul_nat : (cInt - s * dInt).natAbs * (cInt + s * dInt).natAbs =
      ∑ j ∈ Finset.range q, b ^ j := by
    have h := congrArg Int.natAbs hmul_Z
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  intro hprime
  rw [← hmul_nat] at hprime
  rcases Nat.prime_mul_iff.mp hprime with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

end PrimeMod4

end OMA.Proof_oeis_a023887_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro q hq _hq13 hq4
  have : Fact q.Prime := ⟨hq⟩
  exact OMA.Proof_oeis_a023887_R1_H2_R1_H2_R1_H1.not_prime_sigma_of_mod_four_eq_one q hq4
