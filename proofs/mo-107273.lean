import OMAStatements.S_mo_107273

open OMA.S_mo_107273
open CategoryTheory AlgebraicGeometry Polynomial

namespace OMA.P_mo_107273

universe u

abbrev kF : Type u := ULift.{u} (ZMod 2)

abbrev R : Type u := Polynomial kF.{u} × DualNumber kF.{u}

lemma two_eq_zero_kF : (2 : kF.{u}) = 0 := by
  apply ULift.ext
  decide

lemma two_eq_zero_R : (2 : R.{u}) = 0 := by
  apply Prod.ext
  · change (2 : Polynomial kF.{u}) = 0
    rw [← map_ofNat Polynomial.C 2, two_eq_zero_kF, map_zero]
  · apply TrivSqZeroExt.ext
    · change (2 : kF.{u}) = 0
      exact two_eq_zero_kF
    · rfl

lemma add_self_kF (a : kF.{u}) : a + a = 0 := by
  rw [← two_mul, two_eq_zero_kF, zero_mul]

lemma add_self_R (x : R.{u}) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_R, zero_mul]

lemma finiteType_R : Algebra.FiniteType kF.{u} R.{u} := by
  classical
  let S : Finset R.{u} :=
    {((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})), (Polynomial.X, 0), (0, DualNumber.eps)}
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨p, d⟩ -
  have h10 : ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) ∈ Algebra.adjoin kF.{u} (S : Set R.{u}) :=
    Algebra.subset_adjoin (by simp [S])
  have hX0 : ((Polynomial.X : Polynomial kF.{u}), (0 : DualNumber kF.{u})) ∈
      Algebra.adjoin kF.{u} (S : Set R.{u}) :=
    Algebra.subset_adjoin (by simp [S])
  have h0e : ((0 : Polynomial kF.{u}), (DualNumber.eps : DualNumber kF.{u})) ∈
      Algebra.adjoin kF.{u} (S : Set R.{u}) :=
    Algebra.subset_adjoin (by simp [S])
  have h01 : ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) ∈
      Algebra.adjoin kF.{u} (S : Set R.{u}) := by
    have hsub : ((1 : R.{u}) - (1, 0)) = (0, 1) := by apply Prod.ext <;> simp
    rw [← hsub]
    exact sub_mem (one_mem _) h10
  have hp : (p, (0 : DualNumber kF.{u})) ∈ Algebra.adjoin kF.{u} (S : Set R.{u}) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have : (p₁ + p₂, (0 : DualNumber kF.{u})) = (p₁, 0) + (p₂, 0) := by apply Prod.ext <;> simp
      rw [this]
      exact add_mem ih₁ ih₂
    | monomial n a =>
      have hpow : ((Polynomial.X : Polynomial kF.{u}) ^ n, (0 : DualNumber kF.{u})) ∈
          Algebra.adjoin kF.{u} (S : Set R.{u}) := by
        cases n with
        | zero => simpa using h10
        | succ m =>
          have : ((Polynomial.X : Polynomial kF.{u}) ^ (m + 1), (0 : DualNumber kF.{u})) =
              (Polynomial.X, 0) ^ (m + 1) := by
            apply Prod.ext
            · simp
            · change (0 : DualNumber kF.{u}) = (0 : DualNumber kF.{u}) ^ (m + 1)
              simp
          rw [this]
          exact pow_mem hX0 (m + 1)
      have hmon : (Polynomial.monomial n a, (0 : DualNumber kF.{u})) =
          a • (Polynomial.X ^ n, (0 : DualNumber kF.{u})) := by
        apply Prod.ext
        · apply Polynomial.ext
          intro m
          simp only [Prod.smul_fst, Polynomial.coeff_monomial, Polynomial.coeff_smul,
            Polynomial.coeff_X_pow]
          by_cases h : n = m
          · subst h
            simp
          · have h' : m ≠ n := Ne.symm h
            simp [h, h']
        · simp
      rw [hmon]
      exact Subalgebra.smul_mem _ hpow a
  have hd : ((0 : Polynomial kF.{u}), d) ∈ Algebra.adjoin kF.{u} (S : Set R.{u}) := by
    have hdecomp : ((0 : Polynomial kF.{u}), d) =
        d.fst • ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) +
        d.snd • ((0 : Polynomial kF.{u}), (DualNumber.eps : DualNumber kF.{u})) := by
      apply Prod.ext
      · simp
      · apply TrivSqZeroExt.ext
        · change d.fst = d.fst * 1 + d.snd * 0
          ring
        · change d.snd = d.fst * 0 + d.snd * 1
          ring
    rw [hdecomp]
    exact add_mem (Subalgebra.smul_mem _ h01 d.fst) (Subalgebra.smul_mem _ h0e d.snd)
  have hsum : (p, d) = (p, 0) + (0, d) := by apply Prod.ext <;> simp
  rw [hsum]
  exact add_mem hp hd

noncomputable def derivR (r : R.{u}) : R.{u} :=
  (Polynomial.derivative r.1, TrivSqZeroExt.inl r.2.snd)

lemma derivR_add (x y : R.{u}) : derivR (x + y) = derivR x + derivR y := by
  ext
  · simp [derivR]
  · simp [derivR]
  · simp [derivR]

lemma derivR_mul (x y : R.{u}) : derivR (x * y) = x * derivR y + y * derivR x := by
  apply Prod.ext
  · simp [derivR, Polynomial.derivative_mul, mul_comm, add_comm]
  · apply TrivSqZeroExt.ext
    · simp [derivR, mul_comm, add_comm]
    · simp only [derivR, Prod.snd_add, Prod.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, op_smul_eq_smul, smul_eq_mul, smul_zero,
        zero_add]
      rw [mul_comm y.2.snd x.2.snd, mul_zero, mul_zero, zero_add, add_self_kF]

lemma derivR_algebraMap (a : kF.{u}) : derivR (algebraMap kF.{u} R.{u} a) = 0 := by
  apply Prod.ext
  · simp [derivR]
  · apply TrivSqZeroExt.ext
    · simp [derivR, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [derivR]

lemma derivR_gen : derivR ((Polynomial.X : Polynomial kF.{u}), DualNumber.eps) = 1 := by
  apply Prod.ext
  · simp [derivR]
  · apply TrivSqZeroExt.ext
    · change (DualNumber.eps : DualNumber kF.{u}).snd = 1
      rfl
    · rfl

lemma deriv_eq_derivR_smul {M : Type u} [AddCommGroup M] [Module R.{u} M]
    (δ : R.{u} → M)
    (hadd : ∀ x y, δ (x + y) = δ x + δ y)
    (hmul : ∀ x y, δ (x * y) = x • δ y + y • δ x)
    (hmap : ∀ a : kF.{u}, δ (algebraMap kF.{u} R.{u} a) = 0)
    (r : R.{u}) :
    δ r = derivR r • δ (Polynomial.X, DualNumber.eps) := by
  have htwo_smul : ∀ m : M, m + m = 0 := by
    intro m
    calc m + m = (1 : R.{u}) • m + (1 : R.{u}) • m := by simp
      _ = ((1 : R.{u}) + 1) • m := by rw [← add_smul]
      _ = (2 : R.{u}) • m := by rw [one_add_one_eq_two]
      _ = 0 := by rw [two_eq_zero_R, zero_smul]
  have hzero : δ 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    exact (add_left_cancel (a := δ 0) (by simpa using h.symm)).symm
  have he1 : δ ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) = 0 := by
    have hsq : ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) * (1, 0) = (1, 0) := by
      ext <;> simp
    have h := hmul (1, 0) (1, 0)
    rw [hsq, htwo_smul] at h
    exact h
  have he2 : δ ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) = 0 := by
    have hsq : ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) * (0, 1) = (0, 1) := by
      ext <;> simp
    have h := hmul (0, 1) (0, 1)
    rw [hsq, htwo_smul] at h
    exact h
  have hsmul_k : ∀ (a : kF.{u}) (x : R.{u}), δ (algebraMap kF.{u} R.{u} a * x) =
      algebraMap kF.{u} R.{u} a • δ x := by
    intro a x
    rw [hmul, hmap a, smul_zero, add_zero]
  have hX0 : ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) • δ (Polynomial.X, DualNumber.eps) =
      δ (Polynomial.X, 0) := by
    have h1 : ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) * (Polynomial.X, DualNumber.eps) =
        (Polynomial.X, 0) := by ext <;> simp
    have h := hmul (1, 0) (Polynomial.X, DualNumber.eps)
    rw [h1, he1, smul_zero, add_zero] at h
    exact h.symm
  have h0e : ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) • δ (Polynomial.X, DualNumber.eps) =
      δ (0, DualNumber.eps) := by
    have h1 : ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) * (Polynomial.X, DualNumber.eps) =
        (0, DualNumber.eps) := by ext <;> simp
    have h := hmul (0, 1) (Polynomial.X, DualNumber.eps)
    rw [h1, he2, smul_zero, add_zero] at h
    exact h.symm
  rcases r with ⟨p, d⟩
  have hp : δ (p, (0 : DualNumber kF.{u})) =
      (Polynomial.derivative p, (0 : DualNumber kF.{u})) • δ (Polynomial.X, DualNumber.eps) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have : (p₁ + p₂, (0 : DualNumber kF.{u})) = (p₁, 0) + (p₂, 0) := by
        apply Prod.ext <;> simp
      rw [this, hadd, ih₁, ih₂, ← add_smul]
      congr 1
      apply Prod.ext <;> simp
    | monomial n a =>
      have hpow : ∀ m : ℕ, δ ((Polynomial.X : Polynomial kF.{u}) ^ m, (0 : DualNumber kF.{u})) =
          (((m : Polynomial kF.{u}) * Polynomial.X ^ (m - 1)), (0 : DualNumber kF.{u})) •
            δ (Polynomial.X, 0) := by
        intro m
        induction m with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_mul, he1]
          change 0 = (0 : R.{u}) • δ (Polynomial.X, 0)
          rw [zero_smul]
        | succ m ihm =>
          have hmulX : ((Polynomial.X : Polynomial kF.{u}) ^ (m + 1), (0 : DualNumber kF.{u})) =
              (Polynomial.X, 0) * (Polynomial.X ^ m, 0) := by
            apply Prod.ext <;> simp [pow_succ']
          rw [hmulX, hmul, ihm, smul_smul]
          cases m with
          | zero =>
            rw [← add_smul]
            congr 1
            apply Prod.ext <;> simp
          | succ m =>
            rw [← add_smul]
            congr 1
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.fst_mul, Nat.add_sub_cancel, Nat.cast_add,
                Nat.cast_one]
              ring
            · simp
      have hmon : (Polynomial.monomial n a, (0 : DualNumber kF.{u})) =
          algebraMap kF.{u} R.{u} a * (Polynomial.X ^ n, (0 : DualNumber kF.{u})) := by
        ext
        · simp [Polynomial.coeff_monomial, eq_comm]
        · simp
        · simp
      rw [hmon, hsmul_k, hpow n, smul_smul, ← hX0, smul_smul]
      congr 1
      ext
      · simp [Polynomial.derivative_monomial]
        cases n with
        | zero => simp
        | succ m =>
          simp [Polynomial.coeff_monomial, eq_comm]
      · simp
      · simp
  have hd : δ ((0 : Polynomial kF.{u}), d) =
      ((0 : Polynomial kF.{u}), (TrivSqZeroExt.inl d.snd : DualNumber kF.{u})) •
        δ (Polynomial.X, DualNumber.eps) := by
    have hdecomp : ((0 : Polynomial kF.{u}), d) =
        algebraMap kF.{u} R.{u} d.fst * ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) +
        algebraMap kF.{u} R.{u} d.snd * ((0 : Polynomial kF.{u}), (DualNumber.eps : DualNumber kF.{u})) := by
      apply Prod.ext
      · simp
      · apply TrivSqZeroExt.ext
        · simp only [Prod.snd_add, Prod.snd_mul, DualNumber.eps, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, mul_one,
            mul_zero, add_zero]
          change d.fst = (algebraMap kF.{u} (DualNumber kF.{u}) d.fst).fst
          rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
        · simp only [Prod.snd_add, Prod.snd_mul, DualNumber.eps, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
            op_smul_eq_smul, smul_eq_mul, mul_one]
          have h1 : (algebraMap kF.{u} R.{u} d.fst).2 = TrivSqZeroExt.inl d.fst := by
            change algebraMap kF.{u} (DualNumber kF.{u}) d.fst = _
            rw [TrivSqZeroExt.algebraMap_eq_inl]
          have h2 : (algebraMap kF.{u} R.{u} d.snd).2 = TrivSqZeroExt.inl d.snd := by
            change algebraMap kF.{u} (DualNumber kF.{u}) d.snd = _
            rw [TrivSqZeroExt.algebraMap_eq_inl]
          rw [h1, h2]
          simp
    rw [hdecomp, hadd, hsmul_k, he2, smul_zero, zero_add, hsmul_k, ← h0e, smul_smul]
    congr 1
    apply Prod.ext
    · simp
    · apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
  have hsplit : (p, d) = (p, 0) + (0, d) := by apply Prod.ext <;> simp
  calc δ (p, d) = δ ((p, 0) + (0, d)) := by rw [← hsplit]
    _ = δ (p, 0) + δ (0, d) := hadd _ _
    _ = (((Polynomial.derivative p, (0 : DualNumber kF.{u})) : R.{u}) +
          ((0 : Polynomial kF.{u}), (TrivSqZeroExt.inl d.snd : DualNumber kF.{u}))) •
          δ (Polynomial.X, DualNumber.eps) := by rw [hp, hd, ← add_smul]
    _ = derivR (p, d) • δ (Polynomial.X, DualNumber.eps) := by
      congr 1
      apply Prod.ext <;> simp [derivR]

lemma kaehler_equiv_of_iso {A B : CommRingCat.{u}} (g : A ⟶ B)
    (eA : A ≅ CommRingCat.of kF.{u}) (eB : B ≅ CommRingCat.of R.{u})
    (hnat : eA.inv ≫ g = CommRingCat.ofHom (algebraMap kF.{u} R.{u}) ≫ eB.inv) :
    Nonempty (CommRingCat.KaehlerDifferential g ≃ₗ[B] (Fin 1 → B)) := by
  have hB_inv_hom : ∀ b : B, eB.inv.hom (eB.hom.hom b) = b := fun b => by
    have h := congrArg (fun h => h.hom b) eB.hom_inv_id
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply] at h
    exact h
  have hB_hom_inv : ∀ r : R.{u}, eB.hom.hom (eB.inv.hom r) = r := fun r => by
    have h := congrArg (fun h => h.hom r) eB.inv_hom_id
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply] at h
    exact h
  have hA_inv_hom : ∀ a : A, eA.inv.hom (eA.hom.hom a) = a := fun a => by
    have h := congrArg (fun h => h.hom a) eA.hom_inv_id
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply] at h
    exact h
  let D : (ModuleCat.of B B).Derivation g :=
    ModuleCat.Derivation.mk
      (fun b => eB.inv.hom (derivR (eB.hom.hom b)))
      (fun a b => by
        rw [map_add, derivR_add, map_add])
      (fun a b => by
        rw [map_mul, derivR_mul, map_add, map_mul, map_mul, hB_inv_hom, hB_inv_hom]
        rfl)
      (fun a => by
        have ha : eB.hom.hom (g.hom a) = algebraMap kF.{u} R.{u} (eA.hom.hom a) := by
          have h1 := congrArg (fun h => h.hom (eA.hom.hom a)) hnat
          simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom, hA_inv_hom] at h1
          rw [h1, hB_hom_inv]
        rw [ha, derivR_algebraMap, map_zero])
  let gen : B := eB.inv.hom (Polynomial.X, DualNumber.eps)
  let toFun : CommRingCat.KaehlerDifferential g ⟶ ModuleCat.of B B := D.desc
  let invFun : ModuleCat.of B B ⟶ CommRingCat.KaehlerDifferential g :=
    ModuleCat.ofHom
      { toFun := fun s => s • CommRingCat.KaehlerDifferential.d gen
        map_add' := fun s t => add_smul s t _
        map_smul' := fun s t => mul_smul s t _ }
  have hcomp1 : toFun ≫ invFun = 𝟙 _ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    change (D.desc (CommRingCat.KaehlerDifferential.d b)) • CommRingCat.KaehlerDifferential.d gen =
      CommRingCat.KaehlerDifferential.d b
    rw [ModuleCat.Derivation.desc_d]
    change eB.inv.hom (derivR (eB.hom.hom b)) • CommRingCat.KaehlerDifferential.d gen =
      CommRingCat.KaehlerDifferential.d b
    let _ : Module R.{u} (CommRingCat.KaehlerDifferential g) :=
      Module.compHom (CommRingCat.KaehlerDifferential g) eB.inv.hom
    have hδ := deriv_eq_derivR_smul
      (M := CommRingCat.KaehlerDifferential g)
      (fun r => CommRingCat.KaehlerDifferential.d (eB.inv.hom r))
      (fun x y => by
        rw [map_add]
        exact (CommRingCat.KaehlerDifferential.D g).d_add (eB.inv.hom x) (eB.inv.hom y))
      (fun x y => by
        rw [map_mul]
        exact (CommRingCat.KaehlerDifferential.D g).d_mul (eB.inv.hom x) (eB.inv.hom y))
      (fun a => by
        have ha : eB.inv.hom (algebraMap kF.{u} R.{u} a) = g.hom (eA.inv.hom a) := by
          have h1 := congrArg (fun h => h.hom a) hnat
          simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom] at h1
          exact h1.symm
        rw [ha]
        exact (CommRingCat.KaehlerDifferential.D g).d_map (eA.inv.hom a))
      (eB.hom.hom b)
    rw [hB_inv_hom] at hδ
    exact hδ.symm
  have hcomp2 : invFun ≫ toFun = 𝟙 _ := by
    ext
    change D.desc ((1 : B) • CommRingCat.KaehlerDifferential.d gen) = 1
    rw [one_smul, ModuleCat.Derivation.desc_d]
    change eB.inv.hom (derivR (eB.hom.hom (eB.inv.hom (Polynomial.X, DualNumber.eps)))) = 1
    rw [hB_hom_inv, derivR_gen, map_one]
  let e1 : CommRingCat.KaehlerDifferential g ≃ₗ[B] B :=
    { toFun := toFun.hom
      invFun := invFun.hom
      map_add' := toFun.hom.map_add
      map_smul' := toFun.hom.map_smul
      left_inv := fun z => congrArg (fun h => h.hom z) hcomp1
      right_inv := fun z => congrArg (fun h => h.hom z) hcomp2 }
  exact ⟨e1.trans (LinearEquiv.funUnique (Fin 1) B B).symm⟩

lemma primeSpectrum_dualNumber_subsingleton : Subsingleton (PrimeSpectrum (DualNumber kF.{u})) := by
  constructor
  intro p q
  ext x
  have hiff : ∀ (P : PrimeSpectrum (DualNumber kF.{u})) (y : DualNumber kF.{u}),
      y ∈ P.asIdeal ↔ y.fst = 0 := by
    intro P y
    constructor
    · intro hy
      by_contra hne
      have hu : IsUnit y := by
        rw [isUnit_iff_exists_inv]
        refine ⟨TrivSqZeroExt.inl y.fst⁻¹ + TrivSqZeroExt.inr (y.fst⁻¹ * y.fst⁻¹ * y.snd), ?_⟩
        apply TrivSqZeroExt.ext
        · simp [mul_inv_cancel₀ hne]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, op_smul_eq_smul, smul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, add_self_kF]
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hy hu)
    · intro hy
      have hy_eq : y = TrivSqZeroExt.inr y.snd := by
        apply TrivSqZeroExt.ext
        · simpa using hy
        · rfl
      rw [hy_eq]
      apply P.isPrime.mem_of_pow_mem 2
      have hsq : (TrivSqZeroExt.inr y.snd : DualNumber kF.{u}) ^ 2 = 0 := by
        rw [sq, TrivSqZeroExt.inr_mul_inr]
      rw [hsq]
      exact P.asIdeal.zero_mem
  rw [hiff p x, hiff q x]

lemma primeSpectrum_dualNumber_nonempty : Nonempty (PrimeSpectrum (DualNumber kF.{u})) := by
  exact PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance

lemma ringKrullDim_R : ringKrullDim R.{u} = 1 := by
  have hA : ringKrullDim (Polynomial kF.{u}) = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial kF.{u}) (Polynomial.not_isField kF.{u})
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim]
    apply iSup_le
    intro l
    by_contra hlt
    push Not at hlt
    have hlt' : 1 < l.length := by
      have : ((1 : ℕ) : WithBot ℕ∞) < (l.length : WithBot ℕ∞) := by simpa using hlt
      exact_mod_cast this
    have hlen : 2 ≤ l.length := by omega
    let p0 : PrimeSpectrum R.{u} := l ⟨0, by omega⟩
    let p1 : PrimeSpectrum R.{u} := l ⟨1, by omega⟩
    let p2 : PrimeSpectrum R.{u} := l ⟨2, by omega⟩
    have h01 : p0 < p1 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : p1 < p2 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlt_cases : ∀ (x y : PrimeSpectrum R.{u}), x < y →
        (∃ a b : PrimeSpectrum (Polynomial kF.{u}),
          x = (PrimeSpectrum.primeSpectrumProd (Polynomial kF.{u}) (DualNumber kF.{u})).symm (.inl a) ∧
          y = (PrimeSpectrum.primeSpectrumProd (Polynomial kF.{u}) (DualNumber kF.{u})).symm (.inl b) ∧
          a < b) := by
      intro x y hxy
      set e := PrimeSpectrum.primeSpectrumProd (Polynomial kF.{u}) (DualNumber kF.{u})
      have hx : e.symm (e x) = x := e.symm_apply_apply x
      have hy : e.symm (e y) = y := e.symm_apply_apply y
      cases hEx : e x with
      | inl a =>
        cases hEy : e y with
        | inl b =>
          refine ⟨a, b, ?_, ?_, ?_⟩
          · rw [← hEx, hx]
          · rw [← hEy, hy]
          · have hle : x.asIdeal ≤ y.asIdeal := hxy.le
            have hne : x.asIdeal ≠ y.asIdeal := fun h => hxy.ne (PrimeSpectrum.ext h)
            rw [← hx, hEx, PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hle hne
            rw [← hy, hEy, PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hle hne
            refine lt_of_le_of_ne ?_ ?_
            · intro u hu
              exact (hle (show (u, 0) ∈ Ideal.prod a.asIdeal ⊤ from ⟨hu, trivial⟩)).1
            · intro hab
              apply hne
              rw [hab]
        | inr b =>
          exfalso
          have hle : x.asIdeal ≤ y.asIdeal := hxy.le
          rw [← hx, hEx, PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hle
          rw [← hy, hEy, PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal] at hle
          have h1 : ((0 : Polynomial kF.{u}), (1 : DualNumber kF.{u})) ∈ Ideal.prod a.asIdeal ⊤ :=
            ⟨a.asIdeal.zero_mem, trivial⟩
          exact b.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hle h1).2 isUnit_one)
      | inr a =>
        cases hEy : e y with
        | inl b =>
          exfalso
          have hle : x.asIdeal ≤ y.asIdeal := hxy.le
          rw [← hx, hEx, PrimeSpectrum.primeSpectrumProd_symm_inr_asIdeal] at hle
          rw [← hy, hEy, PrimeSpectrum.primeSpectrumProd_symm_inl_asIdeal] at hle
          have h1 : ((1 : Polynomial kF.{u}), (0 : DualNumber kF.{u})) ∈ Ideal.prod ⊤ a.asIdeal :=
            ⟨trivial, a.asIdeal.zero_mem⟩
          exact b.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hle h1).1 isUnit_one)
        | inr b =>
          exfalso
          have : a = b := primeSpectrum_dualNumber_subsingleton.elim a b
          have hxy_eq : x = y := by
            rw [← hx, ← hy, hEx, hEy, this]
          exact hxy.ne hxy_eq
    rcases hlt_cases p0 p1 h01 with ⟨a0, a1, hp0, hp1, ha01⟩
    rcases hlt_cases p1 p2 h12 with ⟨a1', a2, hp1', hp2, ha12⟩
    have ha1_eq : a1 = a1' := by
      have h := hp1.symm.trans hp1'
      have := (PrimeSpectrum.primeSpectrumProd (Polynomial kF.{u}) (DualNumber kF.{u})).symm.injective h
      exact Sum.inl.inj this
    subst ha1_eq
    let s : LTSeries (PrimeSpectrum (Polynomial kF.{u})) :=
      { length := 2
        toFun := ![a0, a1, a2]
        step := fun i => by
          fin_cases i
          · exact ha01
          · exact ha12 }
    have hle1 : Order.krullDim (PrimeSpectrum (Polynomial kF.{u})) ≤ 1 := by
      rw [← ringKrullDim, hA]
    have hge2 : (2 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (Polynomial kF.{u})) := by
      exact le_iSup (fun t : LTSeries (PrimeSpectrum (Polynomial kF.{u})) => (t.length : WithBot ℕ∞)) s
    have h21 : (2 : WithBot ℕ∞) ≤ 1 := hge2.trans hle1
    norm_cast at h21
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R.{u}]
    rw [← hA, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial kF.{u})]
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (PrimeSpectrum.primeSpectrumProdHomeo (R := Polynomial kF.{u}) (S := DualNumber kF.{u})).isHomeomorph]
    exact Topology.IsInducing.topologicalKrullDim_le
      (f := (Sum.inl : PrimeSpectrum (Polynomial kF.{u}) →
        PrimeSpectrum (Polynomial kF.{u}) ⊕ PrimeSpectrum (DualNumber kF.{u})))
      Topology.IsEmbedding.inl.isInducing

lemma topologicalKrullDim_unique (T : Type u) [TopologicalSpace T] [Nonempty T] [Subsingleton T] :
    topologicalKrullDim T = 0 := by
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds T) := by
    constructor
    intro a b
    ext x
    rcases a.isIrreducible.nonempty with ⟨y, hy⟩
    rcases b.isIrreducible.nonempty with ⟨z, hz⟩
    rw [Subsingleton.elim y x] at hy
    rw [Subsingleton.elim z x] at hz
    exact ⟨fun _ => hz, fun _ => hy⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds T) := by
    refine ⟨⟨Set.univ, ?_, isClosed_univ⟩⟩
    exact ⟨Set.univ_nonempty, fun U V _ _ hU hV => by
      rcases hU with ⟨x, _, hxU⟩
      rcases hV with ⟨y, _, hyV⟩
      rw [Subsingleton.elim y x] at hyV
      exact ⟨x, trivial, hxU, hyV⟩⟩
  exact Order.krullDim_eq_zero

lemma disproof_aux
    (hmain :
      ∀ (k : Type u) [Field k] {X Y : Scheme.{u}}
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType pX] [QuasiCompact pX] [LocallyOfFiniteType pY] [QuasiCompact pY]
      (f : X ⟶ Y), f ≫ pY = pX → ∀ [LocallyOfFiniteType f] [Flat f] (n : ℕ),
      RelativeDifferentialsLocallyFreeOfRank f n →
      (∀ y : Y, topologicalKrullDim (f.fiber y) = (n : WithBot ℕ∞)) →
      ∀ {C : Set X} {D : Set Y}, C ∈ irreducibleComponents X →
      D ∈ irreducibleComponents Y → f '' C ⊆ D →
      topologicalKrullDim C = topologicalKrullDim D + (n : WithBot ℕ∞)) : False := by
  let φ : CommRingCat.of kF.{u} ⟶ CommRingCat.of R.{u} :=
    CommRingCat.ofHom (algebraMap kF.{u} R.{u})
  let X : Scheme.{u} := Spec (CommRingCat.of R.{u})
  let Y : Scheme.{u} := Spec (CommRingCat.of kF.{u})
  let f : X ⟶ Y := Spec.map φ
  have : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr finiteType_R
  have : QuasiCompact f := inferInstance
  have : LocallyOfFiniteType (𝟙 Y) := inferInstance
  have : QuasiCompact (𝟙 Y) := inferInstance
  have : Flat f := by
    rw [Flat.SpecMap_iff, RingHom.Flat]
    exact @Module.Flat.of_free kF.{u} R.{u} _ _ φ.hom.toAlgebra.toModule
      (@Module.Free.of_divisionRing kF.{u} R.{u} _ _ φ.hom.toAlgebra.toModule)
  have hΩ : RelativeDifferentialsLocallyFreeOfRank f 1 := by
    intro x
    refine ⟨⊤, isAffineOpen_top Y, ⊤, isAffineOpen_top X, trivial, le_top, ?_⟩
    set e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens) := le_top
    have hnat : (Scheme.ΓSpecIso (CommRingCat.of kF.{u})).inv ≫ f.appLE ⊤ ⊤ e =
        φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv := by
      have h1 : f.appLE ⊤ ⊤ e = f.appTop := by
        rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
        change f.app ⊤ ≫ X.presheaf.map (𝟙 _) = f.app ⊤
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      rw [h1]
      have h2 := Scheme.ΓSpecIso_naturality φ
      calc (Scheme.ΓSpecIso (CommRingCat.of kF.{u})).inv ≫ f.appTop
          = (Scheme.ΓSpecIso (CommRingCat.of kF.{u})).inv ≫
              (f.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R.{u})).hom) ≫
              (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv := by simp
        _ = (Scheme.ΓSpecIso (CommRingCat.of kF.{u})).inv ≫
              ((Scheme.ΓSpecIso (CommRingCat.of kF.{u})).hom ≫ φ) ≫
              (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv := by rw [h2]
        _ = φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R.{u})).inv := by simp
    exact kaehler_equiv_of_iso (f.appLE ⊤ ⊤ e)
      (Scheme.ΓSpecIso (CommRingCat.of kF.{u}))
      (Scheme.ΓSpecIso (CommRingCat.of R.{u})) hnat
  have hYsub : Subsingleton Y := by
    change Subsingleton (PrimeSpectrum kF.{u})
    infer_instance
  have hYne : Nonempty Y := by
    change Nonempty (PrimeSpectrum kF.{u})
    exact PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have hFibers : ∀ y : Y, topologicalKrullDim (f.fiber y) = (1 : WithBot ℕ∞) := by
    intro y
    have hpre : f ⁻¹' {y} = Set.univ := by
      ext x
      simp [Subsingleton.elim (f x) y]
    let eFiber : f.fiber y ≃ₜ X :=
      (f.fiberHomeo y).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ X))
    rw [IsHomeomorph.topologicalKrullDim_eq _ eFiber.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum R.{u}) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R.{u}]
    exact ringKrullDim_R
  have hD : (Set.univ : Set Y) ∈ irreducibleComponents Y := by
    have : IrreducibleSpace Y :=
      { isPreirreducible_univ := fun U V _ _ hU hV => by
          rcases hU with ⟨x, _, hxU⟩
          rcases hV with ⟨y, _, hyV⟩
          rw [Subsingleton.elim y x] at hyV
          exact ⟨x, trivial, hxU, hyV⟩
        toNonempty := hYne }
    rw [irreducibleComponents_eq_singleton]
    rfl
  obtain ⟨pB⟩ := primeSpectrum_dualNumber_nonempty.{u}
  let p0 : X := (PrimeSpectrum.primeSpectrumProd (Polynomial kF.{u}) (DualNumber kF.{u})).symm (.inr pB)
  have hC : ({p0} : Set X) ∈ irreducibleComponents X := by
    let eProd := PrimeSpectrum.primeSpectrumProdHomeo (R := Polynomial kF.{u}) (S := DualNumber kF.{u})
    have hpre : eProd ⁻¹' Set.range Sum.inr = ({p0} : Set X) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨q, hq⟩
        have hqp : q = pB := primeSpectrum_dualNumber_subsingleton.elim q pB
        rw [hqp] at hq
        have : eProd x = eProd p0 := by
          rw [← hq]
          change _ = eProd (eProd.symm (.inr pB))
          simp
        exact eProd.injective this
      · rintro rfl
        refine ⟨pB, ?_⟩
        change Sum.inr pB = eProd (eProd.symm (.inr pB))
        simp
    have hopen : IsOpen ({p0} : Set X) := by
      rw [← hpre]
      exact isOpen_range_inr.preimage eProd.continuous
    have hclosed : IsClosed ({p0} : Set X) := by
      rw [← hpre]
      exact isClosed_range_inr.preimage eProd.continuous
    refine ⟨isIrreducible_singleton, fun s hs hps => ?_⟩
    intro x hx
    by_contra hne
    have h1 : (s ∩ {p0}).Nonempty := ⟨p0, hps rfl, rfl⟩
    have h2 : (s ∩ ({p0}ᶜ)).Nonempty := ⟨x, hx, hne⟩
    rcases hs.isPreirreducible {p0} ({p0}ᶜ) hopen hclosed.isOpen_compl h1 h2 with ⟨z, _, hz1, hz2⟩
    exact hz2 hz1
  have hImage : f '' ({p0} : Set X) ⊆ Set.univ := Set.subset_univ _
  have hEq := hmain kF.{u} f (𝟙 Y) f (Category.comp_id f) 1 hΩ hFibers hC hD hImage
  have hdimC : topologicalKrullDim ({p0} : Set X) = 0 :=
    topologicalKrullDim_unique ({p0} : Set X)
  have hdimD : topologicalKrullDim (Set.univ : Set Y) = 0 :=
    topologicalKrullDim_unique (Set.univ : Set Y)
  rw [hdimC, hdimD] at hEq
  norm_num at hEq

end OMA.P_mo_107273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107273.main) :=
  fun h => OMA.P_mo_107273.disproof_aux h
