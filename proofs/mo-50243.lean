import OMAStatements.S_mo_50243
import Mathlib

open scoped TensorProduct

namespace MO50243Proof

open OMA.S_mo_50243

/-- Tensor product of a simple F-algebra and a central simple F-algebra is simple. -/
private lemma isSimpleRing_tensorProduct
    (F B A : Type*) [Field F] [Ring B] [Algebra F B] [IsSimpleRing B]
    [Ring A] [Algebra F A] [IsSimpleRing A] [Algebra.IsCentral F A] :
    IsSimpleRing (B ⊗[F] A) := by
  classical
  let b := Module.Basis.ofVectorSpace F B
  let e : (B ⊗[F] A) ≃ₗ[F] (Module.Basis.ofVectorSpaceIndex F B →₀ A) :=
    (b.repr.rTensor A).trans (TensorProduct.finsuppScalarLeft F A _)
  have he_tmul : ∀ (r : B) (a : A) i, e (r ⊗ₜ[F] a) i = (b.repr r i) • a := by
    intro r a i
    change TensorProduct.finsuppScalarLeft F A _ (b.repr r ⊗ₜ[F] a) i = _
    simp [TensorProduct.finsuppScalarLeft, TensorProduct.finsuppLeft_apply_tmul_apply]
  have he_mul_left : ∀ (u : A) (x : B ⊗[F] A) i,
      e (((1 : B) ⊗ₜ[F] u) * x) i = u * e x i := by
    intro u x i
    induction x with
    | zero => simp
    | add x y hx hy => simp [mul_add, map_add, hx, hy]
    | tmul r a =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he_tmul, Algebra.mul_smul_comm]
  have he_mul_right : ∀ (v : A) (x : B ⊗[F] A) i,
      e (x * ((1 : B) ⊗ₜ[F] v)) i = e x i * v := by
    intro v x i
    induction x with
    | zero => simp
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
    | tmul r a =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, he_tmul, Algebra.smul_mul_assoc]
  have hnt : Nontrivial (B ⊗[F] A) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (1 : B) ≠ 0 := one_ne_zero
    have hsupp : (b.repr (1 : B)).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (by simp [h1])
    obtain ⟨i, hi⟩ := hsupp
    have hbi : b.repr (1 : B) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have h0 : e (1 : B ⊗[F] A) i = 0 := by rw [h, map_zero]; rfl
    have h1' : e ((1 : B) ⊗ₜ[F] (1 : A)) i = (b.repr (1 : B) i) • (1 : A) := he_tmul 1 1 i
    change e ((1 : B) ⊗ₜ[F] (1 : A)) i = 0 at h0
    rw [h1', ← Algebra.algebraMap_eq_smul_one] at h0
    have hinj := FaithfulSMul.algebraMap_injective F A
    exact hbi (hinj (by simpa using h0))
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ (e x).support.card = n := by
    have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      ext x
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨x, hxI, hx0⟩ := hne
    exact ⟨(e x).support.card, x, hxI, hx0, rfl⟩
  let n := Nat.find hex
  obtain ⟨x, hxI, hx0, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ z ∈ I, z ≠ 0 → n ≤ (e z).support.card := fun z hzI hz0 =>
    Nat.find_min' hex ⟨z, hzI, hz0, rfl⟩
  have hsupp_ne : (e x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hx0 (e.injective (by simpa using h)))
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  have ha₀ : e x i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    { a : A | ∃ y ∈ I, (e y).support ⊆ (e x).support ∧ e y i₀ = a }
    ⟨0, I.zero_mem, by simp, by simp⟩
    (fun ⟨y₁, hy₁, hs₁, h₁⟩ ⟨y₂, hy₂, hs₂, h₂⟩ =>
      ⟨y₁ + y₂, I.add_mem hy₁ hy₂,
        (by rw [map_add]; exact (Finsupp.support_add).trans (Finset.union_subset hs₁ hs₂)),
        by simp [map_add, h₁, h₂]⟩)
    (fun ⟨y, hy, hs, h⟩ =>
      ⟨-y, I.neg_mem hy, by simpa [map_neg] using hs, by simp [map_neg, h]⟩)
    (fun {u _} ⟨y, hy, hs, h⟩ =>
      ⟨((1 : B) ⊗ₜ[F] u) * y, I.mul_mem_left _ _ hy,
        fun i hi => hs (Finsupp.mem_support_iff.mpr fun h0 => by
          have := Finsupp.mem_support_iff.mp hi
          rw [he_mul_left, h0, mul_zero] at this
          exact this rfl),
        by rw [he_mul_left, h]⟩)
    (fun {_ v} ⟨y, hy, hs, h⟩ =>
      ⟨y * ((1 : B) ⊗ₜ[F] v), I.mul_mem_right _ _ hy,
        fun i hi => hs (Finsupp.mem_support_iff.mpr fun h0 => by
          have := Finsupp.mem_support_iff.mp hi
          rw [he_mul_right, h0, zero_mul] at this
          exact this rfl),
        by rw [he_mul_right, h]⟩)
  have h1J : (1 : A) ∈ J :=
    IsSimpleRing.one_mem_of_ne_zero_mem J ha₀
      ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨x, hxI, subset_rfl, rfl⟩)
  obtain ⟨y, hyI, hysupp, hyi₀⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1J
  have hy_center : ∀ i, e y i ∈ Subalgebra.center F A := by
    intro i
    rw [Subalgebra.mem_center_iff]
    intro c
    let z : B ⊗[F] A := ((1 : B) ⊗ₜ[F] c) * y - y * ((1 : B) ⊗ₜ[F] c)
    have hzI : z ∈ I :=
      I.sub_mem (I.mul_mem_left _ _ hyI) (I.mul_mem_right _ _ hyI)
    have hez : ∀ j, e z j = c * e y j - e y j * c := fun j => by
      simp [z, map_sub, he_mul_left, he_mul_right]
    have hz_supp : (e z).support ⊆ (e x).support.erase i₀ := by
      intro j hj
      have hj0 : e z j ≠ 0 := Finsupp.mem_support_iff.mp hj
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hji
        subst hji
        rw [hez, hyi₀, mul_one, one_mul, sub_self] at hj0
        exact hj0 rfl
      · apply hysupp
        rw [Finsupp.mem_support_iff]
        intro h0
        rw [hez, h0, mul_zero, zero_mul, sub_self] at hj0
        exact hj0 rfl
    have hz0 : z = 0 := by
      by_contra hz_ne
      have hlt : (e z).support.card < n := by
        calc (e z).support.card
            ≤ ((e x).support.erase i₀).card := Finset.card_le_card hz_supp
          _ < (e x).support.card := Finset.card_erase_lt_of_mem hi₀
          _ = n := hcard
      exact (not_le_of_gt hlt) (hmin z hzI hz_ne)
    have h0 : e z i = 0 := by rw [hz0, map_zero]; rfl
    rw [hez, sub_eq_zero] at h0
    exact h0
  have hy_scalar : ∀ i, ∃ k : F, e y i = algebraMap F A k := fun i =>
    (Algebra.IsCentral.mem_center_iff F).mp (hy_center i)
  choose k hk using hy_scalar
  let b₀ : B := ∑ i ∈ (e y).support, k i • b i
  have hy_eq : y = b₀ ⊗ₜ[F] (1 : A) := by
    apply e.injective
    ext i
    rw [he_tmul]
    have hrepr : b.repr b₀ i = if i ∈ (e y).support then k i else 0 := by
      simp only [b₀, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [hrepr]
    split_ifs with hi
    · rw [hk i, Algebra.algebraMap_eq_smul_one]
    · rw [zero_smul]
      exact Finsupp.notMem_support_iff.mp hi
  have hb₀ : b₀ ≠ 0 := by
    intro h0
    have : e y i₀ = 0 := by rw [hy_eq, h0, TensorProduct.zero_tmul, map_zero]; rfl
    rw [hyi₀] at this
    exact one_ne_zero this
  let K : TwoSidedIdeal B := TwoSidedIdeal.mk'
    { r : B | r ⊗ₜ[F] (1 : A) ∈ I }
    (by simp [I.zero_mem])
    (fun hr₁ hr₂ => by simpa [TensorProduct.add_tmul] using I.add_mem hr₁ hr₂)
    (fun hr => by simpa [TensorProduct.neg_tmul] using I.neg_mem hr)
    (fun {u _} hr => by
      have := I.mul_mem_left (u ⊗ₜ[F] (1 : A)) _ hr
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using this)
    (fun {_ v} hr => by
      have := I.mul_mem_right _ (v ⊗ₜ[F] (1 : A)) hr
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using this)
  have hb₀K : b₀ ∈ K := by
    simp only [K, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    rwa [← hy_eq]
  have h1K : (1 : B) ∈ K := IsSimpleRing.one_mem_of_ne_zero_mem K hb₀ hb₀K
  have h1I : (1 : B ⊗[F] A) ∈ I := by
    simp only [K, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at h1K
    exact h1K
  ext z
  simp only [TwoSidedIdeal.mem_top, iff_true]
  simpa using I.mul_mem_left z 1 h1I

/-- Two simple modules over a simple Artinian ring are isomorphic. -/
private lemma simple_modules_equiv
    (R S₁ S₂ : Type*) [Ring R] [IsSimpleRing R] [IsArtinianRing R]
    [AddCommGroup S₁] [Module R S₁] [IsSimpleModule R S₁]
    [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂] :
    Nonempty (S₁ ≃ₗ[R] S₂) := by
  have hiso : IsIsotypic R (S₁ × S₂) := IsSimpleRing.isIsotypic R (S₁ × S₂)
  let M₁ : Submodule R (S₁ × S₂) := LinearMap.range (LinearMap.inl R S₁ S₂)
  let M₂ : Submodule R (S₁ × S₂) := LinearMap.range (LinearMap.inr R S₁ S₂)
  have e₁ : S₁ ≃ₗ[R] M₁ := LinearEquiv.ofInjective (LinearMap.inl R S₁ S₂) LinearMap.inl_injective
  have e₂ : S₂ ≃ₗ[R] M₂ := LinearEquiv.ofInjective (LinearMap.inr R S₁ S₂) LinearMap.inr_injective
  have : IsSimpleModule R M₁ := e₁.isSimpleModule_iff.mp inferInstance
  have : IsSimpleModule R M₂ := e₂.isSimpleModule_iff.mp inferInstance
  obtain ⟨e₁₂⟩ := hiso M₂ M₁
  exact ⟨e₁.trans (e₁₂.trans e₂.symm)⟩

/-- For a finite-dimensional simple F-algebra R acting on a nontrivial finite-dimensional
F-vector space A, End_R(A) is simple and dim_F(R) * dim_F(End_R(A)) = dim_F(A)^2. -/
private lemma simple_artinian_end_dim
    (F R A : Type*) [Field F] [Ring R] [Algebra F R] [IsSimpleRing R] [Module.Finite F R]
    [AddCommGroup A] [Module F A] [Module R A] [IsScalarTower F R A] [Module.Finite F A]
    [Nontrivial A] :
    IsSimpleRing (Module.End R A) ∧
      Module.finrank F R * Module.finrank F (Module.End R A) = Module.finrank F A ^ 2 := by
  classical
  have : IsArtinianRing R := IsArtinianRing.of_finite F R
  have : Module.Finite R A := Module.Finite.of_restrictScalars_finite F R A
  obtain ⟨t, ht, S₁, hS₁, ⟨eR⟩⟩ := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  obtain ⟨r, hr, S₂, hS₂, ⟨eA⟩⟩ := (IsSimpleRing.isIsotypic R A).linearEquiv_fun
  obtain ⟨eS⟩ := simple_modules_equiv R S₂ S₁
  let eA' : A ≃ₗ[R] (Fin r → S₁) := eA.trans (LinearEquiv.piCongrRight fun _ : Fin r => eS)
  have : IsSimpleModule R S₁ := hS₁
  have eEndA : Module.End R A ≃ₐ[F] Matrix (Fin r) (Fin r) (Module.End R S₁) :=
    (eA'.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin r) F R S₁)
  have eEndR : Rᵐᵒᵖ ≃ₐ[F] Matrix (Fin t) (Fin t) (Module.End R S₁) :=
    (AlgEquiv.moduleEndSelf F).trans
      ((eR.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin t) F R S₁))
  have hsimple : IsSimpleRing (Module.End R A) :=
    IsSimpleRing.of_ringEquiv eEndA.toRingEquiv.symm inferInstance
  refine ⟨hsimple, ?_⟩
  have hfinEndA : Module.finrank F (Module.End R A) =
      r ^ 2 * Module.finrank F (Module.End R S₁) := by
    rw [eEndA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinR_mat : Module.finrank F R = t ^ 2 * Module.finrank F (Module.End R S₁) := by
    have h1 : Module.finrank F R = Module.finrank F Rᵐᵒᵖ :=
      (MulOpposite.opLinearEquiv F).finrank_eq
    rw [h1, eEndR.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinR_S : Module.finrank F R = t * Module.finrank F S₁ := by
    have eRF : R ≃ₗ[F] (Fin t → S₁) := eR.restrictScalars F
    rw [eRF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hfinA_S : Module.finrank F A = r * Module.finrank F S₁ := by
    have eAF : A ≃ₗ[F] (Fin r → S₁) := eA'.restrictScalars F
    rw [eAF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have ht0 : t ≠ 0 := ht.out
  have hS_eq : Module.finrank F S₁ = t * Module.finrank F (Module.End R S₁) := by
    have : t * Module.finrank F S₁ = t * (t * Module.finrank F (Module.End R S₁)) := by
      rw [← hfinR_S, hfinR_mat, sq, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht0) this
  have hfinA_D : Module.finrank F A = r * t * Module.finrank F (Module.End R S₁) := by
    rw [hfinA_S, hS_eq, mul_assoc]
  rw [hfinR_mat, hfinEndA, hfinA_D]
  ring

/-- Double centralizer theorem: for a simple subalgebra B of a finite-dimensional CSA A over F,
its centralizer C is simple and dim_F(B) * dim_F(C) = dim_F(A). -/
private lemma double_centralizer_main
    (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
    (B : Subalgebra F A) [IsSimpleRing B] :
    IsSimpleRing (Subalgebra.centralizer F (B : Set A)) ∧
      Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
        Module.finrank F A := by
  classical
  let C := Subalgebra.centralizer F (B : Set A)
  let R := B ⊗[F] Aᵐᵒᵖ
  have : IsSimpleRing R := isSimpleRing_tensorProduct F B Aᵐᵒᵖ
  have : Module.Finite F B := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian B.toSubmodule)
  have : Module.Finite F Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv F)
  have : Module.Finite F R := inferInstance
  -- R-module structure on A via (b ⊗ op a) • x = b * x * a
  let φ : R →ₐ[F] Module.End F A :=
    (AlgHom.mulLeftRight F A).comp (Algebra.TensorProduct.map B.val (AlgHom.id F Aᵐᵒᵖ))
  let _ : Module R A := Module.compHom A φ.toRingHom
  have hsmul : ∀ (b : B) (a x : A), (b ⊗ₜ[F] MulOpposite.op a : R) • x = (b : A) * x * a := by
    intro b a x
    change (AlgHom.mulLeftRight F A) ((b : A) ⊗ₜ[F] MulOpposite.op a) x = _
    simp only [AlgHom.mulLeftRight_apply]
    rfl
  have : IsScalarTower F R A := ⟨fun c r x => by
    change φ (c • r) x = c • φ r x
    rw [map_smul]
    rfl⟩
  -- Algebra isomorphism C ≃ₐ[F] Module.End R A
  let eEnd : C ≃ₐ[F] Module.End R A :=
    { toFun := fun c =>
        { toFun := fun x => (c : A) * x
          map_add' := fun x y => mul_add _ _ _
          map_smul' := fun r x => by
            induction r using TensorProduct.induction_on with
            | zero =>
              change (c : A) * φ 0 x = φ 0 ((c : A) * x)
              simp
            | add r₁ r₂ h₁ h₂ => simp [add_smul, mul_add, h₁, h₂]
            | tmul b a =>
              obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
              simp only [RingHom.id_apply, hsmul]
              have hbc : (b : A) * (c : A) = (c : A) * (b : A) := c.2 b b.2
              calc (c : A) * ((b : A) * x * a)
                  = ((c : A) * (b : A)) * x * a := by simp [mul_assoc]
                _ = ((b : A) * (c : A)) * x * a := by rw [hbc]
                _ = (b : A) * ((c : A) * x) * a := by simp [mul_assoc] }
      invFun := fun f =>
        ⟨f 1, by
          rw [Subalgebra.mem_centralizer_iff]
          intro b hb
          have h1 := f.map_smul ((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ) : R) (1 : A)
          have h2 := f.map_smul ((1 : B) ⊗ₜ[F] MulOpposite.op b : R) (1 : A)
          change f (((⟨b, hb⟩ : B) ⊗ₜ[F] MulOpposite.op (1 : A) : R) • (1 : A)) =
            ((⟨b, hb⟩ : B) ⊗ₜ[F] MulOpposite.op (1 : A) : R) • f 1 at h1
          rw [hsmul, hsmul, mul_one, mul_one, mul_one] at h1
          rw [hsmul, hsmul, Subalgebra.coe_one, one_mul, one_mul, one_mul] at h2
          rw [← h1, h2]⟩
      left_inv := fun c => by ext; simp
      right_inv := fun f => by
        ext x
        have h := f.map_smul ((1 : B) ⊗ₜ[F] MulOpposite.op x : R) (1 : A)
        rw [hsmul, hsmul, Subalgebra.coe_one, one_mul, one_mul, one_mul] at h
        exact h.symm
      map_mul' := fun c₁ c₂ => by ext x; simp [mul_assoc]
      map_add' := fun c₁ c₂ => by ext x; simp [add_mul]
      commutes' := fun k => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
  have ⟨hEndSimple, hEndDim⟩ := simple_artinian_end_dim F R A
  refine ⟨IsSimpleRing.of_ringEquiv eEnd.toRingEquiv.symm hEndSimple, ?_⟩
  have hfinR_BA : Module.finrank F R = Module.finrank F B * Module.finrank F A := by
    rw [Module.finrank_tensorProduct, (MulOpposite.opLinearEquiv F).symm.finrank_eq]
  have hmul : Module.finrank F B * Module.finrank F C * Module.finrank F A =
      Module.finrank F A * Module.finrank F A := by
    calc Module.finrank F B * Module.finrank F C * Module.finrank F A
        = (Module.finrank F B * Module.finrank F A) * Module.finrank F C := by ring
      _ = Module.finrank F R * Module.finrank F (Module.End R A) := by
          rw [← hfinR_BA, eEnd.toLinearEquiv.finrank_eq]
      _ = Module.finrank F A ^ 2 := hEndDim
      _ = Module.finrank F A * Module.finrank F A := sq _
  have hApos : 0 < Module.finrank F A := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hApos hmul

/-- Double centralizer equality: C_A(C_A(B)) = B. -/
private lemma double_centralizer_eq
    (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
    (B : Subalgebra F A) [IsSimpleRing B] :
    Subalgebra.centralizer F (Subalgebra.centralizer F (B : Set A) : Set A) = B := by
  let C := Subalgebra.centralizer F (B : Set A)
  have ⟨hCsimple, hdimBC⟩ := double_centralizer_main F A B
  have : IsSimpleRing C := hCsimple
  have ⟨_, hdimCD⟩ := double_centralizer_main F A C
  have hle : B ≤ Subalgebra.centralizer F (C : Set A) := fun b hb c hc => (hc b hb).symm
  have hCpos : 0 < Module.finrank F C := Module.finrank_pos
  have hfin_eq : Module.finrank F B = Module.finrank F (Subalgebra.centralizer F (C : Set A)) := by
    apply Nat.eq_of_mul_eq_mul_left hCpos
    linarith [mul_comm (Module.finrank F B) (Module.finrank F C)]
  have hsub_eq : B.toSubmodule = (Subalgebra.centralizer F (C : Set A)).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  exact SetLike.ext' (congrArg SetLike.coe hsub_eq).symm

/-- For a finite-dimensional division F-algebra Δ and a maximal subfield K ≤ Δ,
dim_F(Δ) = dim_F(Z(Δ)) * (dim_K(Δ))^2. -/
private lemma finrank_divisionRing_of_isMaximalSubfield
    (F Δ : Type) [Field F] [DivisionRing Δ] [Algebra F Δ] [Module.Finite F Δ]
    (K : Subalgebra F Δ) (hK : IsMaximalSubfield K) :
    Module.finrank F Δ = Module.finrank F (Subalgebra.center F Δ) * Module.finrank K Δ ^ 2 := by
  classical
  -- Step 1: centralizer of K in Δ is K
  have hcentK : Subalgebra.centralizer F (K : Set Δ) = K := by
    apply le_antisymm
    · intro x hx
      let S := Algebra.adjoin F (insert x (K : Set Δ))
      have hKS : K ≤ S := fun y hy => Algebra.subset_adjoin (Set.mem_insert_of_mem x hy)
      have hcomm : ∀ a b : S, a * b = b * a := by
        have hScomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
          intro a ha
          induction ha using Algebra.adjoin_induction with
          | mem a ha =>
            intro b hb
            induction hb using Algebra.adjoin_induction with
            | mem b hb =>
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · rfl
              · exact (hx b hb).symm
              · exact hx a ha
              · exact congrArg Subtype.val (hK.1 ⟨a, ha⟩ ⟨b, hb⟩)
            | algebraMap r => exact (Algebra.commutes r a).symm
            | add b₁ b₂ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
            | mul b₁ b₂ _ _ h₁ h₂ => rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
          | algebraMap r => intro b _; exact Algebra.commutes r b
          | add a₁ a₂ _ _ h₁ h₂ => intro b hb; rw [add_mul, mul_add, h₁ b hb, h₂ b hb]
          | mul a₁ a₂ _ _ h₁ h₂ => intro b hb; rw [mul_assoc, h₂ b hb, ← mul_assoc, h₁ b hb, mul_assoc]
        intro a b
        exact Subtype.ext (hScomm a a.2 b b.2)
      have hSK : S = K := hK.2 S hcomm hKS
      rw [← hSK]
      exact Algebra.subset_adjoin (Set.mem_insert x _)
    · intro x hx y hy
      exact congrArg Subtype.val (hK.1 ⟨y, hy⟩ ⟨x, hx⟩)
  -- Step 2: Z := center F Δ is a field and Z ≤ K
  let Z := Subalgebra.center F Δ
  have hZK : Z ≤ K := by
    rw [← hcentK]
    intro z hz y _
    exact Subalgebra.mem_center_iff.mp hz y
  let _ : Field Z := by
    have hinv : ∀ z : Z, z ≠ 0 → ∃ w : Z, z * w = 1 := by
      intro z hz
      have hz0 : (z : Δ) ≠ 0 := fun h => hz (Subtype.ext h)
      refine ⟨⟨(z : Δ)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩
      rw [Subalgebra.mem_center_iff]
      intro a
      have hcomm : a * (z : Δ) = (z : Δ) * a := Subalgebra.mem_center_iff.mp z.2 a
      calc a * (z : Δ)⁻¹ = (z : Δ)⁻¹ * ((z : Δ) * a) * (z : Δ)⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
        _ = (z : Δ)⁻¹ * (a * (z : Δ)) * (z : Δ)⁻¹ := by rw [← hcomm]
        _ = (z : Δ)⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
    exact IsField.toField
      ⟨⟨1, 0, one_ne_zero⟩,
        fun a b => Subtype.ext (Subalgebra.mem_center_iff.mp a.2 b).symm,
        fun {z} hz => hinv z hz⟩
  -- Step 3: K is a field
  let _ : Field K := by
    have hinv : ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1 := by
      intro x hx
      have hx0 : (x : Δ) ≠ 0 := fun h => hx (Subtype.ext h)
      have hxinv : (x : Δ)⁻¹ ∈ K := by
        let y : Δ := x.1
        change y⁻¹ ∈ K
        rw [← hcentK, Subalgebra.mem_centralizer_iff]
        intro a ha
        have hcomm : a * y = y * a := congrArg Subtype.val (hK.1 ⟨a, ha⟩ x)
        calc a * y⁻¹ = y⁻¹ * (y * a) * y⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
          _ = y⁻¹ * (a * y) * y⁻¹ := by rw [← hcomm]
          _ = y⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      exact ⟨⟨(x : Δ)⁻¹, hxinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
    exact IsField.toField ⟨⟨1, 0, one_ne_zero⟩, hK.1, fun {x} hx => hinv x hx⟩
  -- Step 4: Δ is a finite-dimensional central simple Z-algebra
  let _ : Algebra Z Δ :=
    { algebraMap := Z.val.toRingHom
      commutes' := fun z a => (Subalgebra.mem_center_iff.mp z.2 a).symm
      smul_def' := fun _ _ => rfl }
  have : IsScalarTower F Z Δ := ⟨fun c z a => by
    change (c • z : Z).1 * a = c • (z.1 * a)
    exact smul_mul_assoc c z.1 a⟩
  have : Module.Finite Z Δ := Module.Finite.of_restrictScalars_finite F Z Δ
  have : Algebra.IsCentral Z Δ := ⟨fun x hx => by
    have hxZ : x ∈ Z := Subalgebra.mem_center_iff.mpr fun a => Subalgebra.mem_center_iff.mp hx a
    exact ⟨⟨x, hxZ⟩, rfl⟩⟩
  -- Step 5: View K as a Z-subalgebra KZ of Δ
  let KZ : Subalgebra Z Δ :=
    { carrier := K
      mul_mem' := K.mul_mem'
      add_mem' := K.add_mem'
      algebraMap_mem' := fun z => hZK z.2 }
  let _ : Field KZ := inferInstanceAs (Field K)
  have : IsSimpleRing KZ := DivisionRing.isSimpleRing KZ
  have hcentKZ : Subalgebra.centralizer Z (KZ : Set Δ) = KZ := by
    ext x
    change x ∈ Subalgebra.centralizer F (K : Set Δ) ↔ x ∈ K
    rw [hcentK]
  have ⟨_, hdimKZ⟩ := double_centralizer_main Z Δ KZ
  rw [hcentKZ] at hdimKZ
  -- Step 6: Tower law over Z ≤ K ≤ Δ and F ≤ Z ≤ Δ
  let _ : SMul Z K := ⟨fun z x => ⟨z.1 * x.1, K.mul_mem (hZK z.2) x.2⟩⟩
  let _ : Module Z K :=
    { one_smul := fun x => Subtype.ext (one_mul x.1)
      mul_smul := fun z₁ z₂ x => Subtype.ext (mul_assoc z₁.1 z₂.1 x.1)
      smul_zero := fun z => Subtype.ext (mul_zero z.1)
      smul_add := fun z x y => Subtype.ext (mul_add z.1 x.1 y.1)
      add_smul := fun z₁ z₂ x => Subtype.ext (add_mul z₁.1 z₂.1 x.1)
      zero_smul := fun x => Subtype.ext (zero_mul x.1) }
  have : IsScalarTower Z K Δ := ⟨fun z x d => mul_assoc z.1 x.1 d⟩
  have : Module.Finite Z K := by
    change Module.Finite Z KZ
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian KZ.toSubmodule)
  have hfin_eq_K : Module.finrank Z KZ = Module.finrank Z K := by
    let eZK : KZ ≃ₗ[Z] K :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eZK.finrank_eq
  have htower_ZK : Module.finrank Z K * Module.finrank K Δ = Module.finrank Z Δ :=
    Module.finrank_mul_finrank Z K Δ
  have hZ_K_pos : 0 < Module.finrank Z K := Module.finrank_pos
  have hK_eq : Module.finrank K Δ = Module.finrank Z K := by
    apply Nat.eq_of_mul_eq_mul_left hZ_K_pos
    rw [htower_ZK, ← hfin_eq_K, hdimKZ]
  have hZ_sq : Module.finrank Z Δ = Module.finrank K Δ ^ 2 := by
    rw [← htower_ZK, hK_eq, sq]
  have : Module.Finite F Z := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Z.toSubmodule)
  have htower_FZ : Module.finrank F Z * Module.finrank Z Δ = Module.finrank F Δ :=
    Module.finrank_mul_finrank F Z Δ
  rw [← htower_FZ, hZ_sq]

/-- Center of a matrix algebra M_d(Δ) has the same F-dimension as the center of Δ (when d ≠ 0). -/
private lemma finrank_center_of_algEquiv_matrix
    {F S Δ : Type} [Field F] [Ring S] [Algebra F S] [Ring Δ] [Algebra F Δ]
    {d : ℕ} [NeZero d] (e : S ≃ₐ[F] Matrix (Fin d) (Fin d) Δ) :
    Module.finrank F (Subalgebra.center F S) = Module.finrank F (Subalgebra.center F Δ) := by
  let eCenter : Subalgebra.center F S ≃ₐ[F] Subalgebra.center F (Matrix (Fin d) (Fin d) Δ) :=
    { toFun := fun x => ⟨e x, by
        rw [Subalgebra.mem_center_iff]
        intro y
        obtain ⟨s, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp x.2 s]⟩
      invFun := fun y => ⟨e.symm y, by
        rw [Subalgebra.mem_center_iff]
        intro s
        have h := Subalgebra.mem_center_iff.mp y.2 (e s)
        simpa using congrArg e.symm h⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      commutes' := fun r => Subtype.ext (e.commutes r) }
  let scalarHom : Subalgebra.center F Δ →ₐ[F] Subalgebra.center F (Matrix (Fin d) (Fin d) Δ) :=
    { toFun := fun x => ⟨Matrix.scalar (Fin d) x.1, by
        rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
        exact ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one (Matrix.scalar (Fin d)))
      map_mul' := fun _ _ => Subtype.ext (map_mul (Matrix.scalar (Fin d)) _ _)
      map_zero' := Subtype.ext (map_zero (Matrix.scalar (Fin d)))
      map_add' := fun _ _ => Subtype.ext (map_add (Matrix.scalar (Fin d)) _ _)
      commutes' := fun r => Subtype.ext ((Matrix.scalarAlgHom (Fin d) F).commutes r) }
  have hbij : Function.Bijective scalarHom := by
    constructor
    · intro x y h
      have h' : Matrix.scalar (Fin d) x.1 = Matrix.scalar (Fin d) y.1 := congrArg Subtype.val h
      have h0 := congrFun (congrFun h' (0 : Fin d)) (0 : Fin d)
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h0
      exact Subtype.ext h0
    · intro y
      have hy : (y : Matrix (Fin d) (Fin d) Δ) ∈
          (Subalgebra.center F Δ).map (Matrix.scalarAlgHom (Fin d) F) := by
        rw [← Matrix.subalgebraCenter_eq_scalarAlgHom_map]
        exact y.2
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let eScalar : Subalgebra.center F Δ ≃ₐ[F] Subalgebra.center F (Matrix (Fin d) (Fin d) Δ) :=
    AlgEquiv.ofBijective scalarHom hbij
  exact (eCenter.trans eScalar.symm).toLinearEquiv.finrank_eq

private lemma finite_of_algEquiv_matrix
    {F S Δ : Type} [Field F] [Ring S] [Algebra F S] [Module.Finite F S]
    [Ring Δ] [Algebra F Δ] {d : ℕ} [NeZero d]
    (e : S ≃ₐ[F] Matrix (Fin d) (Fin d) Δ) : Module.Finite F Δ := by
  have : Module.Finite F (Matrix (Fin d) (Fin d) Δ) := Module.Finite.equiv e.toLinearEquiv
  exact Module.Finite.of_surjective (Matrix.entryLinearMap F Δ (0 : Fin d) (0 : Fin d))
    fun x => ⟨Matrix.of fun _ _ => x, rfl⟩

end MO50243Proof

theorem OMA.solution : type_of% @OMA.S_mo_50243.main := by
  intro F A ΔA ΔB ΔC _ _ _ _ _ _ B _ n m k _ _ _ _ _ _ eA eB eC KA KB KC hKA hKB hKC
  classical
  let C := Subalgebra.centralizer F (B : Set A)
  have ⟨hCsimple, hdimBC⟩ := MO50243Proof.double_centralizer_main F A B
  have : IsSimpleRing C := hCsimple
  have hcentC : Subalgebra.centralizer F (C : Set A) = B :=
    MO50243Proof.double_centralizer_eq F A B
  -- Nonzero matrix sizes follow from nontriviality of A, B, C
  have hn0 : NeZero n := ⟨fun h => by
    subst h
    have hsub : Subsingleton A := eA.toEquiv.subsingleton
    exact not_subsingleton A hsub⟩
  have hm0 : NeZero m := ⟨fun h => by
    subst h
    have hsub : Subsingleton B := eB.toEquiv.subsingleton
    exact not_subsingleton B hsub⟩
  have hk0 : NeZero k := ⟨fun h => by
    subst h
    have hsub : Subsingleton C := eC.toEquiv.subsingleton
    exact not_subsingleton C hsub⟩
  -- Finite-dimensionality of ΔA, ΔB, ΔC over F
  have : Module.Finite F B := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian B.toSubmodule)
  have : Module.Finite F C := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian C.toSubmodule)
  have : Module.Finite F ΔA := MO50243Proof.finite_of_algEquiv_matrix eA
  have : Module.Finite F ΔB := MO50243Proof.finite_of_algEquiv_matrix eB
  have : Module.Finite F ΔC := MO50243Proof.finite_of_algEquiv_matrix eC
  -- Dimensions of A, B, C via Wedderburn-Artin isomorphisms
  have hfinA : Module.finrank F A = n ^ 2 * Module.finrank F ΔA := by
    rw [eA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinB : Module.finrank F B = m ^ 2 * Module.finrank F ΔB := by
    rw [eB.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hfinC : Module.finrank F C = k ^ 2 * Module.finrank F ΔC := by
    rw [eC.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hpart1 :
      m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
        n ^ 2 * Module.finrank F ΔA := by
    rw [← hfinB, ← hfinC, ← hfinA]
    exact hdimBC
  refine ⟨hpart1, ?_⟩
  -- Centers: Z(ΔA) ≃ F, Z(ΔB) ≃ B ⊓ C, Z(ΔC) ≃ B ⊓ C
  have hZΔA : Module.finrank F (Subalgebra.center F ΔA) = 1 := by
    rw [← MO50243Proof.finrank_center_of_algEquiv_matrix eA,
      Algebra.IsCentral.center_eq_bot]
    exact (Algebra.botEquiv F A).toLinearEquiv.finrank_eq.trans (Module.finrank_self F)
  have hZB_inf : Module.finrank F (Subalgebra.center F B) = Module.finrank F ↥(B ⊓ C) := by
    let eZB : Subalgebra.center F B ≃ₗ[F] ↥(B ⊓ C) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun b hb =>
          congrArg Subtype.val (Subalgebra.mem_center_iff.mp x.2 ⟨b, hb⟩)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subalgebra.mem_center_iff.mpr fun b =>
          Subtype.ext (x.2.2 b.1 b.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eZB.finrank_eq
  have hZC_inf : Module.finrank F (Subalgebra.center F C) = Module.finrank F ↥(B ⊓ C) := by
    let eZC : Subalgebra.center F C ≃ₗ[F] ↥(B ⊓ C) :=
      { toFun := fun x => ⟨x.1.1, by
            rw [← hcentC]
            intro c hc
            exact congrArg Subtype.val (Subalgebra.mem_center_iff.mp x.2 ⟨c, hc⟩),
          x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subalgebra.mem_center_iff.mpr fun c =>
          Subtype.ext (c.2 x.1 x.2.1).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eZC.finrank_eq
  have hZΔB : Module.finrank F (Subalgebra.center F ΔB) = Module.finrank F ↥(B ⊓ C) := by
    rw [← MO50243Proof.finrank_center_of_algEquiv_matrix eB, hZB_inf]
  have hZΔC : Module.finrank F (Subalgebra.center F ΔC) = Module.finrank F ↥(B ⊓ C) := by
    rw [← MO50243Proof.finrank_center_of_algEquiv_matrix eC, hZC_inf]
  -- Apply Schur-index formula to ΔA, ΔB, ΔC
  have hΔA := MO50243Proof.finrank_divisionRing_of_isMaximalSubfield F ΔA KA hKA
  have hΔB := MO50243Proof.finrank_divisionRing_of_isMaximalSubfield F ΔB KB hKB
  have hΔC := MO50243Proof.finrank_divisionRing_of_isMaximalSubfield F ΔC KC hKC
  rw [hZΔA, one_mul] at hΔA
  rw [hZΔB] at hΔB
  rw [hZΔC] at hΔC
  have hsq :
      (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC * Module.finrank F ↥(B ⊓ C)) ^ 2 =
        (n * Module.finrank KA ΔA) ^ 2 := by
    calc (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC * Module.finrank F ↥(B ⊓ C)) ^ 2
        = m ^ 2 * (Module.finrank F ↥(B ⊓ C) * Module.finrank KB ΔB ^ 2) *
            (k ^ 2 * (Module.finrank F ↥(B ⊓ C) * Module.finrank KC ΔC ^ 2)) := by ring
      _ = m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) := by
            rw [← hΔB, ← hΔC]
      _ = n ^ 2 * Module.finrank F ΔA := hpart1
      _ = n ^ 2 * Module.finrank KA ΔA ^ 2 := by rw [hΔA]
      _ = (n * Module.finrank KA ΔA) ^ 2 := by ring
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
