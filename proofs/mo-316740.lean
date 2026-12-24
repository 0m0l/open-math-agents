import OMAStatements.S_mo_316740

open OMA.S_mo_316740 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace OMA.P_mo_316740

/-! Section 1: Base rings ZMod 4, ZMod 2, and small extension φ -/

abbrev R4 : Type := ZMod 4
abbrev S2 : Type := ZMod 2

instance instIsLocalRingR4 : IsLocalRing R4 := by
  haveI : Nontrivial R4 := ⟨⟨0, 1, by decide⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have h : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ (∃ b, (1 - a) * b = 1) := by decide
  rcases h a with hb | hb
  · exact Or.inl (isUnit_iff_exists_inv.mpr hb)
  · exact Or.inr (isUnit_iff_exists_inv.mpr hb)

instance instIsLocalRingS2 : IsLocalRing S2 := inferInstance

def φ42 : R4 →+* S2 := ZMod.castHom (by decide : 2 ∣ 4) S2

lemma φ42_eq_zero_cases : ∀ a : ZMod 4, φ42 a = 0 → a = 0 ∨ a = 2 := by decide

lemma φ42_ne_zero_unit : ∀ a : ZMod 4, φ42 a ≠ 0 → ∃ b, a * b = 1 := by decide

lemma φ42_surj : ∀ y : ZMod 2, ∃ x : ZMod 4, φ42 x = y := by decide

lemma R4_nonunit_cases : ∀ b : ZMod 4, (¬ ∃ c, b * c = 1) → b = 0 ∨ b = 2 := by decide

lemma R4_ker_mul : ∀ a b : ZMod 4, φ42 a = 0 → (b = 0 ∨ b = 2) → a * b = 0 := by decide

instance instIsLocalHomφ42 : IsLocalHom φ42 where
  map_nonunit a ha := isUnit_iff_exists_inv.mpr (φ42_ne_zero_unit a ha.ne_zero)

lemma isSmallExtension_φ42 : IsSmallExtension φ42 := by
  refine ⟨fun y => φ42_surj y, ?_⟩
  rw [eq_bot_iff]
  refine Ideal.mul_le.mpr fun a ha b hb => ?_
  have ha2 : φ42 a = 0 := RingHom.mem_ker.mp ha
  have hb2 : ¬ IsUnit b := mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal b).mp hb)
  have h0 : a * b = 0 :=
    R4_ker_mul a b ha2 (R4_nonunit_cases b (fun h => hb2 (isUnit_iff_exists_inv.mpr h)))
  rw [h0]
  exact Ideal.zero_mem _

/-! Section 2: Smooth affine group scheme G over ZMod 2 -/

abbrev GCoord : Type := MvPolynomial (Fin 3) S2

noncomputable def comulAlg : GCoord →ₐ[S2] GCoord ⊗[S2] GCoord :=
  MvPolynomial.aeval fun i =>
    match i with
    | 0 => (MvPolynomial.X 0 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 0 : GCoord)
    | 1 => (MvPolynomial.X 1 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 1 : GCoord) +
             ((MvPolynomial.X 2 : GCoord) ^ 2) ⊗ₜ[S2] (MvPolynomial.X 0 : GCoord)
    | 2 => (MvPolynomial.X 2 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 2 : GCoord)

noncomputable def counitAlg : GCoord →ₐ[S2] S2 :=
  MvPolynomial.aeval fun _ => (0 : S2)

noncomputable def antipodeAlg : GCoord →ₐ[S2] GCoord :=
  MvPolynomial.aeval fun i =>
    match i with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1 + (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 0
    | 2 => MvPolynomial.X 2

lemma comulAlg_X0 : comulAlg (MvPolynomial.X 0) =
    (MvPolynomial.X 0 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 0 : GCoord) := by
  rw [comulAlg, MvPolynomial.aeval_X]

lemma comulAlg_X1 : comulAlg (MvPolynomial.X 1) =
    (MvPolynomial.X 1 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 1 : GCoord) +
      ((MvPolynomial.X 2 : GCoord) ^ 2) ⊗ₜ[S2] (MvPolynomial.X 0 : GCoord) := by
  rw [comulAlg, MvPolynomial.aeval_X]

lemma comulAlg_X2 : comulAlg (MvPolynomial.X 2) =
    (MvPolynomial.X 2 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 2 : GCoord) := by
  rw [comulAlg, MvPolynomial.aeval_X]

lemma counitAlg_X (i : Fin 3) : counitAlg (MvPolynomial.X i) = 0 := by
  rw [counitAlg, MvPolynomial.aeval_X]

lemma antipodeAlg_X0 : antipodeAlg (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [antipodeAlg, MvPolynomial.aeval_X]

lemma antipodeAlg_X1 : antipodeAlg (MvPolynomial.X 1) =
    MvPolynomial.X 1 + (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 0 := by
  rw [antipodeAlg, MvPolynomial.aeval_X]

lemma antipodeAlg_X2 : antipodeAlg (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  rw [antipodeAlg, MvPolynomial.aeval_X]

lemma two_eq_zero_S2 : (2 : S2) = 0 := by decide

lemma S2_eq_one_of_ne_zero {x : S2} (hx : x ≠ 0) : x = 1 := by
  have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h x hx

lemma R4_eq_zero_or_two_of_φ42_eq_zero {x : R4} (hx : φ42 x = 0) : x = 0 ∨ x = 2 :=
  φ42_eq_zero_cases x hx

lemma S2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

def ringHomFromS2 {T : Type*} [CommRing T] (h2 : (2 : T) = 0) : S2 →+* T where
  toFun x := if x = 0 then 0 else 1
  map_one' := if_neg (by decide)
  map_zero' := if_pos rfl
  map_mul' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases S2_cases x with rfl | rfl <;> rcases S2_cases y with rfl | rfl <;> simp [h10]
  map_add' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases S2_cases x with rfl | rfl <;> rcases S2_cases y with rfl | rfl <;>
      simp [h10, h11, one_add_one_eq_two, h2]

lemma ringHomFromS2_zero {T : Type*} [CommRing T] (h2 : (2 : T) = 0) :
    ringHomFromS2 h2 0 = 0 := map_zero _

lemma ringHomFromS2_one {T : Type*} [CommRing T] (h2 : (2 : T) = 0) :
    ringHomFromS2 h2 1 = 1 := map_one _

lemma sq_add_S2 {A : Type*} [CommRing A] [Algebra S2 A] (a b : A) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : A) = 0 := by
    have := map_ofNat (algebraMap S2 A) 2
    rw [two_eq_zero_S2, map_zero] at this
    exact this.symm
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

lemma add_self_S2 {A : Type*} [CommRing A] [Algebra S2 A] (a : A) : a + a = 0 := by
  have h2 : (2 : A) = 0 := by
    have := map_ofNat (algebraMap S2 A) 2
    rw [two_eq_zero_S2, map_zero] at this
    exact this.symm
  calc a + a = 2 * a := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma assoc_one_tmul (z : GCoord) :
    (Algebra.TensorProduct.assoc S2 S2 S2 GCoord GCoord GCoord)
      ((1 : GCoord ⊗[S2] GCoord) ⊗ₜ[S2] z) = (1 : GCoord) ⊗ₜ[S2] ((1 : GCoord) ⊗ₜ[S2] z) := by
  rw [Algebra.TensorProduct.one_def]
  rfl

lemma comul_X2_sq :
    ((MvPolynomial.X 2 : GCoord) ⊗ₜ[S2] (1 : GCoord) + (1 : GCoord) ⊗ₜ[S2] (MvPolynomial.X 2 : GCoord)) ^ 2 =
      ((MvPolynomial.X 2 : GCoord) ^ 2) ⊗ₜ[S2] (1 : GCoord) +
        (1 : GCoord) ⊗ₜ[S2] ((MvPolynomial.X 2 : GCoord) ^ 2) := by
  rw [sq_add_S2, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

noncomputable instance instBialgebraGCoord : Bialgebra S2 GCoord :=
  Bialgebra.ofAlgHom comulAlg counitAlg
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comulAlg_X0, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
          assoc_one_tmul]
        rw [Algebra.TensorProduct.one_def]
      · simp [comulAlg_X0, comulAlg_X1, comulAlg_X2, comul_X2_sq, TensorProduct.tmul_add,
          TensorProduct.add_tmul, assoc_one_tmul]
        rw [Algebra.TensorProduct.one_def]
        abel
      · simp [comulAlg_X2, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
          assoc_one_tmul]
        rw [Algebra.TensorProduct.one_def])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [comulAlg_X0, comulAlg_X1, comulAlg_X2, counitAlg_X])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [comulAlg_X0, comulAlg_X1, comulAlg_X2, counitAlg_X])

lemma comulAlgHom_eq : Bialgebra.comulAlgHom S2 GCoord = comulAlg :=
  AlgHom.ext fun a => by with_unfolding_all rfl

lemma counitAlgHom_eq : Bialgebra.counitAlgHom S2 GCoord = counitAlg :=
  AlgHom.ext fun a => by with_unfolding_all rfl

noncomputable instance instHopfAlgebraGCoord : HopfAlgebra S2 GCoord :=
  HopfAlgebra.ofAlgHom antipodeAlg
    (by
      rw [comulAlgHom_eq, counitAlgHom_eq]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comulAlg_X0, counitAlg_X]
        erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        simp [antipodeAlg_X0, add_self_S2]
      · simp [comulAlg_X1, counitAlg_X]
        erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
          Algebra.TensorProduct.lift_tmul]
        simp [antipodeAlg_X0, antipodeAlg_X1, antipodeAlg_X2]
        have h := add_self_S2 (A := GCoord)
          (MvPolynomial.X 1 + (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 0)
        linear_combination h
      · simp [comulAlg_X2, counitAlg_X]
        erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        simp [antipodeAlg_X2, add_self_S2])
    (by
      rw [comulAlgHom_eq, counitAlgHom_eq]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [comulAlg_X0, counitAlg_X, antipodeAlg_X0,
          add_self_S2]
      · simp [comulAlg_X1, counitAlg_X, antipodeAlg_X0,
          antipodeAlg_X1, antipodeAlg_X2]
        have h := add_self_S2 (A := GCoord)
          (MvPolynomial.X 1 + (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 0)
        linear_combination h
      · simp [comulAlg_X2, counitAlg_X, antipodeAlg_X2,
          add_self_S2])

noncomputable abbrev GScheme : Scheme := Spec (.of GCoord)

noncomputable abbrev wG : GScheme ⟶ Spec (.of S2) :=
  Spec.map (CommRingCat.ofHom (algebraMap S2 GCoord))

lemma smooth_wG : Smooth wG := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap S2 GCoord).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

noncomputable abbrev hG : GrpObj (Over.mk wG) :=
  AlgebraicGeometry.instGrpObjSpecAsOverSpec (R := CommRingCat.of S2) (A := CommRingCat.of GCoord)


/-! Section 3: Pure polynomial obstruction lemma -/

abbrev Poly6 : Type := MvPolynomial (Fin 6) R4

noncomputable def J3 : Ideal Poly6 :=
  Ideal.span (Set.range (MvPolynomial.X (R := R4) (σ := Fin 6)))

abbrev A3 : Type := Poly6 ⧸ (J3 ^ 4)

abbrev Poly6S2 : Type := MvPolynomial (Fin 6) S2

lemma two_eq_zero_of_S2 (K : Type) [CommRing K] [Algebra S2 K] : (2 : K) = 0 := by
  have := map_ofNat (algebraMap S2 K) 2
  rw [two_eq_zero_S2, map_zero] at this
  exact this.symm

lemma taylor_aeval {K : Type} [CommRing K] [Algebra S2 K] (v0 w : Fin 6 → K) (p : Poly6S2) :
    ∃ k0 k1 : K, ∀ σ : K, σ * σ = 0 →
      MvPolynomial.aeval (fun i => v0 i + σ * w i) p = k0 + σ * k1 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap S2 K a, 0, fun σ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨k0, k1, hk⟩ := hp
    obtain ⟨l0, l1, hl⟩ := hq
    exact ⟨k0 + l0, k1 + l1, fun σ hσ => by rw [map_add, hk σ hσ, hl σ hσ]; ring⟩
  | mul_X p i hp =>
    obtain ⟨k0, k1, hk⟩ := hp
    exact ⟨k0 * v0 i, k1 * v0 i + k0 * w i, fun σ hσ => by
      rw [map_mul, MvPolynomial.aeval_X, hk σ hσ]
      linear_combination (k1 * w i) * hσ⟩

noncomputable def FK {K : Type} [CommRing K] [Algebra S2 K] (B : Poly6S2) (σ τ : K) : K :=
  MvPolynomial.aeval (![σ, 0, σ, τ, 0, τ] : Fin 6 → K) B

lemma FK_taylor_left {K : Type} [CommRing K] [Algebra S2 K] (B : Poly6S2) (σ1 σ2 τ : K)
    (h1 : σ1 * σ1 = 0) (h2 : σ2 * σ2 = 0) :
    FK B (σ1 + σ2) τ + FK B σ1 τ + FK B σ2 τ + FK B 0 τ = 0 := by
  obtain ⟨k0, k1, hk⟩ := taylor_aeval (K := K) ![0, 0, 0, τ, 0, τ] ![1, 0, 1, 0, 0, 0] B
  have hfun : ∀ σ : K, (fun i => (![0, 0, 0, τ, 0, τ] : Fin 6 → K) i +
      σ * (![1, 0, 1, 0, 0, 0] : Fin 6 → K) i) = ![σ, 0, σ, τ, 0, τ] := by
    intro σ
    funext i
    fin_cases i <;> simp
  have hF : ∀ σ : K, σ * σ = 0 → FK B σ τ = k0 + σ * k1 := by
    intro σ hσ
    rw [FK, ← hfun σ]
    exact hk σ hσ
  have h2K := two_eq_zero_of_S2 K
  have h12 : (σ1 + σ2) * (σ1 + σ2) = 0 := by
    linear_combination h1 + h2 + (σ1 * σ2) * h2K
  rw [hF _ h12, hF _ h1, hF _ h2, hF 0 (by simp)]
  linear_combination (2 * k0 + (σ1 + σ2) * k1) * h2K

lemma FK_taylor_right {K : Type} [CommRing K] [Algebra S2 K] (B : Poly6S2) (σ τ1 τ2 : K)
    (h1 : τ1 * τ1 = 0) (h2 : τ2 * τ2 = 0) :
    FK B σ (τ1 + τ2) + FK B σ τ1 + FK B σ τ2 + FK B σ 0 = 0 := by
  obtain ⟨k0, k1, hk⟩ := taylor_aeval (K := K) ![σ, 0, σ, 0, 0, 0] ![0, 0, 0, 1, 0, 1] B
  have hfun : ∀ τ : K, (fun i => (![σ, 0, σ, 0, 0, 0] : Fin 6 → K) i +
      τ * (![0, 0, 0, 1, 0, 1] : Fin 6 → K) i) = ![σ, 0, σ, τ, 0, τ] := by
    intro τ
    funext i
    fin_cases i <;> simp
  have hF : ∀ τ : K, τ * τ = 0 → FK B σ τ = k0 + τ * k1 := by
    intro τ hτ
    rw [FK, ← hfun τ]
    exact hk τ hτ
  have h2K := two_eq_zero_of_S2 K
  have h12 : (τ1 + τ2) * (τ1 + τ2) = 0 := by
    linear_combination h1 + h2 + (τ1 * τ2) * h2K
  rw [hF _ h12, hF _ h1, hF _ h2, hF 0 (by simp)]
  linear_combination (2 * k0 + (τ1 + τ2) * k1) * h2K

lemma aeval_comp6 {K : Type} [CommRing K] [Algebra S2 K] (g : Fin 6 → K)
    (v : Fin 6 → Poly6S2) (p : Poly6S2) :
    MvPolynomial.aeval g (MvPolynomial.aeval v p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval g (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

noncomputable def Ebar (A B : Poly6S2) : Poly6S2 :=
  MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4
    - MvPolynomial.X 1 ^ 2 * A
    + MvPolynomial.aeval (![MvPolynomial.X 0, 0, MvPolynomial.X 1, MvPolynomial.X 2, 0,
        MvPolynomial.X 3] : Fin 6 → Poly6S2) B
    + MvPolynomial.aeval (![MvPolynomial.X 0 + MvPolynomial.X 2,
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 3,
        MvPolynomial.X 4, 0, MvPolynomial.X 5] : Fin 6 → Poly6S2) B
    - MvPolynomial.aeval (![MvPolynomial.X 2, 0, MvPolynomial.X 3, MvPolynomial.X 4, 0,
        MvPolynomial.X 5] : Fin 6 → Poly6S2) B
    - MvPolynomial.aeval (![MvPolynomial.X 0, 0, MvPolynomial.X 1,
        MvPolynomial.X 2 + MvPolynomial.X 4, MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4,
        MvPolynomial.X 3 + MvPolynomial.X 5] : Fin 6 → Poly6S2) B

lemma rho_Ebar {K : Type} [CommRing K] [Algebra S2 K] (A B : Poly6S2) (t1 t2 t3 : K)
    (h1 : t1 * t1 = 0) (h2 : t2 * t2 = 0) :
    MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K) (Ebar A B) =
      t1 * t2 * t3 + FK B t1 t2 + FK B (t1 + t2) t3 - FK B t2 t3 - FK B t1 (t2 + t3) := by
  have e1 : (fun i => MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K)
      ((![MvPolynomial.X 0, 0, MvPolynomial.X 1, MvPolynomial.X 2, 0,
        MvPolynomial.X 3] : Fin 6 → Poly6S2) i)) = ![t1, 0, t1, t2, 0, t2] := by
    funext i
    fin_cases i <;> simp
  have e2 : (fun i => MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K)
      ((![MvPolynomial.X 0 + MvPolynomial.X 2,
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 3,
        MvPolynomial.X 4, 0, MvPolynomial.X 5] : Fin 6 → Poly6S2) i)) =
      ![t1 + t2, 0, t1 + t2, t3, 0, t3] := by
    funext i
    fin_cases i <;> simp [pow_two, h1]
  have e3 : (fun i => MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K)
      ((![MvPolynomial.X 2, 0, MvPolynomial.X 3, MvPolynomial.X 4, 0,
        MvPolynomial.X 5] : Fin 6 → Poly6S2) i)) = ![t2, 0, t2, t3, 0, t3] := by
    funext i
    fin_cases i <;> simp
  have e4 : (fun i => MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K)
      ((![MvPolynomial.X 0, 0, MvPolynomial.X 1,
        MvPolynomial.X 2 + MvPolynomial.X 4, MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4,
        MvPolynomial.X 3 + MvPolynomial.X 5] : Fin 6 → Poly6S2) i)) =
      ![t1, 0, t1, t2 + t3, 0, t2 + t3] := by
    funext i
    fin_cases i <;> simp [pow_two, h2]
  simp only [Ebar, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, aeval_comp6,
    e1, e2, e3, e4, FK]
  simp [pow_two, h1]

lemma sq_zero_pow_mul {K : Type} [CommRing K] (t : K) (h : t * t = 0) (a b : ℕ)
    (hab : 2 ≤ a + b) : t ^ a * t ^ b = 0 := by
  rw [← pow_add]
  exact pow_eq_zero_of_le hab (by rw [pow_two]; exact h)

lemma aeval_J4 {K : Type} [CommRing K] [Algebra S2 K] (t1 t2 t3 : K)
    (h1 : t1 * t1 = 0) (h2 : t2 * t2 = 0) (h3 : t3 * t3 = 0)
    (p : Poly6S2) (hp : p ∈ MvPolynomial.idealOfVars (Fin 6) S2 ^ 4) :
    MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K) p = 0 := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff] at hp
  rw [congrArg (MvPolynomial.aeval (![t1, t1, t2, t2, t3, t3] : Fin 6 → K)) p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdeg := hp d hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_six] at hdeg
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_six]
  have z1 := sq_zero_pow_mul t1 h1 (d 0) (d 1)
  have z2 := sq_zero_pow_mul t2 h2 (d 2) (d 3)
  have z3 := sq_zero_pow_mul t3 h3 (d 4) (d 5)
  have hcase : 2 ≤ d 0 + d 1 ∨ 2 ≤ d 2 + d 3 ∨ 2 ≤ d 4 + d 5 := by omega
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rcases hcase with h | h | h
  · linear_combination (algebraMap S2 K (MvPolynomial.coeff d p) * t2 ^ d 2 * t2 ^ d 3 *
      t3 ^ d 4 * t3 ^ d 5) * z1 h
  · linear_combination (algebraMap S2 K (MvPolynomial.coeff d p) * t1 ^ d 0 * t1 ^ d 1 *
      t3 ^ d 4 * t3 ^ d 5) * z2 h
  · linear_combination (algebraMap S2 K (MvPolynomial.coeff d p) * t1 ^ d 0 * t1 ^ d 1 *
      t2 ^ d 2 * t2 ^ d 3) * z3 h

abbrev K1 : Type := DualNumber S2
abbrev K2 : Type := DualNumber K1
abbrev K3 : Type := DualNumber K2

instance instCentralK2 : IsCentralScalar K2 K2 := ⟨fun a b => mul_comm b a⟩

noncomputable def sA : K3 := TrivSqZeroExt.inl (TrivSqZeroExt.inl DualNumber.eps)
noncomputable def sB : K3 := TrivSqZeroExt.inl DualNumber.eps
noncomputable def sC : K3 := DualNumber.eps

lemma sA_sq : sA * sA = 0 := by
  rw [sA, ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps,
    TrivSqZeroExt.inl_zero, TrivSqZeroExt.inl_zero]
lemma sB_sq : sB * sB = 0 := by
  rw [sB, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
lemma sC_sq : sC * sC = 0 := DualNumber.eps_mul_eps

lemma sABC_ne : sA * sB * sC ≠ 0 := by
  intro h
  have h1 := congrArg (fun k : K3 => k.snd.snd.snd) h
  simp [sA, sB, sC, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul] at h1

lemma obstruction_generic {K : Type} [CommRing K] [Algebra S2 K] (a b c : K)
    (hA : a * a = 0) (hB : b * b = 0) (hC : c * c = 0) (A B : Poly6S2)
    (hmem : Ebar A B ∈ MvPolynomial.idealOfVars (Fin 6) S2 ^ 4) : a * b * c = 0 := by
  have h2K := two_eq_zero_of_S2 K
  have z : (0 : K) * 0 = 0 := mul_zero 0
  have e000 := aeval_J4 (0 : K) 0 0 z z z _ hmem
  have e100 := aeval_J4 a 0 0 hA z z _ hmem
  have e010 := aeval_J4 0 b 0 z hB z _ hmem
  have e110 := aeval_J4 a b 0 hA hB z _ hmem
  have e001 := aeval_J4 0 0 c z z hC _ hmem
  have e101 := aeval_J4 a 0 c hA z hC _ hmem
  have e011 := aeval_J4 0 b c z hB hC _ hmem
  have e111 := aeval_J4 a b c hA hB hC _ hmem
  rw [rho_Ebar A B _ _ _ z z] at e000 e001
  rw [rho_Ebar A B _ _ _ hA z] at e100 e101
  rw [rho_Ebar A B _ _ _ z hB] at e010 e011
  rw [rho_Ebar A B _ _ _ hA hB] at e110 e111
  simp only [zero_add, add_zero, mul_zero, zero_mul] at e000 e100 e010 e110 e001 e101 e011
  have T1a := FK_taylor_left B a b (0 : K) hA hB
  have T1b := FK_taylor_left B a b c hA hB
  have T2a := FK_taylor_right B (0 : K) b c hB hC
  have T2b := FK_taylor_right B a b c hB hC
  linear_combination e000 + e100 + e010 + e110 + e001 + e101 + e011 + e111 - T1a - T1b
    + T2a + T2b
    - (FK B (0 : K) 0 + FK B a 0 + FK B 0 b + FK B a b) * h2K
    + (FK B (0 : K) 0 + FK B b 0 + FK B 0 c + FK B b c) * h2K

lemma obstruction_S2 (A B : Poly6S2) :
    Ebar A B ∉ MvPolynomial.idealOfVars (Fin 6) S2 ^ 4 := fun hmem =>
  sABC_ne (obstruction_generic sA sB sC sA_sq sB_sq sC_sq A B hmem)

lemma R4_two_mul : ∀ a : ZMod 4, 2 * a = 0 → φ42 a = 0 := by decide

lemma two_mul_mem_J4 (E : Poly6)
    (h : MvPolynomial.C (2 : R4) * E ∈ MvPolynomial.idealOfVars (Fin 6) R4 ^ 4) :
    MvPolynomial.map φ42 E ∈ MvPolynomial.idealOfVars (Fin 6) S2 ^ 4 := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff'] at h ⊢
  intro d hd
  have h0 := h d hd
  rw [MvPolynomial.coeff_C_mul] at h0
  rw [MvPolynomial.coeff_map]
  exact R4_two_mul _ h0

lemma map_aeval_comm (v : Fin 6 → Poly6) (f : Poly6) :
    MvPolynomial.map φ42 (MvPolynomial.aeval v f) =
      MvPolynomial.aeval (fun i => MvPolynomial.map φ42 (v i)) (MvPolynomial.map φ42 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hp]

lemma two_eq_zero_Poly6S2 : (2 : Poly6S2) = 0 := two_eq_zero_of_S2 Poly6S2

-- The main polynomial obstruction theorem!
lemma poly_obstruction_false (fX fY fU : Poly6)
    (hassoc :
      let x1 : Poly6 := MvPolynomial.X 0
      let u1 : Poly6 := MvPolynomial.X 1
      let x2 : Poly6 := MvPolynomial.X 2
      let u2 : Poly6 := MvPolynomial.X 3
      let x3 : Poly6 := MvPolynomial.X 4
      let u3 : Poly6 := MvPolynomial.X 5
      let eval6 : (Fin 6 → Poly6) → Poly6 → Poly6 := fun v p => MvPolynomial.aeval v p
      let v12 : Fin 6 → Poly6 := ![x1, 0, u1, x2, 0, u2]
      let g12_x : Poly6 := x1 + x2 + 2 * eval6 v12 fX
      let g12_y : Poly6 := u1 ^ 2 * x2 + 2 * eval6 v12 fY
      let g12_u : Poly6 := u1 + u2 + 2 * eval6 v12 fU
      let v12_3 : Fin 6 → Poly6 := ![g12_x, g12_y, g12_u, x3, 0, u3]
      let lhs_y : Poly6 := g12_y + g12_u ^ 2 * x3 + 2 * eval6 v12_3 fY
      let v23 : Fin 6 → Poly6 := ![x2, 0, u2, x3, 0, u3]
      let g23_x : Poly6 := x2 + x3 + 2 * eval6 v23 fX
      let g23_y : Poly6 := u2 ^ 2 * x3 + 2 * eval6 v23 fY
      let g23_u : Poly6 := u2 + u3 + 2 * eval6 v23 fU
      let v1_23 : Fin 6 → Poly6 := ![x1, 0, u1, g23_x, g23_y, g23_u]
      let rhs_y : Poly6 := g23_y + u1 ^ 2 * g23_x + 2 * eval6 v1_23 fY
      lhs_y - rhs_y ∈ J3 ^ 4) : False := by
  dsimp only at hassoc
  have h4 : (4 : Poly6) = 0 := by
    have h4R : (4 : R4) = 0 := by decide
    have := congrArg (MvPolynomial.C (σ := Fin 6)) h4R
    rwa [map_ofNat, map_zero] at this
  have hsq : ∀ (a b c : Poly6), (a + b + 2 * c) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by
    intro a b c
    calc (a + b + 2 * c) ^ 2
        = a ^ 2 + b ^ 2 + 2 * (a * b) + 4 * ((a + b) * c + c ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 + 2 * (a * b) := by rw [h4, zero_mul, add_zero]
  set x1 : Poly6 := MvPolynomial.X 0
  set u1 : Poly6 := MvPolynomial.X 1
  set x2 : Poly6 := MvPolynomial.X 2
  set u2 : Poly6 := MvPolynomial.X 3
  set x3 : Poly6 := MvPolynomial.X 4
  set u3 : Poly6 := MvPolynomial.X 5
  set v12 : Fin 6 → Poly6 := ![x1, 0, u1, x2, 0, u2]
  set g12_x : Poly6 := x1 + x2 + 2 * MvPolynomial.aeval v12 fX
  set g12_y : Poly6 := u1 ^ 2 * x2 + 2 * MvPolynomial.aeval v12 fY
  set g12_u : Poly6 := u1 + u2 + 2 * MvPolynomial.aeval v12 fU
  set v12_3 : Fin 6 → Poly6 := ![g12_x, g12_y, g12_u, x3, 0, u3]
  set v23 : Fin 6 → Poly6 := ![x2, 0, u2, x3, 0, u3]
  set g23_x : Poly6 := x2 + x3 + 2 * MvPolynomial.aeval v23 fX
  set g23_y : Poly6 := u2 ^ 2 * x3 + 2 * MvPolynomial.aeval v23 fY
  set g23_u : Poly6 := u2 + u3 + 2 * MvPolynomial.aeval v23 fU
  set v1_23 : Fin 6 → Poly6 := ![x1, 0, u1, g23_x, g23_y, g23_u]
  have hdiff :
      (g12_y + g12_u ^ 2 * x3 + 2 * MvPolynomial.aeval v12_3 fY) -
      (g23_y + u1 ^ 2 * g23_x + 2 * MvPolynomial.aeval v1_23 fY) =
      MvPolynomial.C (2 : R4) * (u1 * u2 * x3 - u1 ^ 2 * MvPolynomial.aeval v23 fX +
        MvPolynomial.aeval v12 fY + MvPolynomial.aeval v12_3 fY -
        MvPolynomial.aeval v23 fY - MvPolynomial.aeval v1_23 fY) := by
    have hgu : g12_u ^ 2 = u1 ^ 2 + u2 ^ 2 + 2 * (u1 * u2) := hsq u1 u2 _
    rw [hgu]
    simp only [g12_y, g23_y, g23_x, map_ofNat]
    ring
  rw [hdiff] at hassoc
  have hmem := two_mul_mem_J4 _ hassoc
  have h2P := two_eq_zero_Poly6S2
  have hv12 : (fun i => MvPolynomial.map φ42 (v12 i)) =
      (![MvPolynomial.X 0, 0, MvPolynomial.X 1, MvPolynomial.X 2, 0,
        MvPolynomial.X 3] : Fin 6 → Poly6S2) := by
    funext i
    fin_cases i <;> simp [v12, x1, u1, x2, u2]
  have hv23 : (fun i => MvPolynomial.map φ42 (v23 i)) =
      (![MvPolynomial.X 2, 0, MvPolynomial.X 3, MvPolynomial.X 4, 0,
        MvPolynomial.X 5] : Fin 6 → Poly6S2) := by
    funext i
    fin_cases i <;> simp [v23, x2, u2, x3, u3]
  have hv12_3 : (fun i => MvPolynomial.map φ42 (v12_3 i)) =
      (![MvPolynomial.X 0 + MvPolynomial.X 2,
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 3,
        MvPolynomial.X 4, 0, MvPolynomial.X 5] : Fin 6 → Poly6S2) := by
    funext i
    fin_cases i <;> simp [v12_3, g12_x, g12_y, g12_u, x1, u1, x2, u2, x3, u3, h2P]
  have hv1_23 : (fun i => MvPolynomial.map φ42 (v1_23 i)) =
      (![MvPolynomial.X 0, 0, MvPolynomial.X 1,
        MvPolynomial.X 2 + MvPolynomial.X 4, MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4,
        MvPolynomial.X 3 + MvPolynomial.X 5] : Fin 6 → Poly6S2) := by
    funext i
    fin_cases i <;> simp [v1_23, g23_x, g23_y, g23_u, x1, u1, x2, u2, x3, u3, h2P]
  have hE : MvPolynomial.map φ42 (u1 * u2 * x3 - u1 ^ 2 * MvPolynomial.aeval v23 fX +
        MvPolynomial.aeval v12 fY + MvPolynomial.aeval v12_3 fY -
        MvPolynomial.aeval v23 fY - MvPolynomial.aeval v1_23 fY) =
      Ebar (MvPolynomial.aeval (![MvPolynomial.X 2, 0, MvPolynomial.X 3, MvPolynomial.X 4, 0,
        MvPolynomial.X 5] : Fin 6 → Poly6S2) (MvPolynomial.map φ42 fX))
        (MvPolynomial.map φ42 fY) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_aeval_comm, hv12, hv23, hv12_3,
      hv1_23, Ebar]
    simp [x1, u1, x2, u2, x3, u3]
  rw [hE] at hmem
  exact obstruction_S2 _ _ hmem

/-! Section 4: Local coordinates on a smooth lift G' and contradiction -/

lemma mem_span_X_of_constCoeff {R : Type} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R)
    (h : MvPolynomial.constantCoeff p = 0) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin n))) := by
  have h1 : p ∈ MvPolynomial.idealOfVars (Fin n) R ^ 1 := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by
      have h0 : Finsupp.degree x = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff x).mp h0
    rw [hx0]
    exact h
  rwa [pow_one] at h1

lemma counitAlg_eq_constCoeff (p : GCoord) : counitAlg p = MvPolynomial.constantCoeff p := by
  rw [counitAlg, MvPolynomial.aeval_zero']
  rfl

-- Helper: for any R4-algebra B and R4-algebra hom ev : B →ₐ[R4] S2 with kernel mB,
-- if B → B_S is a surjection onto Localization.Away f (f ∈ GCoord, f(0)=1)
-- whose kernel is contained in Ideal.span {2}, then lifting x,y,u to x',y',u' ∈ B
-- gives B = im(MvPolynomial (Fin 3) R4 → B) + mB^5.
lemma surj_mod_pow_five {B : Type} [CommRing B] [Algebra R4 B]
    (f : GCoord) (hf0 : counitAlg f = 1)
    (π : B →+* Localization.Away f) (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ b : B, π b = 0 → ∃ c : B, b = 2 * c)
    (x' y' u' : B)
    (hx' : π x' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 0))
    (hy' : π y' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 1))
    (hu' : π u' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 2))
    (mB : Ideal B)
    (hmB_eq : ∀ b : B, b ∈ mB ↔
      ∃ q : GCoord, ∃ k : ℕ, counitAlg q = 0 ∧
        π b = IsLocalization.mk' (Localization.Away f) q (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) :
    ∀ b : B, ∃ p : MvPolynomial (Fin 3) R4,
      b - MvPolynomial.aeval ![x', y', u'] p ∈ mB ^ 5 := by
  let eval3 : MvPolynomial (Fin 3) R4 →+* B := (MvPolynomial.aeval ![x', y', u']).toRingHom
  -- Step 1: prove b = eval3 p + 2 * c + m with m ∈ mB^5
  have hstep : ∀ b : B, ∃ (p : MvPolynomial (Fin 3) R4) (c : B) (m : B),
      m ∈ mB ^ 5 ∧ b = eval3 p + 2 * c + m := by
    intro b
    -- Write π b = mk' a (f^k)
    obtain ⟨⟨a, ⟨s, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) (π b)
    -- Write f = 1 - r where counitAlg r = 0
    let r : GCoord := 1 - f
    have hr0 : counitAlg r = 0 := by simp [r, hf0]
    -- Lift r to rB ∈ mB
    obtain ⟨rB, hrB⟩ := hπ_surj (algebraMap GCoord (Localization.Away f) r)
    have hrB_mem : rB ∈ mB := by
      rw [hmB_eq]
      refine ⟨r, 0, hr0, ?_⟩
      rw [hrB]
      exact (IsLocalization.mk'_one (M := Submonoid.powers f) (Localization.Away f) r).symm
    -- In Localization.Away f: (1 - r) * (1 + r + r^2 + r^3 + r^4) = 1 - r^5
    let inv5 : GCoord := 1 + r + r ^ 2 + r ^ 3 + r ^ 4
    have hgeom : f * inv5 = 1 - r ^ 5 := by
      have hf_eq : f = 1 - r := by simp [r]
      rw [hf_eq]
      dsimp [inv5]
      ring
    -- So in Localization.Away f: a / f^k - a * inv5^k = (a * (1 - (f * inv5)^k)) / f^k
    -- and 1 - (f * inv5)^k = 1 - (1 - r^5)^k is divisible by r^5!
    have hdiv_all : ∀ n : ℕ, ∃ t : GCoord, 1 - (f * inv5) ^ n = r ^ 5 * t := by
      intro n
      rw [hgeom]
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨1 + (1 - r ^ 5) * t, ?_⟩
        calc 1 - (1 - r ^ 5) ^ (n + 1)
            = r ^ 5 + (1 - r ^ 5) * (1 - (1 - r ^ 5) ^ n) := by ring
          _ = r ^ 5 + (1 - r ^ 5) * (r ^ 5 * t) := by rw [ht]
          _ = r ^ 5 * (1 + (1 - r ^ 5) * t) := by ring
    obtain ⟨t, ht⟩ := hdiv_all k
    -- Lift a * inv5^k from GCoord to MvPolynomial (Fin 3) R4
    have hlift_poly : ∀ q : GCoord, ∃ p : MvPolynomial (Fin 3) R4,
        π (eval3 p) = algebraMap GCoord (Localization.Away f) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        obtain ⟨c4, rfl⟩ := isSmallExtension_φ42.1 c
        refine ⟨MvPolynomial.C c4, ?_⟩
        simp only [eval3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        have h2loc : (2 : Localization.Away f) = 0 := by
          have := map_natCast (algebraMap S2 (Localization.Away f)) 2
          simpa [two_eq_zero_S2] using this.symm
        fin_cases c4
        · change π (algebraMap R4 B 0) = algebraMap GCoord (Localization.Away f) (MvPolynomial.C (φ42 0))
          rw [map_zero, map_zero, map_zero, map_zero, map_zero]
        · change π (algebraMap R4 B 1) = algebraMap GCoord (Localization.Away f) (MvPolynomial.C (φ42 1))
          rw [map_one, map_one, map_one, map_one, map_one]
        · change π (algebraMap R4 B 2) = algebraMap GCoord (Localization.Away f) (MvPolynomial.C (φ42 2))
          have hφ2 : φ42 2 = 0 := by decide
          rw [hφ2, map_ofNat, map_ofNat, map_zero, map_zero, h2loc]
        · change π (algebraMap R4 B 3) = algebraMap GCoord (Localization.Away f) (MvPolynomial.C (φ42 3))
          have hφ3 : φ42 3 = 1 := by decide
          rw [hφ3, map_ofNat, map_ofNat, map_one, map_one]
          have h3loc : (3 : Localization.Away f) = 1 + 2 := by norm_num
          rw [h3loc, h2loc, add_zero]
      | add q1 q2 h1 h2 =>
        obtain ⟨p1, hp1⟩ := h1
        obtain ⟨p2, hp2⟩ := h2
        exact ⟨p1 + p2, by rw [map_add, map_add, hp1, hp2, map_add]⟩
      | mul_X q1 i h1 =>
        obtain ⟨p1, hp1⟩ := h1
        refine ⟨p1 * MvPolynomial.X i, ?_⟩
        rw [map_mul, map_mul, hp1, map_mul]
        congr 1
        change π (MvPolynomial.aeval ![x', y', u'] (MvPolynomial.X i)) = _
        rw [MvPolynomial.aeval_X]
        fin_cases i
        · exact hx'
        · exact hy'
        · exact hu'
    obtain ⟨p, hp⟩ := hlift_poly (a * inv5 ^ k)
    -- Lift mk' (a * t) (f^k) to wB ∈ B
    obtain ⟨wB, hwB⟩ := hπ_surj (IsLocalization.mk' (Localization.Away f) (a * t)
      (⟨f ^ k, k, rfl⟩ : Submonoid.powers f))
    let m : B := rB ^ 5 * wB
    have hm : m ∈ mB ^ 5 := Ideal.mul_mem_right wB _ (Ideal.pow_mem_pow hrB_mem 5)
    -- Check π (b - eval3 p - m) = 0
    have hzero : π (b - eval3 p - m) = 0 := by
      have hfk_unit : IsUnit (algebraMap GCoord (Localization.Away f) (f ^ k)) :=
        IsLocalization.map_units (Localization.Away f) (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
      apply hfk_unit.mul_left_cancel
      rw [mul_zero, map_sub, map_sub, hp, mul_sub, mul_sub]
      have h1 : algebraMap GCoord (Localization.Away f) (f ^ k) * π b =
          algebraMap GCoord (Localization.Away f) a := by
        rw [← hmk]
        exact IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
      have h2 : algebraMap GCoord (Localization.Away f) (f ^ k) * π m =
          algebraMap GCoord (Localization.Away f) (r ^ 5 * (a * t)) := by
        have hspec := IsLocalization.mk'_spec' (Localization.Away f) (a * t)
          (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
        dsimp only at hspec
        simp only [map_mul, map_pow] at hspec
        simp only [m, map_mul, map_pow, hrB, hwB]
        linear_combination (algebraMap GCoord (Localization.Away f) r) ^ 5 * hspec
      rw [h1, h2, ← map_mul, ← map_sub, ← map_sub]
      have hcalc : a - f ^ k * (a * inv5 ^ k) - r ^ 5 * (a * t) = 0 := by
        calc a - f ^ k * (a * inv5 ^ k) - r ^ 5 * (a * t)
            = a * (1 - (f * inv5) ^ k - r ^ 5 * t) := by ring
          _ = a * (r ^ 5 * t - r ^ 5 * t) := by rw [ht]
          _ = 0 := by ring
      rw [hcalc, map_zero]
    obtain ⟨c, hc⟩ := hπ_ker _ hzero
    refine ⟨p, c, m, hm, ?_⟩
    linear_combination hc
  -- Step 2: apply hstep twice and use 4 = 0 in B!
  intro b
  obtain ⟨p1, c1, m1, hm1, hb1⟩ := hstep b
  obtain ⟨p2, c2, m2, hm2, hc1⟩ := hstep c1
  refine ⟨p1 + MvPolynomial.C 2 * p2, ?_⟩
  have h4B : (4 : B) = 0 := by
    have h4 : (4 : R4) = 0 := by decide
    have := congrArg (algebraMap R4 B) h4
    rwa [map_ofNat, map_zero] at this
  have heq : b - eval3 (p1 + MvPolynomial.C 2 * p2) = m1 + 2 * m2 := by
    rw [hb1, hc1, map_add, map_mul]
    have hC2 : eval3 (MvPolynomial.C 2) = 2 := by
      change MvPolynomial.aeval ![x', y', u'] (MvPolynomial.C (2 : R4)) = 2
      rw [MvPolynomial.aeval_C, map_ofNat]
    rw [hC2]
    calc eval3 p1 + 2 * (eval3 p2 + 2 * c2 + m2) + m1 - (eval3 p1 + 2 * eval3 p2)
        = m1 + 2 * m2 + 4 * c2 := by ring
      _ = m1 + 2 * m2 := by rw [h4B, zero_mul, add_zero]
  change b - eval3 (p1 + MvPolynomial.C 2 * p2) ∈ mB ^ 5
  rw [heq]
  exact Ideal.add_mem _ hm1 (Ideal.mul_mem_left _ 2 hm2)

/-! Section 4a: auxiliary rings (they do not depend on the lift) -/

noncomputable instance instAlgebraR4S2 : Algebra R4 S2 := φ42.toAlgebra

lemma two_sq_zero_of_R4 (A : Type) [CommRing A] [Algebra R4 A] : (2 : A) ^ 2 = 0 := by
  have h22 : (2 : R4) ^ 2 = 0 := by decide
  have h := congrArg (algebraMap R4 A) h22
  rwa [map_pow, map_ofNat, map_zero] at h

lemma span_two_sq_bot (A : Type) [CommRing A] [Algebra R4 A] :
    (Ideal.span {(2 : A)}) ^ 2 = ⊥ := by
  rw [eq_bot_iff, Ideal.span_singleton_pow]
  refine Ideal.span_le.mpr ?_
  rintro _ rfl
  simp [two_sq_zero_of_R4 A]

lemma sup_pow5 {A : Type} [CommRing A] (I J : Ideal A) (hI : I ^ 2 = ⊥) (hJ : J ^ 4 = ⊥) :
    (I ⊔ J) ^ 5 = ⊥ := by
  have h2 : (I ⊔ J) * (I ⊔ J) ≤ J * (I ⊔ J) := by
    rw [Ideal.sup_mul]
    refine sup_le ?_ le_rfl
    rw [Ideal.mul_sup, ← sq, hI, bot_sup_eq, mul_comm]
    exact Ideal.mul_mono_right le_sup_left
  have key : ∀ n : ℕ, (I ⊔ J) ^ (n + 1) ≤ J ^ n * (I ⊔ J) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (I ⊔ J) ^ (n + 1 + 1) = (I ⊔ J) ^ (n + 1) * (I ⊔ J) := pow_succ _ _
        _ ≤ J ^ n * (I ⊔ J) * (I ⊔ J) := Ideal.mul_mono_left ih
        _ = J ^ n * ((I ⊔ J) * (I ⊔ J)) := mul_assoc _ _ _
        _ ≤ J ^ n * (J * (I ⊔ J)) := Ideal.mul_mono_right h2
        _ = J ^ (n + 1) * (I ⊔ J) := by rw [← mul_assoc, ← pow_succ]
  have h5 := key 4
  rw [hJ, Ideal.bot_mul] at h5
  exact le_bot_iff.mp h5

noncomputable def M1 : Ideal (MvPolynomial (Fin 3) R4) :=
  Ideal.span {(2 : MvPolynomial (Fin 3) R4), MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.X 2}

def A1 : Type := MvPolynomial (Fin 3) R4 ⧸ (M1 ^ 5)

noncomputable instance instCommRingA1 : CommRing A1 :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) R4 ⧸ (M1 ^ 5)))

noncomputable instance instAlgebraA1 : Algebra R4 A1 :=
  inferInstanceAs (Algebra R4 (MvPolynomial (Fin 3) R4 ⧸ (M1 ^ 5)))

noncomputable abbrev qA1 : MvPolynomial (Fin 3) R4 →ₐ[R4] A1 := Ideal.Quotient.mkₐ R4 (M1 ^ 5)

noncomputable abbrev I2_A1 : Ideal A1 := Ideal.span {(2 : A1)}

lemma hI2_A1_sq : I2_A1 ^ 2 = ⊥ := span_two_sq_bot A1

noncomputable abbrev redA1 : A1 →ₐ[R4] A1 ⧸ I2_A1 := Ideal.Quotient.mkₐ R4 I2_A1

lemma h2A1S : (2 : A1 ⧸ I2_A1) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

noncomputable def mapG_A1S : GCoord →+* A1 ⧸ I2_A1 :=
  MvPolynomial.eval₂Hom (ringHomFromS2 h2A1S) (fun i => redA1 (qA1 (MvPolynomial.X i)))

lemma mapG_A1S_X (i : Fin 3) :
    mapG_A1S (MvPolynomial.X i) = redA1 (qA1 (MvPolynomial.X i)) := by
  simp [mapG_A1S]

lemma X_mem_M1 (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) R4) ∈ M1 := by
  unfold M1
  fin_cases i
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

lemma two_mem_M1 : (2 : MvPolynomial (Fin 3) R4) ∈ M1 := by
  unfold M1
  exact Ideal.subset_span (by simp)

lemma mapG_A1S_map (p : MvPolynomial (Fin 3) R4) :
    mapG_A1S (MvPolynomial.map φ42 p) = redA1 (qA1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C]
    have h1 : mapG_A1S (MvPolynomial.C (φ42 a)) = ringHomFromS2 h2A1S (φ42 a) := by
      simp [mapG_A1S]
    rw [h1]
    exact RingHom.congr_fun (Subsingleton.elim ((ringHomFromS2 h2A1S).comp φ42)
      ((redA1.toRingHom.comp qA1.toRingHom).comp MvPolynomial.C)) a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.map_X, mapG_A1S_X, map_mul, map_mul]

lemma span_X_le_M1 :
    Ideal.span (Set.range (MvPolynomial.X (R := R4) (σ := Fin 3))) ≤ M1 := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact X_mem_M1 i

lemma mapG_A1S_nilp (r : GCoord) (hr : MvPolynomial.constantCoeff r = 0) :
    (mapG_A1S r) ^ 5 = 0 := by
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective φ42 isSmallExtension_φ42.1 r
  have hc : φ42 (MvPolynomial.constantCoeff p) = 0 := by
    rw [← MvPolynomial.constantCoeff_map]
    exact hr
  have hpM : p ∈ M1 := by
    have hsub : p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ M1 :=
      span_X_le_M1 (mem_span_X_of_constCoeff
        (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) (by simp))
    have hcm : MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ M1 := by
      rcases R4_eq_zero_or_two_of_φ42_eq_zero hc with h | h <;> rw [h]
      · simp
      · rw [map_ofNat]
        exact two_mem_M1
    have h := Ideal.add_mem M1 hsub hcm
    rwa [sub_add_cancel] at h
  have hz : qA1 (p ^ 5) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hpM 5)
  rw [mapG_A1S_map, ← map_pow, ← map_pow, hz, map_zero]

lemma hf_unit_A1S (f : GCoord) (hf0 : counitAlg f = 1) : IsUnit (mapG_A1S f) := by
  have hr : MvPolynomial.constantCoeff (1 - f) = 0 := by
    rw [map_sub, map_one, ← counitAlg_eq_constCoeff, hf0, sub_self]
  have hn := mapG_A1S_nilp (1 - f) hr
  have hf_eq : mapG_A1S f = 1 - mapG_A1S (1 - f) := by
    rw [map_sub, map_one]
    ring
  rw [hf_eq]
  have hmul : (1 - mapG_A1S (1 - f)) * (1 + mapG_A1S (1 - f) + mapG_A1S (1 - f) ^ 2 +
      mapG_A1S (1 - f) ^ 3 + mapG_A1S (1 - f) ^ 4) = 1 := by
    linear_combination (-1 : A1 ⧸ I2_A1) * hn
  exact ⟨⟨_, _, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩

lemma aeval_M1_le {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2) (a b c : A)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) :
    M1 ≤ (RingHom.ker q.toRingHom).comap
      (MvPolynomial.aeval ![a, b, c] : MvPolynomial (Fin 3) R4 →ₐ[R4] A).toRingHom := by
  unfold M1
  refine Ideal.span_le.mpr ?_
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
  rcases hr with rfl | rfl | rfl | rfl
  · change q (MvPolynomial.aeval ![a, b, c] 2) = 0
    rw [map_ofNat, map_ofNat]
    exact two_eq_zero_S2
  · change q (MvPolynomial.aeval ![a, b, c] (MvPolynomial.X 0)) = 0
    rw [MvPolynomial.aeval_X]
    exact ha
  · change q (MvPolynomial.aeval ![a, b, c] (MvPolynomial.X 1)) = 0
    rw [MvPolynomial.aeval_X]
    exact hb
  · change q (MvPolynomial.aeval ![a, b, c] (MvPolynomial.X 2)) = 0
    rw [MvPolynomial.aeval_X]
    exact hc

lemma aeval_M1_pow_zero {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
    (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥) (a b c : A)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0)
    (p : MvPolynomial (Fin 3) R4) (hp : p ∈ M1 ^ 5) :
    MvPolynomial.aeval ![a, b, c] p = 0 := by
  have h1 := Ideal.pow_right_mono (aeval_M1_le q a b c ha hb hc) 5 hp
  have h2 := Ideal.le_comap_pow _ 5 h1
  rw [hM5] at h2
  exact Ideal.mem_bot.mp (Ideal.mem_comap.mp h2)

noncomputable def liftA1 {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
    (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥) (a b c : A)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) : A1 →ₐ[R4] A :=
  Ideal.Quotient.liftₐ (M1 ^ 5) (MvPolynomial.aeval ![a, b, c])
    (fun p hp => aeval_M1_pow_zero q hM5 a b c ha hb hc p hp)

lemma liftA1_qA1 {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
    (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥) (a b c : A)
    (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) (p : MvPolynomial (Fin 3) R4) :
    liftA1 q hM5 a b c ha hb hc (qA1 p) = MvPolynomial.aeval ![a, b, c] p := rfl

noncomputable def ev0 : Poly6 →ₐ[R4] S2 := MvPolynomial.aeval (fun _ : Fin 6 => (0 : S2))

lemma ev0_X (i : Fin 6) : ev0 (MvPolynomial.X i) = 0 := by
  simp [ev0]

lemma mem_of_ev0 (p : Poly6) (hp0 : ev0 p = 0) :
    (MvPolynomial.coeff 0 p = 0 ∨ MvPolynomial.coeff 0 p = 2) ∧
      p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈ J3 := by
  constructor
  · apply R4_eq_zero_or_two_of_φ42_eq_zero
    rw [ev0, MvPolynomial.aeval_zero'] at hp0
    exact hp0
  · exact mem_span_X_of_constCoeff _ (by simp [MvPolynomial.constantCoeff_eq])

noncomputable def M2 : Ideal Poly6 :=
  Ideal.span ({(2 : Poly6)} ∪ Set.range (MvPolynomial.X (R := R4) (σ := Fin 6)))

lemma M2_le_ker : M2 ≤ RingHom.ker ev0.toRingHom := by
  unfold M2
  refine Ideal.span_le.mpr ?_
  rintro r (hr | ⟨i, rfl⟩)
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    refine RingHom.mem_ker.mpr ?_
    change ev0 2 = 0
    rw [map_ofNat]
    exact two_eq_zero_S2
  · exact RingHom.mem_ker.mpr (ev0_X i)

def A2 : Type := Poly6 ⧸ (M2 ^ 5)

noncomputable instance instCommRingA2 : CommRing A2 :=
  inferInstanceAs (CommRing (Poly6 ⧸ (M2 ^ 5)))

noncomputable instance instAlgebraA2 : Algebra R4 A2 :=
  inferInstanceAs (Algebra R4 (Poly6 ⧸ (M2 ^ 5)))

noncomputable abbrev qA2 : Poly6 →ₐ[R4] A2 := Ideal.Quotient.mkₐ R4 (M2 ^ 5)

noncomputable def evA2 : A2 →ₐ[R4] S2 :=
  Ideal.Quotient.liftₐ (M2 ^ 5) ev0 (fun p hp =>
    RingHom.mem_ker.mp (M2_le_ker (Ideal.pow_le_self (by decide : (5 : ℕ) ≠ 0) hp)))

lemma evA2_qA2 (p : Poly6) : evA2 (qA2 p) = ev0 p := rfl

lemma mem_M2_of_ev0 (p : Poly6) (hp0 : ev0 p = 0) : p ∈ M2 := by
  obtain ⟨hconst, hsub⟩ := mem_of_ev0 p hp0
  have hsub2 : p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈ M2 := by
    unfold M2
    exact Ideal.span_mono Set.subset_union_right hsub
  have hc_mem : MvPolynomial.C (MvPolynomial.coeff 0 p) ∈ M2 := by
    rcases hconst with h | h <;> rw [h]
    · simp
    · unfold M2
      exact Ideal.subset_span (Set.mem_union_left _
        (Set.mem_singleton_iff.mpr (map_ofNat MvPolynomial.C 2)))
  have h := Ideal.add_mem M2 hsub2 hc_mem
  rwa [sub_add_cancel] at h

lemma aeval_M2_le {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2) (v : Fin 6 → A)
    (hv : ∀ i, q (v i) = 0) :
    M2 ≤ (RingHom.ker q.toRingHom).comap (MvPolynomial.aeval v : Poly6 →ₐ[R4] A).toRingHom := by
  unfold M2
  refine Ideal.span_le.mpr ?_
  rintro r (hr | ⟨i, rfl⟩)
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    change q (MvPolynomial.aeval v 2) = 0
    rw [map_ofNat, map_ofNat]
    exact two_eq_zero_S2
  · refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    change q (MvPolynomial.aeval v (MvPolynomial.X i)) = 0
    rw [MvPolynomial.aeval_X]
    exact hv i

noncomputable def liftA2 {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
    (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥) (v : Fin 6 → A) (hv : ∀ i, q (v i) = 0) :
    A2 →ₐ[R4] A :=
  Ideal.Quotient.liftₐ (M2 ^ 5) (MvPolynomial.aeval v) (fun p hp => by
    have h1 := Ideal.pow_right_mono (aeval_M2_le q v hv) 5 hp
    have h2 := Ideal.le_comap_pow _ 5 h1
    rw [hM5] at h2
    exact Ideal.mem_bot.mp (Ideal.mem_comap.mp h2))

lemma liftA2_qA2 {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
    (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥) (v : Fin 6 → A) (hv : ∀ i, q (v i) = 0)
    (p : Poly6) : liftA2 q hM5 v hv (qA2 p) = MvPolynomial.aeval v p := rfl

lemma hM2_5 : (RingHom.ker evA2.toRingHom) ^ 5 = ⊥ := by
  have hker : RingHom.ker evA2.toRingHom ≤ M2.map qA2.toRingHom := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem qA2.toRingHom (mem_M2_of_ev0 p (RingHom.mem_ker.mp hx))
  rw [eq_bot_iff]
  exact ((Ideal.pow_right_mono hker 5).trans (Ideal.map_pow qA2.toRingHom M2 5).ge).trans
    (Ideal.map_le_iff_le_comap.mpr (fun p hp =>
      Ideal.mem_comap.mpr (Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp))))

lemma hqX (i : Fin 6) : evA2 (qA2 (MvPolynomial.X i)) = 0 := ev0_X i

noncomputable abbrev I2_A2 : Ideal A2 := Ideal.span {(2 : A2)}

abbrev A2S : Type := A2 ⧸ I2_A2

noncomputable abbrev redA2 : A2 →ₐ[R4] A2S := Ideal.Quotient.mkₐ R4 I2_A2

lemma h2A2S : (2 : A2S) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

noncomputable def algS2_A2S : S2 →+* A2S := ringHomFromS2 h2A2S

noncomputable instance instAlgebraS2A2S : Algebra S2 A2S := algS2_A2S.toAlgebra

lemma hredA2_S2 (r : R4) : algebraMap S2 A2S (φ42 r) = redA2 (algebraMap R4 A2 r) :=
  RingHom.congr_fun (Subsingleton.elim ((algebraMap S2 A2S).comp φ42)
    (redA2.toRingHom.comp (algebraMap R4 A2))) r

noncomputable abbrev qA3 : Poly6 →ₐ[R4] A3 := Ideal.Quotient.mkₐ R4 (J3 ^ 4)

lemma J3_le_ker : J3 ≤ RingHom.ker ev0.toRingHom := by
  unfold J3
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (ev0_X i)

noncomputable def evA3 : A3 →ₐ[R4] S2 :=
  Ideal.Quotient.liftₐ (J3 ^ 4) ev0 (fun p hp =>
    RingHom.mem_ker.mp (J3_le_ker (Ideal.pow_le_self (by decide : (4 : ℕ) ≠ 0) hp)))

lemma hM3_5 : (RingHom.ker evA3.toRingHom) ^ 5 = ⊥ := by
  have hI2_sq : (Ideal.span {(2 : A3)}) ^ 2 = ⊥ := span_two_sq_bot A3
  have hJ4 : (J3.map qA3.toRingHom) ^ 4 = ⊥ := by
    rw [eq_bot_iff]
    exact (Ideal.map_pow qA3.toRingHom J3 4).ge.trans
      (Ideal.map_le_iff_le_comap.mpr (fun p hp =>
        Ideal.mem_comap.mpr (Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hp))))
  have hker : RingHom.ker evA3.toRingHom ≤ Ideal.span {(2 : A3)} ⊔ J3.map qA3.toRingHom := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨hconst, hsub⟩ := mem_of_ev0 p (RingHom.mem_ker.mp hx)
    have hp_eq : qA3 p = qA3 (MvPolynomial.C (MvPolynomial.coeff 0 p)) +
        qA3 (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) := by
      rw [← map_add, add_sub_cancel]
    change qA3 p ∈ _
    rw [hp_eq]
    refine Ideal.add_mem _ ?_ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hsub))
    rcases hconst with h | h <;> rw [h]
    · simp
    · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton_iff.mpr
        (by rw [map_ofNat MvPolynomial.C 2, map_ofNat])))
  exact le_bot_iff.mp ((Ideal.pow_right_mono hker 5).trans (le_of_eq (sup_pow5 _ _ hI2_sq hJ4)))

lemma hqX3 (i : Fin 6) : evA3 (qA3 (MvPolynomial.X i)) = 0 := ev0_X i


-- Main contradiction from a lift of G!
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 40000000 in
lemma no_lift
    (G' : Scheme) (w' : G' ⟶ Spec (.of R4)) (hw' : Smooth w')
    (hG' : GrpObj (Over.mk w'))
    (hlift : IsGroupSchemeLift φ42 wG hG w' hG') : False := by
  letI := hG
  letI := hG'
  letI := hw'
  let SpecR : Scheme := Spec (.of R4)
  let SpecS : Scheme := Spec (.of S2)
  let fφ : SpecS ⟶ SpecR := Spec.map (CommRingCat.ofHom φ42)
  letI : GrpObj (Over.mk (pullback.snd w' fφ)) := Over.grpObjMkPullbackSnd
  obtain ⟨e_iso⟩ := hlift
  -- Group isomorphism e : Over.mk (pullback.snd w' fφ) ≅ Over.mk wG
  let e_hom : Over.mk (pullback.snd w' fφ) ⟶ Over.mk wG := e_iso.hom.hom.hom
  let e_inv : Over.mk wG ⟶ Over.mk (pullback.snd w' fφ) := e_iso.inv.hom.hom
  haveI : IsMonHom e_hom := e_iso.hom.hom.isMonHom_hom
  haveI : IsMonHom e_inv := e_iso.inv.hom.isMonHom_hom
  have he_hom_inv : e_hom ≫ e_inv = 𝟙 _ :=
    congrArg (fun u => u.hom.hom) e_iso.hom_inv_id
  have he_inv_hom : e_inv ≫ e_hom = 𝟙 _ :=
    congrArg (fun u => u.hom.hom) e_iso.inv_hom_id
  -- Underlying scheme morphism ιG : GScheme ⟶ G'
  let ιG : GScheme ⟶ G' := e_inv.left ≫ pullback.fst w' fφ
  have hιG_w : ιG ≫ w' = wG ≫ fφ := by
    dsimp [ιG]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hw : e_inv.left ≫ pullback.snd w' fφ = wG := Over.w e_inv
    rw [hw]
  -- Unique point of SpecR and SpecS
  let ptS : SpecS := ⟨⊥, Ideal.bot_prime⟩
  let ptR : SpecR := ⟨IsLocalRing.maximalIdeal R4, inferInstance⟩
  have hptS_unique : ∀ p : SpecS, p = ptS := fun p => by
    apply PrimeSpectrum.ext
    have hle : p.asIdeal ≤ ⊥ := by
      intro x hx
      fin_cases x
      · exact Ideal.zero_mem ⊥
      · exact absurd (Ideal.eq_top_of_isUnit_mem p.asIdeal hx isUnit_one) p.isPrime.ne_top
    exact le_antisymm hle bot_le
  have hptR_unique : ∀ p : SpecR, p = ptR := fun p => by
    apply PrimeSpectrum.ext
    have h2 : (2 : R4) ∈ p.asIdeal := by
      have h0 : (2 : R4) * 2 ∈ p.asIdeal := by
        have : (2 : R4) * 2 = 0 := by decide
        rw [this]; exact Ideal.zero_mem _
      exact (p.isPrime.mem_or_mem h0).elim id id
    have h3unit : IsUnit (3 : R4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
    have h2notunit : ¬ IsUnit (2 : R4) := by
      rintro ⟨u, hu⟩
      have hmul : (2 : R4) * (2 : R4) * u.inv = 0 := by
        have : (2 : R4) * 2 = 0 := by decide
        rw [this, zero_mul]
      have hmul2 : (2 : R4) * (2 : R4) * u.inv = 2 := by
        rw [← hu, mul_assoc, u.val_inv, mul_one]
      exact (by decide : (2 : R4) ≠ 0) (hmul2.symm.trans hmul)
    ext x
    fin_cases x
    · exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
    · exact ⟨fun h => absurd (Ideal.eq_top_of_isUnit_mem p.asIdeal h isUnit_one) p.isPrime.ne_top,
             fun h => absurd (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
               (IsLocalRing.maximalIdeal.isMaximal R4).ne_top⟩
    · exact ⟨fun _ => (IsLocalRing.mem_maximalIdeal _).mpr h2notunit, fun _ => h2⟩
    · exact ⟨fun h => absurd (Ideal.eq_top_of_isUnit_mem p.asIdeal h h3unit) p.isPrime.ne_top,
             fun h => absurd (Ideal.eq_top_of_isUnit_mem _ h h3unit)
               (IsLocalRing.maximalIdeal.isMaximal R4).ne_top⟩
  -- Identity section of G' and G
  let one' : SpecR ⟶ G' := (η[Over.mk w']).left
  let oneG : SpecS ⟶ GScheme := (η[Over.mk wG]).left
  have honeG_eq : oneG = Spec.map (CommRingCat.ofHom counitAlg.toRingHom) := by
    refine (AlgebraicGeometry.one_spec_asOver_spec_left
      (R := CommRingCat.of S2) (A := CommRingCat.of GCoord)).trans ?_
    exact congrArg (fun h : GCoord →ₐ[S2] S2 => Spec.map (CommRingCat.ofHom h.toRingHom))
      counitAlgHom_eq
  let originG : GScheme := oneG.base ptS
  let e0 : G' := one'.base ptR
  have h_one_pb : (η[Over.mk (pullback.snd w' fφ)]).left ≫ pullback.fst w' fφ = fφ ≫ one' := by
    rw [Over.grpObjMkPullbackSnd_one, Over.comp_left, Category.assoc]
    have hmap : ((Over.pullback fφ).map η[Over.mk w']).left ≫ pullback.fst w' fφ =
        pullback.fst (𝟙 SpecR) fφ ≫ one' := pullback.lift_fst _ _ _
    rw [hmap, ← Category.assoc]
    congr 1
    have hcond : pullback.fst (𝟙 SpecR) fφ = pullback.snd (𝟙 SpecR) fφ ≫ fφ := by
      simpa using pullback.condition (f := 𝟙 SpecR) (g := fφ)
    rw [hcond, ← Category.assoc]
    have hwε : (Functor.LaxMonoidal.ε (Over.pullback fφ)).left ≫ pullback.snd (𝟙 SpecR) fφ = 𝟙 SpecS :=
      Over.w (Functor.LaxMonoidal.ε (Over.pullback fφ))
    rw [hwε]
    exact Category.id_comp fφ
  have honeG_ιG : oneG ≫ ιG = fφ ≫ one' := by
    have h1 : (η[Over.mk wG] ≫ e_inv).left = (η[Over.mk (pullback.snd w' fφ)]).left := by
      congr 1
      exact IsMonHom.one_hom e_inv
    calc oneG ≫ ιG = (oneG ≫ e_inv.left) ≫ pullback.fst w' fφ := by
          simp [ιG, Category.assoc]
      _ = (η[Over.mk (pullback.snd w' fφ)]).left ≫ pullback.fst w' fφ := by
          rw [← h1]; rfl
      _ = fφ ≫ one' := h_one_pb
  -- Show ιG.base originG = e0
  have hιG_origin : ιG.base originG = e0 := by
    have h4 := congrArg (fun m : SpecS ⟶ G' => m.base ptS) honeG_ιG
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h4
    rw [hptR_unique (fφ.base ptS)] at h4
    exact h4
  -- Step A: pick affine open V0 of G' containing e0
  obtain ⟨_, ⟨V0, hV0, rfl⟩, he0_V0, _⟩ :=
    G'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ e0) isOpen_univ
  -- U0 = ιG ⁻¹ᵁ V0 is open in GScheme containing originG
  let U0 : GScheme.Opens := ιG ⁻¹ᵁ V0
  have horig_U0 : originG ∈ U0 := by
    change ιG.base originG ∈ V0
    rw [hιG_origin]; exact he0_V0
  -- Find f ∈ GCoord with originG ∈ basicOpen f ≤ U0
  obtain ⟨_, ⟨f, rfl⟩, horig_f, hf_le_U0⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := GCoord))
      horig_U0
  -- Show counitAlg f = 1
  have hf0 : counitAlg f = 1 := by
    have hmem : f ∉ originG.asIdeal := horig_f
    have hker : originG.asIdeal = RingHom.ker counitAlg.toRingHom := by
      ext a
      change a ∈ (oneG.base ptS).asIdeal ↔ counitAlg a = 0
      rw [honeG_eq]
      exact Ideal.mem_bot
    rw [hker, RingHom.mem_ker] at hmem
    exact S2_eq_one_of_ne_zero hmem
  -- Show ιG is a closed immersion (since φ42 is surjective)
  haveI : IsClosedImmersion fφ :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ42) isSmallExtension_φ42.1
  haveI : IsClosedImmersion (pullback.fst w' fφ) := inferInstance
  haveI : IsIso e_inv.left :=
    ⟨⟨e_hom.left, congrArg (fun u => u.left) he_inv_hom, congrArg (fun u => u.left) he_hom_inv⟩⟩
  haveI : IsClosedImmersion ιG := by
    change IsClosedImmersion (e_inv.left ≫ pullback.fst w' fφ)
    infer_instance
  -- Therefore ιG.app V0 : Γ(G', V0) ⟶ Γ(GScheme, U0) is surjective!
  have hsurj_V0 : Function.Surjective (ιG.app V0).hom :=
    Scheme.Hom.app_surjective ιG V0 hV0
  -- Lift f|_U0 ∈ Γ(GScheme, U0) to f̃ ∈ Γ(G', V0)
  let f_G : Γ(GScheme, ⊤) := (Scheme.ΓSpecIso (.of GCoord)).inv f
  let f_U0 : Γ(GScheme, U0) := GScheme.presheaf.map (homOfLE le_top).op f_G
  obtain ⟨f_tilde, hf_tilde⟩ := hsurj_V0 f_U0
  -- Shrink V0 to V := G'.basicOpen f_tilde (an affine open of G' containing e0!)
  let V : G'.Opens := G'.basicOpen f_tilde
  have hV_le_V0 : V ≤ V0 := G'.basicOpen_le f_tilde
  have hV_aff : IsAffineOpen V := hV0.basicOpen f_tilde
  have hbasic_eq : GScheme.basicOpen f_G = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of GCoord) f
  -- Check ιG ⁻¹ᵁ V = GScheme.basicOpen f_G = basicOpen f!
  have hpre_V : ιG ⁻¹ᵁ V = GScheme.basicOpen f_G := by
    have h1 : ιG ⁻¹ᵁ (G'.basicOpen f_tilde) = GScheme.basicOpen ((ιG.app V0) f_tilde) :=
      Scheme.preimage_basicOpen ιG f_tilde
    rw [h1, hf_tilde]
    have h2 : GScheme.basicOpen f_U0 = U0 ⊓ GScheme.basicOpen f_G :=
      GScheme.basicOpen_res f_G (homOfLE le_top).op
    rw [h2, inf_eq_right]
    intro x hx
    rw [hbasic_eq] at hx
    exact hf_le_U0 hx
  have he0_V : e0 ∈ V := by
    rw [← hιG_origin]
    change originG ∈ ιG ⁻¹ᵁ V
    rw [hpre_V, hbasic_eq]
    exact horig_f
  -- Let B := Γ(G', V), equipped with its R4-algebra structure via w'
  let B : Type := Γ(G', V)
  let algR4B_hom : R4 →+* B :=
    ((Scheme.ΓSpecIso (.of R4)).inv ≫ w'.appLE ⊤ V le_top).hom
  letI : Algebra R4 B := algR4B_hom.toAlgebra
  -- B is formally smooth over R4!
  have hB_smooth : RingHom.Smooth algR4B_hom := by
    have h1 : (w'.appLE ⊤ V le_top).hom.Smooth :=
      w'.smooth_appLE (isAffineOpen_top SpecR) hV_aff le_top
    have h2 : ((Scheme.ΓSpecIso (.of R4)).inv).hom.Smooth :=
      RingHom.Smooth.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R4)).inv)
    exact RingHom.Smooth.comp h2 h1
  haveI : Algebra.Smooth R4 B := RingHom.smooth_algebraMap.mp hB_smooth
  haveI : Algebra.FormallySmooth R4 B := inferInstance
  -- Next: construct π : B →+* Localization.Away f with:
  -- (1) Surjective
  -- (2) ker π ≤ (2)
  -- (3) π ∘ algR4B_hom = algebraMap GCoord (Away f) ∘ algebraMap S2 GCoord ∘ φ42
  haveI : IsLocalization.Away f_G Γ(GScheme, GScheme.basicOpen f_G) :=
    (isAffineOpen_top GScheme).isLocalization_basicOpen f_G
  let eG : GCoord ≃+* Γ(GScheme, ⊤) := (Scheme.ΓSpecIso (.of GCoord)).symm.commRingCatIsoToRingEquiv
  have hfG_eq : eG f = f_G := rfl
  let locEquiv : Γ(GScheme, GScheme.basicOpen f_G) ≃+* Localization.Away f :=
    IsLocalization.ringEquivOfRingEquiv
      (S := Γ(GScheme, GScheme.basicOpen f_G)) (Q := Localization.Away f)
      (M := Submonoid.powers f_G) (T := Submonoid.powers f) eG.symm (by
        ext x
        simp [Submonoid.mem_powers_iff, ← hfG_eq])
  have hwV_fromSpec : hV_aff.fromSpec ≫ w' = Spec.map (CommRingCat.ofHom algR4B_hom) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec w' (isAffineOpen_top SpecR) hV_aff le_top]
    rw [IsAffineOpen.fromSpec_top]
    have hSpecR_iso : SpecR.isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of R4)).inv := by
      simp [SpecR, Scheme.isoSpec_Spec_inv]
    rw [hSpecR_iso, ← Spec.map_comp]
    rfl
  let π_raw : B →+* Γ(GScheme, GScheme.basicOpen f_G) :=
    (ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm)).hom
  let π : B →+* Localization.Away f := locEquiv.toRingHom.comp π_raw
  have hπ_surj : Function.Surjective π := by
    refine locEquiv.surjective.comp ?_
    -- π_raw is ιG.app V composed with eqToHom
    have : π_raw = (GScheme.presheaf.map (eqToHom hpre_V.symm).op).hom.comp (ιG.app V).hom := by
      ext b; rfl
    rw [this]
    exact (ConcreteCategory.bijective_of_isIso
      (GScheme.presheaf.map (eqToHom hpre_V.symm).op)).2.comp
      (Scheme.Hom.app_surjective ιG V hV_aff)
  have hfromSpec_app : ∀ (e : ⊤ ≤ hV_aff.fromSpec ⁻¹ᵁ V),
      hV_aff.fromSpec.appLE V ⊤ e = (Scheme.ΓSpecIso (.of B)).inv := by
    intro e
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_of_le hV_aff V le_rfl]
    simp only [B, Category.assoc]
    rw [← Functor.map_comp]
    have hid : ∀ (h : Opposite.op (⊤ : (Spec Γ(G', V)).Opens) ⟶ Opposite.op ⊤),
        (Spec Γ(G', V)).presheaf.map h = 𝟙 _ := fun h => by
      rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]
    rw [hid, Category.comp_id]
    have hid2 : ∀ (h : Opposite.op V ⟶ Opposite.op V), G'.presheaf.map h = 𝟙 _ := fun h => by
      rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]
    rw [hid2, Category.id_comp]
    try rfl
  have hfromSpec_mem : ∀ y : Spec Γ(G', V), hV_aff.fromSpec y ∈ V := fun y => by
    have hx : hV_aff.fromSpec y ∈ Set.range hV_aff.fromSpec := Set.mem_range_self y
    rw [hV_aff.range_fromSpec] at hx
    exact hx
  have htop_le : (⊤ : (Spec Γ(G', V)).Opens) ≤ hV_aff.fromSpec ⁻¹ᵁ V :=
    fun x _ => hfromSpec_mem x
  -- Prove ker π ≤ (2)
  have hπ_ker : ∀ b : B, π b = 0 → ∃ c : B, b = 2 * c := by
    intro b hb
    let I2 : Ideal B := Ideal.span {(2 : B)}
    let B2 : Type := B ⧸ I2
    let qB2 : B →+* B2 := Ideal.Quotient.mk I2
    have h2B2 : (2 : B2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    let algS2B2 : S2 →+* B2 := ringHomFromS2 h2B2
    have halgS2B2 : algS2B2.comp φ42 = qB2.comp algR4B_hom := by
      ext r
      fin_cases r
      · change algS2B2 (φ42 0) = qB2 (algR4B_hom 0)
        rw [map_zero, map_zero, map_zero, map_zero]
      · change algS2B2 (φ42 1) = qB2 (algR4B_hom 1)
        rw [map_one, map_one, map_one, map_one]
      · change algS2B2 (φ42 2) = qB2 (algR4B_hom 2)
        have hφ2 : φ42 2 = 0 := by decide
        rw [hφ2, map_zero, map_ofNat, map_ofNat, h2B2]
      · change algS2B2 (φ42 3) = qB2 (algR4B_hom 3)
        have hφ3 : φ42 3 = 1 := by decide
        rw [hφ3, map_one, map_ofNat, map_ofNat]
        have h3 : (3 : B2) = 1 + 2 := by norm_num
        rw [h3, h2B2, add_zero]
    let mG' : Spec (.of B2) ⟶ G' := Spec.map (CommRingCat.ofHom qB2) ≫ hV_aff.fromSpec
    have hmG'_w : mG' ≫ w' = Spec.map (CommRingCat.ofHom algS2B2) ≫ fφ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, halgS2B2, CommRingCat.ofHom_comp, Spec.map_comp]
      dsimp [mG']
      rw [Category.assoc]
      exact congrArg (Spec.map (CommRingCat.ofHom qB2) ≫ ·) hwV_fromSpec
    let mPb : Spec (.of B2) ⟶ pullback w' fφ :=
      pullback.lift mG' (Spec.map (CommRingCat.ofHom algS2B2)) hmG'_w
    let mG : Spec (.of B2) ⟶ GScheme := mPb ≫ e_hom.left
    have hmG_ι : mG ≫ ιG = mG' := by
      dsimp [mG, ιG]
      rw [Category.assoc, ← Category.assoc e_hom.left,
        show e_hom.left ≫ e_inv.left = 𝟙 _ from congrArg (fun u => u.left) he_hom_inv,
        Category.id_comp, pullback.lift_fst]
    have hmG'_range : ⊤ ≤ mG' ⁻¹ᵁ V := by
      intro x _
      exact hfromSpec_mem _
    have hmG_range : ⊤ ≤ mG ⁻¹ᵁ GScheme.basicOpen f_G := by
      rw [← hpre_V]
      intro x hx
      have h := congrArg (fun f : Spec (.of B2) ⟶ G' => f.base x) hmG_ι
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h
      change ιG.base (mG.base x) ∈ V
      rw [h]
      exact hmG'_range hx
    have hπ_raw_b : π_raw b = 0 := locEquiv.injective (by simpa [π] using hb)
    have hqB2_b : qB2 b = 0 := by
      have h1 : ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm) ≫
          mG.appLE (GScheme.basicOpen f_G) ⊤ hmG_range =
          mG'.appLE V ⊤ hmG'_range := by
        rw [Scheme.Hom.appLE_comp_appLE]
        congr 1
      have h2 : mG'.appLE V ⊤ hmG'_range =
          (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map (CommRingCat.ofHom qB2)).appTop := by
        dsimp [mG']
        rw [← Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ htop_le le_top]
        rw [hfromSpec_app]
        rfl
      have h3 : (Spec.map (CommRingCat.ofHom qB2)).appTop ≫ (Scheme.ΓSpecIso (.of B2)).hom =
          (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom qB2 := by
        simp [Scheme.ΓSpecIso_naturality]
      have hcomm : (mG.appLE (GScheme.basicOpen f_G) ⊤ hmG_range ≫ (Scheme.ΓSpecIso (.of B2)).hom)
          (π_raw b) = qB2 b := by
        have h4 : (ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm) ≫
            mG.appLE (GScheme.basicOpen f_G) ⊤ hmG_range ≫ (Scheme.ΓSpecIso (.of B2)).hom) =
            CommRingCat.ofHom qB2 := by
          rw [← Category.assoc, h1, h2, Category.assoc, h3, Iso.inv_hom_id_assoc]
        exact congrArg (fun u : Γ(G', V) ⟶ CommRingCat.of B2 => u b) h4
      rw [← hcomm, hπ_raw_b, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hqB2_b
    exact hqB2_b
  -- Lift x, y, u ∈ GCoord to x̃, ỹ, ũ ∈ B via hπ_surj
  obtain ⟨x_tilde, hx_tilde⟩ := hπ_surj (algebraMap GCoord (Localization.Away f) (MvPolynomial.X 0))
  obtain ⟨y_tilde, hy_tilde⟩ := hπ_surj (algebraMap GCoord (Localization.Away f) (MvPolynomial.X 1))
  obtain ⟨u_tilde, hu_tilde⟩ := hπ_surj (algebraMap GCoord (Localization.Away f) (MvPolynomial.X 2))
  -- Define ev_e0 : B →ₐ[R4] S2 via π and Localization.Away f → S2 (extending counitAlg)
  have hf_unit_S2 : IsUnit (counitAlg f) := by rw [hf0]; exact isUnit_one
  let evLoc : Localization.Away f →+* S2 :=
    IsLocalization.Away.lift f (g := counitAlg.toRingHom) hf_unit_S2
  let ev_e0_ring : B →+* S2 := evLoc.comp π
  have hev_R4 : ev_e0_ring.comp algR4B_hom = φ42 := by
    ext r
    fin_cases r
    · change ev_e0_ring (algR4B_hom 0) = φ42 0
      rw [map_zero, map_zero, map_zero]
    · change ev_e0_ring (algR4B_hom 1) = φ42 1
      rw [map_one, map_one, map_one]
    · change ev_e0_ring (algR4B_hom 2) = φ42 2
      have hφ2 : φ42 2 = 0 := by decide
      rw [hφ2, map_ofNat, map_ofNat, two_eq_zero_S2]
    · change ev_e0_ring (algR4B_hom 3) = φ42 3
      have hφ3 : φ42 3 = 1 := by decide
      rw [hφ3, map_ofNat, map_ofNat]
      decide
  let ev_e0 : B →ₐ[R4] S2 :=
    { ev_e0_ring with
      commutes' := fun r => congrArg (fun g : R4 →+* S2 => g r) hev_R4 }
  have hev_e0_spec : Spec.map (CommRingCat.ofHom ev_e0.toRingHom) ≫ hV_aff.fromSpec = fφ ≫ one' := by
    have hU_aff : IsAffineOpen (GScheme.basicOpen f_G) := (isAffineOpen_top GScheme).basicOpen f_G
    have hfac : Spec.map (ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm)) ≫
        hV_aff.fromSpec = hU_aff.fromSpec ≫ ιG :=
      IsAffineOpen.SpecMap_appLE_fromSpec ιG hV_aff hU_aff (le_of_eq hpre_V.symm)
    have hsplit : Spec.map (CommRingCat.ofHom ev_e0.toRingHom) =
        Spec.map (CommRingCat.ofHom (evLoc.comp locEquiv.toRingHom)) ≫
        Spec.map (ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm)) := by
      rw [← Spec.map_comp]
      rfl
    rw [hsplit, Category.assoc, hfac, ← Category.assoc, ← honeG_ιG]
    congr 1
    -- Show Spec.map (evLoc ∘ locEquiv) ≫ hU_aff.fromSpec = oneG!
    have hU_from : hU_aff.fromSpec ≫ GScheme.toSpecΓ =
        Spec.map (GScheme.presheaf.map (homOfLE le_top).op) :=
      IsAffineOpen.fromSpec_toSpecΓ hU_aff
    haveI : IsIso GScheme.toSpecΓ := inferInstance
    rw [← cancel_mono GScheme.toSpecΓ, Category.assoc, hU_from, ← Spec.map_comp]
    rw [honeG_eq]
    have hG_toSpec : GScheme.toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of GCoord)).hom := by
      simp [GScheme, Scheme.isoSpec_Spec_hom]
    rw [hG_toSpec, ← Spec.map_comp]
    congr 1
    ext g
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom]
    have hres : locEquiv (GScheme.presheaf.map (homOfLE le_top).op g) =
        algebraMap GCoord (Localization.Away f) (eG.symm g) := by
      simp [locEquiv, IsLocalization.ringEquivOfRingEquiv_eq, eG]
      exact IsLocalization.map_eq _ g
    change evLoc (locEquiv (GScheme.presheaf.map (homOfLE le_top).op g)) = _
    rw [hres]
    exact IsLocalization.Away.lift_eq f hf_unit_S2 (eG.symm g)
  let mB : Ideal B := RingHom.ker ev_e0.toRingHom
  -- Check characterization of mB for surj_mod_pow_five
  have hmB_eq : ∀ b : B, b ∈ mB ↔
      ∃ q : GCoord, ∃ k : ℕ, counitAlg q = 0 ∧
        π b = IsLocalization.mk' (Localization.Away f) q (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) := by
    intro b
    constructor
    · intro hb
      obtain ⟨⟨q, ⟨s, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) (π b)
      refine ⟨q, k, ?_, hmk.symm⟩
      have h0 : evLoc (π b) = 0 := hb
      rw [← hmk] at h0
      have hmul := IsLocalization.mk'_spec' (Localization.Away f) q
        (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
      have h1 := congrArg evLoc hmul
      simp only [map_mul, h0, mul_zero, evLoc, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    · rintro ⟨q, k, hq, hπb⟩
      change evLoc (π b) = 0
      rw [hπb]
      have hmul := IsLocalization.mk'_spec' (Localization.Away f) q
        (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
      have h1 := congrArg evLoc hmul
      simp only [map_mul, evLoc, IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_pow, hf0, one_pow, mul_one] at h1
      rw [one_mul, hq] at h1
      exact h1
  -- Now construct A1 := MvPolynomial (Fin 3) R4 ⧸ M1^5
  let locToA1S :=
    IsLocalization.Away.lift (S := Localization.Away f) (P := A1 ⧸ I2_A1) (g := mapG_A1S) f (hf_unit_A1S f hf0)
  let ψbar_ring : B →+* A1 ⧸ I2_A1 := locToA1S.comp π
  have hψbar_R4 : ψbar_ring.comp algR4B_hom = (redA1.comp (Algebra.ofId R4 A1)).toRingHom := by
    ext r
    fin_cases r
    · change ψbar_ring (algR4B_hom 0) = redA1 (algebraMap R4 A1 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    · change ψbar_ring (algR4B_hom 1) = redA1 (algebraMap R4 A1 1)
      rw [map_one, map_one, map_one, map_one]
    · change ψbar_ring (algR4B_hom 2) = redA1 (algebraMap R4 A1 2)
      rw [map_ofNat, map_ofNat, map_ofNat, map_ofNat, h2A1S]
    · change ψbar_ring (algR4B_hom 3) = redA1 (algebraMap R4 A1 3)
      rw [map_ofNat, map_ofNat, map_ofNat, map_ofNat]
  let ψbar : B →ₐ[R4] A1 ⧸ I2_A1 :=
    { ψbar_ring with
      commutes' := fun r => congrArg (fun g : R4 →+* A1 ⧸ I2_A1 => g r) hψbar_R4 }
  -- Use Algebra.FormallySmooth R4 B to lift ψbar to ψ : B →ₐ[R4] A1!
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective (R := R4) (A := B) (I := I2_A1)
    hI2_A1_sq ψbar
  -- Adjust x_tilde, y_tilde, u_tilde so that ψ(x') = qA1(X 0), ψ(y') = qA1(X 1), ψ(u') = qA1(X 2)!
  have hψ_diff : ∀ (b : B) (i : Fin 3),
      π b = algebraMap GCoord (Localization.Away f) (MvPolynomial.X i) →
      ∃ h : MvPolynomial (Fin 3) R4, ψ b - qA1 (MvPolynomial.X i) = 2 * qA1 h := by
    intro b i hb
    have hred : redA1 (ψ b - qA1 (MvPolynomial.X i)) = 0 := by
      rw [map_sub]
      have h1 : redA1 (ψ b) = ψbar b := AlgHom.congr_fun hψ b
      rw [h1]
      change locToA1S (π b) - redA1 (qA1 (MvPolynomial.X i)) = 0
      rw [hb, IsLocalization.Away.lift_eq]
      simp [mapG_A1S]
    have hred2 : ψ b - qA1 (MvPolynomial.X i) ∈ I2_A1 := Ideal.Quotient.eq_zero_iff_mem.mp hred
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hred2
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨h, hc⟩
  obtain ⟨h0, hh0⟩ := hψ_diff x_tilde 0 hx_tilde
  obtain ⟨h1, hh1⟩ := hψ_diff y_tilde 1 hy_tilde
  obtain ⟨h2, hh2⟩ := hψ_diff u_tilde 2 hu_tilde
  let x' : B := x_tilde - 2 * MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde] h0
  let y' : B := y_tilde - 2 * MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde] h1
  let u' : B := u_tilde - 2 * MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde] h2
  have hπ_two : ∀ b : B, π (2 * b) = 0 := fun b => by
    rw [map_mul, map_ofNat]
    have h2loc : (2 : Localization.Away f) = 0 := by
      have := map_natCast (algebraMap S2 (Localization.Away f)) 2
      simpa [two_eq_zero_S2] using this.symm
    rw [h2loc, zero_mul]
  have hx' : π x' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 0) := by
    simp [x', map_sub, hπ_two, hx_tilde]
  have hy' : π y' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 1) := by
    simp [y', map_sub, hπ_two, hy_tilde]
  have hu' : π u' = algebraMap GCoord (Localization.Away f) (MvPolynomial.X 2) := by
    simp [u', map_sub, hπ_two, hu_tilde]
  have h4A1 : (4 : A1) = 0 := by
    have h4 : (4 : R4) = 0 := by decide
    have := congrArg (algebraMap R4 A1) h4
    rwa [map_ofNat, map_zero] at this
  have h2_aeval_ψ : ∀ h : MvPolynomial (Fin 3) R4,
      (2 : A1) * ψ (MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde] h) = 2 * qA1 h := by
    intro h
    have hcomp : ψ.comp (MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde]) =
        MvPolynomial.aeval ![ψ x_tilde, ψ y_tilde, ψ u_tilde] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    change (2 : A1) * (ψ.comp (MvPolynomial.aeval ![x_tilde, y_tilde, u_tilde])) h = 2 * qA1 h
    rw [hcomp]
    induction h using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.aeval_C, AlgHom.commutes]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      have hxi : ∃ c : A1, ![ψ x_tilde, ψ y_tilde, ψ u_tilde] i = qA1 (MvPolynomial.X i) + 2 * c := by
        fin_cases i
        · exact ⟨qA1 h0, by simp; linear_combination hh0⟩
        · exact ⟨qA1 h1, by simp; linear_combination hh1⟩
        · exact ⟨qA1 h2, by simp; linear_combination hh2⟩
      obtain ⟨c, hc⟩ := hxi
      rw [← mul_assoc, hp, hc]
      calc 2 * qA1 p * (qA1 (MvPolynomial.X i) + 2 * c)
          = 2 * (qA1 p * qA1 (MvPolynomial.X i)) + 4 * (qA1 p * c) := by ring
        _ = 2 * (qA1 p * qA1 (MvPolynomial.X i)) := by rw [h4A1, zero_mul, add_zero]
  have hψx' : ψ x' = qA1 (MvPolynomial.X 0) := by
    simp only [x', map_sub, map_mul, map_ofNat, h2_aeval_ψ]
    linear_combination hh0
  have hψy' : ψ y' = qA1 (MvPolynomial.X 1) := by
    simp only [y', map_sub, map_mul, map_ofNat, h2_aeval_ψ]
    linear_combination hh1
  have hψu' : ψ u' = qA1 (MvPolynomial.X 2) := by
    simp only [u', map_sub, map_mul, map_ofNat, h2_aeval_ψ]
    linear_combination hh2
  -- Key Lemma 1 for (x', y', u')!
  have hsurj5 : ∀ b : B, ∃ p : MvPolynomial (Fin 3) R4,
      b - MvPolynomial.aeval ![x', y', u'] p ∈ mB ^ 5 :=
    surj_mod_pow_five f hf0 π hπ_surj hπ_ker x' y' u' hx' hy' hu' mB hmB_eq
  -- Now set up the functor of points K(A) for any R4-algebra A with q : A →ₐ[R4] S2
  -- whose kernel M satisfies M^5 = ⊥!
  -- Given (A, q, hM5):
  -- Every g : Over.mk (Spec.map (algebraMap R4 A)) ⟶ Over.mk w' with Spec.map q ≫ g = 1
  -- factors uniquely through V.toScheme ≅ Spec B, giving g* : B →ₐ[R4] A with q ∘ g* = ev_e0!
  have hone_w : one' ≫ w' = 𝟙 SpecR := Over.w (η[Over.mk w'])
  let specOver (A : Type) [CommRing A] [Algebra R4 A] : Over SpecR :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R4 A)))
  -- Map from (B →ₐ[R4] A) to (specOver A ⟶ Over.mk w')
  let toPoint {A : Type} [CommRing A] [Algebra R4 A] (α : B →ₐ[R4] A) :
      specOver A ⟶ Over.mk w' :=
    Over.homMk (Spec.map (CommRingCat.ofHom α.toRingHom) ≫ hV_aff.isoSpec.inv ≫ V.ι) (by
      rw [Category.assoc]
      change Spec.map (CommRingCat.ofHom α.toRingHom) ≫ (hV_aff.fromSpec ≫ w') = _
      rw [hwV_fromSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact α.comp_algebraMap)
  -- E_A(a, b, c) for a, b, c ∈ ker q where (ker q)^5 = ⊥
  let E_hom {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (a b c : A) (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) : B →ₐ[R4] A :=
    (liftA1 q hM5 a b c ha hb hc).comp ψ
  let E_pt {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (a b c : A) (ha : q a = 0) (hb : q b = 0) (hc : q c = 0) :
      specOver A ⟶ Over.mk w' :=
    toPoint (E_hom q hM5 a b c ha hb hc)
  -- Check E_hom evaluates (x', y', u') to (a, b, c)!
  have hE_coords : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (a b c : A) (ha : q a = 0) (hb : q b = 0) (hc : q c = 0),
      E_hom q hM5 a b c ha hb hc x' = a ∧
      E_hom q hM5 a b c ha hb hc y' = b ∧
      E_hom q hM5 a b c ha hb hc u' = c := by
    intro A _ _ q hM5 a b c ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · change liftA1 q hM5 a b c ha hb hc (ψ x') = a
      rw [hψx', liftA1_qA1]
      simp
    · change liftA1 q hM5 a b c ha hb hc (ψ y') = b
      rw [hψy', liftA1_qA1]
      simp
    · change liftA1 q hM5 a b c ha hb hc (ψ u') = c
      rw [hψu', liftA1_qA1]
      simp
  -- Extract from any centered point g : specOver A ⟶ Over.mk w' its B →ₐ[R4] A!
  have hcentered_factor : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (g : specOver A ⟶ Over.mk w'),
      (Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R4 A)) = Spec.map (CommRingCat.ofHom φ42)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; exact q.comp_algebraMap) : Over.mk fφ ⟶ specOver A) ≫ g =
      Over.homMk (fφ ≫ one') (by
        rw [Category.assoc]
        exact (congrArg (fφ ≫ ·) hone_w).trans (Category.comp_id fφ)) →
      ∃ α : B →ₐ[R4] A, toPoint α = g ∧ q.comp α = ev_e0 := by
    intro A _ _ q hM5 g hq_g
    -- Every prime ideal of A equals ker q (since (ker q)^5 = ⊥ and ker q is maximal)
    have hM_max : (RingHom.ker q.toRingHom).IsMaximal := by
      have hsurj : Function.Surjective q.toRingHom := fun s => by
        obtain ⟨r, rfl⟩ := isSmallExtension_φ42.1 s
        exact ⟨algebraMap R4 A r, q.commutes r⟩
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : IsField S2 := Field.toIsField S2
      exact RingHom.ker_isMaximal_of_surjective q.toRingHom hsurj
    have hprime_unique : ∀ p : Spec (.of A), p = ⟨RingHom.ker q.toRingHom, hM_max.isPrime⟩ := by
      intro p
      apply PrimeSpectrum.ext
      have hle : RingHom.ker q.toRingHom ≤ p.asIdeal := by
        have hpow : (RingHom.ker q.toRingHom) ^ 5 ≤ p.asIdeal := by rw [hM5]; exact bot_le
        exact p.isPrime.le_of_pow_le hpow
      exact (hM_max.eq_of_le p.isPrime.ne_top hle).symm
    -- Range of g.left lies in V!
    have hrange : Set.range g.left ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      rw [hprime_unique p]
      have hpt : (Spec.map (CommRingCat.ofHom q.toRingHom)) ptS =
          ⟨RingHom.ker q.toRingHom, hM_max.isPrime⟩ := by
        apply PrimeSpectrum.ext
        exact (RingHom.ker_eq_comap_bot q.toRingHom).symm
      rw [← hpt]
      have h : g.left ((Spec.map (CommRingCat.ofHom q.toRingHom)) ptS) = one' (fφ ptS) :=
        congrArg (fun m : Over.mk fφ ⟶ Over.mk w' => m.left ptS) hq_g
      rw [h, hptR_unique (fφ ptS)]
      exact he0_V
    -- Lift g.left through V.ι : V.toScheme ⟶ G'
    let gV : Spec (.of A) ⟶ V.toScheme := IsOpenImmersion.lift V.ι g.left hrange
    have hgV : gV ≫ V.ι = g.left := IsOpenImmersion.lift_fac V.ι g.left hrange
    let gSpec : Spec (.of A) ⟶ Spec (.of B) := gV ≫ hV_aff.isoSpec.hom
    let α_ring : B →+* A := (Spec.preimage gSpec).hom
    have hα_spec : Spec.map (CommRingCat.ofHom α_ring) = gSpec := Spec.map_preimage gSpec
    have hα_R4 : α_ring.comp algR4B_hom = algebraMap R4 A := by
      have hcat : CommRingCat.ofHom algR4B_hom ≫ CommRingCat.ofHom α_ring =
          CommRingCat.ofHom (algebraMap R4 A) := by
        apply Spec.map_injective
        rw [Spec.map_comp, hα_spec]
        change (gV ≫ hV_aff.isoSpec.hom) ≫ Spec.map (CommRingCat.ofHom algR4B_hom) = _
        have hwV : hV_aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom algR4B_hom) = V.ι ≫ w' := by
          rw [← hwV_fromSpec, ← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
        rw [Category.assoc, hwV, ← Category.assoc, hgV]
        exact Over.w g
      exact congrArg CommRingCat.Hom.hom hcat
    let α : B →ₐ[R4] A :=
      { α_ring with
        commutes' := fun r => congrArg (fun u : R4 →+* A => u r) hα_R4 }
    refine ⟨α, ?_, ?_⟩
    · ext1
      change Spec.map (CommRingCat.ofHom α_ring) ≫ hV_aff.isoSpec.inv ≫ V.ι = g.left
      rw [hα_spec]
      change (gV ≫ hV_aff.isoSpec.hom) ≫ hV_aff.isoSpec.inv ≫ V.ι = g.left
      rw [Category.assoc, Iso.hom_inv_id_assoc, hgV]
    · -- Show q.comp α = ev_e0 by showing both give the same Spec S2 ⟶ V.toScheme ⟶ G'
      have hcat : CommRingCat.ofHom (q.comp α).toRingHom =
          CommRingCat.ofHom ev_e0.toRingHom := by
        apply Spec.map_injective
        haveI hmono : Mono (hV_aff.isoSpec.inv ≫ V.ι) := inferInstance
        rw [← cancel_mono (hV_aff.isoSpec.inv ≫ V.ι)]
        have hlhs : Spec.map (CommRingCat.ofHom (q.comp α).toRingHom) ≫
            hV_aff.isoSpec.inv ≫ V.ι = fφ ≫ one' := by
          change Spec.map (CommRingCat.ofHom α_ring ≫ CommRingCat.ofHom q.toRingHom) ≫
            hV_aff.isoSpec.inv ≫ V.ι = fφ ≫ one'
          rw [Spec.map_comp, Category.assoc, hα_spec]
          change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
            (gV ≫ hV_aff.isoSpec.hom) ≫ hV_aff.isoSpec.inv ≫ V.ι = fφ ≫ one'
          rw [Category.assoc, Iso.hom_inv_id_assoc, hgV]
          exact congrArg (fun m => m.left) hq_g
        have hrhs : Spec.map (CommRingCat.ofHom ev_e0.toRingHom) ≫
            hV_aff.isoSpec.inv ≫ V.ι = fφ ≫ one' := hev_e0_spec
        rw [hlhs, hrhs]
      exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom hcat)
  -- Uniqueness: if α₁ α₂ : B →ₐ[R4] A both satisfy q ∘ αᵢ = ev_e0 and agree on (x', y', u'),
  -- then α₁ = α₂!
  have huniq : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (α₁ α₂ : B →ₐ[R4] A),
      q.comp α₁ = ev_e0 → q.comp α₂ = ev_e0 →
      α₁ x' = α₂ x' → α₁ y' = α₂ y' → α₁ u' = α₂ u' → α₁ = α₂ := by
    intro A _ _ q hM5 α₁ α₂ hq1 hq2 hx hy hu
    have hkill : ∀ (α : B →ₐ[R4] A), q.comp α = ev_e0 → ∀ m ∈ mB ^ 5, α m = 0 := by
      intro α hqα m hm
      have hmaps : mB ≤ (RingHom.ker q.toRingHom).comap α.toRingHom := by
        intro b hb
        change q (α b) = 0
        have := AlgHom.congr_fun hqα b
        exact this.trans hb
      have hpow : mB ^ 5 ≤ ((RingHom.ker q.toRingHom) ^ 5).comap α.toRingHom :=
        (Ideal.pow_right_mono hmaps 5).trans (Ideal.le_comap_pow _ _)
      have := hpow hm
      rw [hM5] at this
      exact this
    ext b
    obtain ⟨p, hp⟩ := hsurj5 b
    have h1 := hkill α₁ hq1 _ hp
    have h2 := hkill α₂ hq2 _ hp
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]
    have haeval : α₁.comp (MvPolynomial.aeval ![x', y', u']) =
        α₂.comp (MvPolynomial.aeval ![x', y', u']) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [hx, hy, hu]
    exact AlgHom.congr_fun haeval p
  -- Check that toPoint (E_hom ...) is centered!
  have hE_centered : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (a b c : A) (ha : q a = 0) (hb : q b = 0) (hc : q c = 0),
      q.comp (E_hom q hM5 a b c ha hb hc) = ev_e0 := by
    intro A _ _ q hM5 a b c ha hb hc
    ext x
    -- q ∘ E_hom factors through A ⧸ (2) and matches ev_e0!
    -- Specifically, q (E_hom x) = q (lift_abc (ψ x)).
    -- Since q kills 2, q ∘ lift_abc factors through redA1 : A1 → A1 ⧸ I2_A1,
    -- so q (lift_abc (ψ x)) depends only on redA1 (ψ x) = ψbar x = locToA1S (π x)!
    have hq2 : q 2 = 0 := by rw [map_ofNat]; exact two_eq_zero_S2
    let q_bar : A1 ⧸ I2_A1 →+* S2 :=
      Ideal.Quotient.lift I2_A1 (q.toRingHom.comp (liftA1 q hM5 a b c ha hb hc).toRingHom)
        (by
          intro y hy
          obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
          change q (liftA1 q hM5 a b c ha hb hc (2 * z)) = 0
          rw [map_mul, map_mul, map_ofNat, hq2, zero_mul])
    have hqE : q (E_hom q hM5 a b c ha hb hc x) = q_bar (ψbar x) := by
      rw [← AlgHom.congr_fun hψ x]
      rfl
    rw [AlgHom.comp_apply, hqE]
    change q_bar (locToA1S (π x)) = evLoc (π x)
    have hcore : q_bar.comp mapG_A1S = counitAlg.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro s
        exact RingHom.congr_fun (RingHom.ext_zmod ((q_bar.comp mapG_A1S).comp MvPolynomial.C)
          (counitAlg.toRingHom.comp MvPolynomial.C)) s
      · intro i
        change q_bar (mapG_A1S (MvPolynomial.X i)) = counitAlg (MvPolynomial.X i)
        rw [mapG_A1S_X, counitAlg_X]
        change q (liftA1 q hM5 a b c ha hb hc (qA1 (MvPolynomial.X i))) = 0
        rw [liftA1_qA1, MvPolynomial.aeval_X]
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
    have hagree : q_bar.comp locToA1S = evLoc := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      apply RingHom.ext
      intro g
      change q_bar (locToA1S (algebraMap GCoord (Localization.Away f) g)) =
        evLoc (algebraMap GCoord (Localization.Away f) g)
      have h1 : locToA1S (algebraMap GCoord (Localization.Away f) g) = mapG_A1S g :=
        IsLocalization.Away.lift_eq f (hf_unit_A1S f hf0) g
      have h2 : evLoc (algebraMap GCoord (Localization.Away f) g) = counitAlg.toRingHom g :=
        IsLocalization.Away.lift_eq f hf_unit_S2 g
      rw [h1, h2]
      exact RingHom.congr_fun hcore g
    exact RingHom.congr_fun hagree (π x)
  -- Now take A2 := MvPolynomial (Fin 6) R4 ⧸ M2^5!
  let gA2_1 : specOver A2 ⟶ Over.mk w' :=
    E_pt evA2 hM2_5 (qA2 (MvPolynomial.X 0)) (qA2 (MvPolynomial.X 1)) (qA2 (MvPolynomial.X 2))
      (hqX 0) (hqX 1) (hqX 2)
  let gA2_2 : specOver A2 ⟶ Over.mk w' :=
    E_pt evA2 hM2_5 (qA2 (MvPolynomial.X 3)) (qA2 (MvPolynomial.X 4)) (qA2 (MvPolynomial.X 5))
      (hqX 3) (hqX 4) (hqX 5)
  let gA2_prod : specOver A2 ⟶ Over.mk w' := gA2_1 * gA2_2
  -- Show gA2_prod is centered!
  have hcentered_mul : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (g1 g2 : specOver A ⟶ Over.mk w'),
      let sq : Over.mk fφ ⟶ specOver A := Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R4 A)) = Spec.map (CommRingCat.ofHom φ42)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; exact q.comp_algebraMap)
      let oneS : Over.mk fφ ⟶ Over.mk w' :=
        Over.homMk (fφ ≫ one') (by
        rw [Category.assoc]
        exact (congrArg (fφ ≫ ·) hone_w).trans (Category.comp_id fφ))
      sq ≫ g1 = oneS → sq ≫ g2 = oneS → sq ≫ (g1 * g2) = oneS := by
    intro A _ _ q g1 g2 sq oneS h1 h2
    rw [MonObj.comp_mul, h1, h2]
    have honeS_eq : oneS = 1 := by
      ext1
      dsimp [oneS, Hom.one_def, one']
      simp [toUnit_unique]
    rw [honeS_eq, mul_one]
  have htoPoint_centered : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (α : B →ₐ[R4] A), q.comp α = ev_e0 →
      (Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R4 A)) = Spec.map (CommRingCat.ofHom φ42)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; exact q.comp_algebraMap) :
        Over.mk fφ ⟶ specOver A) ≫ toPoint α =
      Over.homMk (fφ ≫ one') (by
        rw [Category.assoc]
        exact (congrArg (fφ ≫ ·) hone_w).trans (Category.comp_id fφ)) := by
    intro A _ _ q α hqα
    ext1
    change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫ hV_aff.fromSpec = fφ ≫ one'
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom α.toRingHom ≫ CommRingCat.ofHom q.toRingHom =
        CommRingCat.ofHom ev_e0.toRingHom :=
      congrArg (fun h : B →ₐ[R4] S2 => CommRingCat.ofHom h.toRingHom) hqα
    rw [hcomp]
    exact hev_e0_spec
  obtain ⟨α_prod, hα_prod, hα_prod_q⟩ := hcentered_factor evA2 hM2_5 gA2_prod
    (hcentered_mul evA2 gA2_1 gA2_2
      (htoPoint_centered evA2 _ (hE_centered evA2 hM2_5 _ _ _ _ _ _))
      (htoPoint_centered evA2 _ (hE_centered evA2 hM2_5 _ _ _ _ _ _)))
  -- Lift α_prod x', α_prod y', α_prod u' from A2 to Poly6!
  obtain ⟨PX, hPX⟩ := Ideal.Quotient.mk_surjective (α_prod x')
  have hPX' : qA2 PX = α_prod x' := hPX
  obtain ⟨PY, hPY⟩ := Ideal.Quotient.mk_surjective (α_prod y')
  have hPY' : qA2 PY = α_prod y' := hPY
  obtain ⟨PU, hPU⟩ := Ideal.Quotient.mk_surjective (α_prod u')
  have hPU' : qA2 PU = α_prod u' := hPU
  -- Reduce mod 2 to compare with the group law of GScheme on A2 ⧸ (2)!
  let specA2S_S : Over SpecS := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S2 A2S)))
  have hcS : Spec.map (CommRingCat.ofHom redA2.toRingHom) ≫ (specOver A2).hom =
      Spec.map (CommRingCat.ofHom (algebraMap S2 A2S)) ≫ fφ := by
    change Spec.map (CommRingCat.ofHom redA2.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R4 A2)) =
      Spec.map (CommRingCat.ofHom (algebraMap S2 A2S)) ≫ Spec.map (CommRingCat.ofHom φ42)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h : R4 →+* A2S => Spec.map (CommRingCat.ofHom h))
      (RingHom.ext fun r => (hredA2_S2 r).symm)
  let cS : specA2S_S ⟶ (Over.pullback fφ).obj (specOver A2) :=
    Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom redA2.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S2 A2S))) hcS) (pullback.lift_snd _ _ _)
  let liftToG (g : specOver A2 ⟶ Over.mk w') : specA2S_S ⟶ Over.mk wG :=
    cS ≫ ((Over.pullback fφ).map g :
      (Over.pullback fφ).obj (specOver A2) ⟶ Over.mk (pullback.snd w' fφ)) ≫ e_hom
  have hliftToG_mul : ∀ g1 g2 : specOver A2 ⟶ Over.mk w',
      liftToG (g1 * g2) = liftToG g1 * liftToG g2 := by
    intro g1 g2
    let m1 : (Over.pullback fφ).obj (specOver A2) ⟶ Over.mk (pullback.snd w' fφ) :=
      (Over.pullback fφ).map g1
    let m2 : (Over.pullback fφ).obj (specOver A2) ⟶ Over.mk (pullback.snd w' fφ) :=
      (Over.pullback fφ).map g2
    let m12 : (Over.pullback fφ).obj (specOver A2) ⟶ Over.mk (pullback.snd w' fφ) :=
      (Over.pullback fφ).map (g1 * g2)
    have hF : m12 = m1 * m2 := Functor.map_mul (Over.pullback fφ) g1 g2
    exact (congrArg (fun t => cS ≫ t ≫ e_hom) hF).trans
      ((congrArg (cS ≫ ·) (MonObj.mul_comp m1 m2 e_hom)).trans (MonObj.comp_mul cS _ _))
  have hliftToG_toPoint : ∀ (α : B →ₐ[R4] A2) (i : Fin 3) (b : B),
      π b = algebraMap GCoord (Localization.Away f) (MvPolynomial.X i) →
      ((Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG (toPoint α))).ofConv (MvPolynomial.X i) = redA2 (α b) := by
    intro α i b hb
    -- Check that liftToG (toPoint α) composed with ιG equals Spec.map (redA2 ∘ α) ≫ isoSpec.inv ≫ V.ι
    have hcomp_ι : (liftToG (toPoint α)).left ≫ ιG =
        Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom) ≫ hV_aff.fromSpec := by
      have h1 : e_hom.left ≫ e_inv.left = 𝟙 _ := congrArg (fun u => u.left) he_hom_inv
      have h2 : ((Over.pullback fφ).map (toPoint α)).left ≫ pullback.fst w' fφ =
          pullback.fst (specOver A2).hom fφ ≫ (toPoint α).left := pullback.lift_fst _ _ _
      have h3 : cS.left ≫ pullback.fst (specOver A2).hom fφ =
          Spec.map (CommRingCat.ofHom redA2.toRingHom) := pullback.lift_fst _ _ _
      have h1' : e_hom.left ≫ e_inv.left ≫ pullback.fst w' fφ = pullback.fst w' fφ := by
        rw [← Category.assoc, h1]
        exact Category.id_comp _
      change (cS.left ≫ ((Over.pullback fφ).map (toPoint α)).left ≫ e_hom.left) ≫
        e_inv.left ≫ pullback.fst w' fφ = _
      rw [Category.assoc, Category.assoc, h1', h2, ← Category.assoc, h3]
      change Spec.map (CommRingCat.ofHom redA2.toRingHom) ≫
        Spec.map (CommRingCat.ofHom α.toRingHom) ≫ hV_aff.fromSpec = _
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    -- Let gam : GCoord →ₐ[S2] A2S be (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG (toPoint α))
    let gam := ((Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG (toPoint α))).ofConv
    have hgam_spec : Spec.map (CommRingCat.ofHom gam.toRingHom) = (liftToG (toPoint α)).left := by
      have := (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).apply_symm_apply (liftToG (toPoint α))
      exact congrArg (fun u => u.left) this
    have hrange_V : ⊤ ≤ (Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom) ≫ hV_aff.fromSpec) ⁻¹ᵁ V := by
      intro p _
      exact hfromSpec_mem _
    have hrange_gam : ⊤ ≤ (liftToG (toPoint α)).left ⁻¹ᵁ GScheme.basicOpen f_G := by
      rw [← hpre_V]
      intro p hp
      change ιG.base ((liftToG (toPoint α)).left.base p) ∈ V
      have h := congrArg (fun m : Spec (.of A2S) ⟶ G' => m.base p) hcomp_ι
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h
      rw [h]
      exact hrange_V hp
    have hπb_eq : π_raw b = GScheme.presheaf.map (homOfLE le_top).op (eG (MvPolynomial.X i)) := by
      apply locEquiv.injective
      change π b = locEquiv (GScheme.presheaf.map (homOfLE le_top).op (eG (MvPolynomial.X i)))
      rw [hb]
      simp [locEquiv, IsLocalization.ringEquivOfRingEquiv_eq, eG]
      exact ((IsLocalization.map_eq _ (eG (MvPolynomial.X i))).trans
        (congrArg (algebraMap GCoord (Localization.Away f))
          (eG.symm_apply_apply (MvPolynomial.X i)))).symm
    have h1 : ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm) ≫
        (liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam =
        (Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom) ≫ hV_aff.fromSpec).appLE V ⊤ hrange_V := by
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 1
    have h2 : (Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom) ≫ hV_aff.fromSpec).appLE V ⊤ hrange_V =
        (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom)).appTop := by
      rw [← Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ htop_le le_top]
      rw [hfromSpec_app]
      rfl
    have h3 : (Spec.map (CommRingCat.ofHom (redA2.comp α).toRingHom)).appTop ≫
        (Scheme.ΓSpecIso (.of A2S)).hom =
        (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom (redA2.comp α).toRingHom := by
      simp [Scheme.ΓSpecIso_naturality]
    have h4 : ((liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam ≫
        (Scheme.ΓSpecIso (.of A2S)).hom) (π_raw b) = redA2 (α b) := by
      have hcomp := congrArg (fun u : Γ(G', V) ⟶ CommRingCat.of A2S => u b) (show
          ιG.appLE V (GScheme.basicOpen f_G) (le_of_eq hpre_V.symm) ≫
            (liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam ≫
            (Scheme.ΓSpecIso (.of A2S)).hom =
          CommRingCat.ofHom (redA2.comp α).toRingHom by
        rw [← Category.assoc, h1, h2, Category.assoc, h3, Iso.inv_hom_id_assoc])
      exact hcomp
    have h5 : ((liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam ≫
        (Scheme.ΓSpecIso (.of A2S)).hom)
        (GScheme.presheaf.map (homOfLE le_top).op (eG (MvPolynomial.X i))) =
        gam (MvPolynomial.X i) := by
      have hmap : GScheme.presheaf.map (homOfLE le_top).op ≫
          (liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam =
          (liftToG (toPoint α)).left.appTop := by
        rw [Scheme.Hom.map_appLE]
        rfl
      have hnat : (liftToG (toPoint α)).left.appTop ≫ (Scheme.ΓSpecIso (.of A2S)).hom =
          (Scheme.ΓSpecIso (.of GCoord)).hom ≫ CommRingCat.ofHom gam.toRingHom := by
        rw [← hgam_spec]
        simp [Scheme.ΓSpecIso_naturality]
      have htot := congrArg (fun u : Γ(GScheme, ⊤) ⟶ CommRingCat.of A2S => u (eG (MvPolynomial.X i)))
        (show GScheme.presheaf.map (homOfLE le_top).op ≫
            (liftToG (toPoint α)).left.appLE (GScheme.basicOpen f_G) ⊤ hrange_gam ≫
            (Scheme.ΓSpecIso (.of A2S)).hom =
            (Scheme.ΓSpecIso (.of GCoord)).hom ≫ CommRingCat.ofHom gam.toRingHom by
          rw [← Category.assoc, hmap, hnat])
      have hX : (Scheme.ΓSpecIso (.of GCoord)).hom (eG (MvPolynomial.X i)) =
          MvPolynomial.X i := eG.symm_apply_apply (MvPolynomial.X i)
      exact htot.trans (congrArg gam hX)
    rw [← h5, ← hπb_eq, h4]
  -- Apply hliftToG_mul to gA2_prod = gA2_1 * gA2_2!
  have hprod_red :
      redA2 (α_prod x') = redA2 (qA2 (MvPolynomial.X 0)) + redA2 (qA2 (MvPolynomial.X 3)) ∧
      redA2 (α_prod y') = redA2 (qA2 (MvPolynomial.X 1)) + redA2 (qA2 (MvPolynomial.X 4)) +
        (redA2 (qA2 (MvPolynomial.X 2))) ^ 2 * redA2 (qA2 (MvPolynomial.X 3)) ∧
      redA2 (α_prod u') = redA2 (qA2 (MvPolynomial.X 2)) + redA2 (qA2 (MvPolynomial.X 5)) := by
    have hmul_eq : (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG gA2_prod) =
        (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG gA2_1) * (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG gA2_2) := by
      have hm := hliftToG_mul gA2_1 gA2_2
      exact (congrArg (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm hm).trans
        (map_mul (Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm _ _)
    have hx_lhs := hliftToG_toPoint α_prod 0 x' hx'
    have hy_lhs := hliftToG_toPoint α_prod 1 y' hy'
    have hu_lhs := hliftToG_toPoint α_prod 2 u' hu'
    rw [hα_prod] at hx_lhs hy_lhs hu_lhs
    let α1 : B →ₐ[R4] A2 := E_hom evA2 hM2_5
      (qA2 (MvPolynomial.X 0)) (qA2 (MvPolynomial.X 1)) (qA2 (MvPolynomial.X 2))
      (hqX 0) (hqX 1) (hqX 2)
    let α2 : B →ₐ[R4] A2 := E_hom evA2 hM2_5
      (qA2 (MvPolynomial.X 3)) (qA2 (MvPolynomial.X 4)) (qA2 (MvPolynomial.X 5))
      (hqX 3) (hqX 4) (hqX 5)
    have h1_0 := hliftToG_toPoint α1 0 x' hx'
    have h1_1 := hliftToG_toPoint α1 1 y' hy'
    have h1_2 := hliftToG_toPoint α1 2 u' hu'
    have h2_0 := hliftToG_toPoint α2 0 x' hx'
    have h2_1 := hliftToG_toPoint α2 1 y' hy'
    have h2_2 := hliftToG_toPoint α2 2 u' hu'
    obtain ⟨e10, e11, e12⟩ := hE_coords evA2 hM2_5
      (qA2 (MvPolynomial.X 0)) (qA2 (MvPolynomial.X 1)) (qA2 (MvPolynomial.X 2))
      (hqX 0) (hqX 1) (hqX 2)
    obtain ⟨e20, e21, e22⟩ := hE_coords evA2 hM2_5
      (qA2 (MvPolynomial.X 3)) (qA2 (MvPolynomial.X 4)) (qA2 (MvPolynomial.X 5))
      (hqX 3) (hqX 4) (hqX 5)
    -- Compute convolution product on X 0, X 1, X 2!
    let gam1 :=
      ((Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG gA2_1)).ofConv
    let gam2 :=
      ((Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm (liftToG gA2_2)).ofConv
    have hgam10 : gam1 (MvPolynomial.X 0) = redA2 (qA2 (MvPolynomial.X 0)) :=
      h1_0.trans (congrArg redA2 e10)
    have hgam11 : gam1 (MvPolynomial.X 1) = redA2 (qA2 (MvPolynomial.X 1)) :=
      h1_1.trans (congrArg redA2 e11)
    have hgam12 : gam1 (MvPolynomial.X 2) = redA2 (qA2 (MvPolynomial.X 2)) :=
      h1_2.trans (congrArg redA2 e12)
    have hgam20 : gam2 (MvPolynomial.X 0) = redA2 (qA2 (MvPolynomial.X 3)) :=
      h2_0.trans (congrArg redA2 e20)
    have hgam21 : gam2 (MvPolynomial.X 1) = redA2 (qA2 (MvPolynomial.X 4)) :=
      h2_1.trans (congrArg redA2 e21)
    have hgam22 : gam2 (MvPolynomial.X 2) = redA2 (qA2 (MvPolynomial.X 5)) :=
      h2_2.trans (congrArg redA2 e22)
    have hconv : ∀ i : Fin 3,
        ((Spec.mapMulEquiv (R := S2) (S := GCoord) (T := A2S)).symm
          (liftToG gA2_prod)).ofConv (MvPolynomial.X i) =
        Algebra.TensorProduct.lmul' S2
          (Algebra.TensorProduct.map gam1 gam2 (comulAlg (MvPolynomial.X i))) := by
      intro i
      rw [hmul_eq]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx_lhs, hconv 0]
      simp [comulAlg_X0, hgam10, hgam20]
    · rw [← hy_lhs, hconv 1]
      simp [comulAlg_X1, hgam11, hgam21, hgam12, hgam20]
    · rw [← hu_lhs, hconv 2]
      simp [comulAlg_X2, hgam12, hgam22]
  -- Extract fX, fY, fU ∈ Poly6 from hprod_red!
  have hextract : ∀ (P Q : Poly6), redA2 (qA2 P) = redA2 (qA2 Q) →
      ∃ f : Poly6, qA2 P = qA2 (Q + 2 * f) := by
    intro P Q hPQ
    have h0 : redA2 (qA2 P - qA2 Q) = 0 := by rw [map_sub, hPQ, sub_self]
    have h0' : qA2 P - qA2 Q ∈ I2_A2 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h0'
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨f, ?_⟩
    have hc' : qA2 P - qA2 Q = 2 * qA2 f := hc
    rw [map_add, map_mul, map_ofNat]
    linear_combination hc'
  obtain ⟨fX, hfX⟩ := hextract PX (MvPolynomial.X 0 + MvPolynomial.X 3) (by
    rw [hPX']
    simp only [map_add, map_mul, map_pow]
    exact hprod_red.1)
  obtain ⟨fY, hfY⟩ := hextract PY (MvPolynomial.X 1 + MvPolynomial.X 4 +
      (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 3) (by
    rw [hPY']
    simp only [map_add, map_mul, map_pow]
    exact hprod_red.2.1)
  obtain ⟨fU, hfU⟩ := hextract PU (MvPolynomial.X 2 + MvPolynomial.X 5) (by
    rw [hPU']
    simp only [map_add, map_mul, map_pow]
    exact hprod_red.2.2)
  -- Naturality of multiplication: for any (A, q, hM5) and a1,b1,c1,a2,b2,c2 ∈ ker q,
  -- E_pt(a1,b1,c1) * E_pt(a2,b2,c2) = E_pt(eval (a1..c2) (X0+X3+2fX), ...)!
  have hmul_formula : ∀ {A : Type} [CommRing A] [Algebra R4 A] (q : A →ₐ[R4] S2)
      (hM5 : (RingHom.ker q.toRingHom) ^ 5 = ⊥)
      (a1 b1 c1 a2 b2 c2 : A)
      (ha1 : q a1 = 0) (hb1 : q b1 = 0) (hc1 : q c1 = 0)
      (ha2 : q a2 = 0) (hb2 : q b2 = 0) (hc2 : q c2 = 0),
      let v : Fin 6 → A := ![a1, b1, c1, a2, b2, c2]
      let rx : A := a1 + a2 + 2 * MvPolynomial.aeval v fX
      let ry : A := b1 + b2 + c1 ^ 2 * a2 + 2 * MvPolynomial.aeval v fY
      let ru : A := c1 + c2 + 2 * MvPolynomial.aeval v fU
      have hrx : q rx = 0 := by
        dsimp [rx]; rw [map_add, map_add, map_mul, map_ofNat, ha1, ha2, two_eq_zero_S2]; simp
      have hry : q ry = 0 := by
        dsimp [ry]; rw [map_add, map_add, map_add, map_mul, map_pow, map_mul, map_ofNat,
          hb1, hb2, hc1, ha2, two_eq_zero_S2]; simp
      have hru : q ru = 0 := by
        dsimp [ru]; rw [map_add, map_add, map_mul, map_ofNat, hc1, hc2, two_eq_zero_S2]; simp
      E_pt q hM5 a1 b1 c1 ha1 hb1 hc1 * E_pt q hM5 a2 b2 c2 ha2 hb2 hc2 =
        E_pt q hM5 rx ry ru hrx hry hru := by
    intro A _ _ q hM5 a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 ha2 hb2 hc2 v rx ry ru hrx hry hru
    -- Map A2 →ₐ[R4] A sending X i ↦ v i!
    have hv : ∀ i, q (v i) = 0 := by
      intro i
      fin_cases i
      · exact ha1
      · exact hb1
      · exact hc1
      · exact ha2
      · exact hb2
      · exact hc2
    let θ : A2 →ₐ[R4] A := liftA2 q hM5 v hv
    have hθX : ∀ i : Fin 6, θ (qA2 (MvPolynomial.X i)) = v i := fun i => by
      change MvPolynomial.aeval v (MvPolynomial.X i) = v i
      rw [MvPolynomial.aeval_X]
    have hθ_q : q.comp θ = evA2 := by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change q (MvPolynomial.aeval v p) = ev0 p
      have h : (q.comp (MvPolynomial.aeval v)) = ev0 := by
        apply MvPolynomial.algHom_ext
        intro i
        change q (MvPolynomial.aeval v (MvPolynomial.X i)) = ev0 (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X, hv i, ev0_X]
      exact AlgHom.congr_fun h p
    let fθ : specOver A ⟶ specOver A2 :=
      Over.homMk (Spec.map (CommRingCat.ofHom θ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R4 A2)) =
          Spec.map (CommRingCat.ofHom (algebraMap R4 A))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun h : R4 →+* A => Spec.map (CommRingCat.ofHom h)) θ.comp_algebraMap)
    -- fθ ≫ gA2_1 = E_pt a1 b1 c1 and fθ ≫ gA2_2 = E_pt a2 b2 c2 (by huniq!)
    have hfθ_toPoint : ∀ α : B →ₐ[R4] A2, fθ ≫ toPoint α = toPoint (θ.comp α) := fun α => by
      ext1
      change Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom α.toRingHom) ≫ hV_aff.fromSpec =
        Spec.map (CommRingCat.ofHom (θ.comp α).toRingHom) ≫ hV_aff.fromSpec
      rw [← Category.assoc, ← Spec.map_comp]
      all_goals rfl
    have h1 : fθ ≫ gA2_1 = E_pt q hM5 a1 b1 c1 ha1 hb1 hc1 := by
      dsimp [gA2_1, E_pt]
      rw [hfθ_toPoint]
      congr 1
      apply huniq q hM5
      · rw [← AlgHom.comp_assoc, hθ_q]; exact hE_centered evA2 hM2_5 _ _ _ _ _ _
      · exact hE_centered q hM5 _ _ _ _ _ _
      · obtain ⟨e0, _, _⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 0) (hqX 1) (hqX 2)
        obtain ⟨e0', _, _⟩ := hE_coords q hM5 a1 b1 c1 ha1 hb1 hc1
        exact (congrArg θ e0).trans ((hθX _).trans e0'.symm)
      · obtain ⟨_, e1, _⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 0) (hqX 1) (hqX 2)
        obtain ⟨_, e1', _⟩ := hE_coords q hM5 a1 b1 c1 ha1 hb1 hc1
        exact (congrArg θ e1).trans ((hθX _).trans e1'.symm)
      · obtain ⟨_, _, e2⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 0) (hqX 1) (hqX 2)
        obtain ⟨_, _, e2'⟩ := hE_coords q hM5 a1 b1 c1 ha1 hb1 hc1
        exact (congrArg θ e2).trans ((hθX _).trans e2'.symm)
    have h2 : fθ ≫ gA2_2 = E_pt q hM5 a2 b2 c2 ha2 hb2 hc2 := by
      dsimp [gA2_2, E_pt]
      rw [hfθ_toPoint]
      congr 1
      apply huniq q hM5
      · rw [← AlgHom.comp_assoc, hθ_q]; exact hE_centered evA2 hM2_5 _ _ _ _ _ _
      · exact hE_centered q hM5 _ _ _ _ _ _
      · obtain ⟨e0, _, _⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 3) (hqX 4) (hqX 5)
        obtain ⟨e0', _, _⟩ := hE_coords q hM5 a2 b2 c2 ha2 hb2 hc2
        exact (congrArg θ e0).trans ((hθX _).trans e0'.symm)
      · obtain ⟨_, e1, _⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 3) (hqX 4) (hqX 5)
        obtain ⟨_, e1', _⟩ := hE_coords q hM5 a2 b2 c2 ha2 hb2 hc2
        exact (congrArg θ e1).trans ((hθX _).trans e1'.symm)
      · obtain ⟨_, _, e2⟩ := hE_coords evA2 hM2_5 _ _ _ (hqX 3) (hqX 4) (hqX 5)
        obtain ⟨_, _, e2'⟩ := hE_coords q hM5 a2 b2 c2 ha2 hb2 hc2
        exact (congrArg θ e2).trans ((hθX _).trans e2'.symm)
    rw [← h1, ← h2, ← MonObj.comp_mul, show gA2_1 * gA2_2 = gA2_prod from rfl, ← hα_prod,
      hfθ_toPoint]
    dsimp [E_pt]
    congr 1
    apply huniq q hM5
    · rw [← AlgHom.comp_assoc, hθ_q]; exact hα_prod_q
    · exact hE_centered q hM5 _ _ _ _ _ _
    · obtain ⟨e0', _, _⟩ := hE_coords q hM5 rx ry ru hrx hry hru
      rw [e0', AlgHom.comp_apply, ← hPX', hfX]
      change MvPolynomial.aeval v (MvPolynomial.X 0 + MvPolynomial.X 3 + 2 * fX) = rx
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      rfl
    · obtain ⟨_, e1', _⟩ := hE_coords q hM5 rx ry ru hrx hry hru
      rw [e1', AlgHom.comp_apply, ← hPY', hfY]
      change MvPolynomial.aeval v (MvPolynomial.X 1 + MvPolynomial.X 4 +
        (MvPolynomial.X 2) ^ 2 * MvPolynomial.X 3 + 2 * fY) = ry
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      rfl
    · obtain ⟨_, _, e2'⟩ := hE_coords q hM5 rx ry ru hrx hry hru
      rw [e2', AlgHom.comp_apply, ← hPU', hfU]
      change MvPolynomial.aeval v (MvPolynomial.X 2 + MvPolynomial.X 5 + 2 * fU) = ru
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      rfl
  -- Finally, apply hmul_formula to A3 = Poly6 ⧸ J3^4 and use mul_assoc!
  let g1 := E_pt evA3 hM3_5 (qA3 (MvPolynomial.X 0)) 0 (qA3 (MvPolynomial.X 1))
    (hqX3 0) (map_zero _) (hqX3 1)
  let g2 := E_pt evA3 hM3_5 (qA3 (MvPolynomial.X 2)) 0 (qA3 (MvPolynomial.X 3))
    (hqX3 2) (map_zero _) (hqX3 3)
  let g3 := E_pt evA3 hM3_5 (qA3 (MvPolynomial.X 4)) 0 (qA3 (MvPolynomial.X 5))
    (hqX3 4) (map_zero _) (hqX3 5)
  have hassoc_pt : (g1 * g2) * g3 = g1 * (g2 * g3) := mul_assoc g1 g2 g3
  rw [hmul_formula, hmul_formula, hmul_formula, hmul_formula] at hassoc_pt
  -- Compare Y-coordinates using toPoint injectivity (via Spec.map_injective and mono)!
  have htoPoint_inj : ∀ {α₁ α₂ : B →ₐ[R4] A3}, toPoint α₁ = toPoint α₂ → α₁ = α₂ := by
    intro α₁ α₂ h
    have h1 : Spec.map (CommRingCat.ofHom α₁.toRingHom) ≫ hV_aff.isoSpec.inv ≫ V.ι =
        Spec.map (CommRingCat.ofHom α₂.toRingHom) ≫ hV_aff.isoSpec.inv ≫ V.ι :=
      congrArg (fun u => u.left) h
    haveI : Mono (hV_aff.isoSpec.inv ≫ V.ι) := inferInstance
    rw [cancel_mono] at h1
    apply AlgHom.coe_ringHom_injective
    exact (CommRingCat.hom_ext_iff ..).mp (Spec.map_injective h1)
  have hα_eq := htoPoint_inj hassoc_pt
  have hy_eq := AlgHom.congr_fun hα_eq y'
  rw [(hE_coords evA3 hM3_5 _ _ _ _ _ _).2.1, (hE_coords evA3 hM3_5 _ _ _ _ _ _).2.1] at hy_eq
  simp only [zero_add, add_zero] at hy_eq
  have haeval_qA3 : ∀ (a0 a1 a2 a3 a4 a5 : Poly6) (p : Poly6),
      qA3 (MvPolynomial.aeval ![a0, a1, a2, a3, a4, a5] p) =
        MvPolynomial.aeval ![qA3 a0, qA3 a1, qA3 a2, qA3 a3, qA3 a4, qA3 a5] p := by
    intro a0 a1 a2 a3 a4 a5 p
    have h : qA3.comp (MvPolynomial.aeval ![a0, a1, a2, a3, a4, a5]) =
        MvPolynomial.aeval ![qA3 a0, qA3 a1, qA3 a2, qA3 a3, qA3 a4, qA3 a5] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp
    exact AlgHom.congr_fun h p
  apply poly_obstruction_false fX fY fU
  dsimp only
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change qA3 _ = 0
  rw [map_sub, sub_eq_zero]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, haeval_qA3]
  exact hy_eq

end OMA.P_mo_316740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316740.main) := by
  intro H
  obtain ⟨G', w', hw', hG', hlift⟩ :=
    H OMA.P_mo_316740.R4 OMA.P_mo_316740.S2 OMA.P_mo_316740.φ42
      OMA.P_mo_316740.isSmallExtension_φ42
      OMA.P_mo_316740.GScheme OMA.P_mo_316740.wG
      OMA.P_mo_316740.smooth_wG OMA.P_mo_316740.hG
  exact OMA.P_mo_316740.no_lift G' w' hw' hG' hlift
