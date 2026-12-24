import OMAStatements.S_mo_381995

namespace OMA.S_mo_381995.Proof

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_381995

/-- Multivariable chain rule for `MvPolynomial.pderiv`. -/
lemma pderiv_aeval_eq {V W R : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] [CommRing R]
    (μ : V → MvPolynomial W R) (F : MvPolynomial V R) (w : W) :
    pderiv w (aeval μ F) = ∑ v : V, aeval μ (pderiv v F) * pderiv w (μ v) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p v₀ hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, hp, Pi.single_apply, smul_eq_mul,
      map_add, apply_ite (aeval μ), map_one, map_zero]
    rw [Finset.mul_sum]
    symm
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun x _ => by ring

/-- Changing the column bijection `e` multiplies `augDet` by `±1`. -/
lemma augDet_equiv_change {V W R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (e₁ e₂ : V ≃ Fin 2 ⊕ W) (v₁ v₂ : V → R) (D : V → W → R) :
    augDet e₂ v₁ v₂ D =
      ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : R) * augDet e₁ v₁ v₂ D := by
  set σ : Equiv.Perm V := e₂.trans e₁.symm
  let M : Matrix V V R := fun i j =>
    match e₁ j with
    | Sum.inl 0 => v₁ i
    | Sum.inl 1 => v₂ i
    | Sum.inr w => D i w
  let M₂ : Matrix V V R := fun i j =>
    match e₂ j with
    | Sum.inl 0 => v₁ i
    | Sum.inl 1 => v₂ i
    | Sum.inr w => D i w
  have hmat : M₂ = (M.transpose.submatrix σ id).transpose := by
    apply Matrix.ext; intro i j
    change M₂ i j = M i (e₁.symm (e₂ j))
    simp [M, M₂]
  change M₂.det = ((Equiv.Perm.sign σ : ℤ) : R) * M.det
  rw [hmat, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]

/-- Localization away from a nonzero element of an integrally closed domain is integrally closed. -/
lemma isIntegrallyClosed_localization_away {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (f : R) (hf : f ≠ 0) :
    IsIntegrallyClosed (Localization.Away f) := by
  have hle : Submonoid.powers f ≤ nonZeroDivisors R := by
    rintro _ ⟨m, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero m hf
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away f) hle
  rw [isIntegrallyClosed_iff (FractionRing (Localization.Away f))]
  intro x hx
  have hRL_inj : Function.Injective (algebraMap R (Localization.Away f)) :=
    IsLocalization.injective (Localization.Away f) hle
  have hLK_inj : Function.Injective (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))) :=
    IsFractionRing.injective _ _
  have hRK_inj : Function.Injective (algebraMap R (FractionRing (Localization.Away f))) := by
    rw [IsScalarTower.algebraMap_eq R (Localization.Away f) (FractionRing (Localization.Away f))]
    exact hLK_inj.comp hRL_inj
  have : IsFractionRing R (FractionRing (Localization.Away f)) := by
    refine ⟨fun ⟨r, hr⟩ => ?_, fun z => ?_, fun {a b} hab => ⟨1, by simp [hRK_inj hab]⟩⟩
    · rw [IsScalarTower.algebraMap_eq R (Localization.Away f)
        (FractionRing (Localization.Away f))]
      have hr' : algebraMap R (Localization.Away f) r ∈
          nonZeroDivisors (Localization.Away f) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        exact mem_nonZeroDivisors_iff_ne_zero.mp hr (hRL_inj (by simpa using h0))
      exact IsLocalization.map_units (FractionRing (Localization.Away f)) ⟨_, hr'⟩
    · obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj
        (nonZeroDivisors (Localization.Away f)) z
      obtain ⟨⟨a₁, ⟨_, m₁, rfl⟩⟩, ha₁⟩ := IsLocalization.surj (Submonoid.powers f) a
      obtain ⟨⟨b₁, ⟨_, m₂, rfl⟩⟩, hb₁⟩ := IsLocalization.surj (Submonoid.powers f) b
      have hb₁_ne : b₁ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hb₁
        have hfu : IsUnit (algebraMap R (Localization.Away f) (f ^ m₂)) := by
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow m₂
        have hb0 : b = 0 := (mul_eq_zero.mp hb₁).resolve_right hfu.ne_zero
        exact mem_nonZeroDivisors_iff_ne_zero.mp hb hb0
      refine ⟨⟨a₁ * f ^ m₂, ⟨b₁ * f ^ m₁, mem_nonZeroDivisors_iff_ne_zero.mpr
        (mul_ne_zero hb₁_ne (pow_ne_zero m₁ hf))⟩⟩, ?_⟩
      simp only [IsScalarTower.algebraMap_eq R (Localization.Away f)
        (FractionRing (Localization.Away f)), RingHom.comp_apply, map_mul, map_pow]
      have h1 : z * algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
          (b * algebraMap R (Localization.Away f) (f ^ m₂)) =
        algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
          (a * algebraMap R (Localization.Away f) (f ^ m₂)) := by
        rw [map_mul, map_mul, ← mul_assoc, hzb]
      have h2 : z * algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
          (algebraMap R (Localization.Away f) b₁ *
            algebraMap R (Localization.Away f) (f ^ m₁)) =
        algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
          (algebraMap R (Localization.Away f) a₁ *
            algebraMap R (Localization.Away f) (f ^ m₂)) := by
        rw [← hb₁, ← ha₁]
        have : z * algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
            (b * algebraMap R (Localization.Away f) (f ^ m₂) *
              algebraMap R (Localization.Away f) (f ^ m₁)) =
          algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
            (a * algebraMap R (Localization.Away f) (f ^ m₁) *
              algebraMap R (Localization.Away f) (f ^ m₂)) := by
          rw [map_mul, ← mul_assoc, h1, ← map_mul]
          congr 1; ring
        simpa [map_mul, mul_assoc] using this
      simpa [map_mul, map_pow] using h2
  obtain ⟨P, hPmon, hPx⟩ := hx
  have hclear : ∀ i : ℕ, ∃ (m : ℕ) (r : R),
      P.coeff i * algebraMap R (Localization.Away f) (f ^ m) =
        algebraMap R (Localization.Away f) r := by
    intro i
    obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers f) (P.coeff i)
    exact ⟨m, r, hr⟩
  choose m_of r_of hm_of using hclear
  let M : ℕ := (Finset.range (P.natDegree + 1)).sup m_of
  let aR : ℕ → R := fun i => r_of i * f ^ (M - m_of i)
  have haR : ∀ i ≤ P.natDegree,
      algebraMap R (Localization.Away f) (aR i) =
        P.coeff i * algebraMap R (Localization.Away f) (f ^ M) := by
    intro i hi
    have hle' : m_of i ≤ M := Finset.le_sup (f := m_of) (Finset.mem_range.mpr (by omega))
    dsimp [aR]
    rw [map_mul, ← hm_of i, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hle']
  let d := P.natDegree
  let Q : Polynomial R :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d,
      Polynomial.C (aR i * f ^ (M * (d - 1 - i))) * Polynomial.X ^ i
  have hQmon : Q.Monic := by
    apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _)
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have hQx :
      Polynomial.aeval (algebraMap R (FractionRing (Localization.Away f)) (f ^ M) * x) Q = 0 := by
    set fk := algebraMap R (FractionRing (Localization.Away f)) (f ^ M)
    have hPx_eq : x ^ d + ∑ i ∈ Finset.range d,
        algebraMap (Localization.Away f) (FractionRing (Localization.Away f)) (P.coeff i) *
          x ^ i = 0 := by
      have h0 := hPx
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPmon.coeff_natDegree,
        map_one, one_mul, add_comm] at h0
      exact h0
    have hQeval :
        Polynomial.aeval (fk * x) Q =
          fk ^ d * (x ^ d + ∑ i ∈ Finset.range d,
            algebraMap (Localization.Away f) (FractionRing (Localization.Away f)) (P.coeff i) *
              x ^ i) := by
      dsimp [Q]
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [mul_add, mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have haR_K :
          algebraMap R (FractionRing (Localization.Away f)) (aR i) =
            algebraMap (Localization.Away f) (FractionRing (Localization.Away f)) (P.coeff i) *
              fk := by
        rw [IsScalarTower.algebraMap_eq R (Localization.Away f)
          (FractionRing (Localization.Away f)), RingHom.comp_apply, haR i (le_of_lt hid), map_mul]
        rfl
      have hfk_pow :
          algebraMap R (FractionRing (Localization.Away f)) f ^ (M * (d - 1 - i)) =
            fk ^ (d - 1 - i) := by
        simp [fk, pow_mul, map_pow]
      have hpow : fk ^ (d - 1 - i) * fk ^ i * fk = fk ^ d := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [haR_K, hfk_pow, mul_pow, ← hpow]
      ring
    rw [hQeval, hPx_eq, mul_zero]
  have hintR : IsIntegral R (algebraMap R (FractionRing (Localization.Away f)) (f ^ M) * x) :=
    ⟨Q, hQmon, hQx⟩
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing (Localization.Away f))).mp
    (inferInstance : IsIntegrallyClosed R) hintR
  refine ⟨algebraMap R (Localization.Away f) y * (IsLocalization.Away.invSelf f) ^ M, ?_⟩
  have hunit : algebraMap R (FractionRing (Localization.Away f)) (f ^ M) ≠ 0 := by
    intro h0
    exact pow_ne_zero M hf (hRK_inj (by simpa using h0))
  apply mul_left_cancel₀ hunit
  have hinv : algebraMap R (FractionRing (Localization.Away f)) f *
      algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
        (IsLocalization.Away.invSelf f) = 1 := by
    rw [IsScalarTower.algebraMap_eq R (Localization.Away f)
      (FractionRing (Localization.Away f)), RingHom.comp_apply, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have hinvM : algebraMap R (FractionRing (Localization.Away f)) (f ^ M) *
      (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
        (IsLocalization.Away.invSelf f)) ^ M = 1 := by
    rw [map_pow, ← mul_pow, hinv, one_pow]
  rw [← hy, map_mul]
  rw [map_pow (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))]
  have hy_eq :
      algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
        (algebraMap R (Localization.Away f) y) =
      algebraMap R (FractionRing (Localization.Away f)) y := by
    rw [IsScalarTower.algebraMap_eq R (Localization.Away f) (FractionRing (Localization.Away f))]
    rfl
  rw [hy_eq]
  calc
    algebraMap R (FractionRing (Localization.Away f)) (f ^ M) *
        (algebraMap R (FractionRing (Localization.Away f)) y *
          algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
            (IsLocalization.Away.invSelf f) ^ M)
      = algebraMap R (FractionRing (Localization.Away f)) y *
          (algebraMap R (FractionRing (Localization.Away f)) (f ^ M) *
            algebraMap (Localization.Away f) (FractionRing (Localization.Away f))
              (IsLocalization.Away.invSelf f) ^ M) := by ring
    _ = algebraMap R (FractionRing (Localization.Away f)) y * 1 := by rw [hinvM]
    _ = algebraMap R (FractionRing (Localization.Away f)) y := mul_one _

/-- Transport `IsIntegrallyClosed` across a `RingEquiv`. -/
lemma isIntegrallyClosed_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (e : A ≃+* B) [IsIntegrallyClosed B] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hmap : Submonoid.map e.toMonoidHom (nonZeroDivisors A) = nonZeroDivisors B := by
    ext y
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩ h0
      exact ha (e.injective (by simpa using h0))
    · intro hy
      exact ⟨e.symm y, fun h0 => hy (by rw [← e.apply_symm_apply y, h0, map_zero]),
        e.apply_symm_apply y⟩
  let fK : FractionRing A ≃+* FractionRing B :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing A) (FractionRing B) e hmap
  have hcomm : ∀ a : A, fK (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (e a) := fun a =>
    IsLocalization.ringEquivOfRingEquiv_eq hmap a
  obtain ⟨P, hPmon, hPx⟩ := hx
  have hfx : IsIntegral B (fK x) := by
    refine ⟨P.map e.toRingHom, hPmon.map e.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap B (FractionRing B)).comp e.toRingHom =
        fK.toRingHom.comp (algebraMap A (FractionRing A)) := by
      ext a; exact (hcomm a).symm
    change Polynomial.eval₂ ((algebraMap B (FractionRing B)).comp e.toRingHom)
      (fK.toRingHom x) P = 0
    rw [hcomp, ← Polynomial.hom_eval₂ P (algebraMap A (FractionRing A)) fK.toRingHom x,
      hPx, map_zero]
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp
    (inferInstance : IsIntegrallyClosed B) hfx
  refine ⟨e.symm b, fK.injective ?_⟩
  rw [hcomm, e.apply_symm_apply, hb]

/-- Abstract quadric cone product variable type: `b_k`, `z_k` (`k : Fin n`), and `u : U`. -/
abbrev QVar (n : ℕ) (U : Type*) := Fin n ⊕ Fin n ⊕ U

/-- The rank-`2n` quadratic form `∑ k : Fin n, b_k * z_k`. -/
noncomputable def quadPoly (n : ℕ) (U : Type*) : MvPolynomial (QVar n U) ℂ :=
  ∑ k : Fin n, X (Sum.inl k) * X (Sum.inr (Sum.inl k))

noncomputable def QIdeal (n : ℕ) (U : Type*) : Ideal (MvPolynomial (QVar n U) ℂ) :=
  Ideal.span {quadPoly n U}

abbrev QRing (n : ℕ) (U : Type*) :=
  MvPolynomial (QVar n U) ℂ ⧸ QIdeal n U

noncomputable def qMk {n : ℕ} {U : Type*} : MvPolynomial (QVar n U) ℂ →ₐ[ℂ] QRing n U :=
  Ideal.Quotient.mkₐ ℂ (QIdeal n U)

noncomputable def qB {n : ℕ} {U : Type*} (k : Fin n) : QRing n U :=
  qMk (X (Sum.inl k))

noncomputable def qZ {n : ℕ} {U : Type*} (k : Fin n) : QRing n U :=
  qMk (X (Sum.inr (Sum.inl k)))

noncomputable def qU {n : ℕ} {U : Type*} (u : U) : QRing n U :=
  qMk (X (Sum.inr (Sum.inr u)))

/-- The `2n` generators `b_0, ..., b_{n-1}, z_0, ..., z_{n-1}` of the singular-locus ideal. -/
noncomputable def quadGen (n : ℕ) (U : Type*) (r : Fin (2 * n)) : QRing n U :=
  if h : r.val < n then qB ⟨r.val, h⟩ else qZ ⟨r.val - n, by omega⟩

noncomputable def QJacIdeal (n : ℕ) (U : Type*) : Ideal (QRing n U) :=
  Ideal.span (Set.range (quadGen n U))

/-- Variable swap `b_k ↔ z_k` fixing `u : U`. -/
def swapBZVar (n : ℕ) (U : Type*) : QVar n U ≃ QVar n U where
  toFun
    | Sum.inl k => Sum.inr (Sum.inl k)
    | Sum.inr (Sum.inl k) => Sum.inl k
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl k => Sum.inr (Sum.inl k)
    | Sum.inr (Sum.inl k) => Sum.inl k
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  left_inv x := by rcases x with k | (k | u) <;> rfl
  right_inv x := by rcases x with k | (k | u) <;> rfl

lemma rename_swapBZVar_quadPoly (n : ℕ) (U : Type*) :
    MvPolynomial.rename (swapBZVar n U) (quadPoly n U) = quadPoly n U := by
  unfold quadPoly
  simp only [map_sum, map_mul, rename_X, swapBZVar, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `ℂ`-algebra involution on `QRing n U` swapping `qB k ↔ qZ k`. -/
noncomputable def swapBZHom (n : ℕ) (U : Type*) : QRing n U →ₐ[ℂ] QRing n U :=
  Ideal.Quotient.liftₐ (QIdeal n U) (qMk.comp (MvPolynomial.rename (swapBZVar n U))) fun f hf => by
    rw [QIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    simp only [AlgHom.comp_apply, map_mul, rename_swapBZVar_quadPoly]
    have hq : qMk (quadPoly n U) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hq, zero_mul]

lemma swapBZHom_qMk (n : ℕ) (U : Type*) (f : MvPolynomial (QVar n U) ℂ) :
    swapBZHom n U (qMk f) = qMk (MvPolynomial.rename (swapBZVar n U) f) := rfl

lemma swapBZHom_comp_self (n : ℕ) (U : Type*) :
    (swapBZHom n U).comp (swapBZHom n U) = AlgHom.id ℂ (QRing n U) := by
  apply AlgHom.coe_ringHom_injective
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change swapBZHom n U (swapBZHom n U (qMk (C c))) = qMk (C c)
    rw [swapBZHom_qMk, swapBZHom_qMk, rename_C, rename_C]
  · intro v
    change swapBZHom n U (swapBZHom n U (qMk (X v))) = qMk (X v)
    rw [swapBZHom_qMk, rename_X, swapBZHom_qMk, rename_X]
    rcases v with k | (k | u) <;> rfl

noncomputable def swapBZRing (n : ℕ) (U : Type*) : QRing n U ≃ₐ[ℂ] QRing n U :=
  AlgEquiv.ofAlgHom (swapBZHom n U) (swapBZHom n U)
    (swapBZHom_comp_self n U) (swapBZHom_comp_self n U)

lemma swapBZRing_qB (n : ℕ) (U : Type*) (k : Fin n) :
    swapBZRing n U (qB k) = qZ k := by
  change swapBZHom n U (qMk (X (Sum.inl k))) = qZ k
  rw [swapBZHom_qMk, rename_X]; rfl

lemma swapBZRing_qZ (n : ℕ) (U : Type*) (k : Fin n) :
    swapBZRing n U (qZ k) = qB k := by
  change swapBZHom n U (qMk (X (Sum.inr (Sum.inl k)))) = qB k
  rw [swapBZHom_qMk, rename_X]; rfl

/-- Reduced variable type omitting `b_k`. -/
abbrev QVarNoB (n : ℕ) (U : Type*) (k : Fin n) :=
  { j : Fin n // j ≠ k } ⊕ Fin n ⊕ U

/-- Remainder quadratic form `∑_{j ≠ k} b_j * z_j`. -/
noncomputable def quadRem (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (QVarNoB n U k) ℂ :=
  ∑ j : { j : Fin n // j ≠ k },
    X (Sum.inl j) * X (Sum.inr (Sum.inl j.val))

def splitBEquiv (n : ℕ) (U : Type*) (k : Fin n) :
    Option (QVarNoB n U k) ≃ QVar n U where
  toFun
    | none => Sum.inl k
    | some (Sum.inl j) => Sum.inl j.val
    | some (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl j)
    | some (Sum.inr (Sum.inr u)) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl j => if h : j = k then none else some (Sum.inl ⟨j, h⟩)
    | Sum.inr (Sum.inl j) => some (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inr u) => some (Sum.inr (Sum.inr u))
  left_inv x := by
    cases x with
    | none => simp
    | some y =>
      rcases y with j | (j | u)
      · simp [j.property]
      · rfl
      · rfl
  right_inv x := by
    rcases x with j | (j | u)
    · by_cases h : j = k <;> simp [h]
    · rfl
    · rfl

noncomputable def polyInB (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (QVar n U) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (QVarNoB n U k) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (splitBEquiv n U k).symm).trans
    (MvPolynomial.optionEquivLeft ℂ (QVarNoB n U k))

lemma polyInB_quadPoly (n : ℕ) (U : Type*) (k : Fin n) :
    polyInB n U k (quadPoly n U) =
      Polynomial.C (X (Sum.inr (Sum.inl k))) * Polynomial.X +
        Polynomial.C (quadRem n U k) := by
  unfold quadPoly quadRem polyInB
  simp only [AlgEquiv.trans_apply, map_sum, map_mul, renameEquiv_apply, rename_X]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk_none : (splitBEquiv n U k).symm (Sum.inl k) = none := by
    simp [splitBEquiv]
  have hzk : (splitBEquiv n U k).symm (Sum.inr (Sum.inl k)) =
      some (Sum.inr (Sum.inl k)) := rfl
  rw [hk_none, hzk, optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm Polynomial.X]
  congr 1
  refine Finset.sum_bij
    (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : { j : Fin n // j ≠ k }))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    (fun j hj => ?_)
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hbj : (splitBEquiv n U k).symm (Sum.inl j) = some (Sum.inl ⟨j, hjk⟩) := by
    simp [splitBEquiv, hjk]
  have hzj : (splitBEquiv n U k).symm (Sum.inr (Sum.inl j)) =
      some (Sum.inr (Sum.inl j)) := rfl
  rw [hbj, hzj, optionEquivLeft_X_some, optionEquivLeft_X_some]

/-- Variable type omitting both `b_k` and `z_k`. -/
abbrev QVarNoBZ (n : ℕ) (U : Type*) (k : Fin n) :=
  { j : Fin n // j ≠ k } ⊕ { j : Fin n // j ≠ k } ⊕ U

noncomputable def quadRem0 (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (QVarNoBZ n U k) ℂ :=
  ∑ j : { j : Fin n // j ≠ k },
    X (Sum.inl j) * X (Sum.inr (Sum.inl j))

def splitZFromNoB (n : ℕ) (U : Type*) (k : Fin n) :
    Option (QVarNoBZ n U k) ≃ QVarNoB n U k where
  toFun
    | none => Sum.inr (Sum.inl k)
    | some (Sum.inl j) => Sum.inl j
    | some (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl j.val)
    | some (Sum.inr (Sum.inr u)) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl j => some (Sum.inl j)
    | Sum.inr (Sum.inl j) => if h : j = k then none else some (Sum.inr (Sum.inl ⟨j, h⟩))
    | Sum.inr (Sum.inr u) => some (Sum.inr (Sum.inr u))
  left_inv x := by
    cases x with
    | none => simp
    | some y =>
      rcases y with j | (j | u)
      · rfl
      · simp [j.property]
      · rfl
  right_inv x := by
    rcases x with j | (j | u)
    · rfl
    · by_cases h : j = k <;> simp [h]
    · rfl

noncomputable def polyInZ (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (QVarNoB n U k) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (QVarNoBZ n U k) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (splitZFromNoB n U k).symm).trans
    (MvPolynomial.optionEquivLeft ℂ (QVarNoBZ n U k))

lemma polyInZ_z0 (n : ℕ) (U : Type*) (k : Fin n) :
    polyInZ n U k (X (Sum.inr (Sum.inl k))) = Polynomial.X := by
  simp [polyInZ, splitZFromNoB]

lemma polyInZ_quadRem (n : ℕ) (U : Type*) (k : Fin n) :
    polyInZ n U k (quadRem n U k) = Polynomial.C (quadRem0 n U k) := by
  unfold quadRem quadRem0 polyInZ
  simp only [AlgEquiv.trans_apply, map_sum, map_mul, renameEquiv_apply, rename_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (splitZFromNoB n U k).symm (Sum.inl j) = some (Sum.inl j) := rfl
  have h2 : (splitZFromNoB n U k).symm (Sum.inr (Sum.inl j.val)) =
      some (Sum.inr (Sum.inl j)) := by
    simp [splitZFromNoB, j.property]
  rw [h1, h2, optionEquivLeft_X_some, optionEquivLeft_X_some]

lemma quadRem0_ne_zero {n : ℕ} (hn : 2 ≤ n) (U : Type*) (k : Fin n) :
    quadRem0 n U k ≠ 0 := by
  classical
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin n, j₁ ≠ k := by
    by_cases hk : k = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      rw [hk] at h
      have := congrArg Fin.val h
      dsimp at this
      omega
    · exact ⟨⟨0, by omega⟩, Ne.symm hk⟩
  let jSub : { j : Fin n // j ≠ k } := ⟨j₁, hj₁⟩
  let ev : QVarNoBZ n U k → ℂ
    | Sum.inl j => if j = jSub then 1 else 0
    | Sum.inr (Sum.inl j) => if j = jSub then 1 else 0
    | Sum.inr (Sum.inr _) => 0
  intro h0
  have hev : MvPolynomial.eval ev (quadRem0 n U k) = 1 := by
    unfold quadRem0
    simp [ev]
  rw [h0, map_zero] at hev
  exact zero_ne_one hev

/-- Division with power-of-leading-coeff remainder by `g = C z0 * X + C R`. -/
lemma pow_z0_mul_eq_mul_g_add_C {S : Type*} [CommRing S] (z0 R : S)
    (p : Polynomial S) :
    ∃ (m : ℕ) (q : Polynomial S) (r : S),
      (Polynomial.C z0) ^ m * p =
        q * (Polynomial.C z0 * Polynomial.X + Polynomial.C R) + Polynomial.C r := by
  set g := Polynomial.C z0 * Polynomial.X + Polynomial.C R
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨m₁, q₁, r₁, hp₁⟩ := h₁
    obtain ⟨m₂, q₂, r₂, hp₂⟩ := h₂
    refine ⟨m₁ + m₂, (Polynomial.C z0) ^ m₂ * q₁ + (Polynomial.C z0) ^ m₁ * q₂,
      z0 ^ m₂ * r₁ + z0 ^ m₁ * r₂, ?_⟩
    rw [pow_add, mul_add]
    calc
      (Polynomial.C z0) ^ m₁ * (Polynomial.C z0) ^ m₂ * p₁ +
          (Polynomial.C z0) ^ m₁ * (Polynomial.C z0) ^ m₂ * p₂
        = (Polynomial.C z0) ^ m₂ * ((Polynomial.C z0) ^ m₁ * p₁) +
          (Polynomial.C z0) ^ m₁ * ((Polynomial.C z0) ^ m₂ * p₂) := by ring
      _ = (Polynomial.C z0) ^ m₂ * (q₁ * g + Polynomial.C r₁) +
          (Polynomial.C z0) ^ m₁ * (q₂ * g + Polynomial.C r₂) := by rw [hp₁, hp₂]
      _ = ((Polynomial.C z0) ^ m₂ * q₁ + (Polynomial.C z0) ^ m₁ * q₂) * g +
          Polynomial.C (z0 ^ m₂ * r₁ + z0 ^ m₁ * r₂) := by
            simp only [map_add, map_mul, map_pow]; ring
  | monomial d c =>
    induction d generalizing c with
    | zero =>
      refine ⟨0, 0, c, ?_⟩
      simp [Polynomial.monomial_zero_left]
    | succ d ih =>
      obtain ⟨m, q, r, hrec⟩ := ih (-c * R)
      refine ⟨m + 1, (Polynomial.C z0) ^ m * Polynomial.monomial d c + q, r, ?_⟩
      have hstep :
          Polynomial.C z0 * Polynomial.monomial (d + 1) c =
            Polynomial.monomial d c * g + Polynomial.monomial d (-c * R) := by
        rw [show Polynomial.monomial (d + 1) c = Polynomial.monomial d c * Polynomial.X by
          simp [Polynomial.monomial_mul_X]]
        dsimp [g]
        rw [mul_add, ← Polynomial.monomial_mul_C]
        simp only [neg_mul, map_neg]
        ring
      calc
        (Polynomial.C z0) ^ (m + 1) * Polynomial.monomial (d + 1) c
          = (Polynomial.C z0) ^ m * (Polynomial.C z0 * Polynomial.monomial (d + 1) c) := by
              rw [pow_succ]; ring
        _ = (Polynomial.C z0) ^ m * (Polynomial.monomial d c * g +
              Polynomial.monomial d (-c * R)) := by rw [hstep]
        _ = (Polynomial.C z0) ^ m * Polynomial.monomial d c * g +
              (Polynomial.C z0) ^ m * Polynomial.monomial d (-c * R) := by ring
        _ = (Polynomial.C z0) ^ m * Polynomial.monomial d c * g + (q * g + Polynomial.C r) := by
              rw [hrec]
        _ = ((Polynomial.C z0) ^ m * Polynomial.monomial d c + q) * g + Polynomial.C r := by
              ring

/-- Cancellation of `(C z0)^m` in `(C z0)^m * p = q * g`. -/
lemma dvd_of_pow_z0_mul_eq {n : ℕ} (hn : 2 ≤ n) (U : Type*) (k : Fin n)
    (m : ℕ) (p q : Polynomial (MvPolynomial (QVarNoB n U k) ℂ))
    (h : (Polynomial.C (X (Sum.inr (Sum.inl k)))) ^ m * p =
      q * (Polynomial.C (X (Sum.inr (Sum.inl k))) * Polynomial.X +
        Polynomial.C (quadRem n U k))) :
    (Polynomial.C (X (Sum.inr (Sum.inl k))) * Polynomial.X +
      Polynomial.C (quadRem n U k)) ∣ p := by
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  set g := Polynomial.C z0 * Polynomial.X + Polynomial.C (quadRem n U k)
  let evZ : MvPolynomial (QVarNoB n U k) ℂ →+* MvPolynomial (QVarNoBZ n U k) ℂ :=
    (Polynomial.evalRingHom 0).comp (polyInZ n U k).toRingHom
  have hevZ_z0 : evZ z0 = 0 := by
    simp [evZ, z0, polyInZ_z0]
  have hevZ_R : evZ (quadRem n U k) = quadRem0 n U k := by
    simp [evZ, polyInZ_quadRem]
  have hdiv_s : ∀ s : MvPolynomial (QVarNoB n U k) ℂ, evZ s = 0 →
      z0 * (polyInZ n U k).symm (Polynomial.divX (polyInZ n U k s)) = s := by
    intro s hs
    apply (polyInZ n U k).injective
    rw [map_mul, polyInZ_z0, AlgEquiv.apply_symm_apply, mul_comm]
    have hc0 : (polyInZ n U k s).coeff 0 = 0 := by
      simpa [evZ, Polynomial.coeff_zero_eq_eval_zero] using hs
    have hdx := Polynomial.divX_mul_X_add (polyInZ n U k s)
    rw [hc0, map_zero, add_zero] at hdx
    exact hdx
  induction m generalizing q with
  | zero =>
    exact ⟨q, by simpa using h.trans (mul_comm _ _)⟩
  | succ m ih =>
    have hmap := congrArg (Polynomial.map evZ) h
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hevZ_z0,
      map_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      hevZ_z0, hevZ_R, map_zero, zero_mul, zero_add] at hmap
    have hR0 : (Polynomial.C (quadRem0 n U k) : Polynomial _) ≠ 0 := by
      intro hc
      exact quadRem0_ne_zero hn U k (Polynomial.C_eq_zero.mp hc)
    have hq0 : Polynomial.map evZ q = 0 :=
      (mul_eq_zero.mp hmap.symm).resolve_right hR0
    let q' : Polynomial (MvPolynomial (QVarNoB n U k) ℂ) :=
      ∑ i ∈ q.support, Polynomial.monomial i
        ((polyInZ n U k).symm (Polynomial.divX (polyInZ n U k (q.coeff i))))
    have hqq' : Polynomial.C z0 * q' = q := by
      apply Polynomial.ext
      intro i
      rw [Polynomial.coeff_C_mul]
      dsimp [q']
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hi : i ∈ q.support
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          apply hdiv_s
          have := congrArg (fun P => P.coeff i) hq0
          simpa [Polynomial.coeff_map] using this
        · intro b _ hbi; simp [hbi]
        · intro hni; exact absurd hi hni
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.notMem_support_iff.mp hi]
        · intro b hb
          have hbi : b ≠ i := fun h => hi (h ▸ hb)
          simp [hbi]
    have hz0_ne : (Polynomial.C z0 : Polynomial (MvPolynomial (QVarNoB n U k) ℂ)) ≠ 0 := by
      intro hc
      exact X_ne_zero _ (Polynomial.C_eq_zero.mp hc)
    have hnext : (Polynomial.C z0) ^ m * p = q' * g := by
      apply mul_left_cancel₀ hz0_ne
      calc
        Polynomial.C z0 * ((Polynomial.C z0) ^ m * p)
          = (Polynomial.C z0) ^ (m + 1) * p := by rw [pow_succ]; ring
        _ = q * g := h
        _ = (Polynomial.C z0 * q') * g := by rw [hqq']
        _ = Polynomial.C z0 * (q' * g) := by ring
    exact ih q' hnext

/-- Embedding `MvPolynomial (QVar n U) ℂ →ₐ[ℂ] Localization.Away z0` (`b_k ↦ -R / z_k`). -/
noncomputable def elimBMap (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (QVar n U) ℂ →ₐ[ℂ]
      Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ) :=
  MvPolynomial.aeval fun v =>
    match (splitBEquiv n U k).symm v with
    | none =>
        -algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
            (Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ))
            (quadRem n U k) *
          IsLocalization.Away.invSelf
            (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ)
    | some w =>
        algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
          (Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ))
          (X w)

lemma elimBMap_comp_polyInB_symm (n : ℕ) (U : Type*) (k : Fin n)
    (P : Polynomial (MvPolynomial (QVarNoB n U k) ℂ)) :
    elimBMap n U k ((polyInB n U k).symm P) =
      Polynomial.eval₂
        (algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
          (Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ)))
        (-algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
            (Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ))
            (quadRem n U k) *
          IsLocalization.Away.invSelf
            (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ)) P := by
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d c =>
    have hC : elimBMap n U k ((polyInB n U k).symm (Polynomial.C c)) =
        algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) c := by
      induction c using MvPolynomial.induction_on with
      | C a =>
        have h1 : (polyInB n U k).symm (Polynomial.C (C a)) = C a := by
          apply (polyInB n U k).injective
          simp [polyInB]
        rw [h1, elimBMap, aeval_C]
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (QVarNoB n U k) ℂ)
          (Localization.Away z0) a
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a w ha =>
        rw [map_mul, map_mul, map_mul, ha, map_mul]
        congr 1
        simp [polyInB, elimBMap, AlgEquiv.symm_trans_apply, z0]
    have hX : elimBMap n U k ((polyInB n U k).symm Polynomial.X) =
        -algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) (quadRem n U k) *
          IsLocalization.Away.invSelf z0 := by
      simp [polyInB, elimBMap, AlgEquiv.symm_trans_apply, z0]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hC, hX,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]

lemma elimBMap_quadPoly (n : ℕ) (U : Type*) (k : Fin n) :
    elimBMap n U k (quadPoly n U) = 0 := by
  have h := elimBMap_comp_polyInB_symm n U k (polyInB n U k (quadPoly n U))
  rw [AlgEquiv.symm_apply_apply, polyInB_quadPoly] at h
  rw [h]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  have hz : algebraMap _ (Localization.Away z0) z0 * IsLocalization.Away.invSelf z0 = 1 :=
    IsLocalization.Away.mul_invSelf z0
  calc
    algebraMap _ (Localization.Away z0) z0 *
        (-algebraMap _ (Localization.Away z0) (quadRem n U k) * IsLocalization.Away.invSelf z0) +
        algebraMap _ (Localization.Away z0) (quadRem n U k)
      = -algebraMap _ (Localization.Away z0) (quadRem n U k) *
          (algebraMap _ (Localization.Away z0) z0 * IsLocalization.Away.invSelf z0) +
          algebraMap _ (Localization.Away z0) (quadRem n U k) := by ring
    _ = -algebraMap _ (Localization.Away z0) (quadRem n U k) * 1 +
          algebraMap _ (Localization.Away z0) (quadRem n U k) := by rw [hz]
    _ = 0 := by ring

noncomputable def qRingToLocZ (n : ℕ) (U : Type*) (k : Fin n) :
    QRing n U →ₐ[ℂ]
      Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ) :=
  Ideal.Quotient.liftₐ (QIdeal n U) (elimBMap n U k) fun f hf => by
    rw [QIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    rw [map_mul, elimBMap_quadPoly, zero_mul]

lemma qRingToLocZ_qMk (n : ℕ) (U : Type*) (k : Fin n) (f : MvPolynomial (QVar n U) ℂ) :
    qRingToLocZ n U k (qMk f) = elimBMap n U k f := rfl

lemma qRingToLocZ_injective {n : ℕ} (hn : 2 ≤ n) (U : Type*) (k : Fin n) :
    Function.Injective (qRingToLocZ n U k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change elimBMap n U k f = 0 at hx
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  set p := polyInB n U k f
  obtain ⟨m, q, r, hdiv⟩ := pow_z0_mul_eq_mul_g_add_C z0 (quadRem n U k) p
  have hr0 : algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) r = 0 := by
    have hg : (polyInB n U k).symm
        (Polynomial.C z0 * Polynomial.X + Polynomial.C (quadRem n U k)) = quadPoly n U := by
      rw [← polyInB_quadPoly, AlgEquiv.symm_apply_apply]
    have h1 := congrArg (fun P => elimBMap n U k ((polyInB n U k).symm P)) hdiv
    rw [map_mul, map_mul, map_add, map_add, map_mul, map_mul, hg,
      AlgEquiv.symm_apply_apply, elimBMap_quadPoly, mul_zero, zero_add, hx, mul_zero] at h1
    have hCr := elimBMap_comp_polyInB_symm n U k (Polynomial.C r)
    simp only [Polynomial.eval₂_C] at hCr
    exact hCr.symm.trans h1.symm
  have hle : Submonoid.powers z0 ≤ nonZeroDivisors (MvPolynomial (QVarNoB n U k) ℂ) := by
    rintro _ ⟨j, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero j (X_ne_zero _)
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0)) :=
    IsLocalization.injective (Localization.Away z0) hle
  have hr : r = 0 := hinj (by simpa using hr0)
  rw [hr, map_zero, add_zero] at hdiv
  obtain ⟨c, hc⟩ := dvd_of_pow_z0_mul_eq hn U k m p q hdiv
  have hf_mem : f ∈ QIdeal n U := by
    rw [QIdeal, Ideal.mem_span_singleton]
    refine ⟨(polyInB n U k).symm c, ?_⟩
    apply (polyInB n U k).injective
    rw [map_mul, polyInB_quadPoly, AlgEquiv.apply_symm_apply]
    exact hc
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem

/-- `QRing n U` is an integral domain for all `n ≥ 2`. -/
lemma isDomain_qRing {n : ℕ} (hn : 2 ≤ n) (U : Type*) : IsDomain (QRing n U) := by
  let k₀ : Fin n := ⟨0, by omega⟩
  set z0 : MvPolynomial (QVarNoB n U k₀) ℂ := X (Sum.inr (Sum.inl k₀))
  have hle : Submonoid.powers z0 ≤ nonZeroDivisors (MvPolynomial (QVarNoB n U k₀) ℂ) := by
    rintro _ ⟨j, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero j (X_ne_zero _)
  have : IsDomain (Localization.Away z0) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away z0) hle
  exact (qRingToLocZ_injective hn U k₀).isDomain (qRingToLocZ n U k₀).toRingHom

lemma qZ_ne_zero {n : ℕ} (_hn : 2 ≤ n) (U : Type*) (k : Fin n) :
    (qZ (U := U) k) ≠ 0 := by
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  intro h0
  have h1 := congrArg (qRingToLocZ n U k) h0
  rw [map_zero] at h1
  have hz : qRingToLocZ n U k (qZ k) =
      algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) z0 := by
    change elimBMap n U k (X (Sum.inr (Sum.inl k))) = _
    simp [elimBMap, splitBEquiv, z0]
  rw [hz] at h1
  have hle : Submonoid.powers z0 ≤ nonZeroDivisors (MvPolynomial (QVarNoB n U k) ℂ) := by
    rintro _ ⟨j, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero j (X_ne_zero _)
  exact X_ne_zero _ (IsLocalization.injective (Localization.Away z0) hle (by simpa using h1))

lemma qB_ne_zero {n : ℕ} (hn : 2 ≤ n) (U : Type*) (k : Fin n) :
    (qB (U := U) k) ≠ 0 := by
  intro h0
  have h1 := congrArg (swapBZRing n U) h0
  rw [swapBZRing_qB, map_zero] at h1
  exact qZ_ne_zero hn U k h1

/-- Ring isomorphism `Localization.Away (qZ k) ≃+* Localization.Away z0`. -/
noncomputable def locZRingEquiv {n : ℕ} (U : Type*) (k : Fin n) :
    Localization.Away (qZ (U := U) k) ≃+*
      Localization.Away (X (Sum.inr (Sum.inl k)) : MvPolynomial (QVarNoB n U k) ℂ) := by
  set z0 : MvPolynomial (QVarNoB n U k) ℂ := X (Sum.inr (Sum.inl k))
  have hunit1 : IsUnit ((qRingToLocZ n U k).toRingHom (qZ k)) := by
    have : (qRingToLocZ n U k).toRingHom (qZ k) =
        algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) z0 := by
      change elimBMap n U k (X (Sum.inr (Sum.inl k))) = _
      simp [elimBMap, splitBEquiv, z0]
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit z0
  let fwd : Localization.Away (qZ (U := U) k) →+* Localization.Away z0 :=
    IsLocalization.Away.lift (qZ k) hunit1
  let bwdPoly : MvPolynomial (QVarNoB n U k) ℂ →+* Localization.Away (qZ (U := U) k) :=
    (algebraMap (QRing n U) (Localization.Away (qZ (U := U) k))).comp
      (qMk.toRingHom.comp (MvPolynomial.rename (fun w => splitBEquiv n U k (some w))).toRingHom)
  have hbwdPoly_C : ∀ c : ℂ,
      bwdPoly (C c) = algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (C c)) := by
    intro c
    simp only [bwdPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
  have hbwdPoly_X : ∀ w : QVarNoB n U k,
      bwdPoly (X w) =
        algebraMap (QRing n U) (Localization.Away (qZ k))
          (qMk (X (splitBEquiv n U k (some w)))) := by
    intro w
    simp only [bwdPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  have hunit2 : IsUnit (bwdPoly z0) := by
    have : bwdPoly z0 = algebraMap (QRing n U) (Localization.Away (qZ k)) (qZ k) := by
      rw [hbwdPoly_X]; rfl
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit (qZ k)
  let bwd : Localization.Away z0 →+* Localization.Away (qZ (U := U) k) :=
    IsLocalization.Away.lift z0 hunit2
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (qZ (U := U) k))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change bwd (fwd (algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (C c)))) =
        algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (C c))
      have h1 : fwd (algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (C c))) =
          algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0) (C c) := by
        rw [IsLocalization.Away.lift_eq]
        change elimBMap n U k (C c) = _
        rw [elimBMap, aeval_C]
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (QVarNoB n U k) ℂ)
          (Localization.Away z0) c
      rw [h1, IsLocalization.Away.lift_eq, hbwdPoly_C]
    · intro v
      change bwd (fwd (algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (X v)))) =
        algebraMap (QRing n U) (Localization.Away (qZ k)) (qMk (X v))
      rcases v with j | (j | u)
      · by_cases hjk : j = k
        · subst hjk
          have hsum : algebraMap (QRing n U) (Localization.Away (qZ (U := U) j)) (qB j) *
              algebraMap (QRing n U) (Localization.Away (qZ (U := U) j)) (qZ j) +
              bwdPoly (quadRem n U j) = 0 := by
            have hq : qMk (quadPoly n U) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            have hq' : algebraMap (QRing n U) (Localization.Away (qZ (U := U) j))
                (qMk (quadPoly n U)) = 0 := by rw [hq, map_zero]
            have hsum_rhs :
                bwdPoly (quadRem n U j) =
                  ∑ i ∈ Finset.univ.erase j,
                    algebraMap (QRing n U) (Localization.Away (qZ (U := U) j)) (qB i) *
                      algebraMap (QRing n U) (Localization.Away (qZ (U := U) j)) (qZ i) := by
              unfold quadRem
              rw [map_sum]
              refine (Finset.sum_bij
                (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : { i : Fin n // i ≠ j }))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
                (fun i hi => by
                  rw [map_mul, hbwdPoly_X, hbwdPoly_X]
                  rfl)).symm
            rw [hsum_rhs, ← hq']
            unfold quadPoly
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_add, map_add, map_mul,
              map_mul, map_sum, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]; rfl
          have hmul_eq :
              bwd (fwd (algebraMap (QRing n U) (Localization.Away (qZ j)) (qB j))) *
                algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j) =
              algebraMap (QRing n U) (Localization.Away (qZ j)) (qB j) *
                algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j) := by
            have h1 : fwd (algebraMap (QRing n U) (Localization.Away (qZ j)) (qB j)) =
                -algebraMap _ (Localization.Away z0) (quadRem n U j) *
                  IsLocalization.Away.invSelf z0 := by
              rw [IsLocalization.Away.lift_eq]
              change elimBMap n U j (X (Sum.inl j)) = _
              simp [elimBMap, splitBEquiv, z0]
            rw [h1, map_mul, map_neg, IsLocalization.Away.lift_eq]
            have hinv : bwd (IsLocalization.Away.invSelf z0) *
                algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j) = 1 := by
              have h2 := congrArg bwd (IsLocalization.Away.mul_invSelf z0)
              rw [map_mul, map_one, mul_comm] at h2
              have hbwdz : bwd (algebraMap _ (Localization.Away z0) z0) =
                  algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j) := by
                rw [IsLocalization.Away.lift_eq, hbwdPoly_X]; rfl
              rwa [hbwdz] at h2
            calc
              -(bwdPoly (quadRem n U j)) * bwd (IsLocalization.Away.invSelf z0) *
                  algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j)
                = -(bwdPoly (quadRem n U j)) * (bwd (IsLocalization.Away.invSelf z0) *
                    algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j)) := by ring
              _ = -(bwdPoly (quadRem n U j)) * 1 := by rw [hinv]
              _ = -(bwdPoly (quadRem n U j)) := mul_one _
              _ = algebraMap (QRing n U) (Localization.Away (qZ j)) (qB j) *
                    algebraMap (QRing n U) (Localization.Away (qZ j)) (qZ j) :=
                      (eq_neg_of_add_eq_zero_left hsum).symm
          have hzU : IsUnit (algebraMap (QRing n U) (Localization.Away (qZ (U := U) j)) (qZ j)) :=
            IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (qZ (U := U) j))
              (qZ (U := U) j)
          exact hzU.mul_right_cancel hmul_eq
        · have h1 : fwd (algebraMap (QRing n U) (Localization.Away (qZ k))
              (qMk (X (Sum.inl j)))) =
              algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0)
                (X (Sum.inl ⟨j, hjk⟩)) := by
            rw [IsLocalization.Away.lift_eq]
            change elimBMap n U k (X (Sum.inl j)) = _
            simp [elimBMap, splitBEquiv, hjk, z0]
          rw [h1, IsLocalization.Away.lift_eq, hbwdPoly_X]; rfl
      · have h1 : fwd (algebraMap (QRing n U) (Localization.Away (qZ k))
            (qMk (X (Sum.inr (Sum.inl j))))) =
            algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0)
              (X (Sum.inr (Sum.inl j))) := by
          rw [IsLocalization.Away.lift_eq]
          change elimBMap n U k (X (Sum.inr (Sum.inl j))) = _
          simp [elimBMap, splitBEquiv, z0]
        rw [h1, IsLocalization.Away.lift_eq, hbwdPoly_X]; rfl
      · have h1 : fwd (algebraMap (QRing n U) (Localization.Away (qZ k))
            (qMk (X (Sum.inr (Sum.inr u))))) =
            algebraMap (MvPolynomial (QVarNoB n U k) ℂ) (Localization.Away z0)
              (X (Sum.inr (Sum.inr u))) := by
          rw [IsLocalization.Away.lift_eq]
          change elimBMap n U k (X (Sum.inr (Sum.inr u))) = _
          simp [elimBMap, splitBEquiv, z0]
        rw [h1, IsLocalization.Away.lift_eq, hbwdPoly_X]; rfl
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z0)
    apply MvPolynomial.ringHom_ext
    · intro c
      change fwd (bwd (algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
        (Localization.Away z0) (C c))) = _
      rw [IsLocalization.Away.lift_eq, hbwdPoly_C, IsLocalization.Away.lift_eq]
      change elimBMap n U k (C c) = _
      rw [elimBMap, aeval_C]
      exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (QVarNoB n U k) ℂ)
        (Localization.Away z0) c
    · intro w
      change fwd (bwd (algebraMap (MvPolynomial (QVarNoB n U k) ℂ)
        (Localization.Away z0) (X w))) = _
      rw [IsLocalization.Away.lift_eq, hbwdPoly_X, IsLocalization.Away.lift_eq]
      change elimBMap n U k (X (splitBEquiv n U k (some w))) = _
      simp [elimBMap, z0]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => RingHom.congr_fun hbf x
      right_inv := fun x => RingHom.congr_fun hfb x
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

/-- `QRing n U` is integrally closed (normal) for all `n ≥ 2`. -/
lemma isIntegrallyClosed_qRing {n : ℕ} (hn : 2 ≤ n) (U : Type*) :
    IsIntegrallyClosed (QRing n U) := by
  have : IsDomain (QRing n U) := isDomain_qRing hn U
  let k₀ : Fin n := ⟨0, by omega⟩
  have hz_ne : (qZ (U := U) k₀) ≠ 0 := qZ_ne_zero hn U k₀
  have hb_ne : (qB (U := U) k₀) ≠ 0 := qB_ne_zero hn U k₀
  set z0 : MvPolynomial (QVarNoB n U k₀) ℂ := X (Sum.inr (Sum.inl k₀))
  have hle_z : Submonoid.powers (qZ (U := U) k₀) ≤ nonZeroDivisors (QRing n U) := by
    rintro _ ⟨m, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero m hz_ne
  have hle_b : Submonoid.powers (qB (U := U) k₀) ≤ nonZeroDivisors (QRing n U) := by
    rintro _ ⟨m, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero m hb_ne
  have hle_z0 : Submonoid.powers z0 ≤ nonZeroDivisors (MvPolynomial (QVarNoB n U k₀) ℂ) := by
    rintro _ ⟨m, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero m (X_ne_zero _)
  have : IsDomain (Localization.Away z0) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away z0) hle_z0
  have : IsDomain (Localization.Away (qZ (U := U) k₀)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (qZ k₀)) hle_z
  have : IsDomain (Localization.Away (qB (U := U) k₀)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (qB k₀)) hle_b
  have : IsIntegrallyClosed (Localization.Away z0) :=
    isIntegrallyClosed_localization_away z0 (X_ne_zero _)
  have hIC_locZ : IsIntegrallyClosed (Localization.Away (qZ (U := U) k₀)) :=
    isIntegrallyClosed_of_ringEquiv (locZRingEquiv U k₀)
  have hmap_BZ :
      Submonoid.map (swapBZRing n U).toRingEquiv.toMonoidHom (Submonoid.powers (qB (U := U) k₀)) =
        Submonoid.powers (qZ (U := U) k₀) := by
    ext y
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      rw [map_pow]
      change (qZ k₀) ^ m = (swapBZRing n U (qB k₀)) ^ m
      rw [swapBZRing_qB]
    · rintro ⟨m, rfl⟩
      refine ⟨(qB k₀) ^ m, ⟨m, rfl⟩, ?_⟩
      rw [map_pow]
      change (swapBZRing n U (qB k₀)) ^ m = (qZ k₀) ^ m
      rw [swapBZRing_qB]
  let locBToZ : Localization.Away (qB (U := U) k₀) ≃+* Localization.Away (qZ (U := U) k₀) :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.Away (qB (U := U) k₀))
      (Localization.Away (qZ (U := U) k₀))
      (swapBZRing n U).toRingEquiv hmap_BZ
  have hIC_locB : IsIntegrallyClosed (Localization.Away (qB (U := U) k₀)) :=
    isIntegrallyClosed_of_ringEquiv locBToZ
  have hmem_loc : ∀ (g : QRing n U) (hg : g ≠ 0)
      [IsDomain (Localization.Away g)] [IsIntegrallyClosed (Localization.Away g)]
      (x : FractionRing (QRing n U)), IsIntegral (QRing n U) x →
      ∃ (p : QRing n U) (m : ℕ),
        algebraMap (QRing n U) (FractionRing (QRing n U)) (g ^ m) * x =
          algebraMap (QRing n U) (FractionRing (QRing n U)) p := by
    intro g hg _ _ x hx
    have hleg : Submonoid.powers g ≤ nonZeroDivisors (QRing n U) := by
      rintro _ ⟨m, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero m hg
    have hRL_inj : Function.Injective (algebraMap (QRing n U) (Localization.Away g)) :=
      IsLocalization.injective (Localization.Away g) hleg
    let emb : Localization.Away g →+* FractionRing (QRing n U) :=
      IsLocalization.Away.lift g
        (IsLocalization.map_units (FractionRing (QRing n U))
          ⟨g, mem_nonZeroDivisors_iff_ne_zero.mpr hg⟩)
    let : Algebra (Localization.Away g) (FractionRing (QRing n U)) := emb.toAlgebra
    have : IsScalarTower (QRing n U) (Localization.Away g) (FractionRing (QRing n U)) :=
      IsScalarTower.of_algebraMap_eq fun r =>
        (IsLocalization.Away.lift_eq g _ r).symm
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) a
      have hr' : emb (a * algebraMap (QRing n U) (Localization.Away g) (g ^ m)) =
          algebraMap (QRing n U) (FractionRing (QRing n U)) r := by
        rw [hr]; exact IsLocalization.Away.lift_eq g _ r
      rw [map_mul, ha, zero_mul] at hr'
      have hr0 : r = 0 := IsFractionRing.injective (QRing n U) (FractionRing (QRing n U))
        (by simpa using hr'.symm)
      rw [hr0, map_zero] at hr
      have hgu : IsUnit (algebraMap (QRing n U) (Localization.Away g) (g ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).pow m
      exact (mul_eq_zero.mp hr).resolve_right hgu.ne_zero
    have : IsFractionRing (Localization.Away g) (FractionRing (QRing n U)) := by
      refine ⟨fun ⟨a, ha⟩ => ?_, fun z => ?_, fun {a b} hab => ⟨1, by simp [hemb_inj hab]⟩⟩
      · change IsUnit (emb a)
        exact IsUnit.mk0 (emb a) (fun h0 =>
          mem_nonZeroDivisors_iff_ne_zero.mp ha (hemb_inj (by simpa using h0)))
      · obtain ⟨⟨r, ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors (QRing n U)) z
        refine ⟨⟨algebraMap (QRing n U) (Localization.Away g) r,
          ⟨algebraMap (QRing n U) (Localization.Away g) s,
            mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
              mem_nonZeroDivisors_iff_ne_zero.mp hs
                (hRL_inj (h0.trans (map_zero _).symm)))⟩⟩, ?_⟩
        change z * emb (algebraMap _ _ s) = emb (algebraMap _ _ r)
        simpa [emb, IsLocalization.Away.lift_eq] using hzs
    have hxL : IsIntegral (Localization.Away g) x := by
      obtain ⟨P, hPmon, hPx⟩ := hx
      refine ⟨P.map (algebraMap (QRing n U) (Localization.Away g)), hPmon.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq (QRing n U) (Localization.Away g) (FractionRing (QRing n U))]
      exact hPx
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing (QRing n U))).mp
      (inferInstance : IsIntegrallyClosed (Localization.Away g)) hxL
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers g) y
    refine ⟨p, m, ?_⟩
    have h1 := congrArg emb hp
    rw [map_mul] at h1
    change emb y * emb (algebraMap _ _ (g ^ m)) = emb (algebraMap _ _ p) at h1
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
    rw [mul_comm, ← hy]
    exact h1
  rw [isIntegrallyClosed_iff (FractionRing (QRing n U))]
  intro x hx
  obtain ⟨p, k, hpk⟩ := hmem_loc (qB k₀) hb_ne x hx
  obtain ⟨q, m, hqm⟩ := hmem_loc (qZ k₀) hz_ne x hx
  have hrel_K :
      algebraMap (QRing n U) (FractionRing (QRing n U)) ((qZ k₀) ^ m * p) =
        algebraMap (QRing n U) (FractionRing (QRing n U)) ((qB k₀) ^ k * q) := by
    rw [map_mul, map_mul, ← hpk, ← hqm]; ring
  have hrel : (qZ k₀) ^ m * p = (qB k₀) ^ k * q :=
    IsFractionRing.injective (QRing n U) (FractionRing (QRing n U)) hrel_K
  have hdvd : ∀ (k : ℕ) (p q : QRing n U),
      (qZ k₀) ^ m * p = (qB k₀) ^ k * q → (qB k₀) ^ k ∣ p := by
    intro k
    induction k with
    | zero => intro p _ _; exact one_dvd p
    | succ k ih =>
      intro p q hEq
      have hb_dvd_p : qB k₀ ∣ p := by
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
        obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hmem : X (Sum.inr (Sum.inl k₀)) ^ m * P -
            X (Sum.inl k₀) ^ (k + 1) * Q ∈ QIdeal n U := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [qZ, qB, qMk, sub_eq_zero] using hEq
        rw [QIdeal, Ideal.mem_span_singleton] at hmem
        obtain ⟨Q₂, hQ₂⟩ := hmem
        let evB : MvPolynomial (QVar n U) ℂ →+* MvPolynomial (QVarNoB n U k₀) ℂ :=
          (Polynomial.evalRingHom 0).comp (polyInB n U k₀).toRingHom
        have hevB_b0 : evB (X (Sum.inl k₀)) = 0 := by
          simp [evB, polyInB, splitBEquiv]
        have hevB_z0 : evB (X (Sum.inr (Sum.inl k₀))) = z0 := by
          simp [evB, polyInB, splitBEquiv, z0]
        have hevB_quad : evB (quadPoly n U) = quadRem n U k₀ := by
          simp [evB, polyInB_quadPoly]
        have hB := congrArg evB hQ₂
        simp only [map_sub, map_mul, map_pow, hevB_b0, hevB_z0, hevB_quad,
          zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at hB
        have hZ := congrArg (polyInZ n U k₀) hB
        simp only [map_mul, map_pow, z0, polyInZ_z0, polyInZ_quadRem] at hZ
        let Tpoly : Polynomial (MvPolynomial (QVarNoBZ n U k₀) ℂ) :=
          ∑ j ∈ (polyInZ n U k₀ (evB P)).support,
            Polynomial.monomial j ((polyInZ n U k₀ (evB Q₂)).coeff (j + m))
        have hTpoly : Polynomial.C (quadRem0 n U k₀) * Tpoly = polyInZ n U k₀ (evB P) := by
          apply Polynomial.ext
          intro j
          rw [Polynomial.coeff_C_mul]
          dsimp [Tpoly]
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial]
          by_cases hj : j ∈ (polyInZ n U k₀ (evB P)).support
          · rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte]
              have hcj := congrArg (fun F => F.coeff (j + m)) hZ
              rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul] at hcj
              have : j + m - m = j := by omega
              simp only [Nat.le_add_left, ↓reduceIte, this] at hcj
              exact hcj.symm
            · intro b _ hbj; simp [hbj]
            · intro hnj; exact absurd hj hnj
          · rw [Finset.sum_eq_zero]
            · rw [mul_zero, (Polynomial.notMem_support_iff.mp hj).symm]
            · intro b hb
              have hbj : b ≠ j := fun h => hj (h ▸ hb)
              simp [hbj]
        let T : MvPolynomial (QVarNoB n U k₀) ℂ := (polyInZ n U k₀).symm Tpoly
        have hRT : quadRem n U k₀ * T = evB P := by
          apply (polyInZ n U k₀).injective
          rw [map_mul, polyInZ_quadRem, AlgEquiv.apply_symm_apply]
          exact hTpoly
        let liftT : MvPolynomial (QVar n U) ℂ := (polyInB n U k₀).symm (Polynomial.C T)
        have hevB_liftT : evB liftT = T := by
          simp [evB, liftT]
        have hevB_diff : evB (P - quadPoly n U * liftT) = 0 := by
          rw [map_sub, map_mul, hevB_quad, hevB_liftT, hRT, sub_self]
        let D : MvPolynomial (QVar n U) ℂ :=
          (polyInB n U k₀).symm (Polynomial.divX (polyInB n U k₀ (P - quadPoly n U * liftT)))
        have hD : X (Sum.inl k₀) * D = P - quadPoly n U * liftT := by
          apply (polyInB n U k₀).injective
          have hbX : polyInB n U k₀ (X (Sum.inl k₀)) = Polynomial.X := by
            simp [polyInB, splitBEquiv]
          rw [map_mul, hbX, AlgEquiv.apply_symm_apply, mul_comm]
          have hc0 : (polyInB n U k₀ (P - quadPoly n U * liftT)).coeff 0 = 0 := by
            simpa [evB, Polynomial.coeff_zero_eq_eval_zero] using hevB_diff
          have hdx := Polynomial.divX_mul_X_add (polyInB n U k₀ (P - quadPoly n U * liftT))
          rw [hc0, map_zero, add_zero] at hdx
          exact hdx
        refine ⟨qMk D, ?_⟩
        have hq0 : qMk (quadPoly n U) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have h1 := congrArg qMk hD
        simp only [map_mul, map_sub, hq0, zero_mul, sub_zero] at h1
        exact h1.symm
      obtain ⟨p', rfl⟩ := hb_dvd_p
      have hnext : (qZ k₀) ^ m * p' = (qB k₀) ^ k * q := by
        apply mul_left_cancel₀ hb_ne
        calc
          qB k₀ * ((qZ k₀) ^ m * p') = (qZ k₀) ^ m * (qB k₀ * p') := by ring
          _ = (qB k₀) ^ (k + 1) * q := hEq
          _ = qB k₀ * ((qB k₀) ^ k * q) := by rw [pow_succ]; ring
      obtain ⟨r, hr⟩ := ih p' q hnext
      exact ⟨r, by rw [hr, pow_succ]; ring⟩
  obtain ⟨p', hp'⟩ := hdvd k p q hrel
  refine ⟨p', ?_⟩
  have hbk_ne : algebraMap (QRing n U) (FractionRing (QRing n U)) ((qB k₀) ^ k) ≠ 0 := by
    intro h0
    exact pow_ne_zero k hb_ne
      (IsFractionRing.injective (QRing n U) (FractionRing (QRing n U)) (by simpa using h0))
  apply mul_left_cancel₀ hbk_ne
  rw [hpk, hp', map_mul]

/-! ### Blowup charts `blowupAlgebra (QJacIdeal n U) (qB k)` and SNC ideal -/

abbrev BCoord (n : ℕ) (U : Type*) (k : Fin n) :=
  Option ({ j : Fin n // j ≠ k } ⊕ { j : Fin n // j ≠ k } ⊕ U)

noncomputable def muBVar (n : ℕ) (U : Type*) (k : Fin n) :
    QVar n U → MvPolynomial (BCoord n U k) ℂ
  | Sum.inl j =>
      if h : j = k then X none else X none * X (some (Sum.inl ⟨j, h⟩))
  | Sum.inr (Sum.inl j) =>
      if h : j = k then
        -X none * ∑ i : { i : Fin n // i ≠ k },
          X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i)))
      else
        X none * X (some (Sum.inr (Sum.inl ⟨j, h⟩)))
  | Sum.inr (Sum.inr u) => X (some (Sum.inr (Sum.inr u)))

lemma aeval_muBVar_quadPoly (n : ℕ) (U : Type*) (k : Fin n) :
    aeval (muBVar n U k) (quadPoly n U) = 0 := by
  unfold quadPoly
  simp only [map_sum, map_mul, aeval_X]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [muBVar, ↓reduceDIte]
  have hsum :
      ∑ x ∈ Finset.univ.erase k,
        (if h : x = k then (X none : MvPolynomial (BCoord n U k) ℂ)
          else X none * X (some (Sum.inl ⟨x, h⟩))) *
        (if h : x = k then
          -X none * ∑ i : { i : Fin n // i ≠ k },
            X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i)))
          else X none * X (some (Sum.inr (Sum.inl ⟨x, h⟩)))) =
        ∑ i : { i : Fin n // i ≠ k },
          (X none : MvPolynomial (BCoord n U k) ℂ) * X none *
            (X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i)))) := by
    refine Finset.sum_bij
      (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : { j : Fin n // j ≠ k }))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
      (fun j hj => ?_)
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [hjk, ↓reduceDIte]
    ring
  rw [hsum, ← Finset.mul_sum]
  ring

noncomputable def muBHom (n : ℕ) (U : Type*) (k : Fin n) :
    QRing n U →ₐ[ℂ] MvPolynomial (BCoord n U k) ℂ :=
  Ideal.Quotient.liftₐ (QIdeal n U) (aeval (muBVar n U k)) fun f hf => by
    rw [QIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    rw [map_mul, aeval_muBVar_quadPoly, zero_mul]

lemma muBHom_qMk (n : ℕ) (U : Type*) (k : Fin n) (f : MvPolynomial (QVar n U) ℂ) :
    muBHom n U k (qMk f) = aeval (muBVar n U k) f := rfl

lemma qB_mem_QJacIdeal (n : ℕ) (U : Type*) (j : Fin n) :
    qB (U := U) j ∈ QJacIdeal n U :=
  Ideal.subset_span ⟨⟨j.val, by omega⟩, by simp [quadGen]⟩

lemma qZ_mem_QJacIdeal (n : ℕ) (U : Type*) (j : Fin n) :
    qZ (U := U) j ∈ QJacIdeal n U :=
  Ideal.subset_span ⟨⟨j.val + n, by omega⟩, by
    have hlt : ¬ j.val + n < n := by omega
    simp [quadGen, hlt]⟩

noncomputable def blowupBwdB (n : ℕ) (U : Type*) (k : Fin n) :
    MvPolynomial (BCoord n U k) ℂ →ₐ[ℂ] blowupAlgebra (QJacIdeal n U) (qB k) :=
  MvPolynomial.aeval fun w =>
    match w with
    | none =>
        ⟨algebraMap (QRing n U) (Localization.Away (qB k)) (qB k),
          Subalgebra.algebraMap_mem _ _⟩
    | some (Sum.inl j) =>
        ⟨algebraMap (QRing n U) (Localization.Away (qB k)) (qB j.val) *
            IsLocalization.Away.invSelf (qB (U := U) k),
          Algebra.subset_adjoin ⟨qB j.val, qB_mem_QJacIdeal n U j.val, rfl⟩⟩
    | some (Sum.inr (Sum.inl j)) =>
        ⟨algebraMap (QRing n U) (Localization.Away (qB k)) (qZ j.val) *
            IsLocalization.Away.invSelf (qB (U := U) k),
          Algebra.subset_adjoin ⟨qZ j.val, qZ_mem_QJacIdeal n U j.val, rfl⟩⟩
    | some (Sum.inr (Sum.inr u)) =>
        ⟨algebraMap (QRing n U) (Localization.Away (qB k)) (qU u),
          Subalgebra.algebraMap_mem _ _⟩

lemma blowupBwdB_muBHom (n : ℕ) (U : Type*) (k : Fin n) (a : QRing n U) :
    blowupBwdB n U k (muBHom n U k a) =
      algebraMap (QRing n U) (blowupAlgebra (QJacIdeal n U) (qB k)) a := by
  let invBk : Localization.Away (qB (U := U) k) :=
    IsLocalization.Away.invSelf (qB (U := U) k)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C c =>
    ext
    change (blowupBwdB n U k (aeval (muBVar n U k) (C c))).val = _
    rw [aeval_C, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (QRing n U) (Localization.Away (qB k)) c)
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p v hp =>
    have hstep : blowupBwdB n U k (muBHom n U k (qMk (X v))) =
        algebraMap (QRing n U) (blowupAlgebra (QJacIdeal n U) (qB k)) (qMk (X v)) := by
      ext
      rw [muBHom_qMk, aeval_X]
      rcases v with j | (j | u)
      · by_cases hjk : j = k
        · subst hjk
          simp only [muBVar, ↓reduceDIte]
          rw [blowupBwdB, aeval_X]; rfl
        · simp only [muBVar, hjk, ↓reduceDIte, map_mul, Subalgebra.coe_mul, blowupBwdB, aeval_X]
          change algebraMap (QRing n U) _ (qB k) * (algebraMap (QRing n U) _ (qB j) * invBk) =
            algebraMap (QRing n U) _ (qB j)
          calc
            algebraMap (QRing n U) _ (qB k) * (algebraMap (QRing n U) _ (qB j) * invBk)
              = algebraMap (QRing n U) _ (qB j) * (algebraMap (QRing n U) _ (qB k) * invBk) := by
                  ring
            _ = algebraMap (QRing n U) (Localization.Away (qB k)) (qB j) * 1 := by
                  rw [IsLocalization.Away.mul_invSelf (S := Localization.Away (qB (U := U) k))]
            _ = algebraMap (QRing n U) (Localization.Away (qB k)) (qB j) := mul_one _
      · by_cases hjk : j = k
        · subst hjk
          simp only [muBVar, ↓reduceDIte, map_mul, map_neg, map_sum, Subalgebra.coe_mul,
            Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum, blowupBwdB, aeval_X]
          have hq0 : algebraMap (QRing n U) (Localization.Away (qB (U := U) j))
              (qMk (quadPoly n U)) = 0 := by
            have : qMk (quadPoly n U) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [this, map_zero]
          have hquad :
              algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB j) *
                algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qZ j) +
              ∑ i : { i : Fin n // i ≠ j },
                algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB i.val) *
                  algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qZ i.val) = 0 := by
            have hsum_rhs :
                ∑ i : { i : Fin n // i ≠ j },
                  algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB i.val) *
                    algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qZ i.val) =
                ∑ i ∈ Finset.univ.erase j,
                  algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB i) *
                    algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qZ i) := by
              refine (Finset.sum_bij
                (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : { i : Fin n // i ≠ j }))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
                (fun _ _ => rfl)).symm
            rw [hsum_rhs, ← hq0]
            unfold quadPoly
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_add, map_add, map_mul,
              map_mul, map_sum, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]; rfl
          have hinv : algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB j) *
              invBk = 1 :=
            IsLocalization.Away.mul_invSelf (qB (U := U) j)
          have hu : IsUnit (algebraMap (QRing n U) (Localization.Away (qB (U := U) j)) (qB j)) :=
            IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (qB (U := U) j))
              (qB (U := U) j)
          apply hu.mul_right_cancel
          change -(algebraMap (QRing n U) (Localization.Away (qB j)) (qB j)) *
              (∑ i : { i : Fin n // i ≠ j },
                algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) * invBk *
                (algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val) * invBk)) *
              algebraMap (QRing n U) (Localization.Away (qB j)) (qB j) =
            algebraMap (QRing n U) (Localization.Away (qB j)) (qZ j) *
              algebraMap (QRing n U) (Localization.Away (qB j)) (qB j)
          have hterm :
              -(algebraMap (QRing n U) (Localization.Away (qB j)) (qB j)) *
                (∑ i : { i : Fin n // i ≠ j },
                  algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) * invBk *
                  (algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val) * invBk)) *
                algebraMap (QRing n U) (Localization.Away (qB j)) (qB j) =
              -(∑ i : { i : Fin n // i ≠ j },
                algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) *
                  algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val)) := by
            rw [neg_mul, neg_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum,
              ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc
              -(algebraMap (QRing n U) (Localization.Away (qB j)) (qB j) *
                (algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) * invBk *
                  (algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val) * invBk) *
                  algebraMap (QRing n U) (Localization.Away (qB j)) (qB j)))
                = -(algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) *
                    algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val) *
                    (algebraMap (QRing n U) (Localization.Away (qB j)) (qB j) * invBk) *
                    (algebraMap (QRing n U) (Localization.Away (qB j)) (qB j) * invBk)) := by
                      ring
              _ = -(algebraMap (QRing n U) (Localization.Away (qB j)) (qB i.val) *
                    algebraMap (QRing n U) (Localization.Away (qB j)) (qZ i.val)) := by
                      rw [hinv]; ring
          rw [hterm, mul_comm]
          exact (eq_neg_of_add_eq_zero_left hquad).symm
        · simp only [muBVar, hjk, ↓reduceDIte, map_mul, Subalgebra.coe_mul, blowupBwdB, aeval_X]
          change algebraMap (QRing n U) _ (qB k) * (algebraMap (QRing n U) _ (qZ j) * invBk) =
            algebraMap (QRing n U) _ (qZ j)
          calc
            algebraMap (QRing n U) _ (qB k) * (algebraMap (QRing n U) _ (qZ j) * invBk)
              = algebraMap (QRing n U) _ (qZ j) * (algebraMap (QRing n U) _ (qB k) * invBk) := by
                  ring
            _ = algebraMap (QRing n U) (Localization.Away (qB k)) (qZ j) * 1 := by
                  rw [IsLocalization.Away.mul_invSelf (S := Localization.Away (qB (U := U) k))]
            _ = algebraMap (QRing n U) (Localization.Away (qB k)) (qZ j) := mul_one _
      · simp [muBVar, blowupBwdB, qU]
    change blowupBwdB n U k (muBHom n U k (qMk p)) =
      algebraMap (QRing n U) (blowupAlgebra (QJacIdeal n U) (qB k)) (qMk p) at hp
    change blowupBwdB n U k (muBHom n U k (qMk p * qMk (X v))) =
      algebraMap (QRing n U) (blowupAlgebra (QJacIdeal n U) (qB k)) (qMk p * qMk (X v))
    rw [map_mul, map_mul, map_mul, hp, hstep]

/-- The `ℂ`-algebra isomorphism
`blowupAlgebra (QJacIdeal n U) (qB k) ≃ₐ[ℂ] MvPolynomial (BCoord n U k) ℂ`. -/
noncomputable def blowupEquivB (n : ℕ) (U : Type*) (k : Fin n) :
    blowupAlgebra (QJacIdeal n U) (qB k) ≃ₐ[ℂ] MvPolynomial (BCoord n U k) ℂ := by
  let invBk : Localization.Away (qB (U := U) k) :=
    IsLocalization.Away.invSelf (qB (U := U) k)
  have hunitX : IsUnit (algebraMap (MvPolynomial (BCoord n U k) ℂ)
      (Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ))
      (muBHom n U k (qB k))) := by
    have : muBHom n U k (qB k) = X none := by
      rw [qB, muBHom_qMk, aeval_X]; simp [muBVar]
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit (X none)
  let ρ : Localization.Away (qB (U := U) k) →+*
      Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ) :=
    IsLocalization.Away.lift (qB k)
      (g := (algebraMap (MvPolynomial (BCoord n U k) ℂ)
        (Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ))).comp
        (muBHom n U k).toRingHom) hunitX
  have hρ_inv : ρ invBk =
      IsLocalization.Away.invSelf (X none : MvPolynomial (BCoord n U k) ℂ) := by
    have hmul : ρ invBk *
        algebraMap (MvPolynomial (BCoord n U k) ℂ)
          (Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ)) (X none) = 1 := by
      have h1 := congrArg ρ (IsLocalization.Away.mul_invSelf (qB (U := U) k))
      rw [map_mul, map_one, mul_comm] at h1
      have hbk : ρ (algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (qB k)) =
          algebraMap (MvPolynomial (BCoord n U k) ℂ)
            (Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ)) (X none) := by
        rw [IsLocalization.Away.lift_eq]
        change algebraMap _ _ (muBHom n U k (qB k)) = _
        rw [qB, muBHom_qMk, aeval_X]; simp [muBVar]
      rwa [hbk] at h1
    have hu : IsUnit (algebraMap (MvPolynomial (BCoord n U k) ℂ)
        (Localization.Away (X none : MvPolynomial (BCoord n U k) ℂ)) (X none)) :=
      IsLocalization.Away.algebraMap_isUnit (X none)
    apply hu.mul_right_cancel
    rw [hmul, mul_comm, IsLocalization.Away.mul_invSelf]
  set PB := MvPolynomial (BCoord n U k) ℂ
  set LB := Localization.Away (X none : PB)
  have hρ_bwd : ∀ P : PB,
      ρ (blowupBwdB n U k P).val = algebraMap PB LB P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : (blowupBwdB n U k (C c)).val =
          algebraMap (QRing n U) (Localization.Away (qB (U := U) k))
            (algebraMap ℂ (QRing n U) c) := by
        rw [blowupBwdB, aeval_C]
        exact IsScalarTower.algebraMap_apply ℂ (QRing n U) (Localization.Away (qB (U := U) k)) c
      rw [this, IsLocalization.Away.lift_eq]
      change algebraMap PB LB (muBHom n U k (algebraMap ℂ (QRing n U) c)) = algebraMap PB LB (C c)
      rw [AlgHom.commutes]
      rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p w hp =>
      have hX : ρ (blowupBwdB n U k (X w)).val = algebraMap PB LB (X w) := by
        cases w with
        | none =>
          simp only [blowupBwdB, aeval_X]
          rw [IsLocalization.Away.lift_eq]
          change algebraMap PB LB (muBHom n U k (qB k)) = _
          rw [qB, muBHom_qMk, aeval_X]; simp [muBVar]
        | some y =>
          rcases y with j | (j | u)
          · simp only [blowupBwdB, aeval_X, map_mul]
            rw [IsLocalization.Away.lift_eq, hρ_inv]
            change algebraMap PB LB (muBHom n U k (qB j.val)) *
              IsLocalization.Away.invSelf (X none : PB) = _
            rw [qB, muBHom_qMk, aeval_X]
            simp only [muBVar, j.property, ↓reduceDIte, map_mul]
            calc
              algebraMap PB LB (X none) * algebraMap PB LB (X (some (Sum.inl j))) *
                  IsLocalization.Away.invSelf (X none : PB)
                = algebraMap PB LB (X (some (Sum.inl j))) *
                    (algebraMap PB LB (X none) * IsLocalization.Away.invSelf (X none : PB)) := by
                      ring
              _ = algebraMap PB LB (X (some (Sum.inl j))) * 1 := by
                    rw [IsLocalization.Away.mul_invSelf]
              _ = algebraMap PB LB (X (some (Sum.inl j))) := mul_one _
          · simp only [blowupBwdB, aeval_X, map_mul]
            rw [IsLocalization.Away.lift_eq, hρ_inv]
            change algebraMap PB LB (muBHom n U k (qZ j.val)) *
              IsLocalization.Away.invSelf (X none : PB) = _
            rw [qZ, muBHom_qMk, aeval_X]
            simp only [muBVar, j.property, ↓reduceDIte, map_mul]
            calc
              algebraMap PB LB (X none) * algebraMap PB LB (X (some (Sum.inr (Sum.inl j)))) *
                  IsLocalization.Away.invSelf (X none : PB)
                = algebraMap PB LB (X (some (Sum.inr (Sum.inl j)))) *
                    (algebraMap PB LB (X none) * IsLocalization.Away.invSelf (X none : PB)) := by
                      ring
              _ = algebraMap PB LB (X (some (Sum.inr (Sum.inl j)))) * 1 := by
                    rw [IsLocalization.Away.mul_invSelf]
              _ = algebraMap PB LB (X (some (Sum.inr (Sum.inl j)))) := mul_one _
          · simp only [blowupBwdB, aeval_X]
            rw [IsLocalization.Away.lift_eq]
            change algebraMap PB LB (muBHom n U k (qU u)) = _
            rw [qU, muBHom_qMk, aeval_X]; rfl
      rw [map_mul, Subalgebra.coe_mul, map_mul, hp, hX, map_mul]
  have hbwd_inj : Function.Injective (blowupBwdB n U k) := by
    intro p₁ p₂ h
    have h1 := congrArg (fun z : blowupAlgebra (QJacIdeal n U) (qB k) => ρ z.val) h
    rw [hρ_bwd, hρ_bwd] at h1
    have hle : Submonoid.powers (X none : MvPolynomial (BCoord n U k) ℂ) ≤
        nonZeroDivisors (MvPolynomial (BCoord n U k) ℂ) := by
      rintro _ ⟨m, rfl⟩; rw [mem_nonZeroDivisors_iff_ne_zero]; exact pow_ne_zero m (X_ne_zero _)
    exact IsLocalization.injective (Localization.Away (X none)) hle h1
  have hbwd_surj : Function.Surjective (blowupBwdB n U k) := by
    intro ⟨y, hy⟩
    change y ∈ Algebra.adjoin (QRing n U) _ at hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro x ⟨h, hh, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨r, rfl⟩
        unfold quadGen
        split_ifs with hr
        · let j : Fin n := ⟨r.val, hr⟩
          by_cases hjk : j = k
          · refine ⟨1, ?_⟩
            ext
            rw [map_one]
            change (1 : Localization.Away (qB (U := U) k)) =
              algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (qB j) *
                IsLocalization.Away.invSelf (qB (U := U) k)
            rw [hjk, IsLocalization.Away.mul_invSelf]
          · exact ⟨X (some (Sum.inl ⟨j, hjk⟩)), by ext; simp [blowupBwdB, j]⟩
        · let j : Fin n := ⟨r.val - n, by omega⟩
          by_cases hjk : j = k
          · refine ⟨-∑ i : { i : Fin n // i ≠ k },
              X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i))), ?_⟩
            ext
            change (blowupBwdB n U k (-∑ i : { i : Fin n // i ≠ k },
                X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i))))).val =
              algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (qZ j) *
                IsLocalization.Away.invSelf (qB (U := U) k)
            rw [hjk]
            have hbk_eq := congrArg Subtype.val (blowupBwdB_muBHom n U k (qZ k))
            have hinv : algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (qB k) *
                invBk = 1 :=
              IsLocalization.Away.mul_invSelf (qB (U := U) k)
            have hu : IsUnit (algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (qB k)) :=
              IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (qB (U := U) k))
                (qB (U := U) k)
            apply hu.mul_right_cancel
            have hmuZ : muBHom n U k (qZ k) =
                -X none * ∑ i : { i : Fin n // i ≠ k },
                  X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i))) := by
              rw [qZ, muBHom_qMk, aeval_X]; simp [muBVar]
            rw [hmuZ, map_mul, map_neg, map_sum, Subalgebra.coe_mul, Subalgebra.coe_neg,
              AddSubmonoidClass.coe_finsetSum] at hbk_eq
            simp only [blowupBwdB, map_neg, map_sum, map_mul, aeval_X,
              Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul] at hbk_eq ⊢
            calc
              -(∑ x : { i : Fin n // i ≠ k },
                  algebraMap (QRing n U) _ (qB x.val) * invBk *
                    (algebraMap (QRing n U) _ (qZ x.val) * invBk)) *
                algebraMap (QRing n U) _ (qB k)
                = -(algebraMap (QRing n U) _ (qB k)) *
                    (∑ x : { i : Fin n // i ≠ k },
                      algebraMap (QRing n U) _ (qB x.val) * invBk *
                        (algebraMap (QRing n U) _ (qZ x.val) * invBk)) := by ring
              _ = algebraMap (QRing n U) _ (qZ k) := hbk_eq
              _ = algebraMap (QRing n U) _ (qZ k) * 1 := (mul_one _).symm
              _ = algebraMap (QRing n U) _ (qZ k) *
                    (algebraMap (QRing n U) _ (qB k) * invBk) := by rw [hinv]
              _ = algebraMap (QRing n U) _ (qZ k) * invBk *
                    algebraMap (QRing n U) _ (qB k) := by ring
          · exact ⟨X (some (Sum.inr (Sum.inl ⟨j, hjk⟩))), by ext; simp [blowupBwdB, j]⟩
      · exact ⟨0, by ext; simp⟩
      · rintro h₁ h₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        refine ⟨p₁ + p₂, ?_⟩
        ext
        have h1 := congrArg Subtype.val hp₁
        have h2 := congrArg Subtype.val hp₂
        simp only [map_add, Subalgebra.coe_add, add_mul]
        rw [h1, h2]
      · rintro a h₁ _ ⟨p₁, hp₁⟩
        refine ⟨muBHom n U k a * p₁, ?_⟩
        ext
        have h1 := congrArg Subtype.val hp₁
        have ha := congrArg Subtype.val (blowupBwdB_muBHom n U k a)
        simp only [map_mul, Subalgebra.coe_mul]
        rw [ha, h1]
        change algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) a *
            (algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) h₁ *
              IsLocalization.Away.invSelf (qB (U := U) k)) =
          algebraMap (QRing n U) (Localization.Away (qB (U := U) k)) (a * h₁) *
            IsLocalization.Away.invSelf (qB (U := U) k)
        rw [map_mul, mul_assoc]
    · intro a
      exact ⟨muBHom n U k a, blowupBwdB_muBHom n U k a⟩
    · rintro x y _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      refine ⟨p₁ + p₂, ?_⟩
      ext
      have h1 := congrArg Subtype.val hp₁
      have h2 := congrArg Subtype.val hp₂
      simp [h1, h2]
    · rintro x y _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      refine ⟨p₁ * p₂, ?_⟩
      ext
      have h1 := congrArg Subtype.val hp₁
      have h2 := congrArg Subtype.val hp₂
      simp [h1, h2]
  exact (AlgEquiv.ofBijective (blowupBwdB n U k) ⟨hbwd_inj, hbwd_surj⟩).symm

lemma blowupEquivB_comp_algebraMap (n : ℕ) (U : Type*) (k : Fin n) (a : QRing n U) :
    blowupEquivB n U k (algebraMap (QRing n U) (blowupAlgebra (QJacIdeal n U) (qB k)) a) =
      muBHom n U k a := by
  apply (blowupEquivB n U k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  have hsymm : (blowupEquivB n U k).symm (muBHom n U k a) = blowupBwdB n U k (muBHom n U k a) := by
    simp only [blowupEquivB, AlgEquiv.symm_symm]
    rfl
  rw [hsymm]
  exact (blowupBwdB_muBHom n U k a).symm

lemma map_muBHom_QJacIdeal (n : ℕ) (U : Type*) (k : Fin n) :
    Ideal.map (muBHom n U k).toRingHom (QJacIdeal n U) = Ideal.span {X none} := by
  apply le_antisymm
  · rw [QJacIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    unfold quadGen
    split_ifs with hr
    · let j : Fin n := ⟨r.val, hr⟩
      by_cases hjk : j = k
      · refine ⟨1, ?_⟩
        change muBHom n U k (qB j) = X none * 1
        rw [hjk, qB, muBHom_qMk, aeval_X]; simp [muBVar]
      · refine ⟨X (some (Sum.inl ⟨j, hjk⟩)), ?_⟩
        change muBHom n U k (qB j) = _
        rw [qB, muBHom_qMk, aeval_X]; simp [muBVar, hjk]
    · let j : Fin n := ⟨r.val - n, by omega⟩
      by_cases hjk : j = k
      · refine ⟨-∑ i : { i : Fin n // i ≠ k },
          X (some (Sum.inl i)) * X (some (Sum.inr (Sum.inl i))), ?_⟩
        change muBHom n U k (qZ j) = _
        rw [hjk, qZ, muBHom_qMk, aeval_X]; simp [muBVar]
      · refine ⟨X (some (Sum.inr (Sum.inl ⟨j, hjk⟩))), ?_⟩
        change muBHom n U k (qZ j) = _
        rw [qZ, muBHom_qMk, aeval_X]; simp [muBVar, hjk]
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : qB (U := U) k ∈ QJacIdeal n U := qB_mem_QJacIdeal n U k
    have heq : (muBHom n U k).toRingHom (qB k) = X none := by
      change muBHom n U k (qB k) = X none
      rw [qB, muBHom_qMk, aeval_X]; simp [muBVar]
    rw [← heq]
    exact Ideal.mem_map_of_mem _ hmem

/-! ### Exact Poincaré-residue discrepancy on `CQuadVar n U = Unit ⊕ QVar n U` -/

abbrev CQuadVar (n : ℕ) (U : Type*) := Unit ⊕ QVar n U

noncomputable def cQuadF1 (n : ℕ) (U : Type*) : MvPolynomial (CQuadVar n U) ℂ :=
  X (Sum.inl ())

noncomputable def cQuadF2 (n : ℕ) (U : Type*) : MvPolynomial (CQuadVar n U) ℂ :=
  ∑ k : Fin n, X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr (Sum.inl k)))

noncomputable def cMuBVar (n : ℕ) (U : Type*) (k : Fin n) :
    CQuadVar n U → MvPolynomial (BCoord n U k) ℂ
  | Sum.inl () => 0
  | Sum.inr v => muBVar n U k v

def canonEquivB (n : ℕ) (U : Type*) (k : Fin n) :
    CQuadVar n U ≃ Fin 2 ⊕ BCoord n U k where
  toFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl j) =>
        if h : j = k then Sum.inr none else Sum.inr (some (Sum.inl ⟨j, h⟩))
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        if h : j = k then Sum.inl 1 else Sum.inr (some (Sum.inr (Sum.inl ⟨j, h⟩)))
    | Sum.inr (Sum.inr (Sum.inr u)) => Sum.inr (some (Sum.inr (Sum.inr u)))
  invFun
    | Sum.inl 0 => Sum.inl ()
    | Sum.inl 1 => Sum.inr (Sum.inr (Sum.inl k))
    | Sum.inr none => Sum.inr (Sum.inl k)
    | Sum.inr (some (Sum.inl j)) => Sum.inr (Sum.inl j.val)
    | Sum.inr (some (Sum.inr (Sum.inl j))) => Sum.inr (Sum.inr (Sum.inl j.val))
    | Sum.inr (some (Sum.inr (Sum.inr u))) => Sum.inr (Sum.inr (Sum.inr u))
  left_inv x := by
    rcases x with ⟨⟩ | (j | (j | u))
    · rfl
    · by_cases h : j = k <;> simp [h]
    · by_cases h : j = k <;> simp [h]
    · rfl
  right_inv x := by
    rcases x with i | y
    · fin_cases i <;> simp
    · cases y with
      | none => simp
      | some z =>
        rcases z with j | (j | u)
        · simp [j.property]
        · simp [j.property]
        · rfl

lemma pderiv_cQuadF1 {n : ℕ} {U : Type*} [DecidableEq U] (v : CQuadVar n U) :
    pderiv v (cQuadF1 n U) = if v = Sum.inl () then 1 else 0 := by
  unfold cQuadF1
  rw [pderiv_X, Pi.single_apply]
  by_cases h : v = Sum.inl () <;> simp [h, eq_comm]

lemma pderiv_cQuadF2 {n : ℕ} {U : Type*} [DecidableEq U] (v : CQuadVar n U) :
    pderiv v (cQuadF2 n U) =
      match v with
      | Sum.inl () => 0
      | Sum.inr (Sum.inl j) => X (Sum.inr (Sum.inr (Sum.inl j)))
      | Sum.inr (Sum.inr (Sum.inl j)) => X (Sum.inr (Sum.inl j))
      | Sum.inr (Sum.inr (Sum.inr _)) => 0 := by
  unfold cQuadF2
  rw [map_sum]
  rcases v with ⟨⟩ | (j | (j | u))
  · simp [Derivation.leibniz, pderiv_X]
  · simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · simp [Derivation.leibniz, pderiv_X]

lemma discrepancy_cQuad_B {n : ℕ} (hn : 2 ≤ n) (U : Type*) [Fintype U] [DecidableEq U]
    (k : Fin n) (e : CQuadVar n U ≃ Fin 2 ⊕ BCoord n U k) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v₁ v₂ : CQuadVar n U → MvPolynomial (BCoord n U k) ℂ,
        augDet e v₁ v₂ (fun v m => pderiv m (cMuBVar n U k v)) =
          (s : MvPolynomial (BCoord n U k) ℂ) * (X none) ^ (2 * n - 3) *
            minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂ := by
  let e₀ := canonEquivB n U k
  let s0 : ℤ := (Equiv.Perm.sign (e.trans e₀.symm) : ℤ)
  have hs0 : s0 = 1 ∨ s0 = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e₀.symm)) with h | h <;> simp [s0, h]
  refine ⟨s0, hs0, fun v₁ v₂ => ?_⟩
  rw [augDet_equiv_change e₀ e]
  suffices hcore :
      augDet e₀ v₁ v₂ (fun v m => pderiv m (cMuBVar n U k v)) =
        (X none) ^ (2 * n - 3) *
          minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂ by
    rw [hcore]; ring
  let R := MvPolynomial (BCoord n U k) ℂ
  let A : Matrix (CQuadVar n U) (CQuadVar n U) R := fun i j =>
    match e₀ j with
    | Sum.inl 0 => v₁ i
    | Sum.inl 1 => v₂ i
    | Sum.inr w => pderiv w (cMuBVar n U k i)
  let rZ : CQuadVar n U := Sum.inr (Sum.inr (Sum.inl k))
  let gradF2 : CQuadVar n U → R := fun v => aeval (cMuBVar n U k) (pderiv v (cQuadF2 n U))
  have hgrad_rZ : gradF2 rZ = X none := by
    simp [gradF2, rZ, pderiv_cQuadF2, cMuBVar, muBVar]
  let A' : Matrix (CQuadVar n U) (CQuadVar n U) R :=
    A.updateRow rZ (fun j => ∑ r : CQuadVar n U, gradF2 r * A r j)
  have hA'_ne : ∀ (r c : CQuadVar n U), r ≠ rZ → A' r c = A r c := by
    intro r c hr
    simp [A', Matrix.updateRow_apply, hr]
  have hA'_self : ∀ (c : CQuadVar n U),
      A' rZ c = ∑ r : CQuadVar n U, gradF2 r * A r c := by
    intro c
    simp [A', Matrix.updateRow_apply]
  have hdetA' : A'.det = (X none : R) * A.det := by
    have hsum_row :
        (fun j : CQuadVar n U => ∑ r : CQuadVar n U, gradF2 r * A r j) =
          ∑ r : CQuadVar n U, gradF2 r • A r := by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [A']
    rw [hsum_row, Matrix.det_updateRow_sum, hgrad_rZ, smul_eq_mul]
  let B : Matrix (Fin 2 ⊕ BCoord n U k) (Fin 2 ⊕ BCoord n U k) R :=
    Matrix.reindex e₀ e₀ A'
  have hdetB : B.det = A'.det := Matrix.det_reindex_self e₀ A'
  have hF2_zero : aeval (cMuBVar n U k) (cQuadF2 n U) = 0 := by
    have h1 := aeval_muBVar_quadPoly n U k
    unfold cQuadF2 quadPoly at *
    simpa [cMuBVar] using h1
  have he0_0 : e₀.symm (Sum.inl 0) = Sum.inl () := rfl
  have he0_1 : e₀.symm (Sum.inl 1) = rZ := rfl
  have he0_inl : e₀ (Sum.inl ()) = Sum.inl 0 := rfl
  have he0_rZ : e₀ rZ = Sum.inl 1 := by simp [e₀, canonEquivB, rZ]
  have h0_ne_rZ : (Sum.inl () : CQuadVar n U) ≠ rZ := Sum.inl_ne_inr
  have hB12 : Matrix.toBlocks₁₂ B = 0 := by
    apply Matrix.ext
    intro i w
    change A' (e₀.symm (Sum.inl i)) (e₀.symm (Sum.inr w)) = 0
    fin_cases i
    · change A' (e₀.symm (Sum.inl 0)) (e₀.symm (Sum.inr w)) = 0
      rw [he0_0, hA'_ne _ _ h0_ne_rZ]
      simp [A, cMuBVar]
    · change A' (e₀.symm (Sum.inl 1)) (e₀.symm (Sum.inr w)) = 0
      rw [he0_1, hA'_self]
      simp only [A, Equiv.apply_symm_apply, gradF2]
      rw [← pderiv_aeval_eq, hF2_zero, map_zero]
  have hB11 : (Matrix.toBlocks₁₁ B).det =
      minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂ := by
    rw [Matrix.det_fin_two]
    have h00 : Matrix.toBlocks₁₁ B 0 0 =
        ∑ v : CQuadVar n U, aeval (cMuBVar n U k) (pderiv v (cQuadF1 n U)) * v₁ v := by
      change A' (e₀.symm (Sum.inl 0)) (e₀.symm (Sum.inl 0)) = _
      rw [he0_0, hA'_ne _ _ h0_ne_rZ]
      simp only [A, he0_inl]
      rw [Finset.sum_eq_single (Sum.inl ())]
      · simp [pderiv_cQuadF1]
      · intro v _ hv; simp [pderiv_cQuadF1, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h01 : Matrix.toBlocks₁₁ B 0 1 =
        ∑ v : CQuadVar n U, aeval (cMuBVar n U k) (pderiv v (cQuadF1 n U)) * v₂ v := by
      change A' (e₀.symm (Sum.inl 0)) (e₀.symm (Sum.inl 1)) = _
      rw [he0_0, hA'_ne _ _ h0_ne_rZ]
      simp only [A, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (Sum.inl ())]
      · simp [pderiv_cQuadF1]
      · intro v _ hv; simp [pderiv_cQuadF1, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h10 : Matrix.toBlocks₁₁ B 1 0 =
        ∑ v : CQuadVar n U, aeval (cMuBVar n U k) (pderiv v (cQuadF2 n U)) * v₁ v := by
      change A' (e₀.symm (Sum.inl 1)) (e₀.symm (Sum.inl 0)) = _
      rw [he0_1, hA'_self]
      simp only [A, Equiv.apply_symm_apply, gradF2]
    have h11 : Matrix.toBlocks₁₁ B 1 1 =
        ∑ v : CQuadVar n U, aeval (cMuBVar n U k) (pderiv v (cQuadF2 n U)) * v₂ v := by
      change A' (e₀.symm (Sum.inl 1)) (e₀.symm (Sum.inl 1)) = _
      rw [he0_1, hA'_self]
      simp only [A, he0_rZ, gradF2]
    rw [h00, h01, h10, h11]
    rfl
  let W₀ := { j : Fin n // j ≠ k } ⊕ { j : Fin n // j ≠ k } ⊕ U
  let optEq : BCoord n U k ≃ Unit ⊕ W₀ :=
    { toFun := fun | none => Sum.inl () | some w => Sum.inr w
      invFun := fun | Sum.inl () => none | Sum.inr w => some w
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | w <;> rfl }
  let C : Matrix (Unit ⊕ W₀) (Unit ⊕ W₀) R :=
    Matrix.reindex optEq optEq (Matrix.toBlocks₂₂ B)
  have hdetC : C.det = (Matrix.toBlocks₂₂ B).det := Matrix.det_reindex_self optEq _
  have hB22_entry : ∀ w₁ w₂ : BCoord n U k,
      Matrix.toBlocks₂₂ B w₁ w₂ = pderiv w₂ (cMuBVar n U k (e₀.symm (Sum.inr w₁))) := by
    intro w₁ w₂
    have hne : e₀.symm (Sum.inr w₁) ≠ rZ := by
      intro heq
      have h1 := congrArg e₀ heq
      rw [Equiv.apply_symm_apply] at h1
      have hrZ : e₀ rZ = Sum.inl 1 := by simp [e₀, canonEquivB, rZ]
      rw [hrZ] at h1
      exact Sum.inr_ne_inl h1
    change A' (e₀.symm (Sum.inr w₁)) (e₀.symm (Sum.inr w₂)) = _
    rw [hA'_ne _ _ hne]
    simp [A]
  have hC12 : Matrix.toBlocks₁₂ C = 0 := by
    apply Matrix.ext
    intro ⟨⟩ w
    change Matrix.toBlocks₂₂ B none (some w) = 0
    rw [hB22_entry]
    change pderiv (some w) (muBVar n U k (Sum.inl k)) = 0
    simp [muBVar, pderiv_X]
  have hC11 : (Matrix.toBlocks₁₁ C).det = 1 := by
    rw [Matrix.det_unique]
    change Matrix.toBlocks₂₂ B none none = 1
    rw [hB22_entry]
    change pderiv none (muBVar n U k (Sum.inl k)) = 1
    simp [muBVar, pderiv_X]
  have hC22 : Matrix.toBlocks₂₂ C =
      Matrix.diagonal (fun w : W₀ =>
        match w with
        | Sum.inl _ => (X none : R)
        | Sum.inr (Sum.inl _) => (X none : R)
        | Sum.inr (Sum.inr _) => (1 : R)) := by
    apply Matrix.ext
    intro w₁ w₂
    change Matrix.toBlocks₂₂ B (some w₁) (some w₂) = _
    rw [hB22_entry, Matrix.diagonal_apply]
    rcases w₁ with j₁ | (j₁ | u₁)
    · change pderiv (some w₂) (muBVar n U k (Sum.inl j₁.val)) = _
      simp only [muBVar, j₁.property, ↓reduceDIte, Derivation.leibniz, pderiv_X, Pi.single_apply,
        smul_eq_mul]
      by_cases h : Sum.inl j₁ = w₂
      · subst h; simp
      · have hne : some (Sum.inl j₁ : W₀) ≠ some w₂ := fun heq => h (Option.some.inj heq)
        simp [h, hne]
    · change pderiv (some w₂) (muBVar n U k (Sum.inr (Sum.inl j₁.val))) = _
      simp only [muBVar, j₁.property, ↓reduceDIte, Derivation.leibniz, pderiv_X, Pi.single_apply,
        smul_eq_mul]
      by_cases h : Sum.inr (Sum.inl j₁) = w₂
      · subst h; simp
      · have hne : some (Sum.inr (Sum.inl j₁) : W₀) ≠ some w₂ :=
          fun heq => h (Option.some.inj heq)
        simp [h, hne]
    · change pderiv (some w₂) (muBVar n U k (Sum.inr (Sum.inr u₁))) = _
      simp only [muBVar, pderiv_X, Pi.single_apply]
      by_cases h : Sum.inr (Sum.inr u₁) = w₂
      · subst h; simp
      · have hne : some (Sum.inr (Sum.inr u₁) : W₀) ≠ some w₂ :=
          fun heq => h (Option.some.inj heq)
        simp [h, hne]
  have hdetC22 : (Matrix.toBlocks₂₂ C).det = (X none : R) ^ (2 * n - 2) := by
    rw [hC22, Matrix.det_diagonal]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Finset.prod_const, Finset.card_univ, one_pow, mul_one, ← pow_add]
    have hcard : Fintype.card { j : Fin n // j ≠ k } = n - 1 := by
      simp [Fintype.card_subtype_compl, Fintype.card_fin]
    rw [hcard]
    congr 1
    omega
  have hdetB22 : (Matrix.toBlocks₂₂ B).det = (X none : R) ^ (2 * n - 2) := by
    rw [← hdetC, ← Matrix.fromBlocks_toBlocks C, hC12, Matrix.det_fromBlocks_zero₁₂,
      hC11, hdetC22, one_mul]
  have hprod : (X none : R) * A.det =
      (X none : R) * ((X none : R) ^ (2 * n - 3) *
        minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂) := by
    calc
      (X none : R) * A.det = A'.det := hdetA'.symm
      _ = B.det := hdetB.symm
      _ = (Matrix.fromBlocks (Matrix.toBlocks₁₁ B) (Matrix.toBlocks₁₂ B)
            (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B)).det := by
              rw [Matrix.fromBlocks_toBlocks]
      _ = (Matrix.toBlocks₁₁ B).det * (Matrix.toBlocks₂₂ B).det := by
              rw [hB12, Matrix.det_fromBlocks_zero₁₂]
      _ = minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂ *
            (X none : R) ^ (2 * n - 2) := by rw [hB11, hdetB22]
      _ = (X none : R) * ((X none : R) ^ (2 * n - 3) *
            minorOfVecs (cQuadF1 n U) (cQuadF2 n U) (cMuBVar n U k) v₁ v₂) := by
              have hexp : 2 * n - 2 = (2 * n - 3) + 1 := by omega
              rw [hexp, pow_succ]
              ring
  have hAeq : augDet e₀ v₁ v₂ (fun v m => pderiv m (cMuBVar n U k v)) = A.det := by
    unfold augDet
    congr 1
    apply Matrix.ext
    intro i j
    cases h : e₀ j with
    | inl a => fin_cases a <;> simp [A, h]
    | inr w => simp [A, h]
  rw [hAeq]
  exact mul_left_cancel₀ (X_ne_zero (none : BCoord n U k)) hprod


/-- Explicit bijection `Fin n ≃ { j : Fin (n + 1) // j ≠ i₀ }`. -/
def succAboveEquiv {n : ℕ} (i₀ : Fin (n + 1)) :
    Fin n ≃ { j : Fin (n + 1) // j ≠ i₀ } where
  toFun k := ⟨i₀.succAbove k, Fin.succAbove_ne i₀ k⟩
  invFun j :=
    if h : j.val.val < i₀.val then
      ⟨j.val.val, by omega⟩
    else
      ⟨j.val.val - 1, by
        have hne : j.val.val ≠ i₀.val := fun he => j.property (Fin.ext he)
        have hlt := j.val.isLt
        omega⟩
  left_inv k := by
    unfold Fin.succAbove
    by_cases h : k.castSucc < i₀
    · simp only [h, ↓reduceIte]
      have hlt : k.val < i₀.val := h
      simp [hlt]
    · simp only [h, ↓reduceIte]
      have hge : ¬ k.val + 1 < i₀.val := by
        have : ¬ k.val < i₀.val := h
        omega
      simp [hge]
  right_inv j := by
    apply Subtype.ext
    unfold Fin.succAbove
    have hne : j.val.val ≠ i₀.val := fun he => j.property (Fin.ext he)
    by_cases h : j.val.val < i₀.val
    · simp only [h, ↓reduceDIte]
      have hlt : (⟨j.val.val, by omega⟩ : Fin n).castSucc < i₀ := h
      simp only [hlt, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (⟨j.val.val - 1, by have := j.val.isLt; omega⟩ : Fin n).castSucc < i₀ := by
        change ¬ j.val.val - 1 < i₀.val
        omega
      simp only [hge, ↓reduceIte]
      ext
      change j.val.val - 1 + 1 = j.val.val
      omega

/-- Exact polynomial difference quotient for a monomial `(x + z)^e - x^e = ∑ k, z_k * Q_k`. -/
def monoDiffQuot {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℕ)
    (x z : Fin n → R) (k : Fin n) : R :=
  (∏ j : Fin n, if j < k then (x j + z j) ^ e j else if k < j then (x j) ^ e j else 1) *
    ∑ m ∈ Finset.range (e k), (x k + z k) ^ m * (x k) ^ (e k - 1 - m)

lemma sum_mul_monoDiffQuot {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℕ)
    (x z : Fin n → R) :
    ∑ k : Fin n, z k * monoDiffQuot e x z k =
      (∏ j : Fin n, (x j + z j) ^ e j) - ∏ j : Fin n, (x j) ^ e j := by
  let P : ℕ → R := fun t =>
    ∏ j : Fin n, if j.val < t then (x j + z j) ^ e j else (x j) ^ e j
  have hstep : ∀ k : Fin n, z k * monoDiffQuot e x z k = P (k.val + 1) - P k.val := by
    intro k
    have hpow :
        z k * ∑ m ∈ Finset.range (e k), (x k + z k) ^ m * (x k) ^ (e k - 1 - m) =
          (x k + z k) ^ e k - (x k) ^ e k := by
      have h := geom_sum₂_mul (x k + z k) (x k) (e k)
      have hsub : x k + z k - x k = z k := by ring
      rw [hsub, mul_comm] at h
      simpa [Nat.sub_sub] using h
    have hmul :
        z k * monoDiffQuot e x z k =
          (∏ j : Fin n, if j < k then (x j + z j) ^ e j else if k < j then (x j) ^ e j else 1) *
            ((x k + z k) ^ e k - (x k) ^ e k) := by
      unfold monoDiffQuot
      rw [← hpow]
      ring
    rw [hmul, mul_sub]
    have h1 :
        (∏ j : Fin n, if j < k then (x j + z j) ^ e j else if k < j then (x j) ^ e j else 1) *
          (x k + z k) ^ e k = P (k.val + 1) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n => if j.val < k.val + 1 then (x j + z j) ^ e j else (x j) ^ e j)
          (Finset.mem_univ k)]
      simp only [lt_irrefl, ↓reduceIte, one_mul, Nat.lt_succ_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      by_cases hlt : j < k
      · have h1' : j.val < k.val + 1 := by have : j.val < k.val := hlt; omega
        simp [hlt, h1']
      · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
        have h2' : ¬ j.val < k.val + 1 := by have : k.val < j.val := hgt; omega
        simp [hlt, hgt, h2']
    have h2 :
        (∏ j : Fin n, if j < k then (x j + z j) ^ e j else if k < j then (x j) ^ e j else 1) *
          (x k) ^ e k = P k.val := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n => if j.val < k.val then (x j + z j) ^ e j else (x j) ^ e j)
          (Finset.mem_univ k)]
      simp only [lt_irrefl, ↓reduceIte, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      by_cases hlt : j < k
      · have h1' : j.val < k.val := hlt
        simp [hlt, h1']
      · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
        have h2' : ¬ j.val < k.val := by have : k.val < j.val := hgt; omega
        simp [hlt, hgt, h2']
    rw [h1, h2]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun t => P (t + 1) - P t) n, Finset.sum_range_sub P n]
  have hPn : P n = ∏ j : Fin n, (x j + z j) ^ e j := by
    dsimp [P]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [j.isLt]
  have hP0 : P 0 = ∏ j : Fin n, (x j) ^ e j := by
    dsimp [P]
  rw [hPn, hP0]

/-- General Jacobian determinant = `1` lemma for any triangular polynomial shear. -/
lemma det_jac_shear {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (p : V → Prop) [DecidablePred p] (f : V → MvPolynomial V R)
    (hf : ∀ i j : V, p i → p j → pderiv j (f i) = 0) :
    Matrix.det (fun i j : V =>
      pderiv j (X i + if p i then f i else 0 : MvPolynomial V R)) = 1 := by
  let e : V ≃ { v : V // p v } ⊕ { v : V // ¬ p v } := (Equiv.sumCompl p).symm
  let M : Matrix V V (MvPolynomial V R) :=
    fun i j => pderiv j (X i + if p i then f i else 0)
  let B : Matrix ({ v : V // p v } ⊕ { v : V // ¬ p v })
      ({ v : V // p v } ⊕ { v : V // ¬ p v }) (MvPolynomial V R) :=
    Matrix.reindex e e M
  have hdet : B.det = M.det := Matrix.det_reindex_self e M
  have hB21 : Matrix.toBlocks₂₁ B = 0 := by
    apply Matrix.ext
    intro i j
    change M i.val j.val = 0
    have hne : i.val ≠ j.val := fun he => i.property (he ▸ j.property)
    simp [M, i.property, pderiv_X, Pi.single_apply, hne]
  have hB11 : Matrix.toBlocks₁₁ B = 1 := by
    apply Matrix.ext
    intro i j
    change M i.val j.val = (1 : Matrix { v : V // p v } { v : V // p v } _) i j
    simp only [M, i.property, ↓reduceIte, map_add, pderiv_X, Pi.single_apply,
      hf i.val j.val i.property j.property, add_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [h, hne]
  have hB22 : Matrix.toBlocks₂₂ B = 1 := by
    apply Matrix.ext
    intro i j
    change M i.val j.val = (1 : Matrix { v : V // ¬ p v } { v : V // ¬ p v } _) i j
    simp only [M, i.property, ↓reduceIte, add_zero, pderiv_X, Pi.single_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [h, hne]
  rw [← hdet, ← Matrix.fromBlocks_toBlocks B, hB21, Matrix.det_fromBlocks_zero₂₁,
    hB11, hB22, Matrix.det_one, Matrix.det_one, mul_one]

/-- Polynomial `aeval S P = P` when `S` fixes all variables in `P.vars`. -/
lemma aeval_eq_self_of_vars {V R : Type*} [DecidableEq V] [CommRing R]
    (p : V → Prop) [DecidablePred p] (S : V → MvPolynomial V R)
    (hS : ∀ v : V, ¬ p v → S v = X v)
    (P : MvPolynomial V R) (hP : ∀ v ∈ P.vars, ¬ p v) :
    aeval S P = P := by
  have h1 : aeval S P = aeval (fun v : V => (X v : MvPolynomial V R)) P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' : v ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨m, hm, hv⟩
    rw [hS v (hP v hv')]
  rw [h1]
  exact AlgHom.congr_fun MvPolynomial.aeval_X_left P

/-- Construct a `ℂ`-algebra automorphism from a triangular shear `X i + if p i then f i else 0`. -/
noncomputable def shearAlgEquiv {V : Type*} [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (f : V → MvPolynomial V ℂ)
    (hf : ∀ i, p i → ∀ v ∈ (f i).vars, ¬ p v) :
    MvPolynomial V ℂ ≃ₐ[ℂ] MvPolynomial V ℂ := by
  let fwdVar : V → MvPolynomial V ℂ := fun i => X i + if p i then f i else 0
  let bwdVar : V → MvPolynomial V ℂ := fun i => X i - if p i then f i else 0
  have hfwd_f : ∀ i, p i → aeval fwdVar (f i) = f i := fun i hi =>
    aeval_eq_self_of_vars p fwdVar (fun v hv => by simp [fwdVar, hv]) (f i) (hf i hi)
  have hbwd_f : ∀ i, p i → aeval bwdVar (f i) = f i := fun i hi =>
    aeval_eq_self_of_vars p bwdVar (fun v hv => by simp [bwdVar, hv]) (f i) (hf i hi)
  refine AlgEquiv.ofAlgHom (aeval fwdVar) (aeval bwdVar) ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, bwdVar, map_sub]
    by_cases hi : p i
    · simp only [hi, ↓reduceIte, fwdVar, hfwd_f i hi]; ring
    · simp [hi, fwdVar]
  · apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, fwdVar, map_add]
    by_cases hi : p i
    · simp only [hi, ↓reduceIte, bwdVar, hbwd_f i hi]; ring
    · simp [hi, bwdVar]

/-- Jacobian determinant of composition of two `AlgHom`s on `MvPolynomial V ℂ`. -/
lemma det_jac_comp {V : Type*} [Fintype V] [DecidableEq V]
    (A B : MvPolynomial V ℂ →ₐ[ℂ] MvPolynomial V ℂ)
    (hA : Matrix.det (fun i j : V => pderiv j (A (X i))) = 1)
    (hB : Matrix.det (fun i j : V => pderiv j (B (X i))) = 1) :
    Matrix.det (fun i j : V => pderiv j (B (A (X i)))) = 1 := by
  let β : V → MvPolynomial V ℂ := fun v => B (X v)
  have hB_eq : ∀ P : MvPolynomial V ℂ, B P = aeval β P := by
    intro P
    have : B = aeval β := MvPolynomial.algHom_ext fun v => by simp [β]
    exact AlgHom.congr_fun this P
  let M₁ : Matrix V V (MvPolynomial V ℂ) := fun i k => B (pderiv k (A (X i)))
  let M₂ : Matrix V V (MvPolynomial V ℂ) := fun k j => pderiv j (B (X k))
  have hmul : (fun i j : V => pderiv j (B (A (X i)))) = M₁ * M₂ := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, hB_eq (A (X i)), pderiv_aeval_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hB_eq]
  have hdet1 : M₁.det = 1 := by
    let M₀ : Matrix V V (MvPolynomial V ℂ) := fun i k => pderiv k (A (X i))
    have hM₁ : M₁ = B.toRingHom.mapMatrix M₀ := rfl
    rw [hM₁, ← RingHom.map_det, hA, map_one]
  rw [hmul, Matrix.det_mul, hdet1, hB, one_mul]

lemma jacMinor_comp_algEquiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (Φ : MvPolynomial V₁ ℂ ≃ₐ[ℂ] MvPolynomial V₂ ℂ)
    (p q : MvPolynomial V₁ ℂ) (v₁ v₂ : V₁) :
    Φ (jacMinor p q v₁ v₂) =
      ∑ w₁ : V₂, ∑ w₂ : V₂,
        Φ (pderiv v₁ (Φ.symm (X w₁)) * pderiv v₂ (Φ.symm (X w₂))) *
          jacMinor (Φ p) (Φ q) w₁ w₂ := by
  let ψ : V₂ → MvPolynomial V₁ ℂ := fun w => Φ.symm (X w)
  have hψ : ∀ P : MvPolynomial V₂ ℂ, aeval ψ P = Φ.symm P := by
    intro P
    have : aeval ψ = Φ.symm.toAlgHom := MvPolynomial.algHom_ext fun w => by simp [ψ]
    exact AlgHom.congr_fun this P
  have hp : ∀ v, pderiv v p = ∑ w : V₂, Φ.symm (pderiv w (Φ p)) * pderiv v (ψ w) := by
    intro v
    have h1 : aeval ψ (Φ p) = p := by rw [hψ]; exact Φ.symm_apply_apply p
    conv_lhs => rw [← h1]
    rw [pderiv_aeval_eq]
    refine Finset.sum_congr rfl fun w _ => by rw [hψ]
  have hq : ∀ v, pderiv v q = ∑ w : V₂, Φ.symm (pderiv w (Φ q)) * pderiv v (ψ w) := by
    intro v
    have h1 : aeval ψ (Φ q) = q := by rw [hψ]; exact Φ.symm_apply_apply q
    conv_lhs => rw [← h1]
    rw [pderiv_aeval_eq]
    refine Finset.sum_congr rfl fun w _ => by rw [hψ]
  unfold jacMinor
  rw [hp v₁, hp v₂, hq v₁, hq v₂, map_sub, map_mul, map_mul]
  simp only [map_sum, map_mul, AlgEquiv.apply_symm_apply]
  -- Pure bilinear antisymmetrization identity:
  let A : V₂ → MvPolynomial V₂ ℂ := fun w => pderiv w (Φ p)
  let C : V₂ → MvPolynomial V₂ ℂ := fun w => pderiv w (Φ q)
  let B₁ : V₂ → MvPolynomial V₂ ℂ := fun w => Φ (pderiv v₁ (ψ w))
  let B₂ : V₂ → MvPolynomial V₂ ℂ := fun w => Φ (pderiv v₂ (ψ w))
  change (∑ w₁, A w₁ * B₁ w₁) * (∑ w₂, C w₂ * B₂ w₂) -
      (∑ w₁, A w₁ * B₂ w₁) * (∑ w₂, C w₂ * B₁ w₂) =
    ∑ w₁, ∑ w₂, (B₁ w₁ * B₂ w₂) * (A w₁ * C w₂ - A w₂ * C w₁)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => by ring
  · rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => by ring


/-- Transport of the Poincaré-residue discrepancy formula along any polynomial `AlgEquiv` `Φ`
with `Φ F = F₁`, `Φ G = F₁ + F₂`, and unit Jacobian determinant `det (Jac Φ) = ±1`! -/
lemma discrepancy_transport {V₁ V₂ W : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq W]
    (Φ : MvPolynomial V₁ ℂ ≃ₐ[ℂ] MvPolynomial V₂ ℂ)
    (π₀ : V₁ ≃ V₂) (sΦ : ℤ) (hsΦ : sΦ = 1 ∨ sΦ = -1)
    (hdetΦ : Matrix.det (fun i j : V₁ => pderiv (π₀ j) (Φ (X i))) = (sΦ : MvPolynomial V₂ ℂ))
    (F G : MvPolynomial V₁ ℂ) (F₁ F₂ : MvPolynomial V₂ ℂ)
    (hF : Φ F = F₁) (hG : Φ G = F₁ + F₂)
    (μ₂ : V₂ → MvPolynomial W ℂ)
    (e₁ : V₁ ≃ Fin 2 ⊕ W)
    (t₀ : MvPolynomial W ℂ) (aE : ℕ)
    (hdisc₂ : ∀ e₂ : V₂ ≃ Fin 2 ⊕ W,
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ∀ w₁ w₂ : V₂ → MvPolynomial W ℂ,
          augDet e₂ w₁ w₂ (fun w m => pderiv m (μ₂ w)) =
            (s : MvPolynomial W ℂ) * t₀ ^ aE * minorOfVecs F₁ F₂ μ₂ w₁ w₂) :
    let μ₁ : V₁ → MvPolynomial W ℂ := fun v => aeval μ₂ (Φ (X v))
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v₁ v₂ : V₁ → MvPolynomial W ℂ,
        augDet e₁ v₁ v₂ (fun v m => pderiv m (μ₁ v)) =
          (s : MvPolynomial W ℂ) * t₀ ^ aE * minorOfVecs F G μ₁ v₁ v₂ := by
  intro μ₁
  let e₂ : V₂ ≃ Fin 2 ⊕ W := π₀.symm.trans e₁
  obtain ⟨s₂, hs₂, h₂⟩ := hdisc₂ e₂
  refine ⟨sΦ * s₂, ?_, fun v₁ v₂ => ?_⟩
  · rcases hsΦ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
  · let ϕ : V₁ → MvPolynomial V₂ ℂ := fun v => Φ (X v)
    let ψ : V₂ → MvPolynomial V₁ ℂ := fun w => Φ.symm (X w)
    have hϕ_eq : ∀ P : MvPolynomial V₁ ℂ, aeval ϕ P = Φ P := by
      intro P
      have : aeval ϕ = Φ.toAlgHom := MvPolynomial.algHom_ext fun v => by simp [ϕ]
      exact AlgHom.congr_fun this P
    have hψ_eq : ∀ P : MvPolynomial V₂ ℂ, aeval ψ P = Φ.symm P := by
      intro P
      have : aeval ψ = Φ.symm.toAlgHom := MvPolynomial.algHom_ext fun w => by simp [ψ]
      exact AlgHom.congr_fun this P
    have haeval_μ₁ : ∀ P : MvPolynomial V₁ ℂ, aeval μ₁ P = aeval μ₂ (Φ P) := by
      intro P
      have : aeval μ₁ = (aeval μ₂).comp Φ.toAlgHom :=
        MvPolynomial.algHom_ext fun v => by simp [μ₁]
      exact AlgHom.congr_fun this P
    let J : Matrix V₁ V₂ (MvPolynomial W ℂ) := fun v w => aeval μ₂ (pderiv w (ϕ v))
    let Jinv : Matrix V₂ V₁ (MvPolynomial W ℂ) := fun w v => aeval μ₁ (pderiv v (ψ w))
    -- `J * Jinv = 1` by the chain rule on `Φ (Φ.symm (X w))` / `Φ.symm (Φ (X v)) = X v`!
    have hJJinv : ∀ i j : V₁, ∑ w : V₂, J i w * Jinv w j = if i = j then 1 else 0 := by
      intro i j
      have hcomp : aeval ψ (ϕ i) = X i := by rw [hψ_eq]; exact Φ.symm_apply_apply (X i)
      have hp := congrArg (fun P => aeval μ₁ (pderiv j P)) hcomp
      rw [pderiv_aeval_eq, map_sum, pderiv_X, Pi.single_apply] at hp
      have hLHS : ∑ w : V₂, J i w * Jinv w j =
          ∑ w : V₂, aeval μ₁ (aeval ψ (pderiv w (ϕ i)) * pderiv j (ψ w)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, haeval_μ₁, hψ_eq, AlgEquiv.apply_symm_apply]
      rw [hLHS, hp]
      by_cases hij : i = j <;> simp [hij]
    let w₁ : V₂ → MvPolynomial W ℂ := fun w => ∑ v : V₁, Jinv w v * v₁ v
    let w₂ : V₂ → MvPolynomial W ℂ := fun w => ∑ v : V₁, Jinv w v * v₂ v
    -- Matrix factorization: `augMatrix e₁ v₁ v₂ Dμ₁ = Jsq * M2sq`!
    let Jsq : Matrix V₁ V₁ (MvPolynomial W ℂ) := fun i j => J i (π₀ j)
    let M₂ : Matrix V₂ V₂ (MvPolynomial W ℂ) := fun i j =>
      match e₂ j with
      | Sum.inl 0 => w₁ i
      | Sum.inl 1 => w₂ i
      | Sum.inr m => pderiv m (μ₂ i)
    let M₂sq : Matrix V₁ V₁ (MvPolynomial W ℂ) := Matrix.reindex π₀.symm π₀.symm M₂
    have hM₁_eq :
        (fun i j : V₁ => match e₁ j with
          | Sum.inl 0 => v₁ i
          | Sum.inl 1 => v₂ i
          | Sum.inr m => pderiv m (μ₁ i)) = Jsq * M₂sq := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply]
      have he2 : e₂ (π₀ j) = e₁ j := by simp [e₂]
      have hsum_eq :
          ∑ k : V₁, Jsq i k * M₂sq k j =
            ∑ w : V₂, J i w * M₂ w (π₀ j) := by
        exact Fintype.sum_equiv π₀ _ _ fun k => by
          simp [Jsq, M₂sq, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hsum_eq]
      dsimp only [M₂]
      rw [he2]
      cases e₁ j with
      | inl a =>
        fin_cases a
        · dsimp only [w₁]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have : ∑ v : V₁, ∑ w : V₂, J i w * (Jinv w v * v₁ v) =
              ∑ v : V₁, (∑ w : V₂, J i w * Jinv w v) * v₁ v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [this]
          simp_rw [hJJinv]
          simp
        · dsimp only [w₂]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have : ∑ v : V₁, ∑ w : V₂, J i w * (Jinv w v * v₂ v) =
              ∑ v : V₁, (∑ w : V₂, J i w * Jinv w v) * v₂ v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [this]
          simp_rw [hJJinv]
          simp
      | inr m =>
        dsimp only [μ₁]
        rw [pderiv_aeval_eq]
    have hdetJsq : Jsq.det = (sΦ : MvPolynomial W ℂ) := by
      let M₀ : Matrix V₁ V₁ (MvPolynomial V₂ ℂ) := fun i j => pderiv (π₀ j) (Φ (X i))
      have hJ : Jsq = (aeval μ₂).toRingHom.mapMatrix M₀ := rfl
      rw [hJ, ← RingHom.map_det, hdetΦ, map_intCast]
    have haug :
        augDet e₁ v₁ v₂ (fun v m => pderiv m (μ₁ v)) =
          (sΦ : MvPolynomial W ℂ) * augDet e₂ w₁ w₂ (fun w m => pderiv m (μ₂ w)) := by
      let M₁ : Matrix V₁ V₁ (MvPolynomial W ℂ) := fun i j =>
        match e₁ j with
        | Sum.inl 0 => v₁ i
        | Sum.inl 1 => v₂ i
        | Sum.inr m => pderiv m (μ₁ i)
      change M₁.det = (sΦ : MvPolynomial W ℂ) * M₂.det
      rw [show M₁ = Jsq * M₂sq from hM₁_eq, Matrix.det_mul, hdetJsq]
      congr 1
      exact Matrix.det_reindex_self π₀.symm M₂
    -- Check `minorOfVecs F₁ F₂ μ₂ w₁ w₂ = minorOfVecs F G μ₁ v₁ v₂`!
    have hpair : ∀ (P : MvPolynomial V₂ ℂ) (v : V₁ → MvPolynomial W ℂ),
        ∑ w : V₂, aeval μ₂ (pderiv w P) * (∑ u : V₁, Jinv w u * v u) =
          ∑ u : V₁, aeval μ₁ (pderiv u (Φ.symm P)) * v u := by
      intro P v
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : aeval μ₁ (pderiv u (Φ.symm P)) =
          ∑ w : V₂, aeval μ₂ (pderiv w P) * Jinv w u := by
        rw [← hψ_eq, pderiv_aeval_eq, map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, haeval_μ₁, hψ_eq, AlgEquiv.apply_symm_apply]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hF₁_symm : Φ.symm F₁ = F := by rw [← hF, AlgEquiv.symm_apply_apply]
    have hF₂_symm : Φ.symm F₂ = G - F := by
      apply Φ.injective
      rw [AlgEquiv.apply_symm_apply, map_sub, hF, hG]; ring
    have hminor : minorOfVecs F₁ F₂ μ₂ w₁ w₂ = minorOfVecs F G μ₁ v₁ v₂ := by
      unfold minorOfVecs
      dsimp only [w₁, w₂]
      rw [hpair F₁ v₁, hpair F₁ v₂, hpair F₂ v₁, hpair F₂ v₂, hF₁_symm, hF₂_symm]
      have hsub : ∀ v : V₁ → MvPolynomial W ℂ,
          ∑ u : V₁, aeval μ₁ (pderiv u (G - F)) * v u =
            (∑ u : V₁, aeval μ₁ (pderiv u G) * v u) -
              (∑ u : V₁, aeval μ₁ (pderiv u F) * v u) := by
        intro v
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsub v₁, hsub v₂]
      ring
    rw [haug, h₂ w₁ w₂, hminor, Int.cast_mul]
    ring


/-! ### Monomial constructors and basic properties -/

def constIdx (n d : ℕ) (i₀ : Fin (n + 1)) : MonoIdx n d :=
  ⟨fun j => if j = i₀ then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.zero_lt_succ d⟩, by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h⟩

def linIdx (n d : ℕ) (hd : 1 ≤ d) (i₀ j : Fin (n + 1)) (hj : j ≠ i₀) : MonoIdx n d :=
  ⟨fun k =>
    if k = i₀ then ⟨d - 1, by omega⟩
    else if k = j then ⟨1, by omega⟩
    else ⟨0, by omega⟩, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]; omega
    · intro k hk hkj
      have hki : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      simp [hki, hkj]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h⟩

lemma constIdx_val_self (n d : ℕ) (i₀ : Fin (n + 1)) :
    ((constIdx n d i₀).val i₀ : ℕ) = d := by
  simp [constIdx]

lemma constIdx_val_ne (n d : ℕ) (i₀ j : Fin (n + 1)) (h : j ≠ i₀) :
    ((constIdx n d i₀).val j : ℕ) = 0 := by
  simp [constIdx, h]

lemma linIdx_val_i0 (n d : ℕ) (hd : 1 ≤ d) (i₀ j : Fin (n + 1)) (hj : j ≠ i₀) :
    ((linIdx n d hd i₀ j hj).val i₀ : ℕ) = d - 1 := by
  simp [linIdx]

lemma linIdx_val_self (n d : ℕ) (hd : 1 ≤ d) (i₀ j : Fin (n + 1)) (hj : j ≠ i₀) :
    ((linIdx n d hd i₀ j hj).val j : ℕ) = 1 := by
  simp [linIdx, hj]

lemma linIdx_val_other (n d : ℕ) (hd : 1 ≤ d) (i₀ j k : Fin (n + 1)) (hj : j ≠ i₀)
    (hki : k ≠ i₀) (hkj : k ≠ j) :
    ((linIdx n d hd i₀ j hj).val k : ℕ) = 0 := by
  simp [linIdx, hki, hkj]

lemma prod_constIdx {n d : ℕ} {R : Type*} [CommRing R] (i₀ : Fin (n + 1)) (x : Fin (n + 1) → R) :
    ∏ j : Fin (n + 1), (x j) ^ ((constIdx n d i₀).val j : ℕ) = (x i₀) ^ d := by
  rw [Finset.prod_eq_single i₀]
  · simp [constIdx]
  · intro j _ hj; simp [constIdx, hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma prod_linIdx {n d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d) (i₀ j : Fin (n + 1))
    (hj : j ≠ i₀) (x : Fin (n + 1) → R) :
    ∏ k : Fin (n + 1), (x k) ^ ((linIdx n d hd i₀ j hj).val k : ℕ) = (x i₀) ^ (d - 1) * x j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  rw [linIdx_val_i0]
  congr 1
  rw [Finset.prod_eq_single j]
  · rw [linIdx_val_self, pow_one]
  · intro k hk hkj
    rw [linIdx_val_other n d hd i₀ j k hj (Finset.mem_erase.mp hk).1 hkj, pow_zero]
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h

lemma linIdx_injective {n d : ℕ} (hd : 1 ≤ d) (i₀ j₁ j₂ : Fin (n + 1))
    (hj₁ : j₁ ≠ i₀) (hj₂ : j₂ ≠ i₀)
    (heq : linIdx n d hd i₀ j₁ hj₁ = linIdx n d hd i₀ j₂ hj₂) : j₁ = j₂ := by
  by_contra hne
  have h := congrArg (fun I : MonoIdx n d => (I.val j₁ : ℕ)) heq
  rw [linIdx_val_self, linIdx_val_other n d hd i₀ j₂ j₁ hj₂ hj₁ hne] at h
  omega

lemma monoIdx_eq_const_or_lin_of_ge {n d : ℕ} (hd : 1 ≤ d) (i₀ : Fin (n + 1))
    (I : MonoIdx n d) (hge : d - 1 ≤ (I.val i₀ : ℕ)) :
    I = constIdx n d i₀ ∨ ∃ (j : Fin (n + 1)) (hj : j ≠ i₀), I = linIdx n d hd i₀ j hj := by
  have hsum := I.property
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
  have hle : (I.val i₀ : ℕ) ≤ d := by omega
  by_cases htop : (I.val i₀ : ℕ) = d
  · left
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (I.val j : ℕ) = 0 := by omega
    apply Subtype.ext
    funext k
    apply Fin.ext
    by_cases hk : k = i₀
    · subst hk; simp [constIdx, htop]
    · have hk0 : (I.val k : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      simp [constIdx, hk, hk0]
  · right
    have hsub : (I.val i₀ : ℕ) = d - 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (I.val j : ℕ) = 1 := by omega
    have hex : ∃ j ∈ Finset.univ.erase i₀, (I.val j : ℕ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have := Finset.sum_eq_zero hall
      omega
    obtain ⟨j, hj_mem, hj_ne0⟩ := hex
    have hj : j ≠ i₀ := (Finset.mem_erase.mp hj_mem).1
    have hrest' := hrest
    rw [← Finset.add_sum_erase _ _ hj_mem] at hrest'
    have hj1 : (I.val j : ℕ) = 1 := by omega
    have hother : ∑ k ∈ (Finset.univ.erase i₀).erase j, (I.val k : ℕ) = 0 := by omega
    refine ⟨j, hj, ?_⟩
    apply Subtype.ext
    funext k
    apply Fin.ext
    by_cases hki : k = i₀
    · subst hki; simp [linIdx, hsub]
    · by_cases hkj : k = j
      · subst hkj; simp [linIdx, hj, hj1]
      · have hk0 : (I.val k : ℕ) = 0 :=
          (Finset.sum_eq_zero_iff.mp hother) k
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
        simp [linIdx, hki, hkj, hk0]

/-! ### Partial derivatives of `chartPolyX` / `chartPolyY` and Euler's identity -/

lemma pderiv_prod_pow {σ R : Type*} [CommRing R] [DecidableEq σ] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (e : ι → ℕ) (v : σ) :
    pderiv v (∏ j ∈ s, (f j) ^ (e j)) =
      ∑ j ∈ s, ((e j : ℕ) : MvPolynomial σ R) * (f j) ^ (e j - 1) * pderiv v (f j) *
        ∏ k ∈ s.erase j, (f k) ^ (e k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have h1 :
        ((e a : ℕ) : MvPolynomial σ R) * f a ^ (e a - 1) * pderiv v (f a) *
            ∏ k ∈ s, f k ^ e k =
          (∏ j ∈ s, f j ^ e j) * pderiv v (f a ^ e a) := by
      rw [pderiv_pow]; ring
    rw [h1, add_comm]
    apply congrArg ((∏ j ∈ s, f j ^ e j) * pderiv v (f a ^ e a) + ·)
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have ha_erase : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_erase]
    ring

lemma pderiv_coeff_chartPolyX {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (I : { I : MonoIdx n d // I ≠ I₀ }) :
    pderiv (Sum.inl I) (chartPolyX n d I₀ iX iY) =
      ∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val.val j : ℕ) := by
  unfold chartPolyX
  rw [map_sum, Finset.sum_eq_single I.val]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : pderiv (Sum.inl I) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I.val) = 1 := by
      simp [coeffVar, I.property, pderiv_X]
    have h2 : pderiv (Sum.inl I)
        (∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val.val j : ℕ)) =
        0 := by
      rw [pderiv_prod_pow]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hx0 : pderiv (Sum.inl I) (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
        unfold xCoordVar
        split_ifs <;> simp [pderiv_X]
      rw [hx0, mul_zero, zero_mul]
    rw [h1, h2, mul_zero, zero_add, mul_one]
  · intro J _ hJI
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : pderiv (Sum.inl I) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) J) = 0 := by
      unfold coeffVar
      split_ifs with hJ0
      · simp
      · rw [pderiv_X, Pi.single_apply]
        have : (Sum.inl ⟨J, hJ0⟩ : ChartVar n d I₀ iX iY) ≠ Sum.inl I :=
          fun h => hJI (congrArg Subtype.val (Sum.inl.inj h))
        simp [this]
    have h2 : pderiv (Sum.inl I)
        (∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (J.val j : ℕ)) =
        0 := by
      rw [pderiv_prod_pow]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hx0 : pderiv (Sum.inl I) (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
        unfold xCoordVar; split_ifs <;> simp [pderiv_X]
      rw [hx0, mul_zero, zero_mul]
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ I.val) h

lemma pderiv_coeff_chartPolyY {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (I : { I : MonoIdx n d // I ≠ I₀ }) :
    pderiv (Sum.inl I) (chartPolyY n d I₀ iX iY) =
      ∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val.val j : ℕ) := by
  unfold chartPolyY
  rw [map_sum, Finset.sum_eq_single I.val]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : pderiv (Sum.inl I) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I.val) = 1 := by
      simp [coeffVar, I.property, pderiv_X]
    have h2 : pderiv (Sum.inl I)
        (∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val.val j : ℕ)) =
        0 := by
      rw [pderiv_prod_pow]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hy0 : pderiv (Sum.inl I) (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
        unfold yCoordVar; split_ifs <;> simp [pderiv_X]
      rw [hy0, mul_zero, zero_mul]
    rw [h1, h2, mul_zero, zero_add, mul_one]
  · intro J _ hJI
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : pderiv (Sum.inl I) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) J) = 0 := by
      unfold coeffVar
      split_ifs with hJ0
      · simp
      · rw [pderiv_X, Pi.single_apply]
        have : (Sum.inl ⟨J, hJ0⟩ : ChartVar n d I₀ iX iY) ≠ Sum.inl I :=
          fun h => hJI (congrArg Subtype.val (Sum.inl.inj h))
        simp [this]
    have h2 : pderiv (Sum.inl I)
        (∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (J.val j : ℕ)) =
        0 := by
      rw [pderiv_prod_pow]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hy0 : pderiv (Sum.inl I) (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
        unfold yCoordVar; split_ifs <;> simp [pderiv_X]
      rw [hy0, mul_zero, zero_mul]
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · intro h; exact absurd (Finset.mem_univ I.val) h

lemma pderiv_x_chartPolyY {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (k : { j : Fin (n + 1) // j ≠ iX }) :
    pderiv (Sum.inr (Sum.inl k)) (chartPolyY n d I₀ iX iY) = 0 := by
  unfold chartPolyY
  rw [map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : pderiv (Sum.inr (Sum.inl k)) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I) = 0 := by
    unfold coeffVar; split_ifs <;> simp [pderiv_X]
  have h2 : pderiv (Sum.inr (Sum.inl k))
      (∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ)) =
      0 := by
    rw [pderiv_prod_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hy0 : pderiv (Sum.inr (Sum.inl k)) (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
      unfold yCoordVar; split_ifs <;> simp [pderiv_X]
    rw [hy0, mul_zero, zero_mul]
  rw [h1, h2, mul_zero, mul_zero, add_zero]

lemma pderiv_y_chartPolyX {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (k : { j : Fin (n + 1) // j ≠ iY }) :
    pderiv (Sum.inr (Sum.inr k)) (chartPolyX n d I₀ iX iY) = 0 := by
  unfold chartPolyX
  rw [map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : pderiv (Sum.inr (Sum.inr k)) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I) = 0 := by
    unfold coeffVar; split_ifs <;> simp [pderiv_X]
  have h2 : pderiv (Sum.inr (Sum.inr k))
      (∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ)) =
      0 := by
    rw [pderiv_prod_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hx0 : pderiv (Sum.inr (Sum.inr k)) (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
      unfold xCoordVar; split_ifs <;> simp [pderiv_X]
    rw [hx0, mul_zero, zero_mul]
  rw [h1, h2, mul_zero, mul_zero, add_zero]

lemma pderiv_x_chartPolyX {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (k : { j : Fin (n + 1) // j ≠ iX }) :
    pderiv (Sum.inr (Sum.inl k)) (chartPolyX n d I₀ iX iY) =
      ∑ I : MonoIdx n d,
        coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I *
          ((I.val k.val : ℕ) : MvPolynomial (ChartVar n d I₀ iX iY) ℂ) *
          (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) k.val) ^ ((I.val k.val : ℕ) - 1) *
          ∏ j ∈ Finset.univ.erase k.val,
            (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ) := by
  unfold chartPolyX
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : pderiv (Sum.inr (Sum.inl k)) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I) = 0 := by
    unfold coeffVar; split_ifs <;> simp [pderiv_X]
  rw [h1, mul_zero, add_zero, pderiv_prod_pow, Finset.sum_eq_single k.val]
  · have hxk : pderiv (Sum.inr (Sum.inl k))
        (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) k.val) = 1 := by
      simp [xCoordVar, k.property, pderiv_X]
    rw [hxk, mul_one]; ring
  · intro j _ hjk
    have hxj : pderiv (Sum.inr (Sum.inl k))
        (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
      unfold xCoordVar
      split_ifs with hjx
      · simp
      · rw [pderiv_X, Pi.single_apply]
        have : (Sum.inr (Sum.inl ⟨j, hjx⟩) : ChartVar n d I₀ iX iY) ≠ Sum.inr (Sum.inl k) :=
          fun h => hjk (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h)))
        simp [this]
    rw [hxj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k.val) h

lemma pderiv_y_chartPolyY {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (k : { j : Fin (n + 1) // j ≠ iY }) :
    pderiv (Sum.inr (Sum.inr k)) (chartPolyY n d I₀ iX iY) =
      ∑ I : MonoIdx n d,
        coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I *
          ((I.val k.val : ℕ) : MvPolynomial (ChartVar n d I₀ iX iY) ℂ) *
          (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) k.val) ^ ((I.val k.val : ℕ) - 1) *
          ∏ j ∈ Finset.univ.erase k.val,
            (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) ^ (I.val j : ℕ) := by
  unfold chartPolyY
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : pderiv (Sum.inr (Sum.inr k)) (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I) = 0 := by
    unfold coeffVar; split_ifs <;> simp [pderiv_X]
  rw [h1, mul_zero, add_zero, pderiv_prod_pow, Finset.sum_eq_single k.val]
  · have hyk : pderiv (Sum.inr (Sum.inr k))
        (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) k.val) = 1 := by
      simp [yCoordVar, k.property, pderiv_X]
    rw [hyk, mul_one]; ring
  · intro j _ hjk
    have hyj : pderiv (Sum.inr (Sum.inr k))
        (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = 0 := by
      unfold yCoordVar
      split_ifs with hjy
      · simp
      · rw [pderiv_X, Pi.single_apply]
        have : (Sum.inr (Sum.inr ⟨j, hjy⟩) : ChartVar n d I₀ iX iY) ≠ Sum.inr (Sum.inr k) :=
          fun h => hjk (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)))
        simp [this]
    rw [hyj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k.val) h

/-! ### Homogeneous gradient, Euler's identity, non-emptiness of `Sing(T)`, and smoothness -/

def gradHomog (n d : ℕ) (a : MonoIdx n d → ℂ) (x : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  ∑ I : MonoIdx n d,
    a I * ((I.val k : ℕ) : ℂ) * (x k) ^ ((I.val k : ℕ) - 1) *
      ∏ j ∈ Finset.univ.erase k, (x j) ^ (I.val j : ℕ)

lemma euler_identity (n d : ℕ) (a : MonoIdx n d → ℂ) (x : Fin (n + 1) → ℂ) :
    ∑ k : Fin (n + 1), x k * gradHomog n d a x k = (d : ℂ) * evalHomog n d a x := by
  unfold gradHomog evalHomog
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hterm : ∀ k : Fin (n + 1),
      x k * (a I * ((I.val k : ℕ) : ℂ) * x k ^ ((I.val k : ℕ) - 1) *
        ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ)) =
      ((I.val k : ℕ) : ℂ) * (a I * ∏ j : Fin (n + 1), x j ^ (I.val j : ℕ)) := by
    intro k
    by_cases hk0 : (I.val k : ℕ) = 0
    · simp [hk0]
    · have hpow : x k * x k ^ ((I.val k : ℕ) - 1) = x k ^ (I.val k : ℕ) := by
        have h1 : ((I.val k : ℕ) - 1) + 1 = (I.val k : ℕ) := by omega
        calc
          x k * x k ^ ((I.val k : ℕ) - 1) = x k ^ (((I.val k : ℕ) - 1) + 1) := by
            rw [pow_succ]; ring
          _ = x k ^ (I.val k : ℕ) := by rw [h1]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ (I.val j : ℕ)) (Finset.mem_univ k),
        ← hpow]
      ring
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hd : ∑ k : Fin (n + 1), ((I.val k : ℕ) : ℂ) = (d : ℂ) := by
    exact_mod_cast I.property
  rw [hd]

lemma eval_chartPoint_coeff {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ) (ha : a I₀ ≠ 0) (I : MonoIdx n d) :
    eval (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)
      (coeffVar (I₀ := I₀) (iX := iX) (iY := iY) I) = a I / a I₀ := by
  unfold coeffVar
  split_ifs with h
  · subst h; simp [div_self ha]
  · simp [chartPoint]

lemma eval_chartPoint_x {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ) (hx : X iX ≠ 0) (j : Fin (n + 1)) :
    eval (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)
      (xCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = X j / X iX := by
  unfold xCoordVar
  split_ifs with h
  · subst h; simp [div_self hx]
  · simp [chartPoint]

lemma eval_chartPoint_y {n d : ℕ} {I₀ : MonoIdx n d} {iX iY : Fin (n + 1)}
    (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ) (hy : Y iY ≠ 0) (j : Fin (n + 1)) :
    eval (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)
      (yCoordVar (I₀ := I₀) (iX := iX) (iY := iY) j) = Y j / Y iY := by
  unfold yCoordVar
  split_ifs with h
  · subst h; simp [div_self hy]
  · simp [chartPoint]

lemma evalHomog_smul (n d : ℕ) (a : MonoIdx n d → ℂ) (c : ℂ) (x : Fin (n + 1) → ℂ) :
    evalHomog n d a (fun j => c * x j) = c ^ d * evalHomog n d a x := by
  unfold evalHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hprod : ∏ j : Fin (n + 1), (c * x j) ^ (I.val j : ℕ) =
      c ^ d * ∏ j : Fin (n + 1), (x j) ^ (I.val j : ℕ) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, I.property]
  rw [hprod]; ring

lemma gradHomog_smul (n d : ℕ) (hd : 1 ≤ d) (a : MonoIdx n d → ℂ) (c : ℂ)
    (x : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    gradHomog n d a (fun j => c * x j) k = c ^ (d - 1) * gradHomog n d a x k := by
  unfold gradHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hk : (I.val k : ℕ) = 0
  · simp [hk]
  · have hsum_erase : ((I.val k : ℕ) - 1) + ∑ j ∈ Finset.univ.erase k, (I.val j : ℕ) = d - 1 := by
      have h := I.property
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
      omega
    have hprod :
        (c * x k) ^ ((I.val k : ℕ) - 1) * ∏ j ∈ Finset.univ.erase k, (c * x j) ^ (I.val j : ℕ) =
          c ^ (d - 1) * (x k ^ ((I.val k : ℕ) - 1) *
            ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ)) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      calc
        c ^ ((I.val k : ℕ) - 1) * x k ^ ((I.val k : ℕ) - 1) *
            (c ^ (∑ j ∈ Finset.univ.erase k, (I.val j : ℕ)) *
              ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ))
          = (c ^ ((I.val k : ℕ) - 1) * c ^ (∑ j ∈ Finset.univ.erase k, (I.val j : ℕ))) *
              (x k ^ ((I.val k : ℕ) - 1) * ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ)) := by
                ring
        _ = c ^ (d - 1) * (x k ^ ((I.val k : ℕ) - 1) *
              ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ)) := by
                rw [← pow_add, hsum_erase]
    calc
      a I * ((I.val k : ℕ) : ℂ) * (c * x k) ^ ((I.val k : ℕ) - 1) *
          ∏ j ∈ Finset.univ.erase k, (c * x j) ^ (I.val j : ℕ)
        = a I * ((I.val k : ℕ) : ℂ) *
            ((c * x k) ^ ((I.val k : ℕ) - 1) *
              ∏ j ∈ Finset.univ.erase k, (c * x j) ^ (I.val j : ℕ)) := by ring
      _ = a I * ((I.val k : ℕ) : ℂ) *
            (c ^ (d - 1) * (x k ^ ((I.val k : ℕ) - 1) *
              ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ))) := by rw [hprod]
      _ = c ^ (d - 1) * (a I * ((I.val k : ℕ) : ℂ) * x k ^ ((I.val k : ℕ) - 1) *
            ∏ j ∈ Finset.univ.erase k, x j ^ (I.val j : ℕ)) := by ring

/-- Part 1 of `main`: `Sing(T)` is nonempty for all `n ≥ 2` and `d ≥ 2`. -/
lemma sing_nonempty {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ (a : MonoIdx n d → ℂ) (X Y : Fin (n + 1) → ℂ)
        (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)),
      InSelfProduct n d a X Y ∧ a I₀ ≠ 0 ∧ X i₀ ≠ 0 ∧ Y i₀ ≠ 0 ∧
      ¬ IsSmoothAtPoint n d I₀ i₀ i₀ (chartPoint (I₀ := I₀) (iX := i₀) (iY := i₀) a X Y) := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi10 : i₁ ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let I₀ : MonoIdx n d := constIdx n d i₁
  let a : MonoIdx n d → ℂ := fun I => if I = I₀ then 1 else 0
  let X : Fin (n + 1) → ℂ := fun j => if j = i₀ then 1 else 0
  have haI0 : a I₀ ≠ 0 := by simp [a]
  have hXi0 : X i₀ ≠ 0 := by simp [X]
  have hev : evalHomog n d a X = 0 := by
    unfold evalHomog
    rw [Finset.sum_eq_single I₀]
    · rw [prod_constIdx]
      simp [a, X, hi10, zero_pow (by omega : d ≠ 0)]
    · intro I _ hI; simp [a, hI]
    · intro h; exact absurd (Finset.mem_univ I₀) h
  refine ⟨a, X, X, I₀, i₀, ⟨?_, ?_, ?_, hev, hev⟩, haI0, hXi0, hXi0, ?_⟩
  · intro h0; exact haI0 (congrFun h0 I₀)
  · intro h0; exact hXi0 (congrFun h0 i₀)
  · intro h0; exact hXi0 (congrFun h0 i₀)
  · intro hsm
    have h1 := hsm 1 (-1) fun v => ?_
    · exact one_ne_zero h1.1
    · rcases v with I | (k | k)
      · rw [pderiv_coeff_chartPolyX, pderiv_coeff_chartPolyY, map_prod, map_prod]
        simp_rw [map_pow, eval_chartPoint_x a X X hXi0, eval_chartPoint_y a X X hXi0]
        ring
      · rw [pderiv_x_chartPolyY, map_zero, mul_zero, add_zero, one_mul, pderiv_x_chartPolyX,
          map_sum]
        refine Finset.sum_eq_zero fun I _ => ?_
        simp only [map_mul, map_pow, map_natCast, map_prod, eval_chartPoint_coeff a X X haI0,
          eval_chartPoint_x a X X hXi0]
        by_cases hI : I = I₀
        · subst hI
          by_cases hk : k.val = i₁
          · rw [hk, constIdx_val_self]
            have h0 : X i₁ / X i₀ = 0 := by simp [X, hi10]
            rw [h0, zero_pow (by omega : d - 1 ≠ 0)]
            ring
          · rw [constIdx_val_ne n d i₁ k.val hk]
            simp
        · simp [a, hI]
      · rw [pderiv_y_chartPolyX, map_zero, mul_zero, zero_add, pderiv_y_chartPolyY, map_sum]
        have hzero :
            ∑ I : MonoIdx n d,
              eval (chartPoint (I₀ := I₀) (iX := i₀) (iY := i₀) a X X)
                (coeffVar I * ((I.val k.val : ℕ) : MvPolynomial _ ℂ) *
                  yCoordVar k.val ^ ((I.val k.val : ℕ) - 1) *
                  ∏ j ∈ Finset.univ.erase k.val, yCoordVar j ^ (I.val j : ℕ)) = 0 := by
          refine Finset.sum_eq_zero fun I _ => ?_
          simp only [map_mul, map_pow, map_natCast, map_prod, eval_chartPoint_coeff a X X haI0,
            eval_chartPoint_y a X X hXi0]
          by_cases hI : I = I₀
          · subst hI
            by_cases hk : k.val = i₁
            · rw [hk, constIdx_val_self]
              have h0 : X i₁ / X i₀ = 0 := by simp [X, hi10]
              rw [h0, zero_pow (by omega : d - 1 ≠ 0)]
              ring
            · rw [constIdx_val_ne n d i₁ k.val hk]
              simp
          · simp [a, hI]
        rw [hzero, mul_zero]

/-- Smoothness at every point with `[X] ≠ [Y]`. -/
lemma smooth_of_not_diag {n d : ℕ} (hd : 2 ≤ d)
    {a : MonoIdx n d → ℂ} {X Y : Fin (n + 1) → ℂ}
    (hT : InSelfProduct n d a X Y) (hnd : ¬ ∃ c : ℂ, c ≠ 0 ∧ Y = c • X)
    (I₀ : MonoIdx n d) (iX iY : Fin (n + 1))
    (ha : a I₀ ≠ 0) (hx : X iX ≠ 0) (hy : Y iY ≠ 0) :
    IsSmoothAtPoint n d I₀ iX iY (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y) := by
  intro α β hlin
  let x : Fin (n + 1) → ℂ := fun j => X j / X iX
  let y : Fin (n + 1) → ℂ := fun j => Y j / Y iY
  have hrel_ne : ∀ I : MonoIdx n d, I ≠ I₀ →
      α * (∏ j, x j ^ (I.val j : ℕ)) + β * (∏ j, y j ^ (I.val j : ℕ)) = 0 := by
    intro I hI
    have h := hlin (Sum.inl ⟨I, hI⟩)
    rw [pderiv_coeff_chartPolyX, pderiv_coeff_chartPolyY, map_prod, map_prod] at h
    simp_rw [map_pow, eval_chartPoint_x a X Y hx, eval_chartPoint_y a X Y hy] at h
    exact h
  have hev_x : evalHomog n d a x = 0 := by
    have : x = fun j => (X iX)⁻¹ * X j := by funext j; simp [x, div_eq_inv_mul]
    rw [this, evalHomog_smul, hT.2.2.2.1, mul_zero]
  have hev_y : evalHomog n d a y = 0 := by
    have : y = fun j => (Y iY)⁻¹ * Y j := by funext j; simp [y, div_eq_inv_mul]
    rw [this, evalHomog_smul, hT.2.2.2.2, mul_zero]
  have hrel_all : ∀ I : MonoIdx n d,
      α * (∏ j, x j ^ (I.val j : ℕ)) + β * (∏ j, y j ^ (I.val j : ℕ)) = 0 := by
    intro I
    by_cases hI : I = I₀
    · rw [hI]
      have h0 : α * evalHomog n d a x + β * evalHomog n d a y = 0 := by
        rw [hev_x, hev_y]; ring
      unfold evalHomog at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)] at h0
      have htail :
          α * (∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, x j ^ (J.val j : ℕ)) +
            β * (∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, y j ^ (J.val j : ℕ)) = 0 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun J hJ => ?_
        have hJne : J ≠ I₀ := (Finset.mem_erase.mp hJ).1
        calc
          α * (a J * ∏ j, x j ^ (J.val j : ℕ)) + β * (a J * ∏ j, y j ^ (J.val j : ℕ))
            = a J * (α * (∏ j, x j ^ (J.val j : ℕ)) + β * (∏ j, y j ^ (J.val j : ℕ))) := by ring
          _ = a J * 0 := by rw [hrel_ne J hJne]
          _ = 0 := mul_zero _
      have hlead :
          a I₀ * (α * (∏ j, x j ^ (I₀.val j : ℕ)) + β * (∏ j, y j ^ (I₀.val j : ℕ))) = 0 := by
        calc
          a I₀ * (α * (∏ j, x j ^ (I₀.val j : ℕ)) + β * (∏ j, y j ^ (I₀.val j : ℕ)))
            = (α * (a I₀ * ∏ j, x j ^ (I₀.val j : ℕ) +
                  ∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, x j ^ (J.val j : ℕ)) +
                β * (a I₀ * ∏ j, y j ^ (I₀.val j : ℕ) +
                  ∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, y j ^ (J.val j : ℕ))) -
              (α * (∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, x j ^ (J.val j : ℕ)) +
                β * (∑ J ∈ Finset.univ.erase I₀, a J * ∏ j, y j ^ (J.val j : ℕ))) := by ring
          _ = 0 - 0 := by rw [h0, htail]
          _ = 0 := sub_self 0
      exact (mul_eq_zero.mp hlead).resolve_left ha
    · exact hrel_ne I hI
  have hα : α = 0 := by
    by_contra hα0
    have hc := hrel_all (constIdx n d iX)
    rw [prod_constIdx, prod_constIdx] at hc
    have hxiX : x iX = 1 := div_self hx
    rw [hxiX, one_pow, mul_one] at hc
    have hyiX : y iX ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : d ≠ 0), mul_zero, add_zero] at hc
      exact hα0 hc
    have hprop : ∀ k : Fin (n + 1), y k = y iX * x k := by
      intro k
      by_cases hk : k = iX
      · subst hk; rw [hxiX, mul_one]
      · have hl := hrel_all (linIdx n d (by omega) iX k hk)
        rw [prod_linIdx, prod_linIdx, hxiX, one_pow, one_mul] at hl
        have hcomb : α * (y iX * x k - y k) = 0 := by
          have hpow : y iX * y iX ^ (d - 1) = y iX ^ d := by
            have h1 : (d - 1) + 1 = d := by omega
            calc
              y iX * y iX ^ (d - 1) = y iX ^ ((d - 1) + 1) := by rw [pow_succ]; ring
              _ = y iX ^ d := by rw [h1]
          calc
            α * (y iX * x k - y k)
              = y iX * (α * x k + β * (y iX ^ (d - 1) * y k)) - y k * (α + β * y iX ^ d) +
                  β * y k * (y iX ^ d - y iX * y iX ^ (d - 1)) := by ring
            _ = y iX * 0 - y k * 0 + β * y k * (y iX ^ d - y iX ^ d) := by rw [hl, hc, hpow]
            _ = 0 := by ring
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hα0)).symm
    apply hnd
    refine ⟨Y iY * y iX / X iX, div_ne_zero (mul_ne_zero hy hyiX) hx, ?_⟩
    funext k
    have hk := hprop k
    dsimp only [x, y] at hk
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := congrArg (fun z => Y iY * z) hk
    rw [mul_div_cancel₀ _ hy] at h1
    rw [h1]
    dsimp only [y]
    field_simp [hx, hy]
  subst hα
  refine ⟨rfl, ?_⟩
  have hc := hrel_all (constIdx n d iY)
  rw [prod_constIdx, prod_constIdx, zero_mul, zero_add] at hc
  have hyiY : y iY = 1 := div_self hy
  rw [hyiY, one_pow, mul_one] at hc
  exact hc

/-- Smoothness at every diagonal point `[X] = [Y]` where `∇_X F(a, X) ≠ 0`. -/
lemma smooth_of_diag_grad_ne_zero {n d : ℕ} (hd : 2 ≤ d)
    {a : MonoIdx n d → ℂ} {X Y : Fin (n + 1) → ℂ}
    (hT : InSelfProduct n d a X Y) (hgrad : ¬ ∀ k : Fin (n + 1), gradHomog n d a X k = 0)
    (I₀ : MonoIdx n d) (iX iY : Fin (n + 1))
    (ha : a I₀ ≠ 0) (hx : X iX ≠ 0) (hy : Y iY ≠ 0) :
    IsSmoothAtPoint n d I₀ iX iY (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y) := by
  intro α β hlin
  let x : Fin (n + 1) → ℂ := fun j => X j / X iX
  let y : Fin (n + 1) → ℂ := fun j => Y j / Y iY
  have hα : α = 0 := by
    by_contra hα0
    -- From `v = x_k` (`k ≠ iX`), `pderiv (x_k) chartPolyY = 0`, so `eval u (pderiv (x_k) F) = 0`.
    have hgk : ∀ k : Fin (n + 1), k ≠ iX → gradHomog n d a x k = 0 := by
      intro k hk
      have h := hlin (Sum.inr (Sum.inl ⟨k, hk⟩))
      rw [pderiv_x_chartPolyY, map_zero, mul_zero, add_zero] at h
      have h0 : eval (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)
          (pderiv (Sum.inr (Sum.inl ⟨k, hk⟩)) (chartPolyX n d I₀ iX iY)) = 0 :=
        (mul_eq_zero.mp h).resolve_left hα0
      rw [pderiv_x_chartPolyX, map_sum] at h0
      have heq :
          (∑ I : MonoIdx n d,
            eval (chartPoint (I₀ := I₀) (iX := iX) (iY := iY) a X Y)
              (coeffVar I * ((I.val k : ℕ) : MvPolynomial _ ℂ) *
                xCoordVar k ^ ((I.val k : ℕ) - 1) *
                ∏ j ∈ Finset.univ.erase k, xCoordVar j ^ (I.val j : ℕ))) =
            gradHomog n d a x k / a I₀ := by
        unfold gradHomog
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [map_mul, map_pow, map_natCast, map_prod, eval_chartPoint_coeff a X Y ha,
          eval_chartPoint_x a X Y hx]
        dsimp [x]
        ring
      rw [heq] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right ha
    have hev_x : evalHomog n d a x = 0 := by
      have : x = fun j => (X iX)⁻¹ * X j := by funext j; simp [x, div_eq_inv_mul]
      rw [this, evalHomog_smul, hT.2.2.2.1, mul_zero]
    have hgiX : gradHomog n d a x iX = 0 := by
      have heul := euler_identity n d a x
      rw [hev_x, mul_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ iX)] at heul
      have hrest : ∑ k ∈ Finset.univ.erase iX, x k * gradHomog n d a x k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hgk k (Finset.mem_erase.mp hk).1, mul_zero]
      rw [hrest, add_zero] at heul
      have hxiX : x iX = 1 := div_self hx
      rwa [hxiX, one_mul] at heul
    apply hgrad
    intro k
    have hgx : gradHomog n d a x k = 0 := by
      by_cases hk : k = iX
      · exact hk ▸ hgiX
      · exact hgk k hk
    have hXeq : X = fun j => X iX * x j := by
      funext j; dsimp [x]; exact (mul_div_cancel₀ _ hx).symm
    rw [hXeq, gradHomog_smul n d (by omega), hgx, mul_zero]
  subst hα
  refine ⟨rfl, ?_⟩
  have hrel_ne : ∀ I : MonoIdx n d, I ≠ I₀ → β * (∏ j, y j ^ (I.val j : ℕ)) = 0 := by
    intro I hI
    have h := hlin (Sum.inl ⟨I, hI⟩)
    rw [zero_mul, zero_add, pderiv_coeff_chartPolyY, map_prod] at h
    simp_rw [map_pow, eval_chartPoint_y a X Y hy] at h
    exact h
  have hev_y : evalHomog n d a y = 0 := by
    have : y = fun j => (Y iY)⁻¹ * Y j := by funext j; simp [y, div_eq_inv_mul]
    rw [this, evalHomog_smul, hT.2.2.2.2, mul_zero]
  have hrel_all : ∀ I : MonoIdx n d, β * (∏ j, y j ^ (I.val j : ℕ)) = 0 := by
    intro I
    by_cases hI : I = I₀
    · rw [hI]
      have h0 : β * evalHomog n d a y = 0 := by rw [hev_y, mul_zero]
      unfold evalHomog at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀), mul_add, Finset.mul_sum] at h0
      have htail : ∑ J ∈ Finset.univ.erase I₀, β * (a J * ∏ j, y j ^ (J.val j : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun J hJ => ?_
        calc
          β * (a J * ∏ j, y j ^ (J.val j : ℕ)) = a J * (β * ∏ j, y j ^ (J.val j : ℕ)) := by ring
          _ = a J * 0 := by rw [hrel_ne J (Finset.mem_erase.mp hJ).1]
          _ = 0 := mul_zero _
      rw [htail, add_zero] at h0
      have h1 : a I₀ * (β * ∏ j, y j ^ (I₀.val j : ℕ)) = 0 := by
        calc
          a I₀ * (β * ∏ j, y j ^ (I₀.val j : ℕ)) = β * (a I₀ * ∏ j, y j ^ (I₀.val j : ℕ)) := by ring
          _ = 0 := h0
      exact (mul_eq_zero.mp h1).resolve_left ha
    · exact hrel_ne I hI
  have hc := hrel_all (constIdx n d iY)
  rw [prod_constIdx, show y iY = 1 from div_self hy, one_pow, mul_one] at hc
  exact hc

/-- At any singular point `[X] = [Y]` with `∇_X F(a, X) = 0`, there exist `i₀` and `I₀` with
`a I₀ ≠ 0`, `X i₀ ≠ 0`, `Y i₀ ≠ 0`, and `(I₀.val i₀ : ℕ) ≤ d - 2`. -/
lemma exists_chart_at_singular {n d : ℕ} (hd : 2 ≤ d)
    {a : MonoIdx n d → ℂ} {X Y : Fin (n + 1) → ℂ}
    (hT : InSelfProduct n d a X Y) (hdiag : ∃ c : ℂ, c ≠ 0 ∧ Y = c • X)
    (hgrad : ∀ k : Fin (n + 1), gradHomog n d a X k = 0) :
    ∃ (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)),
      a I₀ ≠ 0 ∧ X i₀ ≠ 0 ∧ Y i₀ ≠ 0 ∧ (I₀.val i₀ : ℕ) ≤ d - 2 := by
  obtain ⟨c, hc, hY⟩ := hdiag
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), X i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT.2.1 (funext hall)
  have hYi₀ : Y i₀ ≠ 0 := by
    rw [hY]; simp [mul_ne_zero hc hi₀]
  by_contra hno
  push Not at hno
  have ha_zero_low : ∀ I : MonoIdx n d, (I.val i₀ : ℕ) ≤ d - 2 → a I = 0 := by
    intro I hI
    by_contra haI
    have := hno I i₀ haI hi₀ hYi₀
    omega
  -- First show `a (linIdx ... j hj) = 0` for all `j ≠ i₀` using `hgrad j = 0`.
  have ha_lin : ∀ (j : Fin (n + 1)) (hj : j ≠ i₀), a (linIdx n d (by omega) i₀ j hj) = 0 := by
    intro j hj
    have hgj := hgrad j
    unfold gradHomog at hgj
    rw [Finset.sum_eq_single (linIdx n d (by omega) i₀ j hj)] at hgj
    · rw [linIdx_val_self] at hgj
      have hprod :
          ∏ k ∈ Finset.univ.erase j, X k ^ ((linIdx n d (by omega) i₀ j hj).val k : ℕ) =
            X i₀ ^ (d - 1) := by
        rw [Finset.prod_eq_single i₀]
        · rw [linIdx_val_i0]
        · intro k hk hki
          rw [linIdx_val_other n d (by omega) i₀ j k hj hki (Finset.mem_erase.mp hk).1, pow_zero]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i₀⟩) h
      rw [hprod] at hgj
      simp only [Nat.cast_one, mul_one, Nat.sub_self, pow_zero] at hgj
      exact (mul_eq_zero.mp hgj).resolve_right (pow_ne_zero (d - 1) hi₀)
    · intro I _ hI
      by_cases hlow : (I.val i₀ : ℕ) ≤ d - 2
      · rw [ha_zero_low I hlow]; ring
      · have hge : d - 1 ≤ (I.val i₀ : ℕ) := by omega
        rcases monoIdx_eq_const_or_lin_of_ge (by omega) i₀ I hge with hIc | ⟨j', hj', hIl⟩
        · rw [hIc, constIdx_val_ne n d i₀ j hj]; simp
        · have hjj' : j ≠ j' := fun he => hI (by subst he; exact hIl)
          rw [hIl, linIdx_val_other n d (by omega) i₀ j' j hj' hj hjj']; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Next show `a (constIdx n d i₀) = 0` using `evalHomog n d a X = 0`.
  have ha_const : a (constIdx n d i₀) = 0 := by
    have hev := hT.2.2.2.1
    unfold evalHomog at hev
    rw [Finset.sum_eq_single (constIdx n d i₀)] at hev
    · rw [prod_constIdx] at hev
      exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero d hi₀)
    · intro I _ hI
      by_cases hlow : (I.val i₀ : ℕ) ≤ d - 2
      · rw [ha_zero_low I hlow, zero_mul]
      · have hge : d - 1 ≤ (I.val i₀ : ℕ) := by omega
        rcases monoIdx_eq_const_or_lin_of_ge (by omega) i₀ I hge with hIc | ⟨j', hj', hIl⟩
        · exact absurd hIc hI
        · rw [hIl, ha_lin j' hj', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Contradiction with `a ≠ 0`!
  apply hT.1
  funext I
  by_cases hlow : (I.val i₀ : ℕ) ≤ d - 2
  · exact ha_zero_low I hlow
  · have hge : d - 1 ≤ (I.val i₀ : ℕ) := by omega
    rcases monoIdx_eq_const_or_lin_of_ge (by omega) i₀ I hge with hIc | ⟨j', hj', hIl⟩
    · rw [hIc]; exact ha_const
    · rw [hIl]; exact ha_lin j' hj'


lemma shearAlgEquiv_X {V : Type*} [DecidableEq V]
    (p : V → Prop) [DecidablePred p] (f : V → MvPolynomial V ℂ)
    (hf : ∀ i, p i → ∀ v ∈ (f i).vars, ¬ p v) (i : V) :
    shearAlgEquiv p f hf (X i) = X i + if p i then f i else 0 := by
  simp [shearAlgEquiv]


/-- Variable independence helper for triangular shears. -/
abbrev IndepOf {V : Type*} (p : V → Prop) (P : MvPolynomial V ℂ) : Prop :=
  ∀ v ∈ P.vars, ¬ p v

lemma indepOf_zero {V : Type*} (p : V → Prop) : IndepOf p (0 : MvPolynomial V ℂ) := by
  intro v hv; simp at hv

lemma indepOf_one {V : Type*} (p : V → Prop) : IndepOf p (1 : MvPolynomial V ℂ) := by
  intro v hv; simp at hv

lemma indepOf_X {V : Type*} (p : V → Prop) {w : V} (hw : ¬ p w) :
    IndepOf p (X w : MvPolynomial V ℂ) := by
  intro v hv
  rw [MvPolynomial.vars_X] at hv
  rw [Finset.mem_singleton.mp hv]
  exact hw

lemma indepOf_neg {V : Type*} (p : V → Prop) {P : MvPolynomial V ℂ} (hP : IndepOf p P) :
    IndepOf p (-P) := by
  intro v hv
  exact hP v (by simpa [MvPolynomial.vars_neg] using hv)

lemma indepOf_add {V : Type*} [DecidableEq V] (p : V → Prop) {P Q : MvPolynomial V ℂ}
    (hP : IndepOf p P) (hQ : IndepOf p Q) : IndepOf p (P + Q) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset P Q hv) with h | h
  · exact hP v h
  · exact hQ v h

lemma indepOf_sub {V : Type*} [DecidableEq V] (p : V → Prop) {P Q : MvPolynomial V ℂ}
    (hP : IndepOf p P) (hQ : IndepOf p Q) : IndepOf p (P - Q) := by
  rw [sub_eq_add_neg]; exact indepOf_add p hP (indepOf_neg p hQ)

lemma indepOf_mul {V : Type*} [DecidableEq V] (p : V → Prop) {P Q : MvPolynomial V ℂ}
    (hP : IndepOf p P) (hQ : IndepOf p Q) : IndepOf p (P * Q) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul P Q hv) with h | h
  · exact hP v h
  · exact hQ v h

lemma indepOf_pow {V : Type*} [DecidableEq V] (p : V → Prop) {P : MvPolynomial V ℂ}
    (hP : IndepOf p P) (m : ℕ) : IndepOf p (P ^ m) := by
  induction m with
  | zero => simpa using indepOf_one p
  | succ m ih => rw [pow_succ]; exact indepOf_mul p ih hP

lemma indepOf_sum {V ι : Type*} [DecidableEq V] (p : V → Prop) (s : Finset ι)
    (f : ι → MvPolynomial V ℂ) (hf : ∀ i ∈ s, IndepOf p (f i)) :
    IndepOf p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using indepOf_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact indepOf_add p (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma indepOf_prod {V ι : Type*} [DecidableEq V] (p : V → Prop) (s : Finset ι)
    (f : ι → MvPolynomial V ℂ) (hf : ∀ i ∈ s, IndepOf p (f i)) :
    IndepOf p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using indepOf_one p
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact indepOf_mul p (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma pderiv_eq_zero_of_indepOf {V : Type*} [DecidableEq V] (p : V → Prop)
    {P : MvPolynomial V ℂ} (hP : IndepOf p P) {j : V} (hj : p j) :
    pderiv j P = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hmem => hP j hmem hj)

/-- Monomial indices with `I(i₀) ≤ d - 2` (and `I ≠ I₀`). -/
abbrev RestIdx (n d : ℕ) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) :=
  { I : MonoIdx n d // I ≠ I₀ ∧ (I.val i₀ : ℕ) ≤ d - 2 }

abbrev LowIdx (n d : ℕ) (i₀ : Fin (n + 1)) :=
  { I : MonoIdx n d // (I.val i₀ : ℕ) ≤ d - 2 }

abbrev ChartU (n d : ℕ) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) :=
  Fin n ⊕ RestIdx n d I₀ i₀

def varRenameInv (n d : ℕ) (hd : 2 ≤ d) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1))
    (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2) :
    CQuadVar n (ChartU n d I₀ i₀) → ChartVar n d I₀ i₀ i₀
  | Sum.inl () =>
      Sum.inl ⟨constIdx n d i₀, fun h => by
        have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
        rw [constIdx_val_self] at this; omega⟩
  | Sum.inr (Sum.inl k) =>
      let j := succAboveEquiv i₀ k
      Sum.inl ⟨linIdx n d (by omega) i₀ j.val j.property, fun h => by
        have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
        rw [linIdx_val_i0] at this; omega⟩
  | Sum.inr (Sum.inr (Sum.inl k)) =>
      Sum.inr (Sum.inr (succAboveEquiv i₀ k))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
      Sum.inr (Sum.inl (succAboveEquiv i₀ k))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) =>
      Sum.inl ⟨r.val, r.property.1⟩

lemma varRenameInv_bijective (n d : ℕ) (hd : 2 ≤ d) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1))
    (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2) :
    Function.Bijective (varRenameInv n d hd I₀ i₀ hI₀) := by
  constructor
  · intro x y hxy
    rcases x with ⟨⟩ | (k₁ | (k₁ | (k₁ | r₁))) <;>
      rcases y with ⟨⟩ | (k₂ | (k₂ | (k₂ | r₂))) <;>
      simp only [varRenameInv] at hxy
    · rfl
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      rw [constIdx_val_self, linIdx_val_i0] at h; omega
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inl_ne_inr
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      dsimp only at h; rw [constIdx_val_self] at h; have := r₂.property.2; omega
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      rw [constIdx_val_self, linIdx_val_i0] at h; omega
    · have h := linIdx_injective (by omega) i₀ _ _
        (succAboveEquiv i₀ k₁).property (succAboveEquiv i₀ k₂).property
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      exact congrArg (fun k => Sum.inr (Sum.inl k))
        ((succAboveEquiv i₀).injective (Subtype.ext h))
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inl_ne_inr
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      dsimp only at h; rw [linIdx_val_i0] at h; have := r₂.property.2; omega
    · exact absurd hxy Sum.inr_ne_inl
    · exact absurd hxy Sum.inr_ne_inl
    · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k)))
        ((succAboveEquiv i₀).injective (Sum.inr.inj (Sum.inr.inj hxy)))
    · exact absurd (Sum.inr.inj hxy) Sum.inr_ne_inl
    · exact absurd hxy Sum.inr_ne_inl
    · exact absurd hxy Sum.inr_ne_inl
    · exact absurd hxy Sum.inr_ne_inl
    · exact absurd (Sum.inr.inj hxy) Sum.inl_ne_inr
    · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ((succAboveEquiv i₀).injective (Sum.inl.inj (Sum.inr.inj hxy)))
    · exact absurd hxy Sum.inr_ne_inl
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      dsimp only at h; rw [constIdx_val_self] at h; have := r₁.property.2; omega
    · exfalso
      have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ))
        (Subtype.ext_iff.mp (Sum.inl.inj hxy))
      dsimp only at h; rw [linIdx_val_i0] at h; have := r₁.property.2; omega
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inl_ne_inr
    · have hsub : (⟨r₁.val, r₁.property.1⟩ : { I : MonoIdx n d // I ≠ I₀ }) =
          ⟨r₂.val, r₂.property.1⟩ := Sum.inl.inj hxy
      have hr : r₁.val = r₂.val :=
        congrArg (Subtype.val : { I : MonoIdx n d // I ≠ I₀ } → MonoIdx n d) hsub
      exact congrArg (fun r => Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Subtype.ext hr)
  · intro v
    rcases v with ⟨I, hI⟩ | (j | j)
    · by_cases hlow : (I.val i₀ : ℕ) ≤ d - 2
      · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨I, hI, hlow⟩))), rfl⟩
      · have hge : d - 1 ≤ (I.val i₀ : ℕ) := by omega
        rcases monoIdx_eq_const_or_lin_of_ge (by omega) i₀ I hge with hIc | ⟨j, hj, hIl⟩
        · refine ⟨Sum.inl (), ?_⟩
          simp [varRenameInv, hIc]
        · refine ⟨Sum.inr (Sum.inl ((succAboveEquiv i₀).symm ⟨j, hj⟩)), ?_⟩
          have hsub : succAboveEquiv i₀ ((succAboveEquiv i₀).symm ⟨j, hj⟩) = ⟨j, hj⟩ :=
            (succAboveEquiv i₀).apply_symm_apply ⟨j, hj⟩
          simp only [varRenameInv, hsub]
          exact congrArg Sum.inl (Subtype.ext hIl.symm)
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ((succAboveEquiv i₀).symm j)))), by
        simp [varRenameInv]⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ((succAboveEquiv i₀).symm j))), by
        simp [varRenameInv]⟩

noncomputable def varRename (n d : ℕ) (hd : 2 ≤ d) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1))
    (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2) :
    ChartVar n d I₀ i₀ i₀ ≃ CQuadVar n (ChartU n d I₀ i₀) :=
  (Equiv.ofBijective (varRenameInv n d hd I₀ i₀ hI₀)
    (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm

def monoSplitFun (n d : ℕ) (hd : 2 ≤ d) (i₀ : Fin (n + 1)) :
    Unit ⊕ Fin n ⊕ LowIdx n d i₀ → MonoIdx n d
  | Sum.inl () => constIdx n d i₀
  | Sum.inr (Sum.inl k) =>
      linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val (succAboveEquiv i₀ k).property
  | Sum.inr (Sum.inr I) => I.val

lemma monoSplitFun_bijective (n d : ℕ) (hd : 2 ≤ d) (i₀ : Fin (n + 1)) :
    Function.Bijective (monoSplitFun n d hd i₀) := by
  constructor
  · intro x y hxy
    rcases x with ⟨⟩ | (k₁ | I₁) <;> rcases y with ⟨⟩ | (k₂ | I₂) <;>
      simp only [monoSplitFun] at hxy
    · rfl
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [constIdx_val_self, linIdx_val_i0] at h; omega
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [constIdx_val_self] at h; have := I₂.property; omega
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [constIdx_val_self, linIdx_val_i0] at h; omega
    · have h := linIdx_injective (by omega) i₀ _ _ _ _ hxy
      exact congrArg (fun k => Sum.inr (Sum.inl k))
        ((succAboveEquiv i₀).injective (Subtype.ext h))
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [linIdx_val_i0] at h; have := I₂.property; omega
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [constIdx_val_self] at h; have := I₁.property; omega
    · exfalso; have h := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) hxy
      rw [linIdx_val_i0] at h; have := I₁.property; omega
    · exact congrArg (fun I => Sum.inr (Sum.inr I)) (Subtype.ext hxy)
  · intro I
    by_cases hlow : (I.val i₀ : ℕ) ≤ d - 2
    · exact ⟨Sum.inr (Sum.inr ⟨I, hlow⟩), rfl⟩
    · have hge : d - 1 ≤ (I.val i₀ : ℕ) := by omega
      rcases monoIdx_eq_const_or_lin_of_ge (by omega) i₀ I hge with hIc | ⟨j, hj, hIl⟩
      · exact ⟨Sum.inl (), hIc.symm⟩
      · refine ⟨Sum.inr (Sum.inl ((succAboveEquiv i₀).symm ⟨j, hj⟩)), ?_⟩
        have hsub : succAboveEquiv i₀ ((succAboveEquiv i₀).symm ⟨j, hj⟩) = ⟨j, hj⟩ :=
          (succAboveEquiv i₀).apply_symm_apply ⟨j, hj⟩
        simp only [monoSplitFun, hsub]
        exact hIl.symm

lemma sum_monoIdx_split {n d : ℕ} (hd : 2 ≤ d) (i₀ : Fin (n + 1))
    {R : Type*} [AddCommMonoid R] (f : MonoIdx n d → R) :
    ∑ I : MonoIdx n d, f I =
      f (constIdx n d i₀) +
        (∑ k : Fin n, f (linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val
          (succAboveEquiv i₀ k).property)) +
        ∑ I : LowIdx n d i₀, f I.val := by
  let e : MonoIdx n d ≃ Unit ⊕ Fin n ⊕ LowIdx n d i₀ :=
    (Equiv.ofBijective (monoSplitFun n d hd i₀) (monoSplitFun_bijective n d hd i₀)).symm
  rw [Fintype.sum_equiv e f (fun x => f (e.symm x)) (fun I => by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  change f (monoSplitFun n d hd i₀ (Sum.inl ())) +
      ((∑ k : Fin n, f (monoSplitFun n d hd i₀ (Sum.inr (Sum.inl k)))) +
        ∑ I : LowIdx n d i₀, f (monoSplitFun n d hd i₀ (Sum.inr (Sum.inr I)))) = _
  simp only [monoSplitFun, add_assoc]

section ChartPhi

variable {n d : ℕ} (hd : 2 ≤ d) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1))
  (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2)

private abbrev CV (n d : ℕ) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) :=
  CQuadVar n (ChartU n d I₀ i₀)

private noncomputable abbrev c0X : MvPolynomial (CV n d I₀ i₀) ℂ := X (Sum.inl ())
private noncomputable abbrev bX (k : Fin n) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  X (Sum.inr (Sum.inl k))
private noncomputable abbrev zX (k : Fin n) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  X (Sum.inr (Sum.inr (Sum.inl k)))
private noncomputable abbrev xX (k : Fin n) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  X (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
private noncomputable abbrev rX (r : RestIdx n d I₀ i₀) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  X (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))

private noncomputable def lowCoeff (I : LowIdx n d i₀) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  if h : I.val = I₀ then 1 else rX I₀ i₀ ⟨I.val, h, I.property⟩

private noncomputable def affMono (I : MonoIdx n d)
    (w : Fin n → MvPolynomial (CV n d I₀ i₀) ℂ) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  ∏ k : Fin n, (w k) ^ (I.val (i₀.succAbove k) : ℕ)

private noncomputable def Hpoly (w : Fin n → MvPolynomial (CV n d I₀ i₀) ℂ) :
    MvPolynomial (CV n d I₀ i₀) ℂ :=
  ∑ I : LowIdx n d i₀, lowCoeff I₀ i₀ I * affMono I₀ i₀ I.val w

private noncomputable def Qpoly (k : Fin n) : MvPolynomial (CV n d I₀ i₀) ℂ :=
  ∑ I : LowIdx n d i₀,
    lowCoeff I₀ i₀ I *
      monoDiffQuot (fun j : Fin n => (I.val.val (i₀.succAbove j) : ℕ))
        (xX I₀ i₀) (zX I₀ i₀) k

lemma varRename_constIdx :
    varRename n d hd I₀ i₀ hI₀
      (Sum.inl ⟨constIdx n d i₀, fun h => by
        have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
        rw [constIdx_val_self] at this; omega⟩) = Sum.inl () := by
  exact (Equiv.ofBijective _ (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm_apply_apply
    (Sum.inl ())

lemma varRename_linIdx (k : Fin n) :
    varRename n d hd I₀ i₀ hI₀
      (Sum.inl ⟨linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val (succAboveEquiv i₀ k).property,
        fun h => by
          have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
          rw [linIdx_val_i0] at this; omega⟩) = Sum.inr (Sum.inl k) := by
  exact (Equiv.ofBijective _ (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm_apply_apply
    (Sum.inr (Sum.inl k))

lemma varRename_rest (r : RestIdx n d I₀ i₀) :
    varRename n d hd I₀ i₀ hI₀ (Sum.inl ⟨r.val, r.property.1⟩) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) := by
  exact (Equiv.ofBijective _ (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm_apply_apply
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))

lemma varRename_x (k : Fin n) :
    varRename n d hd I₀ i₀ hI₀ (Sum.inr (Sum.inl (succAboveEquiv i₀ k))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) := by
  exact (Equiv.ofBijective _ (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm_apply_apply
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))

lemma varRename_y (k : Fin n) :
    varRename n d hd I₀ i₀ hI₀ (Sum.inr (Sum.inr (succAboveEquiv i₀ k))) =
      Sum.inr (Sum.inr (Sum.inl k)) := by
  exact (Equiv.ofBijective _ (varRenameInv_bijective n d hd I₀ i₀ hI₀)).symm_apply_apply
    (Sum.inr (Sum.inr (Sum.inl k)))

lemma rename_prod_xCoord (I : MonoIdx n d) :
    MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      (∏ j : Fin (n + 1), (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ (I.val j : ℕ)) =
      affMono I₀ i₀ I (xX I₀ i₀) := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hi0 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      ((xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) ^ (I.val i₀ : ℕ)) = 1 := by
    simp [xCoordVar]
  rw [hi0, one_mul]
  unfold affMono
  refine Finset.prod_bij
    (fun j hj => (succAboveEquiv i₀).symm ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have := (succAboveEquiv i₀).symm.injective heq
      exact congrArg Subtype.val this)
    (fun k _ => ⟨(succAboveEquiv i₀ k).val,
      Finset.mem_erase.mpr ⟨(succAboveEquiv i₀ k).property, Finset.mem_univ _⟩,
      by simp⟩)
    (fun j hj => ?_)
  have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
  set k := (succAboveEquiv i₀).symm ⟨j, hjne⟩
  have hk : succAboveEquiv i₀ k = ⟨j, hjne⟩ := (succAboveEquiv i₀).apply_symm_apply ⟨j, hjne⟩
  have hval : i₀.succAbove k = j := congrArg Subtype.val hk
  rw [map_pow, hval]
  congr 1
  unfold xCoordVar
  rw [dif_neg hjne, rename_X]
  have hsub : (⟨j, hjne⟩ : { j : Fin (n + 1) // j ≠ i₀ }) = succAboveEquiv i₀ k := hk.symm
  rw [hsub, varRename_x]

lemma rename_prod_yCoord (I : MonoIdx n d) :
    MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      (∏ j : Fin (n + 1), (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ (I.val j : ℕ)) =
      affMono I₀ i₀ I (zX I₀ i₀) := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hi0 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      ((yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) ^ (I.val i₀ : ℕ)) = 1 := by
    simp [yCoordVar]
  rw [hi0, one_mul]
  unfold affMono
  refine Finset.prod_bij
    (fun j hj => (succAboveEquiv i₀).symm ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have := (succAboveEquiv i₀).symm.injective heq
      exact congrArg Subtype.val this)
    (fun k _ => ⟨(succAboveEquiv i₀ k).val,
      Finset.mem_erase.mpr ⟨(succAboveEquiv i₀ k).property, Finset.mem_univ _⟩,
      by simp⟩)
    (fun j hj => ?_)
  have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
  set k := (succAboveEquiv i₀).symm ⟨j, hjne⟩
  have hk : succAboveEquiv i₀ k = ⟨j, hjne⟩ := (succAboveEquiv i₀).apply_symm_apply ⟨j, hjne⟩
  have hval : i₀.succAbove k = j := congrArg Subtype.val hk
  rw [map_pow, hval]
  congr 1
  unfold yCoordVar
  rw [dif_neg hjne, rename_X]
  have hsub : (⟨j, hjne⟩ : { j : Fin (n + 1) // j ≠ i₀ }) = succAboveEquiv i₀ k := hk.symm
  rw [hsub, varRename_y]

lemma rename_coeffVar_low (I : LowIdx n d i₀) :
    MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀) I.val) = lowCoeff I₀ i₀ I := by
  unfold coeffVar lowCoeff
  by_cases h : I.val = I₀
  · simp [h]
  · rw [dif_neg h, dif_neg h, rename_X]
    exact congrArg X (varRename_rest hd I₀ i₀ hI₀ ⟨I.val, h, I.property⟩)

lemma rename_chartPolyX :
    MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀) (chartPolyX n d I₀ i₀ i₀) =
      c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * xX I₀ i₀ k) + Hpoly I₀ i₀ (xX I₀ i₀) := by
  unfold chartPolyX
  rw [map_sum, sum_monoIdx_split hd i₀]
  have hc0 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀) (constIdx n d i₀) *
        ∏ j, (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ ((constIdx n d i₀).val j : ℕ)) =
      c0X I₀ i₀ := by
    rw [prod_constIdx, map_mul, map_pow]
    have hx1 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) = 1 := by simp [xCoordVar]
    rw [hx1, one_pow, mul_one]
    have hne : constIdx n d i₀ ≠ I₀ := fun h => by
      have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
      rw [constIdx_val_self] at this; omega
    unfold coeffVar
    rw [dif_neg hne, rename_X, varRename_constIdx]
  have hlin : ∀ k : Fin n,
      MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀)
          (linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val (succAboveEquiv i₀ k).property) *
          ∏ j, (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^
            ((linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val
              (succAboveEquiv i₀ k).property).val j : ℕ)) =
      bX I₀ i₀ k * xX I₀ i₀ k := by
    intro k
    rw [prod_linIdx, map_mul, map_mul, map_pow]
    have hx1 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) = 1 := by simp [xCoordVar]
    rw [hx1, one_pow, one_mul]
    have hne : linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val
        (succAboveEquiv i₀ k).property ≠ I₀ := fun h => by
      have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
      rw [linIdx_val_i0] at this; omega
    unfold coeffVar xCoordVar
    rw [dif_neg hne, dif_neg (succAboveEquiv i₀ k).property, rename_X, rename_X,
      varRename_linIdx, varRename_x]
  have hlow : ∀ I : LowIdx n d i₀,
      MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀) I.val *
          ∏ j, (xCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ (I.val.val j : ℕ)) =
      lowCoeff I₀ i₀ I * affMono I₀ i₀ I.val (xX I₀ i₀) := by
    intro I
    rw [map_mul, rename_coeffVar_low, rename_prod_xCoord]
  rw [hc0]
  simp_rw [hlin, hlow]
  rfl

lemma rename_chartPolyY :
    MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀) (chartPolyY n d I₀ i₀ i₀) =
      c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * zX I₀ i₀ k) + Hpoly I₀ i₀ (zX I₀ i₀) := by
  unfold chartPolyY
  rw [map_sum, sum_monoIdx_split hd i₀]
  have hc0 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
      (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀) (constIdx n d i₀) *
        ∏ j, (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ ((constIdx n d i₀).val j : ℕ)) =
      c0X I₀ i₀ := by
    rw [prod_constIdx, map_mul, map_pow]
    have hy1 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) = 1 := by simp [yCoordVar]
    rw [hy1, one_pow, mul_one]
    have hne : constIdx n d i₀ ≠ I₀ := fun h => by
      have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
      rw [constIdx_val_self] at this; omega
    unfold coeffVar
    rw [dif_neg hne, rename_X, varRename_constIdx]
  have hlin : ∀ k : Fin n,
      MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀)
          (linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val (succAboveEquiv i₀ k).property) *
          ∏ j, (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^
            ((linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val
              (succAboveEquiv i₀ k).property).val j : ℕ)) =
      bX I₀ i₀ k * zX I₀ i₀ k := by
    intro k
    rw [prod_linIdx, map_mul, map_mul, map_pow]
    have hy1 : MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) i₀) = 1 := by simp [yCoordVar]
    rw [hy1, one_pow, one_mul]
    have hne : linIdx n d (by omega) i₀ (succAboveEquiv i₀ k).val
        (succAboveEquiv i₀ k).property ≠ I₀ := fun h => by
      have := congrArg (fun I : MonoIdx n d => (I.val i₀ : ℕ)) h
      rw [linIdx_val_i0] at this; omega
    unfold coeffVar yCoordVar
    rw [dif_neg hne, dif_neg (succAboveEquiv i₀ k).property, rename_X, rename_X,
      varRename_linIdx, varRename_y]
  have hlow : ∀ I : LowIdx n d i₀,
      MvPolynomial.rename (varRename n d hd I₀ i₀ hI₀)
        (coeffVar (I₀ := I₀) (iX := i₀) (iY := i₀) I.val *
          ∏ j, (yCoordVar (I₀ := I₀) (iX := i₀) (iY := i₀) j) ^ (I.val.val j : ℕ)) =
      lowCoeff I₀ i₀ I * affMono I₀ i₀ I.val (zX I₀ i₀) := by
    intro I
    rw [map_mul, rename_coeffVar_low, rename_prod_yCoord]
  rw [hc0]
  simp_rw [hlin, hlow]
  rfl

/-! ### The 3 explicit triangular polynomial shears `S₁`, `S₂`, `S₃` -/

private def p1 : CV n d I₀ i₀ → Prop
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | _ => False

private instance : DecidablePred (p1 I₀ i₀) := fun v => by
  rcases v with ⟨⟩ | (_ | (_ | (_ | _))) <;> unfold p1 <;> infer_instance

private noncomputable def f1 : CV n d I₀ i₀ → MvPolynomial (CV n d I₀ i₀) ℂ
  | Sum.inr (Sum.inr (Sum.inl k)) => xX I₀ i₀ k
  | _ => 0

private lemma hf1 : ∀ i, p1 I₀ i₀ i → IndepOf (p1 I₀ i₀) (f1 I₀ i₀ i) := by
  intro i hi
  rcases i with ⟨⟩ | (_ | (k | (_ | _)))
  · exact False.elim hi
  · exact False.elim hi
  · exact indepOf_X (p1 I₀ i₀) (by simp [p1])
  · exact False.elim hi
  · exact False.elim hi

private noncomputable def shear1 :
    MvPolynomial (CV n d I₀ i₀) ℂ ≃ₐ[ℂ] MvPolynomial (CV n d I₀ i₀) ℂ :=
  shearAlgEquiv (p1 I₀ i₀) (f1 I₀ i₀) (hf1 I₀ i₀)

private def p2 : CV n d I₀ i₀ → Prop
  | Sum.inr (Sum.inl _) => True
  | _ => False

private instance : DecidablePred (p2 I₀ i₀) := fun v => by
  rcases v with ⟨⟩ | (_ | (_ | (_ | _))) <;> unfold p2 <;> infer_instance

private lemma indepOf_Qpoly (p : CV n d I₀ i₀ → Prop)
    (hx : ∀ k, ¬ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (hz : ∀ k, ¬ p (Sum.inr (Sum.inr (Sum.inl k))))
    (hr : ∀ r, ¬ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))
    (k : Fin n) : IndepOf p (Qpoly I₀ i₀ k) := by
  refine indepOf_sum p _ _ fun I _ => indepOf_mul p ?_ ?_
  · unfold lowCoeff
    split_ifs
    · exact indepOf_one p
    · exact indepOf_X p (hr _)
  · unfold monoDiffQuot
    refine indepOf_mul p (indepOf_prod p _ _ fun j _ => ?_) (indepOf_sum p _ _ fun i _ => ?_)
    · split_ifs
      · exact indepOf_pow p (indepOf_add p (indepOf_X p (hx j)) (indepOf_X p (hz j))) _
      · exact indepOf_pow p (indepOf_X p (hx j)) _
      · exact indepOf_one p
    · exact indepOf_mul p
        (indepOf_pow p (indepOf_add p (indepOf_X p (hx k)) (indepOf_X p (hz k))) _)
        (indepOf_pow p (indepOf_X p (hx k)) _)

private lemma indepOf_Hpoly_x (p : CV n d I₀ i₀ → Prop)
    (hx : ∀ k, ¬ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (hr : ∀ r, ¬ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))) :
    IndepOf p (Hpoly I₀ i₀ (xX I₀ i₀)) := by
  refine indepOf_sum p _ _ fun I _ => indepOf_mul p ?_ ?_
  · unfold lowCoeff
    split_ifs
    · exact indepOf_one p
    · exact indepOf_X p (hr _)
  · exact indepOf_prod p _ _ fun j _ => indepOf_pow p (indepOf_X p (hx j)) _

private noncomputable def f2 : CV n d I₀ i₀ → MvPolynomial (CV n d I₀ i₀) ℂ
  | Sum.inr (Sum.inl k) => -Qpoly I₀ i₀ k
  | _ => 0

private lemma hf2 : ∀ i, p2 I₀ i₀ i → IndepOf (p2 I₀ i₀) (f2 I₀ i₀ i) := by
  intro i hi
  rcases i with ⟨⟩ | (k | (_ | (_ | _)))
  · exact False.elim hi
  · exact indepOf_neg (p2 I₀ i₀)
      (indepOf_Qpoly I₀ i₀ (p2 I₀ i₀) (fun _ => by simp [p2])
        (fun _ => by simp [p2]) (fun _ => by simp [p2]) k)
  · exact False.elim hi
  · exact False.elim hi
  · exact False.elim hi

private noncomputable def shear2 :
    MvPolynomial (CV n d I₀ i₀) ℂ ≃ₐ[ℂ] MvPolynomial (CV n d I₀ i₀) ℂ :=
  shearAlgEquiv (p2 I₀ i₀) (f2 I₀ i₀) (hf2 I₀ i₀)

private def p3 : CV n d I₀ i₀ → Prop
  | Sum.inl () => True
  | _ => False

private instance : DecidablePred (p3 I₀ i₀) := fun v => by
  rcases v with ⟨⟩ | (_ | (_ | (_ | _))) <;> unfold p3 <;> infer_instance

private noncomputable def f3 : CV n d I₀ i₀ → MvPolynomial (CV n d I₀ i₀) ℂ
  | Sum.inl () => -((∑ k : Fin n, (bX I₀ i₀ k - Qpoly I₀ i₀ k) * xX I₀ i₀ k) +
      Hpoly I₀ i₀ (xX I₀ i₀))
  | _ => 0

private lemma hf3 : ∀ i, p3 I₀ i₀ i → IndepOf (p3 I₀ i₀) (f3 I₀ i₀ i) := by
  intro i hi
  rcases i with ⟨⟩ | (_ | (_ | (_ | _)))
  · refine indepOf_neg (p3 I₀ i₀) (indepOf_add (p3 I₀ i₀) ?_ ?_)
    · refine indepOf_sum (p3 I₀ i₀) _ _ fun k _ => indepOf_mul (p3 I₀ i₀) ?_ ?_
      · exact indepOf_sub (p3 I₀ i₀) (indepOf_X (p3 I₀ i₀) (by simp [p3]))
          (indepOf_Qpoly I₀ i₀ (p3 I₀ i₀) (fun _ => by simp [p3])
            (fun _ => by simp [p3]) (fun _ => by simp [p3]) k)
      · exact indepOf_X (p3 I₀ i₀) (by simp [p3])
    · exact indepOf_Hpoly_x I₀ i₀ (p3 I₀ i₀) (fun _ => by simp [p3]) (fun _ => by simp [p3])
  · exact False.elim hi
  · exact False.elim hi
  · exact False.elim hi
  · exact False.elim hi

private noncomputable def shear3 :
    MvPolynomial (CV n d I₀ i₀) ℂ ≃ₐ[ℂ] MvPolynomial (CV n d I₀ i₀) ℂ :=
  shearAlgEquiv (p3 I₀ i₀) (f3 I₀ i₀) (hf3 I₀ i₀)

noncomputable def chartShears :
    MvPolynomial (CV n d I₀ i₀) ℂ ≃ₐ[ℂ] MvPolynomial (CV n d I₀ i₀) ℂ :=
  (shear1 I₀ i₀).trans ((shear2 I₀ i₀).trans (shear3 I₀ i₀))

noncomputable def chartPhi :
    MvPolynomial (ChartVar n d I₀ i₀ i₀) ℂ ≃ₐ[ℂ] MvPolynomial (CV n d I₀ i₀) ℂ :=
  (MvPolynomial.renameEquiv ℂ (varRename n d hd I₀ i₀ hI₀)).trans (chartShears I₀ i₀)

private lemma shear1_fix {P : MvPolynomial (CV n d I₀ i₀) ℂ} (hP : IndepOf (p1 I₀ i₀) P) :
    shear1 I₀ i₀ P = P :=
  aeval_eq_self_of_vars (p1 I₀ i₀) _ (fun v hv => by simp [hv]) P hP

private lemma shear2_fix {P : MvPolynomial (CV n d I₀ i₀) ℂ} (hP : IndepOf (p2 I₀ i₀) P) :
    shear2 I₀ i₀ P = P :=
  aeval_eq_self_of_vars (p2 I₀ i₀) _ (fun v hv => by simp [hv]) P hP

private lemma shear3_fix {P : MvPolynomial (CV n d I₀ i₀) ℂ} (hP : IndepOf (p3 I₀ i₀) P) :
    shear3 I₀ i₀ P = P :=
  aeval_eq_self_of_vars (p3 I₀ i₀) _ (fun v hv => by simp [hv]) P hP

lemma chartPhi_chartPolyX :
    chartPhi hd I₀ i₀ hI₀ (chartPolyX n d I₀ i₀ i₀) = cQuadF1 n (ChartU n d I₀ i₀) := by
  unfold chartPhi chartShears
  simp only [AlgEquiv.trans_apply, renameEquiv_apply, rename_chartPolyX]
  have hF0_p1 : IndepOf (p1 I₀ i₀)
      (c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * xX I₀ i₀ k) + Hpoly I₀ i₀ (xX I₀ i₀)) :=
    indepOf_add _ (indepOf_add _ (indepOf_X _ (by simp [p1]))
      (indepOf_sum _ _ _ fun k _ =>
        indepOf_mul _ (indepOf_X _ (by simp [p1])) (indepOf_X _ (by simp [p1]))))
      (indepOf_Hpoly_x I₀ i₀ _ (fun _ => by simp [p1]) (fun _ => by simp [p1]))
  rw [shear1_fix I₀ i₀ hF0_p1]
  have hS2 : shear2 I₀ i₀
      (c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * xX I₀ i₀ k) + Hpoly I₀ i₀ (xX I₀ i₀)) =
      c0X I₀ i₀ + (∑ k : Fin n, (bX I₀ i₀ k - Qpoly I₀ i₀ k) * xX I₀ i₀ k) +
        Hpoly I₀ i₀ (xX I₀ i₀) := by
    rw [map_add, map_add, map_sum,
      shear2_fix I₀ i₀ (indepOf_X _ (by simp [p2])),
      shear2_fix I₀ i₀ (indepOf_Hpoly_x I₀ i₀ _ (fun _ => by simp [p2]) (fun _ => by simp [p2]))]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, shear2_fix I₀ i₀ (show IndepOf (p2 I₀ i₀) (xX I₀ i₀ k) from
      indepOf_X _ (by simp [p2]))]
    rw [shear2, shearAlgEquiv_X]
    simp only [p2, ↓reduceIte, f2]
    ring
  rw [hS2, add_assoc, map_add]
  have hrest_p3 : IndepOf (p3 I₀ i₀)
      ((∑ k : Fin n, (bX I₀ i₀ k - Qpoly I₀ i₀ k) * xX I₀ i₀ k) + Hpoly I₀ i₀ (xX I₀ i₀)) := by
    refine indepOf_add _ (indepOf_sum _ _ _ fun k _ => indepOf_mul _ ?_ ?_) ?_
    · exact indepOf_sub _ (indepOf_X _ (by simp [p3]))
        (indepOf_Qpoly I₀ i₀ _ (fun _ => by simp [p3]) (fun _ => by simp [p3])
          (fun _ => by simp [p3]) k)
    · exact indepOf_X _ (by simp [p3])
    · exact indepOf_Hpoly_x I₀ i₀ _ (fun _ => by simp [p3]) (fun _ => by simp [p3])
  rw [shear3_fix I₀ i₀ hrest_p3]
  have hc0 : shear3 I₀ i₀ (c0X I₀ i₀) =
      c0X I₀ i₀ - ((∑ k : Fin n, (bX I₀ i₀ k - Qpoly I₀ i₀ k) * xX I₀ i₀ k) +
        Hpoly I₀ i₀ (xX I₀ i₀)) := by
    rw [shear3, shearAlgEquiv_X]
    simp only [p3, ↓reduceIte, f3]
    ring
  rw [hc0]
  unfold cQuadF1
  ring

lemma chartPhi_chartPolyY :
    chartPhi hd I₀ i₀ hI₀ (chartPolyY n d I₀ i₀ i₀) =
      cQuadF1 n (ChartU n d I₀ i₀) + cQuadF2 n (ChartU n d I₀ i₀) := by
  have hdiff : chartPolyY n d I₀ i₀ i₀ =
      chartPolyX n d I₀ i₀ i₀ + (chartPolyY n d I₀ i₀ i₀ - chartPolyX n d I₀ i₀ i₀) := by ring
  rw [hdiff, map_add, chartPhi_chartPolyX]
  congr 1
  unfold chartPhi chartShears
  simp only [AlgEquiv.trans_apply, renameEquiv_apply]
  rw [map_sub (MvPolynomial.rename (R := ℂ) (varRename n d hd I₀ i₀ hI₀)),
    rename_chartPolyX, rename_chartPolyY]
  have hsub0 :
      (c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * zX I₀ i₀ k) + Hpoly I₀ i₀ (zX I₀ i₀)) -
        (c0X I₀ i₀ + (∑ k : Fin n, bX I₀ i₀ k * xX I₀ i₀ k) + Hpoly I₀ i₀ (xX I₀ i₀)) =
      (∑ k : Fin n, bX I₀ i₀ k * (zX I₀ i₀ k - xX I₀ i₀ k)) +
        (Hpoly I₀ i₀ (zX I₀ i₀) - Hpoly I₀ i₀ (xX I₀ i₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsub0]
  have hS1_H :
      shear1 I₀ i₀ (Hpoly I₀ i₀ (zX I₀ i₀) - Hpoly I₀ i₀ (xX I₀ i₀)) =
        ∑ k : Fin n, Qpoly I₀ i₀ k * zX I₀ i₀ k := by
    rw [map_sub, shear1_fix I₀ i₀ (indepOf_Hpoly_x I₀ i₀ _ (fun _ => by simp [p1])
      (fun _ => by simp [p1]))]
    unfold Hpoly
    rw [map_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ I : LowIdx n d i₀,
        shear1 I₀ i₀ (lowCoeff I₀ i₀ I * affMono I₀ i₀ I.val (zX I₀ i₀)) -
            lowCoeff I₀ i₀ I * affMono I₀ i₀ I.val (xX I₀ i₀) =
          ∑ k : Fin n, (lowCoeff I₀ i₀ I *
            monoDiffQuot (fun j : Fin n => (I.val.val (i₀.succAbove j) : ℕ))
              (xX I₀ i₀) (zX I₀ i₀) k) * zX I₀ i₀ k := by
      intro I
      have hlc : shear1 I₀ i₀ (lowCoeff I₀ i₀ I) = lowCoeff I₀ i₀ I :=
        shear1_fix I₀ i₀ (by
          unfold lowCoeff; split_ifs; exact indepOf_one _; exact indepOf_X _ (by simp [p1]))
      have hmono : shear1 I₀ i₀ (affMono I₀ i₀ I.val (zX I₀ i₀)) =
          affMono I₀ i₀ I.val (fun j => xX I₀ i₀ j + zX I₀ i₀ j) := by
        unfold affMono
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        congr 1
        rw [shear1, shearAlgEquiv_X]
        simp only [p1, ↓reduceIte, f1]
        ring
      rw [map_mul, hlc, hmono, ← mul_sub]
      have hmq := sum_mul_monoDiffQuot
        (fun j : Fin n => (I.val.val (i₀.succAbove j) : ℕ)) (xX I₀ i₀) (zX I₀ i₀)
      change lowCoeff I₀ i₀ I *
        ((∏ j : Fin n, (xX I₀ i₀ j + zX I₀ i₀ j) ^ (I.val.val (i₀.succAbove j) : ℕ)) -
          ∏ j : Fin n, (xX I₀ i₀ j) ^ (I.val.val (i₀.succAbove j) : ℕ)) = _
      rw [← hmq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Qpoly
    rw [Finset.sum_mul]
  have hS1 :
      shear1 I₀ i₀
        ((∑ k : Fin n, bX I₀ i₀ k * (zX I₀ i₀ k - xX I₀ i₀ k)) +
          (Hpoly I₀ i₀ (zX I₀ i₀) - Hpoly I₀ i₀ (xX I₀ i₀))) =
        ∑ k : Fin n, (bX I₀ i₀ k + Qpoly I₀ i₀ k) * zX I₀ i₀ k := by
    rw [map_add, hS1_H, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_sub,
      shear1_fix I₀ i₀ (show IndepOf (p1 I₀ i₀) (bX I₀ i₀ k) from indepOf_X _ (by simp [p1])),
      shear1_fix I₀ i₀ (show IndepOf (p1 I₀ i₀) (xX I₀ i₀ k) from indepOf_X _ (by simp [p1]))]
    have hz : shear1 I₀ i₀ (zX I₀ i₀ k) = zX I₀ i₀ k + xX I₀ i₀ k := by
      rw [shear1, shearAlgEquiv_X]; simp only [p1, ↓reduceIte, f1]
    rw [hz]; ring
  rw [hS1]
  have hS2 :
      shear2 I₀ i₀ (∑ k : Fin n, (bX I₀ i₀ k + Qpoly I₀ i₀ k) * zX I₀ i₀ k) =
        cQuadF2 n (ChartU n d I₀ i₀) := by
    rw [map_sum]
    unfold cQuadF2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_add,
      shear2_fix I₀ i₀ (indepOf_Qpoly I₀ i₀ _ (fun _ => by simp [p2])
        (fun _ => by simp [p2]) (fun _ => by simp [p2]) k),
      shear2_fix I₀ i₀ (show IndepOf (p2 I₀ i₀) (zX I₀ i₀ k) from indepOf_X _ (by simp [p2]))]
    rw [shear2, shearAlgEquiv_X]
    simp only [p2, ↓reduceIte, f2]
    ring
  rw [hS2]
  exact shear3_fix I₀ i₀ (indepOf_sum _ _ _ fun k _ =>
    indepOf_mul _ (indepOf_X _ (by simp [p3])) (indepOf_X _ (by simp [p3])))

lemma det_jac_chartShears :
    Matrix.det (fun i j : CV n d I₀ i₀ => pderiv j (chartShears I₀ i₀ (X i))) = 1 := by
  have h1 : Matrix.det (fun i j : CV n d I₀ i₀ => pderiv j (shear1 I₀ i₀ (X i))) = 1 := by
    simp_rw [shear1, shearAlgEquiv_X]
    refine det_jac_shear (p1 I₀ i₀) (f1 I₀ i₀) fun i j hi hj =>
      pderiv_eq_zero_of_indepOf (p1 I₀ i₀) (hf1 I₀ i₀ i hi) hj
  have h2 : Matrix.det (fun i j : CV n d I₀ i₀ => pderiv j (shear2 I₀ i₀ (X i))) = 1 := by
    simp_rw [shear2, shearAlgEquiv_X]
    refine det_jac_shear (p2 I₀ i₀) (f2 I₀ i₀) fun i j hi hj =>
      pderiv_eq_zero_of_indepOf (p2 I₀ i₀) (hf2 I₀ i₀ i hi) hj
  have h3 : Matrix.det (fun i j : CV n d I₀ i₀ => pderiv j (shear3 I₀ i₀ (X i))) = 1 := by
    simp_rw [shear3, shearAlgEquiv_X]
    refine det_jac_shear (p3 I₀ i₀) (f3 I₀ i₀) fun i j hi hj =>
      pderiv_eq_zero_of_indepOf (p3 I₀ i₀) (hf3 I₀ i₀ i hi) hj
  have h23 : Matrix.det (fun i j : CV n d I₀ i₀ =>
      pderiv j (((shear2 I₀ i₀).trans (shear3 I₀ i₀)) (X i))) = 1 :=
    det_jac_comp (shear2 I₀ i₀).toAlgHom (shear3 I₀ i₀).toAlgHom h2 h3
  exact det_jac_comp (shear1 I₀ i₀).toAlgHom ((shear2 I₀ i₀).trans (shear3 I₀ i₀)).toAlgHom h1 h23

lemma det_jac_chartPhi :
    Matrix.det (fun i j : ChartVar n d I₀ i₀ i₀ =>
      pderiv (varRename n d hd I₀ i₀ hI₀ j) (chartPhi hd I₀ i₀ hI₀ (X i))) = 1 := by
  let M : Matrix (CV n d I₀ i₀) (CV n d I₀ i₀) (MvPolynomial (CV n d I₀ i₀) ℂ) :=
    fun u w => pderiv w (chartShears I₀ i₀ (X u))
  have heq :
      (fun i j : ChartVar n d I₀ i₀ i₀ =>
        pderiv (varRename n d hd I₀ i₀ hI₀ j) (chartPhi hd I₀ i₀ hI₀ (X i))) =
      Matrix.reindex (varRename n d hd I₀ i₀ hI₀).symm (varRename n d hd I₀ i₀ hI₀).symm M := by
    apply Matrix.ext; intro i j
    change pderiv (varRename n d hd I₀ i₀ hI₀ j) (chartPhi hd I₀ i₀ hI₀ (X i)) =
      M (varRename n d hd I₀ i₀ hI₀ i) (varRename n d hd I₀ i₀ hI₀ j)
    simp [M, chartPhi]
  rw [heq, Matrix.det_reindex_self]
  exact det_jac_chartShears I₀ i₀

end ChartPhi


lemma quadGen_ne_zero {n : ℕ} (hn : 2 ≤ n) (U : Type*) (r : Fin (2 * n)) :
    quadGen n U r ≠ 0 := by
  unfold quadGen
  split_ifs with h
  · exact qB_ne_zero hn U ⟨r.val, h⟩
  · exact qZ_ne_zero hn U ⟨r.val - n, by omega⟩

lemma map_swapBZRing_QJacIdeal (n : ℕ) (U : Type*) :
    Ideal.map (swapBZRing n U).toRingHom (QJacIdeal n U) = QJacIdeal n U := by
  have hle : Ideal.map (swapBZRing n U).toRingHom (QJacIdeal n U) ≤ QJacIdeal n U := by
    rw [QJacIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    change swapBZRing n U (quadGen n U r) ∈ QJacIdeal n U
    unfold quadGen
    split_ifs with hr
    · rw [swapBZRing_qB]; exact qZ_mem_QJacIdeal n U _
    · rw [swapBZRing_qZ]; exact qB_mem_QJacIdeal n U _
  apply le_antisymm hle
  intro x hx
  have hinv : swapBZRing n U (swapBZRing n U x) = x :=
    AlgHom.congr_fun (swapBZHom_comp_self n U) x
  have hx' : swapBZRing n U x ∈ QJacIdeal n U :=
    hle (Ideal.mem_map_of_mem (swapBZRing n U).toRingHom hx)
  rw [← hinv]
  exact Ideal.mem_map_of_mem (swapBZRing n U).toRingHom hx'

/-- Projection `c₀ ↦ 0, v ↦ X v` and inclusion `v ↦ X (Sum.inr v)` between `CQuadVar` and `QVar`. -/
noncomputable def cQuadProj (n : ℕ) (U : Type*) :
    MvPolynomial (CQuadVar n U) ℂ →ₐ[ℂ] MvPolynomial (QVar n U) ℂ :=
  aeval fun | Sum.inl () => (0 : MvPolynomial (QVar n U) ℂ) | Sum.inr v => X v

noncomputable def cQuadLift (n : ℕ) (U : Type*) :
    MvPolynomial (QVar n U) ℂ →ₐ[ℂ] MvPolynomial (CQuadVar n U) ℂ :=
  aeval fun v => (X (Sum.inr v) : MvPolynomial (CQuadVar n U) ℂ)

lemma cQuadProj_cQuadF1 (n : ℕ) (U : Type*) :
    cQuadProj n U (cQuadF1 n U) = 0 := by simp [cQuadProj, cQuadF1]

lemma cQuadProj_cQuadF2 (n : ℕ) (U : Type*) :
    cQuadProj n U (cQuadF2 n U) = quadPoly n U := by
  unfold cQuadF2 quadPoly
  simp [cQuadProj]

lemma cQuadLift_quadPoly (n : ℕ) (U : Type*) :
    cQuadLift n U (quadPoly n U) = cQuadF2 n U := by
  unfold cQuadF2 quadPoly
  simp [cQuadLift]

lemma cQuadProj_cQuadLift (n : ℕ) (U : Type*) (P : MvPolynomial (QVar n U) ℂ) :
    cQuadProj n U (cQuadLift n U P) = P := by
  have h : (cQuadProj n U).comp (cQuadLift n U) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro v; simp [cQuadProj, cQuadLift]
  exact AlgHom.congr_fun h P

lemma sub_cQuadLift_cQuadProj_mem (n : ℕ) (U : Type*) (P : MvPolynomial (CQuadVar n U) ℂ) :
    P - cQuadLift n U (cQuadProj n U P) ∈ Ideal.span {cQuadF1 n U} := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [cQuadProj, cQuadLift]
  | add p q hp hq =>
    have heq : p + q - cQuadLift n U (cQuadProj n U (p + q)) =
        (p - cQuadLift n U (cQuadProj n U p)) + (q - cQuadLift n U (cQuadProj n U q)) := by
      simp only [map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rcases v with ⟨⟩ | w
    · have h0 : cQuadProj n U (p * X (Sum.inl ())) = 0 := by
        rw [map_mul]; simp [cQuadProj]
      rw [h0, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
    · have heq : p * X (Sum.inr w) - cQuadLift n U (cQuadProj n U (p * X (Sum.inr w))) =
          (p - cQuadLift n U (cQuadProj n U p)) * X (Sum.inr w) := by
        simp only [map_mul, cQuadProj, cQuadLift, aeval_X]; ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ hp

/-- Variable swap on `CQuadVar` fixing `c₀` and swapping `b_k ↔ z_k`. -/
def cSwapBZ (n : ℕ) (U : Type*) : CQuadVar n U ≃ CQuadVar n U :=
  Equiv.sumCongr (Equiv.refl Unit) (swapBZVar n U)

noncomputable def cSwapPhi (n : ℕ) (U : Type*) :
    MvPolynomial (CQuadVar n U) ℂ ≃ₐ[ℂ] MvPolynomial (CQuadVar n U) ℂ :=
  MvPolynomial.renameEquiv ℂ (cSwapBZ n U)

lemma cSwapPhi_cQuadF1 (n : ℕ) (U : Type*) :
    cSwapPhi n U (cQuadF1 n U) = cQuadF1 n U := by
  simp [cSwapPhi, cSwapBZ, cQuadF1]

lemma cSwapPhi_cQuadF2 (n : ℕ) (U : Type*) :
    cSwapPhi n U (cQuadF2 n U) = cQuadF2 n U := by
  unfold cQuadF2
  simp only [cSwapPhi, renameEquiv_apply, map_sum, map_mul, rename_X, cSwapBZ,
    Equiv.sumCongr_apply, Sum.map_inr, swapBZVar, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma cQuadProj_cSwapPhi (n : ℕ) (U : Type*) (P : MvPolynomial (CQuadVar n U) ℂ) :
    cQuadProj n U (cSwapPhi n U P) = MvPolynomial.rename (swapBZVar n U) (cQuadProj n U P) := by
  have h : (cQuadProj n U).comp (cSwapPhi n U).toAlgHom =
      (MvPolynomial.rename (swapBZVar n U)).comp (cQuadProj n U) := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with ⟨⟩ | w <;> simp [cQuadProj, cSwapPhi, cSwapBZ]
  exact AlgHom.congr_fun h P

lemma jacMinor_add_left {σ R : Type*} [CommRing R] [DecidableEq σ]
    (F₁ F₂ : MvPolynomial σ R) (w₁ w₂ : σ) :
    jacMinor F₁ (F₁ + F₂) w₁ w₂ = jacMinor F₁ F₂ w₁ w₂ := by
  unfold jacMinor
  simp only [map_add]
  ring

lemma qMk_cQuadProj_jacMinor_mem {n : ℕ} {U : Type*} [DecidableEq U]
    (w₁ w₂ : CQuadVar n U) :
    qMk (cQuadProj n U (jacMinor (cQuadF1 n U) (cQuadF2 n U) w₁ w₂)) ∈ QJacIdeal n U := by
  unfold jacMinor
  rw [pderiv_cQuadF1, pderiv_cQuadF1, pderiv_cQuadF2, pderiv_cQuadF2]
  rcases w₁ with ⟨⟩ | (k₁ | (k₁ | u₁)) <;> rcases w₂ with ⟨⟩ | (k₂ | (k₂ | u₂))
  · simp [QJacIdeal]
  · simp only [↓reduceIte, one_mul, Sum.inr_ne_inl, zero_mul, sub_zero, cQuadProj, aeval_X]
    exact qZ_mem_QJacIdeal n U k₂
  · simp only [↓reduceIte, one_mul, Sum.inr_ne_inl, zero_mul, sub_zero, cQuadProj, aeval_X]
    exact qB_mem_QJacIdeal n U k₂
  · simp [QJacIdeal]
  · simp only [Sum.inr_ne_inl, ↓reduceIte, zero_mul, one_mul, zero_sub, map_neg, cQuadProj, aeval_X]
    exact neg_mem (qZ_mem_QJacIdeal n U k₁)
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp only [Sum.inr_ne_inl, ↓reduceIte, zero_mul, one_mul, zero_sub, map_neg, cQuadProj, aeval_X]
    exact neg_mem (qB_mem_QJacIdeal n U k₁)
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]
  · simp [QJacIdeal]

lemma quadGen_eq_qMk_jacMinor {n : ℕ} {U : Type*} [DecidableEq U] (r : Fin (2 * n)) :
    ∃ w₁ w₂ : CQuadVar n U,
      qMk (cQuadProj n U (jacMinor (cQuadF1 n U) (cQuadF2 n U) w₁ w₂)) = quadGen n U r := by
  unfold quadGen
  split_ifs with hr
  · refine ⟨Sum.inl (), Sum.inr (Sum.inr (Sum.inl ⟨r.val, hr⟩)), ?_⟩
    unfold jacMinor
    rw [pderiv_cQuadF1, pderiv_cQuadF1, pderiv_cQuadF2, pderiv_cQuadF2]
    simp [cQuadProj, qB]
  · refine ⟨Sum.inl (), Sum.inr (Sum.inl ⟨r.val - n, by omega⟩), ?_⟩
    unfold jacMinor
    rw [pderiv_cQuadF1, pderiv_cQuadF1, pderiv_cQuadF2, pderiv_cQuadF2]
    simp [cQuadProj, qZ]

/-- Transport of `blowupAlgebra J g` along any `ℂ`-algebra isomorphism `e : A ≃ₐ[ℂ] B`. -/
noncomputable def blowupAlgebraEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (J : Ideal A) (g : A) (J' : Ideal B) (g' : B)
    (hJ : Ideal.map e.toRingHom J = J') (hg : e g = g') :
    blowupAlgebra J g ≃ₐ[ℂ] blowupAlgebra J' g' := by
  have hu_fwd : IsUnit ((algebraMap B (Localization.Away g')).comp e.toRingHom g) := by
    change IsUnit (algebraMap B (Localization.Away g') (e g))
    rw [hg]
    exact IsLocalization.Away.algebraMap_isUnit g'
  let eLocFwd : Localization.Away g →+* Localization.Away g' :=
    IsLocalization.Away.lift g
      (g := (algebraMap B (Localization.Away g')).comp e.toRingHom) hu_fwd
  have hu_bwd : IsUnit ((algebraMap A (Localization.Away g)).comp e.symm.toRingHom g') := by
    change IsUnit (algebraMap A (Localization.Away g) (e.symm g'))
    rw [← hg, e.symm_apply_apply]
    exact IsLocalization.Away.algebraMap_isUnit g
  let eLocBwd : Localization.Away g' →+* Localization.Away g :=
    IsLocalization.Away.lift g'
      (g := (algebraMap A (Localization.Away g)).comp e.symm.toRingHom) hu_bwd
  have hbf : eLocBwd.comp eLocFwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    change eLocBwd (eLocFwd (algebraMap A (Localization.Away g) a)) = _
    rw [IsLocalization.Away.lift_eq]
    change eLocBwd (algebraMap B (Localization.Away g') (e a)) = _
    rw [IsLocalization.Away.lift_eq]
    change algebraMap A (Localization.Away g) (e.symm (e a)) = _
    rw [e.symm_apply_apply]; rfl
  have hfb : eLocFwd.comp eLocBwd = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g')
    ext b
    change eLocFwd (eLocBwd (algebraMap B (Localization.Away g') b)) = _
    rw [IsLocalization.Away.lift_eq]
    change eLocFwd (algebraMap A (Localization.Away g) (e.symm b)) = _
    rw [IsLocalization.Away.lift_eq]
    change algebraMap B (Localization.Away g') (e (e.symm b)) = _
    rw [e.apply_symm_apply]; rfl
  have hinv_fwd : eLocFwd (IsLocalization.Away.invSelf g) = IsLocalization.Away.invSelf g' := by
    have hmul : algebraMap B (Localization.Away g') g' *
        eLocFwd (IsLocalization.Away.invSelf g) = 1 := by
      have h1 := congrArg eLocFwd (IsLocalization.Away.mul_invSelf g)
      rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
      change algebraMap B (Localization.Away g') (e g) * _ = 1 at h1
      rwa [hg] at h1
    apply (IsLocalization.Away.algebraMap_isUnit g').mul_left_cancel
    rw [hmul, IsLocalization.Away.mul_invSelf]
  have hinv_bwd : eLocBwd (IsLocalization.Away.invSelf g') = IsLocalization.Away.invSelf g := by
    have h1 := congrArg eLocBwd hinv_fwd
    have h2 : eLocBwd (eLocFwd (IsLocalization.Away.invSelf g)) = IsLocalization.Away.invSelf g :=
      RingHom.congr_fun hbf _
    exact h1.symm.trans h2
  have hmem_fwd : ∀ x ∈ blowupAlgebra J g, eLocFwd x ∈ blowupAlgebra J' g' := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨h, hh, rfl⟩
      rw [map_mul, IsLocalization.Away.lift_eq, hinv_fwd]
      refine Algebra.subset_adjoin ⟨e h, ?_, rfl⟩
      rw [← hJ]
      exact Ideal.mem_map_of_mem e.toRingHom hh
    · intro a
      rw [IsLocalization.Away.lift_eq]
      exact (blowupAlgebra J' g').algebraMap_mem (e a)
    · intro _ _ _ _ ha hb; rw [map_add]; exact Subalgebra.add_mem _ ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  have hJ_back : ∀ h' ∈ J', e.symm h' ∈ J := by
    intro h' hh'
    rw [← hJ] at hh'
    have hle : Ideal.map e.toRingHom J ≤ Ideal.comap e.symm.toRingHom J := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change e.symm (e a) ∈ J
      rwa [e.symm_apply_apply]
    exact hle hh'
  have hmem_bwd : ∀ y ∈ blowupAlgebra J' g', eLocBwd y ∈ blowupAlgebra J g := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨h', hh', rfl⟩
      rw [map_mul, IsLocalization.Away.lift_eq, hinv_bwd]
      exact Algebra.subset_adjoin ⟨e.symm h', hJ_back h' hh', rfl⟩
    · intro b
      rw [IsLocalization.Away.lift_eq]
      exact (blowupAlgebra J g).algebraMap_mem (e.symm b)
    · intro _ _ _ _ ha hb; rw [map_add]; exact Subalgebra.add_mem _ ha hb
    · intro _ _ _ _ ha hb; rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  exact
    { toFun := fun x => ⟨eLocFwd x.val, hmem_fwd x.val x.property⟩
      invFun := fun y => ⟨eLocBwd y.val, hmem_bwd y.val y.property⟩
      left_inv := fun x => Subtype.ext (RingHom.congr_fun hbf x.val)
      right_inv := fun y => Subtype.ext (RingHom.congr_fun hfb y.val)
      map_mul' := fun x y => Subtype.ext (map_mul eLocFwd x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add eLocFwd x.val y.val)
      commutes' := fun c => by
        apply Subtype.ext
        change eLocFwd (algebraMap ℂ (Localization.Away g) c) =
          algebraMap ℂ (Localization.Away g') c
        rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away g) c,
          IsScalarTower.algebraMap_apply ℂ B (Localization.Away g') c,
          IsLocalization.Away.lift_eq]
        change algebraMap B (Localization.Away g') (e (algebraMap ℂ A c)) = _
        rw [e.commutes] }

lemma blowupAlgebraEquiv_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (J : Ideal A) (g : A) (J' : Ideal B) (g' : B)
    (hJ : Ideal.map e.toRingHom J = J') (hg : e g = g') (a : A) :
    blowupAlgebraEquiv e J g J' g' hJ hg (algebraMap A (blowupAlgebra J g) a) =
      algebraMap B (blowupAlgebra J' g') (e a) := by
  apply Subtype.ext
  simp [blowupAlgebraEquiv, IsLocalization.Away.lift_eq]

/-- Transport of the Poincaré-residue discrepancy formula along a coordinate renaming `W₁ ≃ W₂`. -/
lemma pderiv_rename_equiv {W₁ W₂ R : Type*} [Fintype W₁] [DecidableEq W₁] [DecidableEq W₂]
    [CommRing R] (eW : W₁ ≃ W₂) (P : MvPolynomial W₁ R) (m₂ : W₂) :
    pderiv m₂ (MvPolynomial.rename eW P) = MvPolynomial.rename eW (pderiv (eW.symm m₂) P) := by
  have hren : ∀ Q : MvPolynomial W₁ R,
      MvPolynomial.rename eW Q = aeval (fun w : W₁ => (X (eW w) : MvPolynomial W₂ R)) Q :=
    fun Q => AlgHom.congr_fun (MvPolynomial.algHom_ext fun w => by simp) Q
  rw [hren P, pderiv_aeval_eq, Finset.sum_eq_single (eW.symm m₂)]
  · simp [hren]
  · intro w _ hw
    have hne : eW w ≠ m₂ := fun h => hw (by rw [← h, eW.symm_apply_apply])
    simp [pderiv_X, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma discrepancy_rename_coord {V W₁ W₂ : Type*}
    [Fintype V] [DecidableEq V] [Fintype W₁] [DecidableEq W₁] [DecidableEq W₂]
    (eW : W₁ ≃ W₂) (F G : MvPolynomial V ℂ) (μ : V → MvPolynomial W₁ ℂ)
    (t₀ : MvPolynomial W₁ ℂ) (aE : ℕ)
    (hdisc : ∀ e₁ : V ≃ Fin 2 ⊕ W₁,
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ∀ v₁ v₂ : V → MvPolynomial W₁ ℂ,
          augDet e₁ v₁ v₂ (fun v m => pderiv m (μ v)) =
            (s : MvPolynomial W₁ ℂ) * t₀ ^ aE * minorOfVecs F G μ v₁ v₂)
    (e₂ : V ≃ Fin 2 ⊕ W₂) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ w₁ w₂ : V → MvPolynomial W₂ ℂ,
        augDet e₂ w₁ w₂ (fun v m => pderiv m (MvPolynomial.rename eW (μ v))) =
          (s : MvPolynomial W₂ ℂ) * (MvPolynomial.rename eW t₀) ^ aE *
            minorOfVecs F G (fun v => MvPolynomial.rename eW (μ v)) w₁ w₂ := by
  let e₁ : V ≃ Fin 2 ⊕ W₁ := e₂.trans (Equiv.sumCongr (Equiv.refl (Fin 2)) eW.symm)
  obtain ⟨s, hs, h₁⟩ := hdisc e₁
  refine ⟨s, hs, fun w₁ w₂ => ?_⟩
  let v₁ : V → MvPolynomial W₁ ℂ := fun v => MvPolynomial.rename eW.symm (w₁ v)
  let v₂ : V → MvPolynomial W₁ ℂ := fun v => MvPolynomial.rename eW.symm (w₂ v)
  have hren_inv : ∀ P : MvPolynomial W₂ ℂ,
      MvPolynomial.rename eW (MvPolynomial.rename eW.symm P) = P := fun P => by
    have : (MvPolynomial.rename (R := ℂ) eW).comp (MvPolynomial.rename eW.symm) =
        AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun m => by simp
    exact AlgHom.congr_fun this P
  have haeval_ren : ∀ P : MvPolynomial V ℂ,
      aeval (fun v => MvPolynomial.rename eW (μ v)) P =
        MvPolynomial.rename eW (aeval μ P) := fun P => by
    have : aeval (fun v => MvPolynomial.rename (R := ℂ) eW (μ v)) =
        (MvPolynomial.rename eW).comp (aeval μ) := MvPolynomial.algHom_ext fun v => by simp
    exact AlgHom.congr_fun this P
  have hmap := congrArg (MvPolynomial.rename eW) (h₁ v₁ v₂)
  have hLHS :
      MvPolynomial.rename eW (augDet e₁ v₁ v₂ (fun v m => pderiv m (μ v))) =
        augDet e₂ w₁ w₂ (fun v m => pderiv m (MvPolynomial.rename eW (μ v))) := by
    unfold augDet
    let M₁ : Matrix V V (MvPolynomial W₁ ℂ) := fun i j =>
      match e₁ j with
      | Sum.inl 0 => v₁ i
      | Sum.inl 1 => v₂ i
      | Sum.inr w => pderiv w (μ i)
    change (MvPolynomial.rename (R := ℂ) eW).toRingHom M₁.det = _
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext; intro i j
    change MvPolynomial.rename eW (M₁ i j) = _
    dsimp only [M₁]
    cases h : e₂ j with
    | inl a =>
      have he1 : e₁ j = Sum.inl a := by simp [e₁, h]
      rw [he1]
      fin_cases a
      · exact hren_inv (w₁ i)
      · exact hren_inv (w₂ i)
    | inr m =>
      have he1 : e₁ j = Sum.inr (eW.symm m) := by simp [e₁, h]
      rw [he1]; dsimp only; rw [pderiv_rename_equiv]
  have hRHS :
      MvPolynomial.rename eW ((s : MvPolynomial W₁ ℂ) * t₀ ^ aE * minorOfVecs F G μ v₁ v₂) =
        (s : MvPolynomial W₂ ℂ) * (MvPolynomial.rename eW t₀) ^ aE *
          minorOfVecs F G (fun v => MvPolynomial.rename eW (μ v)) w₁ w₂ := by
    simp only [map_mul, map_pow, map_intCast]
    congr 1
    unfold minorOfVecs
    simp only [map_sub, map_mul, map_sum, haeval_ren, v₁, v₂, hren_inv]
  rw [← hLHS, hmap, hRHS]



/-! ### Abstract-`U` wrappers avoiding nested `Fintype`/`DecidableEq` diamonds -/

lemma jacIdeal_map_cQuad_aux {n : ℕ} {V₁ U : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype U] [DecidableEq U]
    (Φ : MvPolynomial V₁ ℂ ≃ₐ[ℂ] MvPolynomial (CQuadVar n U) ℂ)
    (F G : MvPolynomial V₁ ℂ) (hF : Φ F = cQuadF1 n U) (hG : Φ G = cQuadF1 n U + cQuadF2 n U) :
    (∀ v₁ v₂ : V₁, qMk (cQuadProj n U (Φ (jacMinor F G v₁ v₂))) ∈ QJacIdeal n U) ∧
    (∀ r : Fin (2 * n), ∃ P : MvPolynomial V₁ ℂ,
      Ideal.Quotient.mk (Ideal.span {F, G}) P ∈
        Ideal.span
          { x : MvPolynomial V₁ ℂ ⧸ Ideal.span {F, G} |
            ∃ v₁ v₂ : V₁, x = Ideal.Quotient.mk (Ideal.span {F, G}) (jacMinor F G v₁ v₂) } ∧
      qMk (cQuadProj n U (Φ P)) = quadGen n U r) := by
  constructor
  · intro v₁ v₂
    rw [jacMinor_comp_algEquiv Φ, hF, hG]
    simp only [jacMinor_add_left, map_sum, map_mul]
    refine Ideal.sum_mem _ fun w₁ _ => Ideal.sum_mem _ fun w₂ _ => ?_
    exact Ideal.mul_mem_left _ _ (qMk_cQuadProj_jacMinor_mem w₁ w₂)
  · intro r
    obtain ⟨w₁, w₂, hr⟩ := quadGen_eq_qMk_jacMinor (n := n) (U := U) r
    let P := Φ.symm (jacMinor (cQuadF1 n U) (cQuadF1 n U + cQuadF2 n U) w₁ w₂)
    have hF1 : Φ.symm (cQuadF1 n U) = F := by
      apply Φ.injective; rw [AlgEquiv.apply_symm_apply, hF]
    have hF12 : Φ.symm (cQuadF1 n U + cQuadF2 n U) = G := by
      apply Φ.injective; rw [AlgEquiv.apply_symm_apply, hG]
    refine ⟨P, ?_, ?_⟩
    · dsimp only [P]
      rw [jacMinor_comp_algEquiv Φ.symm, hF1, hF12]
      simp only [map_sum, map_mul]
      refine Ideal.sum_mem _ fun v₁ _ => Ideal.sum_mem _ fun v₂ _ => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v₁, v₂, rfl⟩)
    · dsimp only [P]
      rw [AlgEquiv.apply_symm_apply, jacMinor_add_left, hr]

lemma discrepancy_transport_cQuad {n : ℕ} (hn : 2 ≤ n)
    {V₁ U : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype U] [DecidableEq U]
    (k : Fin n)
    (Φ : MvPolynomial V₁ ℂ ≃ₐ[ℂ] MvPolynomial (CQuadVar n U) ℂ)
    (π₀ : V₁ ≃ CQuadVar n U)
    (hdetΦ : Matrix.det (fun i j : V₁ => pderiv (π₀ j) (Φ (X i))) =
      ((1 : ℤ) : MvPolynomial (CQuadVar n U) ℂ))
    (F G : MvPolynomial V₁ ℂ) (hF : Φ F = cQuadF1 n U) (hG : Φ G = cQuadF1 n U + cQuadF2 n U)
    (e₁ : V₁ ≃ Fin 2 ⊕ BCoord n U k) :
    let μ₀ : V₁ → MvPolynomial (BCoord n U k) ℂ := fun v => aeval (cMuBVar n U k) (Φ (X v))
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v₁ v₂ : V₁ → MvPolynomial (BCoord n U k) ℂ,
        augDet e₁ v₁ v₂ (fun v m => pderiv m (μ₀ v)) =
          (s : MvPolynomial (BCoord n U k) ℂ) * (X none) ^ (2 * n - 3) *
            minorOfVecs F G μ₀ v₁ v₂ :=
  discrepancy_transport Φ π₀ 1 (Or.inl rfl) hdetΦ F G (cQuadF1 n U) (cQuadF2 n U) hF hG
    (cMuBVar n U k) e₁ (X none) (2 * n - 3) (discrepancy_cQuad_B hn U k)

lemma discrepancy_transport_cQuad_rename {n : ℕ} (hn : 2 ≤ n)
    {V₁ U W : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype U] [DecidableEq U] [DecidableEq W]
    (k : Fin n) (eW : BCoord n U k ≃ W)
    (Φ : MvPolynomial V₁ ℂ ≃ₐ[ℂ] MvPolynomial (CQuadVar n U) ℂ)
    (π₀ : V₁ ≃ CQuadVar n U)
    (hdetΦ : Matrix.det (fun i j : V₁ => pderiv (π₀ j) (Φ (X i))) =
      ((1 : ℤ) : MvPolynomial (CQuadVar n U) ℂ))
    (F G : MvPolynomial V₁ ℂ) (hF : Φ F = cQuadF1 n U) (hG : Φ G = cQuadF1 n U + cQuadF2 n U)
    (e₂ : V₁ ≃ Fin 2 ⊕ W) :
    let μ₂ : V₁ → MvPolynomial W ℂ :=
      fun v => MvPolynomial.rename eW (aeval (cMuBVar n U k) (Φ (X v)))
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ w₁ w₂ : V₁ → MvPolynomial W ℂ,
        augDet e₂ w₁ w₂ (fun v m => pderiv m (μ₂ v)) =
          (s : MvPolynomial W ℂ) * (X (eW none)) ^ (2 * n - 3) *
            minorOfVecs F G μ₂ w₁ w₂ := by
  have hres := discrepancy_rename_coord eW F G
    (fun v => aeval (cMuBVar n U k) (Φ (X v))) (X none) (2 * n - 3)
    (discrepancy_transport_cQuad hn k Φ π₀ hdetΦ F G hF hG) e₂
  rwa [rename_X] at hres

/-! ### Final glue: quotient isomorphism, Jacobian ideal, blowup resolution, and `main` -/

section ChartResolution

variable {n d : ℕ} (hd : 2 ≤ d) (I₀ : MonoIdx n d) (i₀ : Fin (n + 1))
  (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2)

private noncomputable def chartToQRing :
    ChartRing n d I₀ i₀ i₀ →ₐ[ℂ] QRing n (ChartU n d I₀ i₀) :=
  Ideal.Quotient.liftₐ (chartIdeal n d I₀ i₀ i₀)
    (qMk.comp ((cQuadProj n (ChartU n d I₀ i₀)).comp (chartPhi hd I₀ i₀ hI₀).toAlgHom))
    fun f hf => by
      change f ∈ RingHom.ker
        (qMk.comp ((cQuadProj n (ChartU n d I₀ i₀)).comp
          (chartPhi hd I₀ i₀ hI₀).toAlgHom)).toRingHom
      refine (Ideal.span_le.mpr ?_) hf
      intro x hx
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · change qMk (cQuadProj n (ChartU n d I₀ i₀)
          (chartPhi hd I₀ i₀ hI₀ (chartPolyX n d I₀ i₀ i₀))) = 0
        rw [chartPhi_chartPolyX, cQuadProj_cQuadF1, map_zero]
      · change qMk (cQuadProj n (ChartU n d I₀ i₀)
          (chartPhi hd I₀ i₀ hI₀ (chartPolyY n d I₀ i₀ i₀))) = 0
        rw [chartPhi_chartPolyY, map_add, cQuadProj_cQuadF1, cQuadProj_cQuadF2, zero_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private noncomputable def qRingToChart :
    QRing n (ChartU n d I₀ i₀) →ₐ[ℂ] ChartRing n d I₀ i₀ i₀ :=
  Ideal.Quotient.liftₐ (QIdeal n (ChartU n d I₀ i₀))
    ((Ideal.Quotient.mkₐ ℂ (chartIdeal n d I₀ i₀ i₀)).comp
      ((chartPhi hd I₀ i₀ hI₀).symm.toAlgHom.comp (cQuadLift n (ChartU n d I₀ i₀))))
    fun f hf => by
      rw [QIdeal, Ideal.mem_span_singleton] at hf
      obtain ⟨c, rfl⟩ := hf
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, cQuadLift_quadPoly]
      have hF2 : (chartPhi hd I₀ i₀ hI₀).symm (cQuadF2 n (ChartU n d I₀ i₀)) =
          chartPolyY n d I₀ i₀ i₀ - chartPolyX n d I₀ i₀ i₀ := by
        apply (chartPhi hd I₀ i₀ hI₀).injective
        rw [AlgEquiv.apply_symm_apply, map_sub, chartPhi_chartPolyX, chartPhi_chartPolyY]
        ring
      rw [hF2]
      have hmem : chartPolyY n d I₀ i₀ i₀ - chartPolyX n d I₀ i₀ i₀ ∈ chartIdeal n d I₀ i₀ i₀ :=
        Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h0 : Ideal.Quotient.mkₐ ℂ (chartIdeal n d I₀ i₀ i₀)
          (chartPolyY n d I₀ i₀ i₀ - chartPolyX n d I₀ i₀ i₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [h0, zero_mul]

noncomputable def chartRingEquivQRing :
    ChartRing n d I₀ i₀ i₀ ≃ₐ[ℂ] QRing n (ChartU n d I₀ i₀) :=
  AlgEquiv.ofAlgHom (chartToQRing hd I₀ i₀ hI₀) (qRingToChart hd I₀ i₀ hI₀)
    (by
      apply AlgHom.coe_ringHom_injective
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro P
      change qMk (cQuadProj n (ChartU n d I₀ i₀)
        (chartPhi hd I₀ i₀ hI₀ ((chartPhi hd I₀ i₀ hI₀).symm
          (cQuadLift n (ChartU n d I₀ i₀) P)))) = qMk P
      rw [AlgEquiv.apply_symm_apply, cQuadProj_cQuadLift])
    (by
      apply AlgHom.coe_ringHom_injective
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro P
      change Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀)
          ((chartPhi hd I₀ i₀ hI₀).symm
            (cQuadLift n (ChartU n d I₀ i₀)
              (cQuadProj n (ChartU n d I₀ i₀) (chartPhi hd I₀ i₀ hI₀ P)))) =
        Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) P
      rw [Ideal.Quotient.eq]
      have hsub := sub_cQuadLift_cQuadProj_mem n (ChartU n d I₀ i₀) (chartPhi hd I₀ i₀ hI₀ P)
      rw [Ideal.mem_span_singleton] at hsub
      obtain ⟨Q, hQ⟩ := hsub
      have hback : P - (chartPhi hd I₀ i₀ hI₀).symm
          (cQuadLift n (ChartU n d I₀ i₀)
            (cQuadProj n (ChartU n d I₀ i₀) (chartPhi hd I₀ i₀ hI₀ P))) =
          (chartPhi hd I₀ i₀ hI₀).symm Q * chartPolyX n d I₀ i₀ i₀ := by
        apply (chartPhi hd I₀ i₀ hI₀).injective
        rw [map_sub, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          chartPhi_chartPolyX, hQ]
        ring
      have hmem : P - (chartPhi hd I₀ i₀ hI₀).symm
          (cQuadLift n (ChartU n d I₀ i₀)
            (cQuadProj n (ChartU n d I₀ i₀) (chartPhi hd I₀ i₀ hI₀ P))) ∈
          chartIdeal n d I₀ i₀ i₀ := by
        rw [hback]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      simpa [neg_sub] using neg_mem hmem)

lemma chartRingEquivQRing_mk (P : MvPolynomial (ChartVar n d I₀ i₀ i₀) ℂ) :
    chartRingEquivQRing hd I₀ i₀ hI₀ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) P) =
      qMk (cQuadProj n (ChartU n d I₀ i₀) (chartPhi hd I₀ i₀ hI₀ P)) := rfl

lemma map_chartRingEquivQRing_jacIdeal :
    Ideal.map (chartRingEquivQRing hd I₀ i₀ hI₀).toRingHom (jacIdeal n d I₀ i₀ i₀) =
      QJacIdeal n (ChartU n d I₀ i₀) := by
  have haux := jacIdeal_map_cQuad_aux (chartPhi hd I₀ i₀ hI₀)
    (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀)
    (chartPhi_chartPolyX hd I₀ i₀ hI₀) (chartPhi_chartPolyY hd I₀ i₀ hI₀)
  apply le_antisymm
  · rw [jacIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v₁, v₂, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    change chartRingEquivQRing hd I₀ i₀ hI₀
      (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀)
        (jacMinor (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀) v₁ v₂)) ∈
      QJacIdeal n (ChartU n d I₀ i₀)
    rw [chartRingEquivQRing_mk]
    exact haux.1 v₁ v₂
  · rw [QJacIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe]
    obtain ⟨P, hPmem, hPimg⟩ := haux.2 r
    have himg : (chartRingEquivQRing hd I₀ i₀ hI₀).toRingHom
        (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) P) = quadGen n (ChartU n d I₀ i₀) r := by
      change chartRingEquivQRing hd I₀ i₀ hI₀ (Ideal.Quotient.mk _ P) = _
      rw [chartRingEquivQRing_mk, hPimg]
    rw [← himg]
    exact Ideal.mem_map_of_mem _ hPmem

lemma muBHom_qMk_cQuadProj (U : Type*) (k : Fin n) (P : MvPolynomial (CQuadVar n U) ℂ) :
    muBHom n U k (qMk (cQuadProj n U P)) = aeval (cMuBVar n U k) P := by
  have h : (muBHom n U k).comp (qMk.comp (cQuadProj n U)) = aeval (cMuBVar n U k) := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with ⟨⟩ | w
    · simp [cQuadProj, cMuBVar]
    · simp [cQuadProj, cMuBVar, muBHom_qMk]
  exact AlgHom.congr_fun h P

end ChartResolution

private lemma blowup_chart_B {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2)
    (bCoordEquiv : (k : Fin n) → BCoord n (ChartU n d I₀ i₀) k ≃ BlowupCoord n d I₀ i₀ i₀)
    (hbCoord_none : ∀ k : Fin n, bCoordEquiv k none = none)
    (k : Fin n) (gr : ChartRing n d I₀ i₀ i₀)
    (hg : chartRingEquivQRing hd I₀ i₀ hI₀ gr = qB k) :
    ∃ (ψ : blowupAlgebra (jacIdeal n d I₀ i₀ i₀) gr ≃ₐ[ℂ]
        MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ) (aE : ℕ),
      0 < aE ∧
      let φ : ChartRing n d I₀ i₀ i₀ →ₐ[ℂ] MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ :=
        ψ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ _ (blowupAlgebra (jacIdeal n d I₀ i₀ i₀) gr))
      Ideal.map φ (jacIdeal n d I₀ i₀ i₀) = Ideal.span {X none} ∧
      let μ : ChartVar n d I₀ i₀ i₀ → MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ :=
        fun v => φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v))
      ∀ e : ChartVar n d I₀ i₀ i₀ ≃ Fin 2 ⊕ BlowupCoord n d I₀ i₀ i₀,
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ v₁ v₂ : ChartVar n d I₀ i₀ i₀ → MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ,
            augDet e v₁ v₂ (fun v m => pderiv m (μ v)) =
              (s : MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ) * (X none) ^ aE *
                minorOfVecs (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀) μ v₁ v₂ := by
  let U := ChartU n d I₀ i₀
  let A := ChartRing n d I₀ i₀ i₀
  let J := jacIdeal n d I₀ i₀ i₀
  let W := BlowupCoord n d I₀ i₀ i₀
  let eR : A ≃ₐ[ℂ] QRing n U := chartRingEquivQRing hd I₀ i₀ hI₀
  have hJ : Ideal.map eR.toRingHom J = QJacIdeal n U :=
    map_chartRingEquivQRing_jacIdeal hd I₀ i₀ hI₀
  let ψ₀ := blowupAlgebraEquiv eR J gr (QJacIdeal n U) (qB k) hJ hg
  let ψ : blowupAlgebra J gr ≃ₐ[ℂ] MvPolynomial W ℂ :=
    (ψ₀.trans (blowupEquivB n U k)).trans (MvPolynomial.renameEquiv ℂ (bCoordEquiv k))
  let φ : A →ₐ[ℂ] MvPolynomial W ℂ :=
    ψ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ A (blowupAlgebra J gr))
  have hφ_eq : ∀ a : A, φ a = MvPolynomial.rename (bCoordEquiv k) (muBHom n U k (eR a)) := by
    intro a
    change MvPolynomial.rename (bCoordEquiv k)
      (blowupEquivB n U k (ψ₀ (algebraMap A (blowupAlgebra J gr) a))) = _
    rw [blowupAlgebraEquiv_algebraMap, blowupEquivB_comp_algebraMap]
  refine ⟨ψ, 2 * n - 3, by omega, ?_, ?_⟩
  · have hφ_hom : φ.toRingHom =
        (MvPolynomial.rename (R := ℂ) (bCoordEquiv k)).toRingHom.comp
          ((muBHom n U k).toRingHom.comp eR.toRingHom) :=
      RingHom.ext fun a => hφ_eq a
    change Ideal.map φ.toRingHom J = Ideal.span {X none}
    rw [hφ_hom, ← Ideal.map_map, ← Ideal.map_map, hJ, map_muBHom_QJacIdeal,
      Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPolynomial.rename (bCoordEquiv k) (X none)} = Ideal.span {X none}
    rw [rename_X, hbCoord_none]
  · dsimp only
    intro e
    have hμ_pt : ∀ v : ChartVar n d I₀ i₀ i₀,
        φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v)) =
          MvPolynomial.rename (bCoordEquiv k)
            (aeval (cMuBVar n U k) (chartPhi hd I₀ i₀ hI₀ (X v))) := by
      intro v
      rw [hφ_eq]
      dsimp only [eR]
      rw [chartRingEquivQRing_mk, muBHom_qMk_cQuadProj]
    change ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v₁ v₂, augDet e v₁ v₂
          (fun v m => pderiv m (φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v)))) =
        (s : MvPolynomial W ℂ) * (X none) ^ (2 * n - 3) *
          minorOfVecs (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀)
            (fun v => φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v))) v₁ v₂
    simp_rw [hμ_pt]
    have hdetΦ : Matrix.det (fun i j : ChartVar n d I₀ i₀ i₀ =>
        pderiv (varRename n d hd I₀ i₀ hI₀ j) (chartPhi hd I₀ i₀ hI₀ (X i))) =
        ((1 : ℤ) : MvPolynomial (CQuadVar n U) ℂ) := by
      rw [det_jac_chartPhi hd I₀ i₀ hI₀]
      simp
    have hres := discrepancy_transport_cQuad_rename hn k (bCoordEquiv k)
      (chartPhi hd I₀ i₀ hI₀) (varRename n d hd I₀ i₀ hI₀) hdetΦ
      (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀)
      (chartPhi_chartPolyX hd I₀ i₀ hI₀) (chartPhi_chartPolyY hd I₀ i₀ hI₀) e
    rw [hbCoord_none] at hres
    exact hres

private lemma blowup_chart_Z {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2)
    (bCoordEquiv : (k : Fin n) → BCoord n (ChartU n d I₀ i₀) k ≃ BlowupCoord n d I₀ i₀ i₀)
    (hbCoord_none : ∀ k : Fin n, bCoordEquiv k none = none)
    (k : Fin n) (gr : ChartRing n d I₀ i₀ i₀)
    (hg : chartRingEquivQRing hd I₀ i₀ hI₀ gr = qZ k) :
    ∃ (ψ : blowupAlgebra (jacIdeal n d I₀ i₀ i₀) gr ≃ₐ[ℂ]
        MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ) (aE : ℕ),
      0 < aE ∧
      let φ : ChartRing n d I₀ i₀ i₀ →ₐ[ℂ] MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ :=
        ψ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ _ (blowupAlgebra (jacIdeal n d I₀ i₀ i₀) gr))
      Ideal.map φ (jacIdeal n d I₀ i₀ i₀) = Ideal.span {X none} ∧
      let μ : ChartVar n d I₀ i₀ i₀ → MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ :=
        fun v => φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v))
      ∀ e : ChartVar n d I₀ i₀ i₀ ≃ Fin 2 ⊕ BlowupCoord n d I₀ i₀ i₀,
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ v₁ v₂ : ChartVar n d I₀ i₀ i₀ → MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ,
            augDet e v₁ v₂ (fun v m => pderiv m (μ v)) =
              (s : MvPolynomial (BlowupCoord n d I₀ i₀ i₀) ℂ) * (X none) ^ aE *
                minorOfVecs (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀) μ v₁ v₂ := by
  let U := ChartU n d I₀ i₀
  let A := ChartRing n d I₀ i₀ i₀
  let J := jacIdeal n d I₀ i₀ i₀
  let W := BlowupCoord n d I₀ i₀ i₀
  let eR : A ≃ₐ[ℂ] QRing n U := chartRingEquivQRing hd I₀ i₀ hI₀
  have hJ : Ideal.map eR.toRingHom J = QJacIdeal n U :=
    map_chartRingEquivQRing_jacIdeal hd I₀ i₀ hI₀
  let eRZ : A ≃ₐ[ℂ] QRing n U := eR.trans (swapBZRing n U)
  have hJZ : Ideal.map eRZ.toRingHom J = QJacIdeal n U := by
    have hcomp : eRZ.toRingHom = (swapBZRing n U).toRingHom.comp eR.toRingHom := rfl
    rw [hcomp, ← Ideal.map_map, hJ, map_swapBZRing_QJacIdeal]
  have hgZ : eRZ gr = qB k := by
    change swapBZRing n U (eR gr) = qB k
    rw [hg, swapBZRing_qZ]
  let ψ₀ := blowupAlgebraEquiv eRZ J gr (QJacIdeal n U) (qB k) hJZ hgZ
  let ψ : blowupAlgebra J gr ≃ₐ[ℂ] MvPolynomial W ℂ :=
    (ψ₀.trans (blowupEquivB n U k)).trans (MvPolynomial.renameEquiv ℂ (bCoordEquiv k))
  let φ : A →ₐ[ℂ] MvPolynomial W ℂ :=
    ψ.toAlgHom.comp (IsScalarTower.toAlgHom ℂ A (blowupAlgebra J gr))
  have hφ_eq : ∀ a : A, φ a = MvPolynomial.rename (bCoordEquiv k) (muBHom n U k (eRZ a)) := by
    intro a
    change MvPolynomial.rename (bCoordEquiv k)
      (blowupEquivB n U k (ψ₀ (algebraMap A (blowupAlgebra J gr) a))) = _
    rw [blowupAlgebraEquiv_algebraMap, blowupEquivB_comp_algebraMap]
  refine ⟨ψ, 2 * n - 3, by omega, ?_, ?_⟩
  · have hφ_hom : φ.toRingHom =
        (MvPolynomial.rename (R := ℂ) (bCoordEquiv k)).toRingHom.comp
          ((muBHom n U k).toRingHom.comp eRZ.toRingHom) :=
      RingHom.ext fun a => hφ_eq a
    change Ideal.map φ.toRingHom J = Ideal.span {X none}
    rw [hφ_hom, ← Ideal.map_map, ← Ideal.map_map, hJZ, map_muBHom_QJacIdeal,
      Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPolynomial.rename (bCoordEquiv k) (X none)} = Ideal.span {X none}
    rw [rename_X, hbCoord_none]
  · dsimp only
    intro e
    let Φz := (chartPhi hd I₀ i₀ hI₀).trans (cSwapPhi n U)
    let πz := (varRename n d hd I₀ i₀ hI₀).trans (cSwapBZ n U)
    have hΦzX : Φz (chartPolyX n d I₀ i₀ i₀) = cQuadF1 n U := by
      dsimp only [Φz]
      rw [AlgEquiv.trans_apply, chartPhi_chartPolyX, cSwapPhi_cQuadF1]
    have hΦzY : Φz (chartPolyY n d I₀ i₀ i₀) = cQuadF1 n U + cQuadF2 n U := by
      dsimp only [Φz]
      rw [AlgEquiv.trans_apply, chartPhi_chartPolyY, map_add, cSwapPhi_cQuadF1, cSwapPhi_cQuadF2]
    have hdetΦz : Matrix.det (fun i j : ChartVar n d I₀ i₀ i₀ => pderiv (πz j) (Φz (X i))) =
        ((1 : ℤ) : MvPolynomial (CQuadVar n U) ℂ) := by
      let M₀ : Matrix (ChartVar n d I₀ i₀ i₀) (ChartVar n d I₀ i₀ i₀)
          (MvPolynomial (CQuadVar n U) ℂ) :=
        fun i j => pderiv (varRename n d hd I₀ i₀ hI₀ j) (chartPhi hd I₀ i₀ hI₀ (X i))
      have hM : (fun i j : ChartVar n d I₀ i₀ i₀ => pderiv (πz j) (Φz (X i))) =
          (cSwapPhi n U).toRingHom.mapMatrix M₀ := by
        apply Matrix.ext; intro i j
        change pderiv (cSwapBZ n U (varRename n d hd I₀ i₀ hI₀ j))
            (MvPolynomial.rename (cSwapBZ n U) (chartPhi hd I₀ i₀ hI₀ (X i))) =
          MvPolynomial.rename (cSwapBZ n U) (M₀ i j)
        rw [pderiv_rename_equiv, Equiv.symm_apply_apply]
      rw [hM, ← RingHom.map_det, show M₀.det = 1 from det_jac_chartPhi hd I₀ i₀ hI₀, map_one]
      simp
    have hμ_pt : ∀ v : ChartVar n d I₀ i₀ i₀,
        φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v)) =
          MvPolynomial.rename (bCoordEquiv k) (aeval (cMuBVar n U k) (Φz (X v))) := by
      intro v
      rw [hφ_eq]
      dsimp only [eRZ, eR, Φz]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, chartRingEquivQRing_mk]
      change MvPolynomial.rename (bCoordEquiv k)
          (muBHom n U k (swapBZHom n U (qMk (cQuadProj n U (chartPhi hd I₀ i₀ hI₀ (X v)))))) = _
      rw [swapBZHom_qMk, ← cQuadProj_cSwapPhi, muBHom_qMk_cQuadProj]
    change ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v₁ v₂, augDet e v₁ v₂
          (fun v m => pderiv m (φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v)))) =
        (s : MvPolynomial W ℂ) * (X none) ^ (2 * n - 3) *
          minorOfVecs (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀)
            (fun v => φ (Ideal.Quotient.mk (chartIdeal n d I₀ i₀ i₀) (X v))) v₁ v₂
    simp_rw [hμ_pt]
    have hres := discrepancy_transport_cQuad_rename hn k (bCoordEquiv k) Φz πz hdetΦz
      (chartPolyX n d I₀ i₀ i₀) (chartPolyY n d I₀ i₀ i₀) hΦzX hΦzY e
    rw [hbCoord_none] at hres
    exact hres

lemma hasTerminalBlowupResolution_of_le {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (I₀ : MonoIdx n d) (i₀ : Fin (n + 1)) (hI₀ : (I₀.val i₀ : ℕ) ≤ d - 2) :
    HasTerminalBlowupResolution n d I₀ i₀ i₀ := by
  let U := ChartU n d I₀ i₀
  let A := ChartRing n d I₀ i₀ i₀
  let J := jacIdeal n d I₀ i₀ i₀
  let W := BlowupCoord n d I₀ i₀ i₀
  let eR : A ≃ₐ[ℂ] QRing n U := chartRingEquivQRing hd I₀ i₀ hI₀
  have hJ : Ideal.map eR.toRingHom J = QJacIdeal n U :=
    map_chartRingEquivQRing_jacIdeal hd I₀ i₀ hI₀
  have : IsDomain (QRing n U) := isDomain_qRing hn U
  have : IsIntegrallyClosed (QRing n U) := isIntegrallyClosed_qRing hn U
  have hDom : IsDomain A := Function.Injective.isDomain eR.toRingHom eR.injective
  have hIC : IsIntegrallyClosed A := isIntegrallyClosed_of_ringEquiv eR.toRingEquiv
  let bCoordEquiv : (k : Fin n) → BCoord n U k ≃ W := fun k =>
    Equiv.optionCongr (Fintype.equivOfCardEq (by
      have eCV : ChartVar n d I₀ i₀ i₀ ≃ Fin 2 ⊕ BCoord n U k :=
        (varRename n d hd I₀ i₀ hI₀).trans (canonEquivB n U k)
      have hc := Fintype.card_congr eCV
      rw [Fintype.card_sum (α := Fin 2), Fintype.card_fin, Fintype.card_option] at hc
      rw [Fintype.card_fin]
      omega))
  have hbCoord_none : ∀ k : Fin n, bCoordEquiv k none = none := fun _ => rfl
  have hNonempty : Nonempty (ChartVar n d I₀ i₀ i₀ ≃ Fin 2 ⊕ W) := by
    let k₀ : Fin n := ⟨0, by omega⟩
    exact ⟨((varRename n d hd I₀ i₀ hI₀).trans (canonEquivB n U k₀)).trans
      (Equiv.sumCongr (Equiv.refl (Fin 2)) (bCoordEquiv k₀))⟩
  let g : Fin (2 * n) → A := fun r => eR.symm (quadGen n U r)
  have hg_ne : ∀ r : Fin (2 * n), g r ≠ 0 := fun r h0 =>
    quadGen_ne_zero hn U r (by
      have h1 := congrArg eR h0
      dsimp only [g] at h1
      rw [eR.apply_symm_apply, map_zero] at h1
      exact h1)
  have hg_span : Ideal.span (Set.range g) = J := by
    have hmap_symm : Ideal.map eR.symm.toRingHom (QJacIdeal n U) = J := by
      rw [← hJ, Ideal.map_map]
      have hcomp : eR.symm.toRingHom.comp eR.toRingHom = RingHom.id A :=
        RingHom.ext fun a => eR.symm_apply_apply a
      rw [hcomp, Ideal.map_id]
    rw [← hmap_symm, QJacIdeal, Ideal.map_span]
    congr 1
    exact Set.ext fun x => by simp [g]
  refine ⟨hDom, hIC, hNonempty, 2 * n, g, by omega, hg_ne, hg_span, fun r => ?_⟩
  by_cases hr : r.val < n
  · let k : Fin n := ⟨r.val, hr⟩
    have hg : eR (g r) = qB k := by
      dsimp only [g]
      rw [eR.apply_symm_apply]
      simp [quadGen, hr, k]
    exact blowup_chart_B hn hd I₀ i₀ hI₀ bCoordEquiv hbCoord_none k (g r) hg
  · let k : Fin n := ⟨r.val - n, by omega⟩
    have hg : eR (g r) = qZ k := by
      dsimp only [g]
      rw [eR.apply_symm_apply]
      simp [quadGen, hr, k]
    exact blowup_chart_Z hn hd I₀ i₀ hI₀ bCoordEquiv hbCoord_none k (g r) hg

end OMA.S_mo_381995.Proof

theorem OMA.solution : type_of% @OMA.S_mo_381995.main := by
  intro n d hn hd
  have hd2 : 2 ≤ d := by omega
  refine ⟨OMA.S_mo_381995.Proof.sing_nonempty hn hd2, fun a X Y hT => ?_⟩
  by_cases hdiag : ∃ c : ℂ, c ≠ 0 ∧ Y = c • X
  · by_cases hgrad : ∀ k : Fin (n + 1), OMA.S_mo_381995.Proof.gradHomog n d a X k = 0
    · right
      obtain ⟨I₀, i₀, ha, hX, hY, hle⟩ :=
        OMA.S_mo_381995.Proof.exists_chart_at_singular hd2 hT hdiag hgrad
      exact ⟨I₀, i₀, ha, hX, hY,
        OMA.S_mo_381995.Proof.hasTerminalBlowupResolution_of_le hn hd2 I₀ i₀ hle⟩
    · left
      exact OMA.S_mo_381995.Proof.smooth_of_diag_grad_ne_zero hd2 hT hgrad
  · left
    exact OMA.S_mo_381995.Proof.smooth_of_not_diag hd2 hT hdiag
