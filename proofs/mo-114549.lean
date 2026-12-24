import OMAStatements.S_mo_114549

/-!
# Disproof of MathOverflow 114549

We refute both yes/no questions of MathOverflow 114549 over any discrete valuation ring `R`
admitting a surjective ring homomorphism `R →+* ZMod 3`, and instantiate with `R = ℤ_[3]`
(the 3-adic integers) and `G = 𝔾_m = GL_1 = Spec R[T, T⁻¹]`.

1. **Failure of surjectivity (`not_alwaysSurjective`)**:
   Take `X = 𝔸²_R = Spec R[x, y]` with scaling action `(x, y) ↦ (T x, T y)` and `𝔽_3`-rational
   special-fiber point `P = (1, 0)`, `m = ker(f ↦ f(1, 0) mod 3)`. Then `O_X^G = R`, while the
   formal quotient `y / x = y ∑_{i ≥ 0} (1 - x)^i` lies in `O_{X,P}^{G'}` and is non-constant
   modulo `m²` (detected in `DualNumber (ZMod 3)`).

2. **Failure of injectivity (`not_alwaysInjective`)**:
   Take `A = { f ∈ R[s, z] | f(1, 0) = f(-1, 0) }` (generated over `R` by `u = s² - 1`,
   `v = s(s² - 1)`, `z`, `w = s z`), an integral domain so `X = Spec A` is reduced and irreducible
   (hence `P` lies on the unique irreducible component of `X`). Let `𝔾_m` act by
   `(s, z) ↦ (s, T z)`, and take `P = (1, 1)`, `m = ker(f ↦ f(1, 1) mod 3)`. Using the truncated
   square root `P_n(u) ≡ √(1 + u) (mod u^n)` (defined over `R` since `2` is a unit in `R`),
   `ξ_n = v - u P_n(u) ∈ A^G` yields a nonzero element of `(A^G)_{m'}^` (detected modulo `(m')²`
   via `s ↦ -1 + ε` in `DualNumber (ZMod 3)`) that maps to `0` in `Â_m` because
   `z^{n+1} ξ_n ∈ (w - z)^n A ⊆ m^n` and `z` is a unit modulo `m^n`.
-/

namespace MO114549Proof

open scoped TensorProduct
open OMA.S_mo_114549

/-! ### Generic helpers for `AdicCompletion`, ideals, and `DualNumber` -/

private lemma smul_top_eq_self {S : Type*} [CommRing S] (I : Ideal S) :
    (I • (⊤ : Submodule S S)) = I := by
  rw [smul_eq_mul, Ideal.mul_top]

private lemma mk_eq_mk_iff_sub_mem {S : Type*} [CommRing S] (I : Ideal S) (a b : S) :
    (Submodule.Quotient.mk a : S ⧸ (I • (⊤ : Submodule S S))) = Submodule.Quotient.mk b ↔
      a - b ∈ I := by
  rw [Submodule.Quotient.eq, smul_top_eq_self]

private lemma seq_sub_mem_of_step {S : Type*} [CommRing S] (I : Ideal S)
    (seq : ℕ → S) (hcompat : ∀ n, seq (n + 1) - seq n ∈ I ^ n)
    {m n : ℕ} (h : m ≤ n) : seq n - seq m ∈ I ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 : seq (k + 1) - seq k ∈ I ^ m := Ideal.pow_le_pow_right hk (hcompat k)
    have h2 : seq (k + 1) - seq m = (seq (k + 1) - seq k) + (seq k - seq m) := by ring
    rw [h2]
    exact (I ^ m).add_mem h1 ih

private lemma eval_mk_adic {S : Type*} [CommRing S] (I : Ideal S)
    (seq : ℕ → S) (hcompat : ∀ n, seq (n + 1) - seq n ∈ I ^ n) :
    ∃ x : AdicCompletion I S,
      ∀ n, AdicCompletion.eval I S n x = Submodule.Quotient.mk (seq n) := by
  refine ⟨⟨fun n => Submodule.Quotient.mk (seq n), ?_⟩, fun _ => rfl⟩
  intro m n hmn
  change Submodule.Quotient.mk (seq n) = Submodule.Quotient.mk (seq m)
  rw [mk_eq_mk_iff_sub_mem]
  exact seq_sub_mem_of_step I seq hcompat hmn

private lemma unit_of_one_sub_mem_pow {S : Type*} [CommRing S] (I : Ideal S)
    (n : ℕ) (x : S) (hx : 1 - x ∈ I) :
    IsUnit (Ideal.Quotient.mk (I ^ n) x) := by
  let inv : S := ∑ i ∈ Finset.range n, (1 - x) ^ i
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (I ^ n) inv, ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq]
  have hgeom : x * inv - 1 = -((1 - x) ^ n) := by
    have h := mul_geom_sum (1 - x) n
    dsimp [inv]
    linear_combination -h
  rw [hgeom]
  exact (I ^ n).neg_mem (Ideal.pow_mem_pow hx n)

private lemma map_eq_zero_of_mem_pow_dual {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* DualNumber (ZMod 3)) (hI : ∀ x ∈ I, (φ x).fst = 0)
    {a : S} (ha : a ∈ I ^ 2) : φ a = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    rw [map_mul]
    ext
    · simp [TrivSqZeroExt.fst_mul, hI x hx, hI y hy]
    · simp [TrivSqZeroExt.snd_mul, hI x hx, hI y hy]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

private lemma sup_pow_le_pow_sup {S : Type*} [CommRing S] (I J : Ideal S) :
    ∀ n k : ℕ, (I ⊔ J) ^ (n + k) ≤ I ^ n ⊔ J ^ k
  | 0, _ => by simp
  | _, 0 => by simp
  | n + 1, k + 1 => by
    have h1 := sup_pow_le_pow_sup I J n (k + 1)
    have h2 := sup_pow_le_pow_sup I J (n + 1) k
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, pow_succ]
    intro z hz
    refine Submodule.mul_induction_on hz ?_
      (fun _ _ ha hb => (I ^ (n + 1) ⊔ J ^ (k + 1)).add_mem ha hb)
    intro y hy x hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [mul_add]
    refine (I ^ (n + 1) ⊔ J ^ (k + 1)).add_mem ?_ ?_
    · have hy1 : y ∈ I ^ n ⊔ J ^ (k + 1) := by
        rw [show n + 1 + k = n + (k + 1) by omega] at hy; exact h1 hy
      rcases Submodule.mem_sup.mp hy1 with ⟨u, hu, v, hv, rfl⟩
      rw [add_mul]
      refine (I ^ (n + 1) ⊔ J ^ (k + 1)).add_mem ?_ ?_
      · exact Ideal.mem_sup_left (by rw [pow_succ]; exact Ideal.mul_mem_mul hu ha)
      · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hv)
    · rcases Submodule.mem_sup.mp (h2 hy) with ⟨u, hu, v, hv, rfl⟩
      rw [add_mul]
      refine (I ^ (n + 1) ⊔ J ^ (k + 1)).add_mem ?_ ?_
      · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hu)
      · exact Ideal.mem_sup_right (by rw [pow_succ]; exact Ideal.mul_mem_mul hv hb)

private lemma coact_mem_sup {R H A : Type} [CommRing R] [IsLocalRing R]
    [CommRing H] [Algebra R H] [CommRing A] [Algebra R A]
    {G : CommHopfAlg R H} (act : RightCoaction G A) (m : Ideal A)
    {a : A} (ha : a ∈ m) :
    act.coact a ∈
      Ideal.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)).toRingHom
        m ⊔
      Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H)).toRingHom
        (idSpecialIdeal G) := by
  let J :=
    Ideal.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)).toRingHom
      m ⊔
    Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H)).toRingHom
      (idSpecialIdeal G)
  have h1 : a ⊗ₜ[R] (1 : H) ∈ J :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
  have h2 : act.coact a - a ⊗ₜ[R] (1 : H) ∈ J := by
    have hdiff : ∀ z : A ⊗[R] H,
        z - ((Algebra.TensorProduct.rid R R A)
              (Algebra.TensorProduct.map (AlgHom.id R A) G.counit z)) ⊗ₜ[R] (1 : H) ∈ J := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        have : x + y - ((Algebra.TensorProduct.rid R R A)
            (Algebra.TensorProduct.map (AlgHom.id R A) G.counit (x + y))) ⊗ₜ[R] (1 : H) =
          (x - ((Algebra.TensorProduct.rid R R A)
            (Algebra.TensorProduct.map (AlgHom.id R A) G.counit x)) ⊗ₜ[R] (1 : H)) +
          (y - ((Algebra.TensorProduct.rid R R A)
            (Algebra.TensorProduct.map (AlgHom.id R A) G.counit y)) ⊗ₜ[R] (1 : H)) := by
          rw [map_add, map_add, TensorProduct.add_tmul]; ring
        rw [this]; exact J.add_mem hx hy
      | tmul b h =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.rid_tmul]
        have hrew : b ⊗ₜ[R] h - (G.counit h • b) ⊗ₜ[R] (1 : H) =
            (b ⊗ₜ[R] (1 : H)) * (1 ⊗ₜ[R] (h - algebraMap R H (G.counit h))) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
            Algebra.algebraMap_eq_smul_one]
          congr 1
          exact TensorProduct.smul_tmul (G.counit h) b (1 : H)
        rw [hrew]
        refine J.mul_mem_left _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_))
        change G.counit (h - algebraMap R H (G.counit h)) ∈ IsLocalRing.maximalIdeal R
        simp [map_sub, AlgHom.commutes]
    have hda := hdiff (act.coact a)
    have hc : (Algebra.TensorProduct.rid R R A)
        (Algebra.TensorProduct.map (AlgHom.id R A) G.counit (act.coact a)) = a := by
      have h := AlgHom.congr_fun act.counit a
      simpa using h
    rwa [hc] at hda
  have hsum : act.coact a = (act.coact a - a ⊗ₜ[R] (1 : H)) + a ⊗ₜ[R] (1 : H) := by ring
  rw [hsum]
  exact J.add_mem h2 h1

private lemma coact_pow_kills {R H A : Type} [CommRing R] [IsLocalRing R]
    [CommRing H] [Algebra R H] [CommRing A] [Algebra R A]
    {G : CommHopfAlg R H} (act : RightCoaction G A) (m : Ideal A)
    (n k : ℕ) {a : A} (ha : a ∈ m ^ (n + k)) :
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (m ^ n))
      (Ideal.Quotient.mkₐ R (idSpecialIdeal G ^ k))
      (act.coact a) = 0 := by
  let Φ := Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R (m ^ n)) (Ideal.Quotient.mkₐ R (idSpecialIdeal G ^ k))
  let I1 := Ideal.map
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)).toRingHom m
  let I2 := Ideal.map
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H)).toRingHom (idSpecialIdeal G)
  have hmem : act.coact a ∈ (I1 ⊔ I2) ^ (n + k) := by
    have : act.coact a ∈ Ideal.map act.coact.toRingHom (m ^ (n + k)) :=
      Ideal.mem_map_of_mem _ ha
    rw [Ideal.map_pow] at this
    have hsub : Ideal.map act.coact.toRingHom m ≤ I1 ⊔ I2 :=
      Ideal.map_le_iff_le_comap.mpr fun x hx => coact_mem_sup act m hx
    exact Ideal.pow_right_mono hsub (n + k) this
  have hmem' : act.coact a ∈ I1 ^ n ⊔ I2 ^ k := sup_pow_le_pow_sup I1 I2 n k hmem
  have hkill : I1 ^ n ⊔ I2 ^ k ≤ RingHom.ker Φ.toRingHom := by
    refine sup_le ?_ ?_
    · rw [← Ideal.map_pow]
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      change Φ (x ⊗ₜ[R] 1) = 0
      simp only [Φ, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
    · rw [← Ideal.map_pow]
      refine Ideal.map_le_iff_le_comap.mpr fun h hh => ?_
      change Φ (1 ⊗ₜ[R] h) = 0
      simp only [Φ, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh, TensorProduct.tmul_zero]
  exact hkill hmem'

/-! ### Part 1: The multiplicative group `𝔾_m = Spec (LaurentPolynomial R)` -/

private lemma T_mul_T_eq {R : Type} [CommRing R] (a b : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial R) * LaurentPolynomial.T b =
      LaurentPolynomial.T (a + b) :=
  (LaurentPolynomial.T_add a b).symm

private lemma T_one_pow {R : Type} [CommRing R] (n : ℕ) :
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) ^ n = LaurentPolynomial.T (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, T_mul_T_eq]; simp

private noncomputable def gmLift {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (u : Bˣ) : LaurentPolynomial R →ₐ[R] B :=
  AddMonoidAlgebra.lift R B ℤ
    { toFun := fun n => (u ^ (Multiplicative.toAdd n) : Bˣ)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add] }

private lemma gmLift_T {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (u : Bˣ) (n : ℤ) : gmLift (R := R) u (LaurentPolynomial.T n) = (u ^ n : Bˣ) := by
  change AddMonoidAlgebra.lift R B ℤ _ (AddMonoidAlgebra.single n (1 : R)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp

private lemma laurent_algHom_ext {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {f g : LaurentPolynomial R →ₐ[R] B}
    (h : ∀ n : ℤ, f (LaurentPolynomial.T n) = g (LaurentPolynomial.T n)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on with
  | h_C a =>
    change f (algebraMap R _ a) = g (algebraMap R _ a)
    rw [AlgHom.commutes, AlgHom.commutes]
  | h_add hp hq => rw [map_add, map_add, hp, hq]
  | h_C_mul_T n a _ =>
    rw [map_mul, map_mul, h]
    congr 1
    change f (algebraMap R _ a) = g (algebraMap R _ a)
    rw [AlgHom.commutes, AlgHom.commutes]
  | h_C_mul_T_Z n a _ =>
    rw [map_mul, map_mul, h]
    congr 1
    change f (algebraMap R _ a) = g (algebraMap R _ a)
    rw [AlgHom.commutes, AlgHom.commutes]

private noncomputable def Tunit (R : Type) [CommRing R] : (LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [T_mul_T_eq]; simp,
    by rw [T_mul_T_eq]; simp⟩

private lemma Tunit_zpow (R : Type) [CommRing R] (n : ℤ) :
    ((Tunit R ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one]
    exact T_mul_T_eq (k : ℤ) 1
  | pred k ih =>
    rw [zpow_sub, Units.val_mul, ih, zpow_one]
    change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1) = _
    rw [T_mul_T_eq, sub_eq_add_neg]

private noncomputable def polyToLaurent (R : Type) [CommRing R] :
    Polynomial R →ₐ[R] LaurentPolynomial R :=
  Polynomial.aeval (LaurentPolynomial.T 1)

private lemma polyToLaurent_X_unit (R : Type) [CommRing R] :
    IsUnit (polyToLaurent R Polynomial.X) := by
  rw [polyToLaurent, Polynomial.aeval_X]
  exact (Tunit R).isUnit

private noncomputable def laurentEquivLoc (R : Type) [CommRing R] :
    LaurentPolynomial R ≃ₐ[R] Localization.Away (Polynomial.X : Polynomial R) :=
  let uX := (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial R)).unit
  let fwd : LaurentPolynomial R →ₐ[R] Localization.Away (Polynomial.X : Polynomial R) :=
    gmLift uX
  let bwdRing : Localization.Away (Polynomial.X : Polynomial R) →+* LaurentPolynomial R :=
    IsLocalization.Away.lift (x := (Polynomial.X : Polynomial R)) (g := (polyToLaurent R).toRingHom)
      (polyToLaurent_X_unit R)
  let bwd : Localization.Away (Polynomial.X : Polynomial R) →ₐ[R] LaurentPolynomial R :=
    { toRingHom := bwdRing
      commutes' := fun r => by
        change bwdRing (algebraMap (Polynomial R) _ (algebraMap R (Polynomial R) r)) = _
        rw [IsLocalization.Away.lift_eq]
        exact (polyToLaurent R).commutes r }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
      apply Polynomial.ringHom_ext
      · intro r
        change fwd (bwd (algebraMap R _ r)) = algebraMap R _ r
        rw [AlgHom.commutes, AlgHom.commutes]
      · change fwd (bwdRing (algebraMap (Polynomial R) _ Polynomial.X)) =
          algebraMap (Polynomial R) _ Polynomial.X
        rw [IsLocalization.Away.lift_eq]
        change fwd (polyToLaurent R Polynomial.X) = _
        rw [polyToLaurent, Polynomial.aeval_X, gmLift_T, zpow_one]
        rfl)
    (laurent_algHom_ext fun n => by
      have hb1 : bwd (fwd (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1 := by
        change bwdRing (gmLift uX (LaurentPolynomial.T 1)) = _
        rw [gmLift_T, zpow_one]
        change bwdRing (algebraMap (Polynomial R) _ Polynomial.X) = _
        rw [IsLocalization.Away.lift_eq]
        change polyToLaurent R Polynomial.X = _
        rw [polyToLaurent, Polynomial.aeval_X]
      have hbm1 : bwd (fwd (LaurentPolynomial.T (-1))) = LaurentPolynomial.T (-1) := by
        have hmul : bwd (fwd (LaurentPolynomial.T (-1))) * LaurentPolynomial.T 1 = 1 := by
          rw [← hb1, ← map_mul, ← map_mul, T_mul_T_eq, neg_add_cancel,
            LaurentPolynomial.T_zero, map_one, map_one]
        calc bwd (fwd (LaurentPolynomial.T (-1)))
            = bwd (fwd (LaurentPolynomial.T (-1))) *
                (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
              rw [T_mul_T_eq, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          _ = (bwd (fwd (LaurentPolynomial.T (-1))) * LaurentPolynomial.T 1) *
                LaurentPolynomial.T (-1) := by ring
          _ = LaurentPolynomial.T (-1) := by rw [hmul, one_mul]
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ih ⊢
        rw [← T_mul_T_eq, map_mul, map_mul, ih, hb1]
      | pred k ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ih ⊢
        rw [sub_eq_add_neg, ← T_mul_T_eq, map_mul, map_mul, ih, hbm1])

/-! ### Abstract DVR section (keeps `R` opaque to avoid unfolding `ℤ_[3]`) -/

section AbstractDVR

variable (R : Type) [CommRing R]

private noncomputable def TTunit :
    (LaurentPolynomial R ⊗[R] LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1,
   LaurentPolynomial.T (-1) ⊗ₜ[R] LaurentPolynomial.T (-1),
   by
     rw [Algebra.TensorProduct.tmul_mul_tmul, T_mul_T_eq, add_neg_cancel,
       LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def],
   by
     rw [Algebra.TensorProduct.tmul_mul_tmul, T_mul_T_eq, neg_add_cancel,
       LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]⟩

private lemma TTunit_zpow (n : ℤ) :
    ((TTunit R ^ n : (LaurentPolynomial R ⊗[R] LaurentPolynomial R)ˣ) :
        LaurentPolynomial R ⊗[R] LaurentPolynomial R) =
      LaurentPolynomial.T n ⊗ₜ[R] LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ k ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one]
    change (LaurentPolynomial.T (k : ℤ) ⊗ₜ[R] LaurentPolynomial.T (k : ℤ)) *
      (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, T_mul_T_eq]
  | pred k ih =>
    rw [zpow_sub, Units.val_mul, ih, zpow_one]
    change (LaurentPolynomial.T (-(k : ℤ)) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ))) *
      (LaurentPolynomial.T (-1) ⊗ₜ[R] LaurentPolynomial.T (-1)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, T_mul_T_eq, sub_eq_add_neg]

private noncomputable def gmComul :
    LaurentPolynomial R →ₐ[R] LaurentPolynomial R ⊗[R] LaurentPolynomial R :=
  gmLift (TTunit R)

private noncomputable def gmCounit : LaurentPolynomial R →ₐ[R] R := gmLift 1

private noncomputable def gmAntipode : LaurentPolynomial R →ₐ[R] LaurentPolynomial R :=
  gmLift (Tunit R)⁻¹

private lemma gmComul_T (n : ℤ) :
    gmComul R (LaurentPolynomial.T n) =
      LaurentPolynomial.T n ⊗ₜ[R] LaurentPolynomial.T n := by
  rw [gmComul, gmLift_T, TTunit_zpow]

private lemma gmCounit_T (n : ℤ) : gmCounit R (LaurentPolynomial.T n) = 1 := by
  rw [gmCounit, gmLift_T]; simp

private lemma gmAntipode_T (n : ℤ) :
    gmAntipode R (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  rw [gmAntipode, gmLift_T, inv_zpow, ← zpow_neg, Tunit_zpow]

private noncomputable def gmHopf : CommHopfAlg R (LaurentPolynomial R) where
  comul := gmComul R
  counit := gmCounit R
  antipode := gmAntipode R
  coassoc := laurent_algHom_ext fun n => by
    simp [gmComul_T, Algebra.TensorProduct.map_tmul]
  counit_left := laurent_algHom_ext fun n => by
    simp [gmComul_T, gmCounit_T, Algebra.TensorProduct.map_tmul]
  counit_right := laurent_algHom_ext fun n => by
    simp [gmComul_T, gmCounit_T, Algebra.TensorProduct.map_tmul]
  antipode_left := laurent_algHom_ext fun n => by
    simp only [AlgHom.comp_apply, gmComul_T, gmCounit_T, gmAntipode_T,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    change LaurentPolynomial.T (-n) * LaurentPolynomial.T n = 1
    rw [T_mul_T_eq, neg_add_cancel, LaurentPolynomial.T_zero]
  antipode_right := laurent_algHom_ext fun n => by
    simp only [AlgHom.comp_apply, gmComul_T, gmCounit_T, gmAntipode_T,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    change LaurentPolynomial.T n * LaurentPolynomial.T (-n) = 1
    rw [T_mul_T_eq, add_neg_cancel, LaurentPolynomial.T_zero]

private lemma gm_finiteType : Algebra.FiniteType R (LaurentPolynomial R) := by
  classical
  let t1 : LaurentPolynomial R := LaurentPolynomial.T 1
  let tm1 : LaurentPolynomial R := LaurentPolynomial.T (-1)
  refine ⟨⟨{t1, tm1}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  have hmem : ∀ q : LaurentPolynomial R, q ∈ Algebra.adjoin R (({t1, tm1} : Finset _) : Set _) := by
    intro q
    induction q using LaurentPolynomial.induction_on with
    | h_C a =>
      change algebraMap R (LaurentPolynomial R) a ∈ _
      exact Subalgebra.algebraMap_mem _ a
    | h_add hp hq => exact Subalgebra.add_mem _ hp hq
    | h_C_mul_T n a h =>
      have heq : LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1) =
          (LaurentPolynomial.C a * LaurentPolynomial.T ↑n) * t1 := by
        rw [mul_assoc, T_mul_T_eq]
      rw [heq]
      exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (by simp [t1]))
    | h_C_mul_T_Z n a h =>
      have heq : LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1) =
          (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n)) * tm1 := by
        rw [mul_assoc, T_mul_T_eq, sub_eq_add_neg]
      rw [heq]
      exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (by simp [tm1]))
  exact hmem p

private lemma gm_smooth : Algebra.Smooth R (LaurentPolynomial R) := by
  have : Algebra.FormallySmooth R (Localization.Away (Polynomial.X : Polynomial R)) :=
    Algebra.FormallySmooth.comp R (Polynomial R) _
  have : Algebra.FinitePresentation R (Localization.Away (Polynomial.X : Polynomial R)) :=
    @Algebra.FinitePresentation.trans R (Polynomial R)
      (Localization.Away (Polynomial.X : Polynomial R)) _ _ _ _ _ _ _ inferInstance inferInstance
  have : Algebra.Smooth R (Localization.Away (Polynomial.X : Polynomial R)) :=
    Algebra.Smooth.mk
  exact Algebra.Smooth.of_equiv (laurentEquivLoc R).symm

private noncomputable def baseChangeEquiv (L : Type) [CommRing L] [Algebra R L] :
    L ⊗[R] LaurentPolynomial R ≃ₐ[L] LaurentPolynomial L :=
  let uL : (L ⊗[R] LaurentPolynomial R)ˣ :=
    ⟨1 ⊗ₜ[R] LaurentPolynomial.T 1, 1 ⊗ₜ[R] LaurentPolynomial.T (-1),
     by
       rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, T_mul_T_eq, add_neg_cancel,
         LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def],
     by
       rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, T_mul_T_eq, neg_add_cancel,
         LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]⟩
  let fwd : L ⊗[R] LaurentPolynomial R →ₐ[L] LaurentPolynomial L :=
    Algebra.TensorProduct.lift (Algebra.ofId L (LaurentPolynomial L))
      (gmLift (R := R) (Tunit L)) (fun _ _ => Commute.all _ _)
  let bwd : LaurentPolynomial L →ₐ[L] L ⊗[R] LaurentPolynomial R := gmLift (R := L) uL
  AlgEquiv.ofAlgHom fwd bwd
    (laurent_algHom_ext fun n => by
      have hf1 : fwd (bwd (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1 := by
        simp [fwd, bwd, gmLift_T, uL, Tunit]
      have hfm1 : fwd (bwd (LaurentPolynomial.T (-1))) = LaurentPolynomial.T (-1) := by
        simp [fwd, bwd, gmLift_T, uL, Tunit]
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ih ⊢
        rw [← T_mul_T_eq, map_mul, map_mul, ih, hf1]
      | pred k ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ih ⊢
        rw [sub_eq_add_neg, ← T_mul_T_eq, map_mul, map_mul, ih, hfm1])
    (by
      apply Algebra.TensorProduct.ext'
      intro l h
      have hbf : ∀ n : ℤ, bwd (fwd (1 ⊗ₜ[R] LaurentPolynomial.T n)) =
          1 ⊗ₜ[R] LaurentPolynomial.T n := by
        intro n
        have h1 : bwd (fwd (1 ⊗ₜ[R] LaurentPolynomial.T 1)) =
            1 ⊗ₜ[R] LaurentPolynomial.T 1 := by
          simp [fwd, bwd, gmLift_T, uL, Tunit]
        have hm1 : bwd (fwd (1 ⊗ₜ[R] LaurentPolynomial.T (-1))) =
            1 ⊗ₜ[R] LaurentPolynomial.T (-1) := by
          simp [fwd, bwd, gmLift_T, uL, Tunit]
        induction n using Int.induction_on with
        | zero =>
          rw [LaurentPolynomial.T_zero, ← Algebra.TensorProduct.one_def, map_one, map_one]
        | succ k ih =>
          rw [← T_mul_T_eq]
          have ht : (1 ⊗ₜ[R] (LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T 1) :
              L ⊗[R] LaurentPolynomial R) =
              (1 ⊗ₜ[R] LaurentPolynomial.T (k : ℤ)) * (1 ⊗ₜ[R] LaurentPolynomial.T 1) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [ht, map_mul, map_mul, ih, h1]
        | pred k ih =>
          rw [sub_eq_add_neg, ← T_mul_T_eq]
          have ht : (1 ⊗ₜ[R] (LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1)) :
              L ⊗[R] LaurentPolynomial R) =
              (1 ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ))) * (1 ⊗ₜ[R] LaurentPolynomial.T (-1)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [ht, map_mul, map_mul, ih, hm1]
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hsmul : l ⊗ₜ[R] h = l • (1 ⊗ₜ[R] h : L ⊗[R] LaurentPolynomial R) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul]
      congr 1
      clear hsmul
      induction h using LaurentPolynomial.induction_on with
      | h_C a =>
        have hc : (1 ⊗ₜ[R] LaurentPolynomial.C a : L ⊗[R] LaurentPolynomial R) =
            algebraMap L (L ⊗[R] LaurentPolynomial R) (algebraMap R L a) := by
          change 1 ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a) = algebraMap R L a ⊗ₜ[R] 1
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
            ← algebraMap_smul L a, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, AlgHom.commutes, AlgHom.commutes]
      | h_add hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
      | h_C_mul_T n a _ =>
        have hc : (1 ⊗ₜ[R] (LaurentPolynomial.C a * LaurentPolynomial.T (↑n + 1)) :
            L ⊗[R] LaurentPolynomial R) =
            (algebraMap R L a) • (1 ⊗ₜ[R] LaurentPolynomial.T (↑n + 1)) := by
          change 1 ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a *
            LaurentPolynomial.T (↑n + 1)) = _
          rw [← Algebra.smul_def, TensorProduct.tmul_smul, algebraMap_smul]
        rw [hc, map_smul, map_smul, hbf]
      | h_C_mul_T_Z n a _ =>
        have hc : (1 ⊗ₜ[R] (LaurentPolynomial.C a * LaurentPolynomial.T (-↑n - 1)) :
            L ⊗[R] LaurentPolynomial R) =
            (algebraMap R L a) • (1 ⊗ₜ[R] LaurentPolynomial.T (-↑n - 1)) := by
          change 1 ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a *
            LaurentPolynomial.T (-↑n - 1)) = _
          rw [← Algebra.smul_def, TensorProduct.tmul_smul, algebraMap_smul]
        rw [hc, map_smul, map_smul, hbf])

private lemma gm_reductive_connected : IsReductiveConnected (gmHopf R) := by
  refine ⟨gm_finiteType R, gm_smooth R, ?_⟩
  intro L _ _ _
  have : IsDomain (L ⊗[R] LaurentPolynomial R) :=
    (baseChangeEquiv R L).toMulEquiv.isDomain (LaurentPolynomial L)
  have hirr : IrreducibleSpace (PrimeSpectrum (L ⊗[R] LaurentPolynomial R)) :=
    PrimeSpectrum.irreducibleSpace
  have hconn : ConnectedSpace (PrimeSpectrum (L ⊗[R] LaurentPolynomial R)) :=
    { isPreconnected_univ := fun u v hu hv _ hnu hnv =>
        hirr.isIrreducible_univ.2 u v hu hv hnu hnv
      toNonempty := hirr.toNonempty }
  refine ⟨hconn, ?_⟩
  intro G_L hbc I hHopf _ _ _ hunip
  rcases hHopf with ⟨_, hI_ker, hI_comul, _⟩
  let HL := L ⊗[R] LaurentPolynomial R
  let q : HL →ₐ[L] HL ⧸ I := Ideal.Quotient.mkₐ L I
  let qΔ : (HL ⧸ I) →ₐ[L] (HL ⧸ I) ⊗[L] (HL ⧸ I) :=
    Ideal.Quotient.liftₐ I ((Algebra.TensorProduct.map q q).comp G_L.comul) hI_comul
  let qε : (HL ⧸ I) →ₐ[L] L :=
    Ideal.Quotient.liftₐ I G_L.counit (fun h hh => hI_ker hh)
  have hqΔ : qΔ.comp q = (Algebra.TensorProduct.map q q).comp G_L.comul := by ext x; rfl
  have hqε : qε.comp q = G_L.counit := by ext x; rfl
  let t1 : HL := 1 ⊗ₜ[R] LaurentPolynomial.T 1
  have ht1_comul : G_L.comul t1 = t1 ⊗ₜ[L] t1 := by
    rw [hbc.1]
    change baseChangeComulMap (R := R) (H := LaurentPolynomial R) (L := L)
      (gmComul R (LaurentPolynomial.T 1)) = t1 ⊗ₜ[L] t1
    rw [gmComul_T]
    simp [baseChangeComulMap, t1]
  have ht1_counit : G_L.counit t1 = 1 := by
    rw [hbc.2.1]
    change algebraMap R L (gmCounit R (LaurentPolynomial.T 1)) = 1
    rw [gmCounit_T, map_one]
  let coact : L →ₗ[L] L ⊗[L] (HL ⧸ I) :=
    { toFun := fun l => l ⊗ₜ[L] q t1
      map_add' := fun a b => TensorProduct.add_tmul a b (q t1)
      map_smul' := fun a b => by simp [TensorProduct.smul_tmul'] }
  have hcoassoc :
      (TensorProduct.assoc L L (HL ⧸ I) (HL ⧸ I)).toLinearMap.comp
        ((LinearMap.rTensor (HL ⧸ I) coact).comp coact) =
      (LinearMap.lTensor L qΔ.toLinearMap).comp coact := by
    apply LinearMap.ext; intro l
    have hqt : qΔ (q t1) = q t1 ⊗ₜ[L] q t1 := by
      change (qΔ.comp q) t1 = _
      rw [hqΔ, AlgHom.comp_apply, ht1_comul, Algebra.TensorProduct.map_tmul]
    change TensorProduct.assoc L L _ _ ((l ⊗ₜ[L] q t1) ⊗ₜ[L] q t1) = l ⊗ₜ[L] qΔ (q t1)
    rw [TensorProduct.assoc_tmul, hqt]
  have hcounit :
      (TensorProduct.rid L L).toLinearMap.comp
        ((LinearMap.lTensor L qε.toLinearMap).comp coact) = LinearMap.id := by
    apply LinearMap.ext; intro l
    have hqe : qε (q t1) = 1 := by
      change (qε.comp q) t1 = _
      rw [hqε, ht1_counit]
    change (TensorProduct.rid L L) (l ⊗ₜ[L] qε (q t1)) = l
    rw [hqe, TensorProduct.rid_tmul, one_smul]
  obtain ⟨v, hv0, hvfix⟩ := hunip qΔ qε hqΔ hqε L coact hcoassoc hcounit
  have hsmul : v • q t1 = v • (1 : HL ⧸ I) := by
    have h := congrArg (TensorProduct.lid L (HL ⧸ I)) hvfix
    change (TensorProduct.lid L _) (v ⊗ₜ[L] q t1) = (TensorProduct.lid L _) (v ⊗ₜ[L] 1) at h
    rwa [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h
  have hqt1 : q t1 = 1 := by
    have h := congrArg (v⁻¹ • ·) hsmul
    simpa [smul_smul, inv_mul_cancel₀ hv0] using h
  have ht1_mem : t1 - 1 ∈ I := by
    rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  have hT_mul : ∀ a b : ℤ,
      ((1 : L) ⊗ₜ[R] LaurentPolynomial.T a : HL) *
        ((1 : L) ⊗ₜ[R] LaurentPolynomial.T b : HL) =
      (1 : L) ⊗ₜ[R] LaurentPolynomial.T (a + b) := fun a b => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, T_mul_T_eq]
  have hT_mem : ∀ n : ℤ, ((1 : L) ⊗ₜ[R] LaurentPolynomial.T n : HL) - 1 ∈ I := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [LaurentPolynomial.T_zero, ← Algebra.TensorProduct.one_def, sub_self]
      exact I.zero_mem
    | succ k ih =>
      have hmul : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (k : ℤ) : HL) * t1 =
          (1 : L) ⊗ₜ[R] LaurentPolynomial.T ((k : ℤ) + 1) := hT_mul (k : ℤ) 1
      have hsplit : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T ((k : ℤ) + 1) : HL) - 1 =
          ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (k : ℤ)) * (t1 - 1) +
          (((1 : L) ⊗ₜ[R] LaurentPolynomial.T (k : ℤ)) - 1) := by
        rw [← hmul]; ring
      rw [hsplit]
      exact I.add_mem (I.mul_mem_left _ ht1_mem) ih
    | pred k ih =>
      have hm1_mul : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1) : HL) * t1 = 1 := by
        rw [show t1 = (1 : L) ⊗ₜ[R] LaurentPolynomial.T 1 from rfl, hT_mul, neg_add_cancel,
          LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]
      have hm1 : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1) : HL) - 1 ∈ I := by
        have h : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1) : HL) - 1 =
            -((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1)) * (t1 - 1) := by
          linear_combination hm1_mul
        rw [h]; exact I.mul_mem_left _ ht1_mem
      have hmul : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ)) : HL) *
          ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1)) =
          (1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ) - 1) := by
        rw [hT_mul, sub_eq_add_neg]
      have hsplit : ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ) - 1) : HL) - 1 =
          ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ))) *
            (((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-1)) - 1) +
          (((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(k : ℤ))) - 1) := by
        rw [← hmul]; ring
      rw [hsplit]
      exact I.add_mem (I.mul_mem_left _ hm1) ih
  apply le_antisymm hI_ker
  intro x hx
  have hsub : ∀ y : HL, y - algebraMap L HL (G_L.counit y) ∈ I := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      have : a + b - algebraMap L HL (G_L.counit (a + b)) =
          (a - algebraMap L HL (G_L.counit a)) + (b - algebraMap L HL (G_L.counit b)) := by
        rw [map_add, map_add]; ring
      rw [this]; exact I.add_mem ha hb
    | tmul l h =>
      have h1 : (l ⊗ₜ[R] h : HL) = algebraMap L HL l * (1 ⊗ₜ[R] h : HL) := by
        have ha : algebraMap L HL l = l ⊗ₜ[R] (1 : LaurentPolynomial R) := rfl
        rw [ha, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hfactor : (l ⊗ₜ[R] h : HL) - algebraMap L HL (G_L.counit (l ⊗ₜ[R] h)) =
          algebraMap L HL l * ((1 ⊗ₜ[R] h : HL) - algebraMap L HL (G_L.counit (1 ⊗ₜ[R] h))) := by
        rw [h1, map_mul, AlgHom.commutes]
        change _ - algebraMap L HL (l * G_L.counit (1 ⊗ₜ[R] h)) = _
        rw [map_mul, mul_sub]
      rw [hfactor]
      refine I.mul_mem_left _ ?_
      clear h1 hfactor
      have hmulC : ∀ (a : R) (k : ℤ),
          ((1 : L) ⊗ₜ[R] (LaurentPolynomial.C a * LaurentPolynomial.T k) : HL) =
          algebraMap L HL (algebraMap R L a) * ((1 : L) ⊗ₜ[R] LaurentPolynomial.T k) := by
        intro a k
        have ha : algebraMap L HL (algebraMap R L a) =
            algebraMap R L a ⊗ₜ[R] (1 : LaurentPolynomial R) := rfl
        rw [ha, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change (1 : L) ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a * LaurentPolynomial.T k) = _
        rw [← Algebra.smul_def, TensorProduct.tmul_smul, ← algebraMap_smul L a,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      induction h using LaurentPolynomial.induction_on with
      | h_C a =>
        have hc : ((1 : L) ⊗ₜ[R] LaurentPolynomial.C a : HL) =
            algebraMap L HL (algebraMap R L a) := by
          have := hmulC a 0
          rw [LaurentPolynomial.T_zero, mul_one, ← Algebra.TensorProduct.one_def, mul_one] at this
          exact this
        rw [hc, AlgHom.commutes]
        change algebraMap L HL (algebraMap R L a) - algebraMap L HL (algebraMap R L a) ∈ I
        rw [sub_self]
        exact I.zero_mem
      | @h_add p q hp hq =>
        rw [TensorProduct.tmul_add, map_add, map_add]
        have : ((1 : L) ⊗ₜ[R] p + (1 : L) ⊗ₜ[R] q : HL) -
            (algebraMap L HL (G_L.counit ((1 : L) ⊗ₜ[R] p)) +
             algebraMap L HL (G_L.counit ((1 : L) ⊗ₜ[R] q))) =
            ((1 : L) ⊗ₜ[R] p - algebraMap L HL (G_L.counit ((1 : L) ⊗ₜ[R] p))) +
            ((1 : L) ⊗ₜ[R] q - algebraMap L HL (G_L.counit ((1 : L) ⊗ₜ[R] q))) := by ring
        rw [this]; exact I.add_mem hp hq
      | h_C_mul_T n a _ =>
        have hc : G_L.counit ((1 : L) ⊗ₜ[R] LaurentPolynomial.T ((n : ℤ) + 1)) = 1 := by
          rw [hbc.2.1]; change algebraMap R L (gmCounit R _) = 1; rw [gmCounit_T, map_one]
        rw [hmulC a ((n : ℤ) + 1), map_mul, AlgHom.commutes, hc, mul_one]
        change algebraMap L HL (algebraMap R L a) * ((1 : L) ⊗ₜ[R] LaurentPolynomial.T _) -
          algebraMap L HL (algebraMap R L a) ∈ I
        rw [← mul_sub_one]
        exact I.mul_mem_left _ (hT_mem ((n : ℤ) + 1))
      | h_C_mul_T_Z n a _ =>
        have hc : G_L.counit ((1 : L) ⊗ₜ[R] LaurentPolynomial.T (-(n : ℤ) - 1)) = 1 := by
          rw [hbc.2.1]; change algebraMap R L (gmCounit R _) = 1; rw [gmCounit_T, map_one]
        rw [hmulC a (-(n : ℤ) - 1), map_mul, AlgHom.commutes, hc, mul_one]
        change algebraMap L HL (algebraMap R L a) * ((1 : L) ⊗ₜ[R] LaurentPolynomial.T _) -
          algebraMap L HL (algebraMap R L a) ∈ I
        rw [← mul_sub_one]
        exact I.mul_mem_left _ (hT_mem (-(n : ℤ) - 1))
  have hx' := hsub x
  have hx0 : G_L.counit x = 0 := hx
  rw [hx0, map_zero, sub_zero] at hx'
  exact hx'

/-! ### Coefficient extraction on `M ⊗[R] LaurentPolynomial R` -/

private noncomputable def coeffT {M : Type} [AddCommGroup M] [Module R M] (d : ℤ) :
    M ⊗[R] LaurentPolynomial R →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := fun h => h.coeff d • m
          map_add' := fun h1 h2 => by
            change (h1.coeff d + h2.coeff d) • m = _
            exact add_smul _ _ _
          map_smul' := fun r h => by
            change (r * h.coeff d) • m = r • (h.coeff d • m)
            exact mul_smul _ _ _ }
      map_add' := fun _ _ => by ext; exact smul_add _ _ _
      map_smul' := fun _ _ => by ext; exact smul_comm _ _ _ }

private lemma coeffT_tmul {M : Type} [AddCommGroup M] [Module R M]
    (d : ℤ) (m : M) (h : LaurentPolynomial R) :
    coeffT R d (m ⊗ₜ[R] h) = h.coeff d • m := rfl

private lemma coeffT_tmul_T {M : Type} [AddCommGroup M] [Module R M] (d k : ℤ) (m : M) :
    coeffT R d (m ⊗ₜ[R] LaurentPolynomial.T k) = if k = d then m else 0 := by
  rw [coeffT_tmul]
  change (Finsupp.single k (1 : R) d) • m = _
  rw [Finsupp.single_apply]
  split_ifs <;> simp

private lemma coeffT_tmul_C_T {M : Type} [AddCommGroup M] [Module R M]
    (d k : ℤ) (a : R) (m : M) :
    coeffT R d (m ⊗ₜ[R] (LaurentPolynomial.C a * LaurentPolynomial.T k)) =
      if k = d then a • m else 0 := by
  have heq : (m ⊗ₜ[R] (LaurentPolynomial.C a * LaurentPolynomial.T k) :
      M ⊗[R] LaurentPolynomial R) = a • (m ⊗ₜ[R] LaurentPolynomial.T k) := by
    change m ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a * LaurentPolynomial.T k) = _
    rw [← Algebra.smul_def, TensorProduct.tmul_smul]
  rw [heq, map_smul, coeffT_tmul_T]
  split_ifs <;> simp

private lemma tensor_reconstruct {M : Type} [AddCommGroup M] [Module R M]
    (z : M ⊗[R] LaurentPolynomial R) :
    ∃ s : Finset ℤ, (∀ k ∉ s, coeffT R k z = 0) ∧
      z = ∑ k ∈ s, coeffT R k z ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => by simp, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨sx, hxs, hxe⟩
    rcases hy with ⟨sy, hys, hye⟩
    refine ⟨sx ∪ sy, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_union, not_or] at hk
      rw [map_add, hxs k hk.1, hys k hk.2, add_zero]
    · have h1 : ∑ k ∈ sx, coeffT R k x ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) =
          ∑ k ∈ sx ∪ sy, coeffT R k x ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) :=
        Finset.sum_subset Finset.subset_union_left fun k _ hk => by
          rw [hxs k hk, TensorProduct.zero_tmul]
      have h2 : ∑ k ∈ sy, coeffT R k y ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) =
          ∑ k ∈ sx ∪ sy, coeffT R k y ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) :=
        Finset.sum_subset Finset.subset_union_right fun k _ hk => by
          rw [hys k hk, TensorProduct.zero_tmul]
      calc x + y
          = (∑ k ∈ sx ∪ sy, coeffT R k x ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R)) +
            (∑ k ∈ sx ∪ sy, coeffT R k y ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R)) := by
            rw [← h1, ← h2, ← hxe, ← hye]
        _ = ∑ k ∈ sx ∪ sy,
              (coeffT R k x ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) +
               coeffT R k y ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R)) :=
            Finset.sum_add_distrib.symm
        _ = ∑ k ∈ sx ∪ sy, coeffT R k (x + y) ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) :=
            Finset.sum_congr rfl fun k _ => by rw [map_add, TensorProduct.add_tmul]
  | tmul m h =>
    induction h using LaurentPolynomial.induction_on with
    | h_C a =>
      have h0 : (LaurentPolynomial.C a : LaurentPolynomial R) =
          LaurentPolynomial.C a * LaurentPolynomial.T 0 := by
        rw [LaurentPolynomial.T_zero, mul_one]
      refine ⟨{0}, ?_, ?_⟩
      · intro k hk
        rw [h0, coeffT_tmul_C_T, if_neg (Ne.symm (Finset.mem_singleton.not.mp hk))]
      · rw [Finset.sum_singleton, h0, coeffT_tmul_C_T, if_pos rfl]
        change m ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a * LaurentPolynomial.T 0) = _
        rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | @h_add p q hp hq =>
      rcases hp with ⟨sp, hps, hpe⟩
      rcases hq with ⟨sq, hqs, hqe⟩
      refine ⟨sp ∪ sq, ?_, ?_⟩
      · intro k hk
        rw [Finset.mem_union, not_or] at hk
        rw [TensorProduct.tmul_add, map_add, hps k hk.1, hqs k hk.2, add_zero]
      · have h1 : ∑ k ∈ sp, coeffT R k (m ⊗ₜ[R] p) ⊗ₜ[R]
              (LaurentPolynomial.T k : LaurentPolynomial R) =
            ∑ k ∈ sp ∪ sq, coeffT R k (m ⊗ₜ[R] p) ⊗ₜ[R]
              (LaurentPolynomial.T k : LaurentPolynomial R) :=
          Finset.sum_subset Finset.subset_union_left fun k _ hk => by
            rw [hps k hk, TensorProduct.zero_tmul]
        have h2 : ∑ k ∈ sq, coeffT R k (m ⊗ₜ[R] q) ⊗ₜ[R]
              (LaurentPolynomial.T k : LaurentPolynomial R) =
            ∑ k ∈ sp ∪ sq, coeffT R k (m ⊗ₜ[R] q) ⊗ₜ[R]
              (LaurentPolynomial.T k : LaurentPolynomial R) :=
          Finset.sum_subset Finset.subset_union_right fun k _ hk => by
            rw [hqs k hk, TensorProduct.zero_tmul]
        calc m ⊗ₜ[R] (p + q)
            = m ⊗ₜ[R] p + m ⊗ₜ[R] q := TensorProduct.tmul_add m p q
          _ = (∑ k ∈ sp ∪ sq, coeffT R k (m ⊗ₜ[R] p) ⊗ₜ[R]
                (LaurentPolynomial.T k : LaurentPolynomial R)) +
              (∑ k ∈ sp ∪ sq, coeffT R k (m ⊗ₜ[R] q) ⊗ₜ[R]
                (LaurentPolynomial.T k : LaurentPolynomial R)) := by
              rw [← h1, ← h2, ← hpe, ← hqe]
          _ = ∑ k ∈ sp ∪ sq,
                (coeffT R k (m ⊗ₜ[R] p) ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R) +
                 coeffT R k (m ⊗ₜ[R] q) ⊗ₜ[R] (LaurentPolynomial.T k : LaurentPolynomial R)) :=
              Finset.sum_add_distrib.symm
          _ = ∑ k ∈ sp ∪ sq, coeffT R k (m ⊗ₜ[R] (p + q)) ⊗ₜ[R]
                (LaurentPolynomial.T k : LaurentPolynomial R) :=
              Finset.sum_congr rfl fun k _ => by
                rw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul]
    | h_C_mul_T n a _ =>
      refine ⟨{(n : ℤ) + 1}, ?_, ?_⟩
      · intro k hk
        rw [coeffT_tmul_C_T, if_neg (Ne.symm (Finset.mem_singleton.not.mp hk))]
      · rw [Finset.sum_singleton, coeffT_tmul_C_T, if_pos rfl]
        change m ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a *
          LaurentPolynomial.T ((n : ℤ) + 1)) = _
        rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | h_C_mul_T_Z n a _ =>
      refine ⟨{-(n : ℤ) - 1}, ?_, ?_⟩
      · intro k hk
        rw [coeffT_tmul_C_T, if_neg (Ne.symm (Finset.mem_singleton.not.mp hk))]
      · rw [Finset.sum_singleton, coeffT_tmul_C_T, if_pos rfl]
        change m ⊗ₜ[R] (algebraMap R (LaurentPolynomial R) a *
          LaurentPolynomial.T (-(n : ℤ) - 1)) = _
        rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

private lemma tensor_eq_zero_of_coeffT {M : Type} [AddCommGroup M] [Module R M]
    {z : M ⊗[R] LaurentPolynomial R} (hz : ∀ d : ℤ, coeffT R d z = 0) : z = 0 := by
  obtain ⟨s, _, hze⟩ := tensor_reconstruct R z
  rw [hze]
  exact Finset.sum_eq_zero fun k _ => by rw [hz k, TensorProduct.zero_tmul]

private lemma monomial_two_eq (e : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.monomial e c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

/-! ### Part 2: Counterexample to `AlwaysSurjective` (`X = 𝔸²_R`, `x = (1, 0)`) -/

private noncomputable def surjCoact :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] LaurentPolynomial R :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    MvPolynomial.X i ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R))

private noncomputable def surjAct : RightCoaction (gmHopf R) (MvPolynomial (Fin 2) R) where
  coact := surjCoact R
  coassoc := by
    apply MvPolynomial.algHom_ext; intro i
    change ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
        (Algebra.TensorProduct.map (surjCoact R) (AlgHom.id R _)))
        (surjCoact R (MvPolynomial.X i)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (gmComul R))
        (surjCoact R (MvPolynomial.X i))
    simp [surjCoact, gmComul_T, Algebra.TensorProduct.map_tmul]
  counit := by
    apply MvPolynomial.algHom_ext; intro i
    change (Algebra.TensorProduct.rid R R _).toAlgHom
        (Algebra.TensorProduct.map (AlgHom.id R _) (gmCounit R)
          (surjCoact R (MvPolynomial.X i))) = MvPolynomial.X i
    simp [surjCoact, gmCounit_T, Algebra.TensorProduct.map_tmul]

private lemma surjCoact_monomial (e : Fin 2 →₀ ℕ) (c : R) :
    surjCoact R (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e c ⊗ₜ[R] LaurentPolynomial.T ((e 0 + e 1 : ℕ) : ℤ) := by
  rw [monomial_two_eq, map_mul, map_mul, map_pow, map_pow]
  have hC : surjCoact R (MvPolynomial.C c) =
      MvPolynomial.C c ⊗ₜ[R] (1 : LaurentPolynomial R) := by
    rw [surjCoact, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]; rfl
  have hX0 : surjCoact R (MvPolynomial.X 0) =
      MvPolynomial.X 0 ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R) :=
    MvPolynomial.aeval_X _ 0
  have hX1 : surjCoact R (MvPolynomial.X 1) =
      MvPolynomial.X 1 ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R) :=
    MvPolynomial.aeval_X _ 1
  rw [hC, hX0, hX1, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    T_one_pow, T_one_pow, Algebra.TensorProduct.tmul_mul_tmul, T_mul_T_eq, ← Nat.cast_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma surj_invariants_const {b : MvPolynomial (Fin 2) R}
    (hb : b ∈ invariantSubalgebra (surjAct R)) :
    b = MvPolynomial.C (MvPolynomial.constantCoeff b) := by
  have heq : surjCoact R b = b ⊗ₜ[R] (1 : LaurentPolynomial R) := hb
  ext e
  by_cases he : e = 0
  · subst he; rw [MvPolynomial.coeff_C, if_pos rfl]; rfl
  · have hpos : ((e 0 + e 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0
      have hnat : e 0 + e 1 = 0 := Int.ofNat.inj h0
      apply he; ext i; fin_cases i <;> simp <;> omega
    set d : ℤ := ((e 0 + e 1 : ℕ) : ℤ)
    have hL : MvPolynomial.coeff e (coeffT R d (surjCoact R b)) = MvPolynomial.coeff e b := by
      have hgen : ∀ p : MvPolynomial (Fin 2) R,
          MvPolynomial.coeff e (coeffT R d (surjCoact R p)) = MvPolynomial.coeff e p := by
        intro p
        induction p using MvPolynomial.induction_on' with
        | monomial s c =>
          rw [surjCoact_monomial, coeffT_tmul_T]
          split_ifs with h
          · rfl
          · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
            split_ifs with hs
            · subst hs; exact (h rfl).elim
            · rfl
        | add p q hp hq =>
          rw [map_add, map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
      exact hgen b
    have hR : coeffT R d (b ⊗ₜ[R] (1 : LaurentPolynomial R)) = 0 := by
      have h1 : (1 : LaurentPolynomial R) = LaurentPolynomial.T 0 := LaurentPolynomial.T_zero.symm
      rw [h1, coeffT_tmul_T, if_neg (Ne.symm hpos)]
    rw [heq, hR, MvPolynomial.coeff_zero] at hL
    rw [← hL, MvPolynomial.coeff_C, if_neg (Ne.symm he)]

private lemma not_alwaysSurjective_of [IsDomain R] [IsDiscreteValuationRing R]
    (toF3 : R →+* ZMod 3) (htoF3 : Function.Surjective toF3) : ¬ AlwaysSurjective := by
  intro hsurj
  have hker : RingHom.ker toF3 = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ htoF3)
  let evS : MvPolynomial (Fin 2) R →+* ZMod 3 := MvPolynomial.eval₂Hom toF3 ![1, 0]
  have hevS_C : ∀ r : R, evS (MvPolynomial.C r) = toF3 r :=
    fun r => MvPolynomial.eval₂Hom_C _ _ r
  have hevS_X0 : evS (MvPolynomial.X 0) = 1 := by
    change MvPolynomial.eval₂ toF3 ![1, 0] (MvPolynomial.X 0) = 1; simp
  have hevS_surj : Function.Surjective evS := fun z =>
    let ⟨r, hr⟩ := htoF3 z; ⟨MvPolynomial.C r, (hevS_C r).trans hr⟩
  let mS : Ideal (MvPolynomial (Fin 2) R) := RingHom.ker evS
  have hmS_rat : IsSpecialFiberRationalPoint R mS := by
    refine ⟨RingHom.ker_isMaximal_of_surjective _ hevS_surj, ?_, ?_⟩
    · ext r
      change evS (MvPolynomial.C r) = 0 ↔ r ∈ IsLocalRing.maximalIdeal R
      rw [hevS_C, ← hker, RingHom.mem_ker]
    · intro a
      obtain ⟨r, hr⟩ := htoF3 (evS a)
      exact ⟨r, by
        change evS (a - MvPolynomial.C r) = 0
        rw [map_sub, hevS_C, hr, sub_self]⟩
  have h1x : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈ mS := by
    change evS (1 - MvPolynomial.X 0) = 0
    rw [map_sub, map_one, hevS_X0, sub_self]
  let fSeq : ℕ → MvPolynomial (Fin 2) R := fun n =>
    MvPolynomial.X 1 * ∑ i ∈ Finset.range n, (1 - MvPolynomial.X 0) ^ i
  have hf_compat : ∀ n, fSeq (n + 1) - fSeq n ∈ mS ^ n := by
    intro n
    have : fSeq (n + 1) - fSeq n = MvPolynomial.X 1 * (1 - MvPolynomial.X 0) ^ n := by
      dsimp [fSeq]; rw [Finset.sum_range_succ, mul_add]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h1x n)
  have hxf : ∀ n, MvPolynomial.X 0 * fSeq n - MvPolynomial.X 1 ∈ mS ^ n := by
    intro n
    have h : MvPolynomial.X 0 * fSeq n - MvPolynomial.X 1 =
        -(MvPolynomial.X 1 * (1 - MvPolynomial.X 0) ^ n) := by
      dsimp [fSeq]
      have hg := mul_geom_sum (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) R) n
      linear_combination -MvPolynomial.X 1 * hg
    rw [h]; exact (mS ^ n).neg_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h1x n))
  obtain ⟨f, hf⟩ := eval_mk_adic mS fSeq hf_compat
  have hinv : IsFormalInvariant (surjAct R) mS f := by
    intro n k a ha
    let Φ := Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (mS ^ n))
      (Ideal.Quotient.mkₐ R (idSpecialIdeal (gmHopf R) ^ k))
    have hdnk : a - fSeq (n + k) ∈ mS ^ (n + k) := by
      rw [← mk_eq_mk_iff_sub_mem, ← ha, hf]
    have hΦa : Φ (surjCoact R a) = Φ (surjCoact R (fSeq (n + k))) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact coact_pow_kills (surjAct R) mS n k hdnk
    have hmka : Ideal.Quotient.mk (mS ^ n) a = Ideal.Quotient.mk (mS ^ n) (fSeq n) := by
      rw [Ideal.Quotient.eq]
      have h1 := Ideal.pow_le_pow_right (Nat.le_add_right n k) hdnk
      have h2 := seq_sub_mem_of_step mS fSeq hf_compat (Nat.le_add_right n k)
      have : a - fSeq n = (a - fSeq (n + k)) + (fSeq (n + k) - fSeq n) := by ring
      rw [this]; exact (mS ^ n).add_mem h1 h2
    change Φ (surjCoact R a) = _
    rw [hΦa, hmka]
    let QA := MvPolynomial (Fin 2) R ⧸ mS ^ n
    let QH := LaurentPolynomial R ⧸ idSpecialIdeal (gmHopf R) ^ k
    let x0 : QA := Ideal.Quotient.mk (mS ^ n) (MvPolynomial.X 0)
    let x1 : QA := Ideal.Quotient.mk (mS ^ n) (MvPolynomial.X 1)
    let fn : QA := Ideal.Quotient.mk (mS ^ n) (fSeq n)
    let t1 : QH := Ideal.Quotient.mk (idSpecialIdeal (gmHopf R) ^ k) (LaurentPolynomial.T 1)
    let tm1 : QH := Ideal.Quotient.mk (idSpecialIdeal (gmHopf R) ^ k) (LaurentPolynomial.T (-1))
    let z : QA ⊗[R] QH := Φ (surjCoact R (fSeq (n + k)))
    have ht : tm1 * t1 = 1 := by
      dsimp [tm1, t1]
      rw [← map_mul, T_mul_T_eq, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    have hmul_eq : Φ (surjCoact R (MvPolynomial.X 0 * fSeq (n + k))) =
        Φ (surjCoact R (MvPolynomial.X 1)) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact coact_pow_kills (surjAct R) mS n k (hxf (n + k))
    have hL : (x0 ⊗ₜ[R] t1) * z = x1 ⊗ₜ[R] t1 := by
      simpa [Φ, surjCoact, map_mul, Algebra.TensorProduct.map_tmul, x0, x1, t1, z] using hmul_eq
    have hL2 : (x0 ⊗ₜ[R] (1 : QH)) * z = x1 ⊗ₜ[R] (1 : QH) := by
      have h1 : ((1 : QA) ⊗ₜ[R] tm1) * (x0 ⊗ₜ[R] t1) = x0 ⊗ₜ[R] (1 : QH) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht]
      have h2 : ((1 : QA) ⊗ₜ[R] tm1) * (x1 ⊗ₜ[R] t1) = x1 ⊗ₜ[R] (1 : QH) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht]
      rw [← h1, mul_assoc, hL, h2]
    have hR2 : (x0 ⊗ₜ[R] (1 : QH)) * (fn ⊗ₜ[R] (1 : QH)) = x1 ⊗ₜ[R] (1 : QH) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
      dsimp [x0, fn, x1]
      rw [← map_mul, Ideal.Quotient.eq]
      exact hxf n
    obtain ⟨u, hu⟩ := unit_of_one_sub_mem_pow mS n (MvPolynomial.X 0) h1x
    have hxmul : ((u⁻¹ : QAˣ) : QA) ⊗ₜ[R] (1 : QH) * (x0 ⊗ₜ[R] (1 : QH)) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, show x0 = (u : QA) from hu.symm, Units.inv_mul,
        mul_one, Algebra.TensorProduct.one_def]
    have hfin : z = fn ⊗ₜ[R] (1 : QH) := by
      calc z = 1 * z := (one_mul z).symm
        _ = (((u⁻¹ : QAˣ) : QA) ⊗ₜ[R] (1 : QH) * (x0 ⊗ₜ[R] (1 : QH))) * z := by rw [hxmul]
        _ = ((u⁻¹ : QAˣ) : QA) ⊗ₜ[R] (1 : QH) * ((x0 ⊗ₜ[R] (1 : QH)) * z) := mul_assoc _ _ _
        _ = ((u⁻¹ : QAˣ) : QA) ⊗ₜ[R] (1 : QH) * ((x0 ⊗ₜ[R] (1 : QH)) * (fn ⊗ₜ[R] (1 : QH))) := by
              rw [hL2, ← hR2]
        _ = (((u⁻¹ : QAˣ) : QA) ⊗ₜ[R] (1 : QH) * (x0 ⊗ₜ[R] (1 : QH))) * (fn ⊗ₜ[R] (1 : QH)) :=
              (mul_assoc _ _ _).symm
        _ = fn ⊗ₜ[R] (1 : QH) := by rw [hxmul, one_mul]
    simpa [z, fn, map_one] using hfin
  obtain ⟨g, hg⟩ := hsurj R (LaurentPolynomial R) (gmHopf R) (gm_reductive_connected R)
    (MvPolynomial (Fin 2) R) inferInstance inferInstance
    (surjAct R) mS hmS_rat f hinv
  let m' := mS.comap (invariantSubalgebra (surjAct R)).val.toRingHom
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval m' (invariantSubalgebra (surjAct R)) 2 g)
  have hfb : fSeq 2 - b.val ∈ mS ^ 2 := by
    rw [← mk_eq_mk_iff_sub_mem, ← hf 2, hg 2 b hb.symm]
  let ψ : MvPolynomial (Fin 2) R →+* DualNumber (ZMod 3) :=
    MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3) ![1, DualNumber.eps]
  have hψ_fst : ∀ x : MvPolynomial (Fin 2) R, (ψ x).fst = evS x := by
    have hfhom : (TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)).toRingHom.comp ψ = evS := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, evS]
      · intro i; fin_cases i <;> simp [ψ, evS]
    intro x; exact RingHom.congr_fun hfhom x
  have hψ_zero : ψ (fSeq 2 - b.val) = 0 :=
    map_eq_zero_of_mem_pow_dual mS ψ (fun x hx => by rw [hψ_fst]; exact hx) hfb
  have hψ_eq : (ψ (fSeq 2)).snd = (ψ b.val).snd := by
    have h := congrArg TrivSqZeroExt.snd hψ_zero
    rw [map_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_zero] at h
    exact sub_eq_zero.mp h
  have hψ_b : (ψ b.val).snd = 0 := by
    rw [surj_invariants_const R b.2]
    change (MvPolynomial.eval₂ ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![1, DualNumber.eps] (MvPolynomial.C (MvPolynomial.constantCoeff b.val))).snd = 0
    simp
  have hψ_f : (ψ (fSeq 2)).snd = 1 := by
    dsimp [fSeq]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change (MvPolynomial.eval₂ ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![1, DualNumber.eps] _).snd = 1
    simp
  rw [hψ_f, hψ_b] at hψ_eq
  exact one_ne_zero hψ_eq

/-! ### Part 3: Counterexample to `AlwaysInjective` (`{f ∈ R[s, z] | f(1, 0) = f(-1, 0)}`) -/

private noncomputable def evP1 : MvPolynomial (Fin 2) R →ₐ[R] R := MvPolynomial.aeval ![1, 0]
private noncomputable def evP2 : MvPolynomial (Fin 2) R →ₐ[R] R := MvPolynomial.aeval ![-1, 0]

private noncomputable def AInj : Subalgebra R (MvPolynomial (Fin 2) R) :=
  AlgHom.equalizer (evP1 R) (evP2 R)

private noncomputable def sB : MvPolynomial (Fin 2) R := MvPolynomial.X 0
private noncomputable def zB : MvPolynomial (Fin 2) R := MvPolynomial.X 1
private noncomputable def uB : MvPolynomial (Fin 2) R := sB R ^ 2 - 1
private noncomputable def vB : MvPolynomial (Fin 2) R := sB R * (sB R ^ 2 - 1)
private noncomputable def wB : MvPolynomial (Fin 2) R := sB R * zB R

private lemma evP1_sB : evP1 R (sB R) = 1 := by simp [evP1, sB]
private lemma evP1_zB : evP1 R (zB R) = 0 := by simp [evP1, zB]
private lemma evP2_sB : evP2 R (sB R) = -1 := by simp [evP2, sB]
private lemma evP2_zB : evP2 R (zB R) = 0 := by simp [evP2, zB]
private lemma evP1_uB : evP1 R (uB R) = 0 := by
  simp only [uB, map_sub, map_pow, map_one, evP1_sB]; ring
private lemma evP2_uB : evP2 R (uB R) = 0 := by
  simp only [uB, map_sub, map_pow, map_one, evP2_sB]; ring

private lemma uB_mem : uB R ∈ AInj R := by
  change evP1 R (uB R) = evP2 R (uB R); rw [evP1_uB, evP2_uB]

private lemma vB_mem : vB R ∈ AInj R := by
  change evP1 R (sB R * uB R) = evP2 R (sB R * uB R)
  rw [map_mul, map_mul, evP1_uB, evP2_uB, mul_zero, mul_zero]

private lemma zB_mem : zB R ∈ AInj R := by
  change evP1 R (zB R) = evP2 R (zB R); rw [evP1_zB, evP2_zB]

private lemma wB_mem : wB R ∈ AInj R := by
  change evP1 R (sB R * zB R) = evP2 R (sB R * zB R)
  rw [map_mul, map_mul, evP1_zB, evP2_zB, mul_zero, mul_zero]

private lemma mul_z_mem (p : MvPolynomial (Fin 2) R) : p * zB R ∈ AInj R := by
  change evP1 R (p * zB R) = evP2 R (p * zB R)
  rw [map_mul, map_mul, evP1_zB, evP2_zB, mul_zero, mul_zero]

private lemma mul_u_mem (p : MvPolynomial (Fin 2) R) : uB R * p ∈ AInj R := by
  change evP1 R (uB R * p) = evP2 R (uB R * p)
  rw [map_mul, map_mul, evP1_uB, evP2_uB, zero_mul, zero_mul]

private noncomputable def uA : AInj R := ⟨uB R, uB_mem R⟩
private noncomputable def vA : AInj R := ⟨vB R, vB_mem R⟩
private noncomputable def zA : AInj R := ⟨zB R, zB_mem R⟩
private noncomputable def wA : AInj R := ⟨wB R, wB_mem R⟩

private noncomputable def polyToB : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R :=
  Polynomial.aeval (sB R)

private lemma polyToB_X2_sub_one : polyToB R (Polynomial.X ^ 2 - 1) = uB R := by
  simp only [polyToB, map_sub, map_pow, map_one, Polynomial.aeval_X, uB]

private lemma polyToB_X_mul : polyToB R (Polynomial.X * (Polynomial.X ^ 2 - 1)) = vB R := by
  simp only [polyToB, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, vB]

private lemma evP1_polyToB (p : Polynomial R) : evP1 R (polyToB R p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    rw [polyToB, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, evP1_sB,
      Polynomial.eval_monomial]; rfl

private lemma evP2_polyToB (p : Polynomial R) : evP2 R (polyToB R p) = p.eval (-1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    rw [polyToB, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, evP2_sB,
      Polynomial.eval_monomial]; rfl

private lemma poly_dvd_of_eval_eq (h2 : IsUnit (2 : R)) {gPoly : Polynomial R}
    (hg : gPoly.eval 1 = gPoly.eval (-1)) :
    (Polynomial.X ^ 2 - 1 : Polynomial R) ∣ gPoly - Polynomial.C (gPoly.eval 1) := by
  let g0 : Polynomial R := gPoly - Polynomial.C (gPoly.eval 1)
  have h1 : (Polynomial.X - Polynomial.C 1 : Polynomial R) ∣ g0 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp [g0]
  obtain ⟨q1, hq1⟩ := h1
  have hq1_eval : q1.eval (-1) = 0 := by
    have he := congrArg (Polynomial.eval (-1)) hq1
    simp only [g0, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, hg, sub_self] at he
    have h2q : (2 : R) * q1.eval (-1) = 0 := by linear_combination he
    exact h2.mul_right_eq_zero.mp h2q
  have h2dvd : (Polynomial.X - Polynomial.C (-1) : Polynomial R) ∣ q1 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; exact hq1_eval
  obtain ⟨q2, hq2⟩ := h2dvd
  refine ⟨q2, ?_⟩
  change g0 = _
  rw [hq1, hq2]
  simp only [map_neg, map_one, sub_neg_eq_add]
  ring

private noncomputable def aInjSub : Subalgebra R (AInj R) :=
  Algebra.adjoin R ({uA R, vA R, zA R, wA R} : Set (AInj R))

private lemma s_pow_z_pow_mem_sub (k m : ℕ) (h : sB R ^ k * zB R ^ (m + 1) ∈ AInj R) :
    (⟨sB R ^ k * zB R ^ (m + 1), h⟩ : AInj R) ∈ aInjSub R := by
  have hu : uA R ∈ aInjSub R := Algebra.subset_adjoin (by simp)
  have hz : zA R ∈ aInjSub R := Algebra.subset_adjoin (by simp)
  have hw : wA R ∈ aInjSub R := Algebra.subset_adjoin (by simp)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have heq : (⟨sB R ^ 0 * zB R ^ (m + 1), h⟩ : AInj R) = zA R ^ (m + 1) := by
        apply Subtype.ext; change sB R ^ 0 * zB R ^ (m + 1) = zB R ^ (m + 1); simp
      rw [heq]; exact (aInjSub R).pow_mem hz _
    | 1 =>
      have heq : (⟨sB R ^ 1 * zB R ^ (m + 1), h⟩ : AInj R) = wA R * zA R ^ m := by
        apply Subtype.ext; change sB R ^ 1 * zB R ^ (m + 1) = (sB R * zB R) * zB R ^ m; ring
      rw [heq]; exact (aInjSub R).mul_mem hw ((aInjSub R).pow_mem hz _)
    | k + 2 =>
      have hprev : sB R ^ k * zB R ^ (m + 1) ∈ AInj R := by
        rw [pow_succ, ← mul_assoc]; exact mul_z_mem R _
      have heq : (⟨sB R ^ (k + 2) * zB R ^ (m + 1), h⟩ : AInj R) =
          (uA R + 1) * ⟨sB R ^ k * zB R ^ (m + 1), hprev⟩ := by
        apply Subtype.ext
        change sB R ^ (k + 2) * zB R ^ (m + 1) =
          (sB R ^ 2 - 1 + 1) * (sB R ^ k * zB R ^ (m + 1))
        ring
      rw [heq]
      exact (aInjSub R).mul_mem ((aInjSub R).add_mem hu (aInjSub R).one_mem)
        (ih k (by omega) hprev)

private lemma u_mul_s_pow_mem_sub (k : ℕ) (h : uB R * sB R ^ k ∈ AInj R) :
    (⟨uB R * sB R ^ k, h⟩ : AInj R) ∈ aInjSub R := by
  have hu : uA R ∈ aInjSub R := Algebra.subset_adjoin (by simp)
  have hv : vA R ∈ aInjSub R := Algebra.subset_adjoin (by simp)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have heq : (⟨uB R * sB R ^ 0, h⟩ : AInj R) = uA R := by
        apply Subtype.ext; change uB R * sB R ^ 0 = uB R; ring
      rw [heq]; exact hu
    | 1 =>
      have heq : (⟨uB R * sB R ^ 1, h⟩ : AInj R) = vA R := by
        apply Subtype.ext; change (sB R ^ 2 - 1) * sB R ^ 1 = sB R * (sB R ^ 2 - 1); ring
      rw [heq]; exact hv
    | k + 2 =>
      have hprev : uB R * sB R ^ k ∈ AInj R := mul_u_mem R _
      have heq : (⟨uB R * sB R ^ (k + 2), h⟩ : AInj R) =
          (uA R + 1) * ⟨uB R * sB R ^ k, hprev⟩ := by
        apply Subtype.ext
        change uB R * sB R ^ (k + 2) = (sB R ^ 2 - 1 + 1) * (uB R * sB R ^ k); ring
      rw [heq]
      exact (aInjSub R).mul_mem ((aInjSub R).add_mem hu (aInjSub R).one_mem)
        (ih k (by omega) hprev)

private lemma tail_sum_mem_sub (p : MvPolynomial (Fin 2) R) (T : Finset (Fin 2 →₀ ℕ))
    (hT : ∀ e ∈ T, e 1 ≠ 0) :
    ∃ hmem : (∑ e ∈ T, MvPolynomial.monomial e (MvPolynomial.coeff e p)) ∈ AInj R,
      (⟨∑ e ∈ T, MvPolynomial.monomial e (MvPolynomial.coeff e p), hmem⟩ : AInj R) ∈
        aInjSub R := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hm0 : (∑ e ∈ (∅ : Finset (Fin 2 →₀ ℕ)),
        MvPolynomial.monomial e (MvPolynomial.coeff e p)) ∈ AInj R := by
      rw [Finset.sum_empty]; exact (AInj R).zero_mem
    refine ⟨hm0, ?_⟩
    have heq : (⟨_, hm0⟩ : AInj R) = 0 := Subtype.ext (by simp)
    rw [heq]; exact (aInjSub R).zero_mem
  | @insert e T heT ih =>
    obtain ⟨hmT, hST⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have he1 : e 1 ≠ 0 := hT e (Finset.mem_insert_self e T)
    have hmon : MvPolynomial.monomial e (MvPolynomial.coeff e p) =
        MvPolynomial.C (MvPolynomial.coeff e p) * (sB R ^ (e 0) * zB R ^ ((e 1 - 1) + 1)) := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero he1), monomial_two_eq]; rfl
    have hmsz : sB R ^ (e 0) * zB R ^ ((e 1 - 1) + 1) ∈ AInj R := by
      rw [pow_succ, ← mul_assoc]; exact mul_z_mem R _
    have hme : MvPolynomial.monomial e (MvPolynomial.coeff e p) ∈ AInj R := by
      rw [hmon]; exact (AInj R).mul_mem ((AInj R).algebraMap_mem _) hmsz
    have hmins : (∑ x ∈ insert e T, MvPolynomial.monomial x (MvPolynomial.coeff x p)) ∈
        AInj R := by
      rw [Finset.sum_insert heT]; exact (AInj R).add_mem hme hmT
    refine ⟨hmins, ?_⟩
    have heq : (⟨_, hmins⟩ : AInj R) =
        algebraMap R (AInj R) (MvPolynomial.coeff e p) *
          ⟨sB R ^ (e 0) * zB R ^ ((e 1 - 1) + 1), hmsz⟩ + ⟨_, hmT⟩ := by
      apply Subtype.ext
      change ∑ x ∈ insert e T, _ = MvPolynomial.C _ * _ + _
      rw [Finset.sum_insert heT, hmon]
    rw [heq]
    exact (aInjSub R).add_mem
      ((aInjSub R).mul_mem ((aInjSub R).algebraMap_mem _)
        (s_pow_z_pow_mem_sub R (e 0) (e 1 - 1) hmsz)) hST

private lemma u_mul_polyToB_mem_sub (p : Polynomial R) :
    (⟨uB R * polyToB R p, mul_u_mem R _⟩ : AInj R) ∈ aInjSub R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (⟨uB R * polyToB R (p + q), mul_u_mem R _⟩ : AInj R) =
        ⟨uB R * polyToB R p, mul_u_mem R _⟩ + ⟨uB R * polyToB R q, mul_u_mem R _⟩ := by
      apply Subtype.ext
      change uB R * polyToB R (p + q) = uB R * polyToB R p + uB R * polyToB R q
      rw [map_add, mul_add]
    rw [heq]; exact (aInjSub R).add_mem hp hq
  | monomial k c =>
    have h1 : uB R * polyToB R (Polynomial.monomial k c) =
        MvPolynomial.C c * (uB R * sB R ^ k) := by
      rw [polyToB, Polynomial.aeval_monomial]
      change uB R * (MvPolynomial.C c * sB R ^ k) = _; ring
    have heq : (⟨uB R * polyToB R (Polynomial.monomial k c), mul_u_mem R _⟩ : AInj R) =
        algebraMap R (AInj R) c * ⟨uB R * sB R ^ k, mul_u_mem R _⟩ :=
      Subtype.ext h1
    rw [heq]
    exact (aInjSub R).mul_mem ((aInjSub R).algebraMap_mem _)
      (u_mul_s_pow_mem_sub R k (mul_u_mem R _))

private lemma aInj_finiteType (h2 : IsUnit (2 : R)) : Algebra.FiniteType R (AInj R) := by
  have hmem_all : ∀ f : AInj R, f ∈ aInjSub R := by
    intro f
    let s0 := f.val.support.filter (fun e => e 1 = 0)
    let s1 := f.val.support.filter (fun e => ¬ e 1 = 0)
    let gB : MvPolynomial (Fin 2) R :=
      ∑ e ∈ s0, MvPolynomial.monomial e (MvPolynomial.coeff e f.val)
    let tB : MvPolynomial (Fin 2) R :=
      ∑ e ∈ s1, MvPolynomial.monomial e (MvPolynomial.coeff e f.val)
    have hsplit : f.val = gB + tB := by
      have hpart := Finset.sum_filter_add_sum_filter_not f.val.support (fun e => e 1 = 0)
        (fun e => MvPolynomial.monomial e (MvPolynomial.coeff e f.val))
      exact (MvPolynomial.as_sum f.val).trans hpart.symm
    obtain ⟨htB_mem, htB_S⟩ :=
      tail_sum_mem_sub R f.val s1 (fun e he => (Finset.mem_filter.mp he).2)
    have hgB_mem : gB ∈ AInj R := by
      have : gB = f.val - tB := eq_sub_of_add_eq hsplit.symm
      rw [this]; exact (AInj R).sub_mem f.2 htB_mem
    let gPoly : Polynomial R :=
      ∑ e ∈ s0, Polynomial.monomial (e 0) (MvPolynomial.coeff e f.val)
    have hgPoly_eq : polyToB R gPoly = gB := by
      dsimp [gPoly, gB]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he1 : e 1 = 0 := (Finset.mem_filter.mp he).2
      rw [polyToB, Polynomial.aeval_monomial, monomial_two_eq, he1, pow_zero, mul_one]; rfl
    have hg_vals : gPoly.eval 1 = gPoly.eval (-1) := by
      rw [← evP1_polyToB, ← evP2_polyToB, hgPoly_eq]
      exact hgB_mem
    obtain ⟨qPoly, hqPoly⟩ := poly_dvd_of_eval_eq R h2 hg_vals
    have hgB_S : (⟨gB, hgB_mem⟩ : AInj R) ∈ aInjSub R := by
      have heq : (⟨gB, hgB_mem⟩ : AInj R) =
          algebraMap R (AInj R) (gPoly.eval 1) + ⟨uB R * polyToB R qPoly, mul_u_mem R _⟩ := by
        apply Subtype.ext
        change gB = MvPolynomial.C (gPoly.eval 1) + uB R * polyToB R qPoly
        rw [← hgPoly_eq]
        have h := congrArg (polyToB R) hqPoly
        rw [map_sub, map_mul, polyToB_X2_sub_one] at h
        have hC : polyToB R (Polynomial.C (gPoly.eval 1)) = MvPolynomial.C (gPoly.eval 1) := by
          rw [polyToB, Polynomial.aeval_C]; rfl
        rw [hC] at h
        exact eq_add_of_sub_eq' h
      rw [heq]
      exact (aInjSub R).add_mem ((aInjSub R).algebraMap_mem _) (u_mul_polyToB_mem_sub R qPoly)
    have hf_eq : f = ⟨gB, hgB_mem⟩ + ⟨tB, htB_mem⟩ := Subtype.ext hsplit
    rw [hf_eq]; exact (aInjSub R).add_mem hgB_S htB_S
  classical
  refine ⟨⟨{uA R, vA R, zA R, wA R}, ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  simpa [aInjSub] using hmem_all f

/-! #### Coaction of `𝔾_m` on `AInj` (`s ↦ s ⊗ 1`, `z ↦ z ⊗ T`) -/

private noncomputable def degPartB (d : ℕ) (p : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ∑ e ∈ p.support.filter (fun e => e 1 = d),
    MvPolynomial.monomial e (MvPolynomial.coeff e p)

private lemma degPartB_mem (d : ℕ) (f : AInj R) : degPartB R d f.val ∈ AInj R := by
  by_cases hd : d = 0
  · subst hd
    have hev1 : evP1 R (degPartB R 0 f.val) = evP1 R f.val := by
      have hpart := Finset.sum_filter_add_sum_filter_not f.val.support (fun e => e 1 = 0)
        (fun e => evP1 R (MvPolynomial.monomial e (MvPolynomial.coeff e f.val)))
      have h0 : ∑ e ∈ f.val.support.filter (fun e => ¬ e 1 = 0),
          evP1 R (MvPolynomial.monomial e (MvPolynomial.coeff e f.val)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have he1 : e 1 ≠ 0 := (Finset.mem_filter.mp he).2
        rw [monomial_two_eq, map_mul, map_mul, map_pow, map_pow]
        change _ * (_ * (evP1 R (zB R)) ^ e 1) = 0
        rw [evP1_zB, zero_pow he1, mul_zero, mul_zero]
      rw [h0, add_zero] at hpart
      conv_rhs => rw [MvPolynomial.as_sum f.val, map_sum]
      rw [degPartB, map_sum, hpart]
    have hev2 : evP2 R (degPartB R 0 f.val) = evP2 R f.val := by
      have hpart := Finset.sum_filter_add_sum_filter_not f.val.support (fun e => e 1 = 0)
        (fun e => evP2 R (MvPolynomial.monomial e (MvPolynomial.coeff e f.val)))
      have h0 : ∑ e ∈ f.val.support.filter (fun e => ¬ e 1 = 0),
          evP2 R (MvPolynomial.monomial e (MvPolynomial.coeff e f.val)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have he1 : e 1 ≠ 0 := (Finset.mem_filter.mp he).2
        rw [monomial_two_eq, map_mul, map_mul, map_pow, map_pow]
        change _ * (_ * (evP2 R (zB R)) ^ e 1) = 0
        rw [evP2_zB, zero_pow he1, mul_zero, mul_zero]
      rw [h0, add_zero] at hpart
      conv_rhs => rw [MvPolynomial.as_sum f.val, map_sum]
      rw [degPartB, map_sum, hpart]
    change evP1 R (degPartB R 0 f.val) = evP2 R (degPartB R 0 f.val)
    rw [hev1, hev2]; exact f.2
  · apply Subalgebra.sum_mem
    intro e he
    have he1 : e 1 = d := (Finset.mem_filter.mp he).2
    rw [monomial_two_eq, he1, ← Nat.succ_pred_eq_of_ne_zero hd, pow_succ, ← mul_assoc,
      ← mul_assoc, show MvPolynomial.X (1 : Fin 2) = zB R from rfl]
    exact mul_z_mem R _

private noncomputable def rhoB :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] LaurentPolynomial R :=
  MvPolynomial.aeval ![sB R ⊗ₜ[R] (1 : LaurentPolynomial R),
    zB R ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R)]

private lemma rhoB_sB : rhoB R (sB R) = sB R ⊗ₜ[R] (1 : LaurentPolynomial R) := by
  simp [rhoB, sB]

private lemma rhoB_zB :
    rhoB R (zB R) = zB R ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R) := by
  simp [rhoB, zB]

private lemma rhoB_monomial (e : Fin 2 →₀ ℕ) (c : R) :
    rhoB R (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e c ⊗ₜ[R] LaurentPolynomial.T (e 1 : ℤ) := by
  rw [monomial_two_eq, map_mul, map_mul, map_pow, map_pow]
  have hC : rhoB R (MvPolynomial.C c) = MvPolynomial.C c ⊗ₜ[R] (1 : LaurentPolynomial R) := by
    rw [rhoB, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]; rfl
  change rhoB R (MvPolynomial.C c) * ((rhoB R (sB R)) ^ e 0 * (rhoB R (zB R)) ^ e 1) = _
  rw [hC, rhoB_sB, rhoB_zB, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, T_one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

private noncomputable def inclTensor :
    AInj R ⊗[R] LaurentPolynomial R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] LaurentPolynomial R :=
  Algebra.TensorProduct.map (AInj R).val (AlgHom.id R (LaurentPolynomial R))

private lemma inclTensor_injective : Function.Injective (inclTensor R) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply tensor_eq_zero_of_coeffT
  intro d
  apply Subtype.ext
  have hcomm : ∀ w : AInj R ⊗[R] LaurentPolynomial R,
      (coeffT R d w).val = coeffT R d (inclTensor R w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      change (coeffT R d a).val + (coeffT R d b).val = _
      rw [ha, hb]
    | tmul a h =>
      simp only [inclTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coeffT_tmul]
      rfl
  rw [hcomm, hz, map_zero]; rfl

private noncomputable def injCoactFun (f : AInj R) : AInj R ⊗[R] LaurentPolynomial R :=
  ∑ d ∈ f.val.support.image (· 1),
    (⟨degPartB R d f.val, degPartB_mem R d f⟩ : AInj R) ⊗ₜ[R] LaurentPolynomial.T (d : ℤ)

private lemma inclTensor_rhoA_eq (f : AInj R) :
    inclTensor R (injCoactFun R f) = rhoB R f.val := by
  dsimp [injCoactFun]
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f.val, map_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := f.val.support) (t := f.val.support.image (· 1))
    (g := fun e : Fin 2 →₀ ℕ => e 1)
    (fun e he => Finset.mem_image_of_mem _ he)
    (fun e => rhoB R (MvPolynomial.monomial e (MvPolynomial.coeff e f.val)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [inclTensor, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val, AlgHom.id_apply,
    degPartB, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [rhoB_monomial, (Finset.mem_filter.mp he).2]

private noncomputable def injCoact : AInj R →ₐ[R] AInj R ⊗[R] LaurentPolynomial R where
  toFun := injCoactFun R
  map_one' := inclTensor_injective R (by rw [map_one, inclTensor_rhoA_eq]; exact map_one (rhoB R))
  map_mul' f g := inclTensor_injective R (by
    rw [map_mul, inclTensor_rhoA_eq, inclTensor_rhoA_eq, inclTensor_rhoA_eq]
    exact map_mul (rhoB R) f.val g.val)
  map_zero' :=
    inclTensor_injective R (by rw [map_zero, inclTensor_rhoA_eq]; exact map_zero (rhoB R))
  map_add' f g := inclTensor_injective R (by
    rw [map_add, inclTensor_rhoA_eq, inclTensor_rhoA_eq, inclTensor_rhoA_eq]
    exact map_add (rhoB R) f.val g.val)
  commutes' r := inclTensor_injective R (by
    rw [inclTensor_rhoA_eq, AlgHom.commutes]; exact AlgHom.commutes (rhoB R) r)

private lemma rTensor_laurent_injective {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (LinearMap.rTensor (LaurentPolynomial R) f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine tensor_eq_zero_of_coeffT R fun d => hf ?_
  rw [map_zero]
  have hcomm : ∀ w : M ⊗[R] LaurentPolynomial R,
      f (coeffT R d w) = coeffT R d (LinearMap.rTensor (LaurentPolynomial R) f w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul m h =>
      rw [LinearMap.rTensor_tmul, coeffT_tmul, coeffT_tmul, map_smul]
  rw [hcomm, hz, map_zero]

private lemma rTensor_two_injective {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective
      (LinearMap.rTensor (LaurentPolynomial R ⊗[R] LaurentPolynomial R) f) := by
  let H := LaurentPolynomial R
  have hf1 : Function.Injective (LinearMap.rTensor H f) :=
    rTensor_laurent_injective R f hf
  have hf2 : Function.Injective (LinearMap.rTensor H (LinearMap.rTensor H f)) :=
    @rTensor_laurent_injective R _ (M ⊗[R] H) (N ⊗[R] H)
      inferInstance TensorProduct.leftModule
      inferInstance TensorProduct.leftModule
      (LinearMap.rTensor H f) hf1
  let e1 := (TensorProduct.assoc R M H H).symm
  let e2 := (TensorProduct.assoc R N H H).symm
  have hcomp : ∀ x : M ⊗[R] (H ⊗[R] H),
      e2 (LinearMap.rTensor (H ⊗[R] H) f x) =
      LinearMap.rTensor H (LinearMap.rTensor H f) (e1 x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul a hh =>
      induction hh using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
      | add u v hu hv =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
      | tmul h1 h2 => rfl
  intro x y hxy
  apply e1.injective
  apply hf2
  rw [← hcomp, ← hcomp, hxy]

private lemma j3_injective :
    Function.Injective (Algebra.TensorProduct.map (AInj R).val
      (AlgHom.id R (LaurentPolynomial R ⊗[R] LaurentPolynomial R))) := by
  have heq : ⇑(Algebra.TensorProduct.map (AInj R).val
      (AlgHom.id R (LaurentPolynomial R ⊗[R] LaurentPolynomial R))) =
      ⇑(LinearMap.rTensor (LaurentPolynomial R ⊗[R] LaurentPolynomial R)
        (AInj R).val.toLinearMap) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a hh => rfl
  rw [heq]
  exact rTensor_two_injective R (AInj R).val.toLinearMap Subtype.val_injective

private noncomputable def injAct : RightCoaction (gmHopf R) (AInj R) where
  coact := injCoact R
  coassoc := by
    let H := LaurentPolynomial R
    let j3 := Algebra.TensorProduct.map (AInj R).val (AlgHom.id R (H ⊗[R] H))
    apply AlgHom.ext; intro f
    apply j3_injective R
    have hL : j3 ((Algebra.TensorProduct.assoc R R R (AInj R) H H)
        (Algebra.TensorProduct.map (injCoact R) (AlgHom.id R H) (injCoact R f))) =
        (Algebra.TensorProduct.assoc R R R (MvPolynomial (Fin 2) R) H H)
          (Algebra.TensorProduct.map (rhoB R) (AlgHom.id R H) (rhoB R f.val)) := by
      have hw : rhoB R f.val = inclTensor R (injCoact R f) := (inclTensor_rhoA_eq R f).symm
      rw [hw]
      generalize injCoact R f = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a h =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, inclTensor, Subalgebra.coe_val]
        have hv : rhoB R a.val = inclTensor R (injCoact R a) := (inclTensor_rhoA_eq R a).symm
        rw [hv]
        generalize injCoact R a = v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        | tmul a' h' => simp [j3, inclTensor, Algebra.TensorProduct.map_tmul]
    have hR : j3 (Algebra.TensorProduct.map (AlgHom.id R (AInj R)) (gmComul R) (injCoact R f)) =
        Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial (Fin 2) R)) (gmComul R)
          (rhoB R f.val) := by
      have hw : rhoB R f.val = inclTensor R (injCoact R f) := (inclTensor_rhoA_eq R f).symm
      rw [hw]
      generalize injCoact R f = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a h => simp [j3, inclTensor, Algebra.TensorProduct.map_tmul]
    change j3 ((Algebra.TensorProduct.assoc R R R (AInj R) H H)
      (Algebra.TensorProduct.map (injCoact R) (AlgHom.id R H) (injCoact R f))) =
      j3 (Algebra.TensorProduct.map (AlgHom.id R (AInj R)) (gmComul R) (injCoact R f))
    rw [hL, hR]
    have hB : ((Algebra.TensorProduct.assoc R R R (MvPolynomial (Fin 2) R) H H).toAlgHom.comp
        (Algebra.TensorProduct.map (rhoB R) (AlgHom.id R H))).comp (rhoB R) =
        (Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial (Fin 2) R)) (gmComul R)).comp
          (rhoB R) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [rhoB, sB, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.one_def]
      · simp [rhoB, zB, gmComul_T, Algebra.TensorProduct.map_tmul]
    exact AlgHom.congr_fun hB f.val
  counit := by
    let H := LaurentPolynomial R
    apply AlgHom.ext; intro f; apply Subtype.ext
    have h1 : ((Algebra.TensorProduct.rid R R (AInj R))
        (Algebra.TensorProduct.map (AlgHom.id R (AInj R)) (gmCounit R) (injCoact R f))).val =
        (Algebra.TensorProduct.rid R R (MvPolynomial (Fin 2) R))
          (Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial (Fin 2) R)) (gmCounit R)
            (rhoB R f.val)) := by
      have hw : rhoB R f.val = inclTensor R (injCoact R f) := (inclTensor_rhoA_eq R f).symm
      rw [hw]
      generalize injCoact R f = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, map_add]
        change ((Algebra.TensorProduct.rid R R (AInj R)) _).val +
          ((Algebra.TensorProduct.rid R R (AInj R)) _).val = _
        rw [ha, hb]
      | tmul a h =>
        simp only [inclTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.rid_tmul]
        rfl
    change ((Algebra.TensorProduct.rid R R (AInj R))
      (Algebra.TensorProduct.map (AlgHom.id R (AInj R)) (gmCounit R) (injCoact R f))).val = f.val
    rw [h1]
    have hB : (Algebra.TensorProduct.rid R R (MvPolynomial (Fin 2) R)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R (MvPolynomial (Fin 2) R)) (gmCounit R)).comp
          (rhoB R)) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [rhoB, sB, Algebra.TensorProduct.map_tmul]
      · simp [rhoB, zB, gmCounit_T, Algebra.TensorProduct.map_tmul]
    exact AlgHom.congr_fun hB f.val

private lemma rhoB_polyToB (p : Polynomial R) :
    rhoB R (polyToB R p) = polyToB R p ⊗ₜ[R] (1 : LaurentPolynomial R) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, TensorProduct.add_tmul, hq, hr]
  | monomial n c =>
    rw [polyToB, Polynomial.aeval_monomial, map_mul, map_pow, rhoB_sB,
      Algebra.TensorProduct.tmul_pow, one_pow]
    have halg : rhoB R (algebraMap R (MvPolynomial (Fin 2) R) c) =
        MvPolynomial.C c ⊗ₜ[R] (1 : LaurentPolynomial R) := by
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]; rfl
    rw [halg, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl

private lemma polyToB_mem_inv (p : Polynomial R) (hp : polyToB R p ∈ AInj R) :
    (⟨polyToB R p, hp⟩ : AInj R) ∈ invariantSubalgebra (injAct R) := by
  change injCoact R ⟨polyToB R p, hp⟩ =
    ⟨polyToB R p, hp⟩ ⊗ₜ[R] (1 : LaurentPolynomial R)
  apply inclTensor_injective R
  rw [show injCoact R ⟨polyToB R p, hp⟩ = injCoactFun R ⟨polyToB R p, hp⟩ from rfl,
    inclTensor_rhoA_eq]
  simp only [inclTensor, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val, AlgHom.id_apply]
  exact rhoB_polyToB R p

private lemma uA_mem_inv : uA R ∈ invariantSubalgebra (injAct R) := by
  have hp : polyToB R (Polynomial.X ^ 2 - 1) ∈ AInj R := by
    rw [polyToB_X2_sub_one]; exact uB_mem R
  rw [show uA R = ⟨polyToB R (Polynomial.X ^ 2 - 1), hp⟩ from
    Subtype.ext (polyToB_X2_sub_one R).symm]
  exact polyToB_mem_inv R _ hp

private lemma vA_mem_inv : vA R ∈ invariantSubalgebra (injAct R) := by
  have hp : polyToB R (Polynomial.X * (Polynomial.X ^ 2 - 1)) ∈ AInj R := by
    rw [polyToB_X_mul]; exact vB_mem R
  rw [show vA R = ⟨polyToB R (Polynomial.X * (Polynomial.X ^ 2 - 1)), hp⟩ from
    Subtype.ext (polyToB_X_mul R).symm]
  exact polyToB_mem_inv R _ hp

private lemma inv_eval_eq (b : invariantSubalgebra (injAct R)) :
    MvPolynomial.eval ![1, 1] b.val.val = MvPolynomial.eval ![-1, 0] b.val.val := by
  have heq : rhoB R b.val.val = b.val.val ⊗ₜ[R] (1 : LaurentPolynomial R) := by
    have hb : injCoact R b.val = b.val ⊗ₜ[R] (1 : LaurentPolynomial R) := b.2
    have h := congrArg (inclTensor R) hb
    rw [show injCoact R b.val = injCoactFun R b.val from rfl, inclTensor_rhoA_eq] at h
    simpa [inclTensor, Algebra.TensorProduct.map_tmul] using h
  have hcoeff0 : ∀ e : Fin 2 →₀ ℕ, e 1 ≠ 0 → MvPolynomial.coeff e b.val.val = 0 := by
    intro e he1
    set d : ℤ := (e 1 : ℤ)
    have hL : MvPolynomial.coeff e (coeffT R d (rhoB R b.val.val)) =
        MvPolynomial.coeff e b.val.val := by
      have hgen : ∀ p : MvPolynomial (Fin 2) R,
          MvPolynomial.coeff e (coeffT R d (rhoB R p)) = MvPolynomial.coeff e p := by
        intro p
        induction p using MvPolynomial.induction_on' with
        | monomial s c =>
          rw [rhoB_monomial, coeffT_tmul_T]
          split_ifs with h
          · rfl
          · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
            split_ifs with hs
            · subst hs; exact (h rfl).elim
            · rfl
        | add p q hp hq =>
          rw [map_add, map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
      exact hgen b.val.val
    have hR : coeffT R d (b.val.val ⊗ₜ[R] (1 : LaurentPolynomial R)) = 0 := by
      have h1 : (1 : LaurentPolynomial R) = LaurentPolynomial.T 0 := LaurentPolynomial.T_zero.symm
      have hne : (0 : ℤ) ≠ d := by dsimp [d]; omega
      rw [h1, coeffT_tmul_T, if_neg hne]
    rw [heq, hR, MvPolynomial.coeff_zero] at hL
    exact hL.symm
  have h11_10 : MvPolynomial.eval ![1, 1] b.val.val = MvPolynomial.eval ![1, 0] b.val.val := by
    rw [MvPolynomial.as_sum b.val.val, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he1 : e 1 = 0
    · rw [monomial_two_eq, he1, pow_zero, mul_one]; simp [map_mul, map_pow]
    · rw [hcoeff0 e he1, map_zero, map_zero, map_zero]
  rw [h11_10]
  exact b.val.2

/-! #### Truncated formal square root `√(1 + X)` over `R` (assuming `2` is a unit) -/

private def sqrtCoeff (half : R) : ℕ → R
  | 0 => 1
  | 1 => half
  | k + 2 => -half * ∑ i : Fin (k + 1), sqrtCoeff half (i.val + 1) * sqrtCoeff half (k + 1 - i.val)
termination_by n => n
decreasing_by all_goals omega

private lemma sqrtCoeff_conv (half : R) (h2 : (2 : R) * half = 1) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), sqrtCoeff R half i * sqrtCoeff R half (m - i) =
      if m ≤ 1 then 1 else 0 := by
  match m with
  | 0 => rw [Finset.sum_range_one, Nat.sub_self, if_pos (by omega), sqrtCoeff, mul_one]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, if_pos (by omega)]
    simp only [Nat.sub_zero, Nat.sub_self, sqrtCoeff, one_mul, mul_one]
    linear_combination h2
  | k + 2 =>
    rw [if_neg (by omega), Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero]
    have hmid : ∑ i ∈ Finset.range (k + 1),
        sqrtCoeff R half (i + 1) * sqrtCoeff R half (k + 2 - (i + 1)) =
        ∑ i : Fin (k + 1), sqrtCoeff R half (i.val + 1) * sqrtCoeff R half (k + 1 - i.val) := by
      symm
      rw [Fin.sum_univ_eq_sum_range
        (fun i => sqrtCoeff R half (i + 1) * sqrtCoeff R half (k + 1 - i)) (k + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + 2 - (i + 1) = k + 1 - i by omega]
    rw [hmid]
    have h0 : sqrtCoeff R half 0 = 1 := by simp [sqrtCoeff]
    have hk2 : sqrtCoeff R half (k + 2) =
        -half * ∑ i : Fin (k + 1),
          sqrtCoeff R half (i.val + 1) * sqrtCoeff R half (k + 1 - i.val) := by
      simp [sqrtCoeff]
    rw [h0, one_mul, mul_one, hk2]
    set S := ∑ i : Fin (k + 1), sqrtCoeff R half (i.val + 1) * sqrtCoeff R half (k + 1 - i.val)
    linear_combination -S * h2

private noncomputable def sqrtPoly (half : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range n, Polynomial.monomial k (sqrtCoeff R half k)

private lemma sqrtPoly_coeff (half : R) (n k : ℕ) :
    (sqrtPoly R half n).coeff k = if k < n then sqrtCoeff R half k else 0 := by
  dsimp [sqrtPoly]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [if_neg (Ne.symm hkm), add_zero]
      by_cases hlt : k < m
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

private lemma sqrtPoly_sq_dvd (half : R) (h2 : (2 : R) * half = 1) (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n ∣ (sqrtPoly R half n) ^ 2 - (1 + Polynomial.X) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, pow_two, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (sqrtPoly R half n).coeff i * (sqrtPoly R half n).coeff j) m]
  have hsum : ∑ i ∈ Finset.range (m + 1),
      (sqrtPoly R half n).coeff i * (sqrtPoly R half n).coeff (m - i) =
      ∑ i ∈ Finset.range (m + 1), sqrtCoeff R half i * sqrtCoeff R half (m - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    rw [sqrtPoly_coeff, sqrtPoly_coeff, if_pos (by omega), if_pos (by omega)]
  rw [hsum, sqrtCoeff_conv R half h2]
  match m with
  | 0 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | k + 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma sqrtPoly_sub_X_dvd (half : R) (h2 : (2 : R) * half = 1) (h2u : IsUnit (2 : R))
    (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X - 1 : Polynomial R) ^ n ∣
      (sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) - Polynomial.X := by
  obtain ⟨q, hq⟩ := sqrtPoly_sq_dvd R half h2 n
  have hcomp : ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1)) ^ 2 - Polynomial.X ^ 2 =
      (Polynomial.X ^ 2 - 1) ^ n * q.comp (Polynomial.X ^ 2 - 1) := by
    have h := congrArg (fun p : Polynomial R => p.comp (Polynomial.X ^ 2 - 1)) hq
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.mul_comp] at h
    convert h using 1; ring
  have hprod : ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) - Polynomial.X) *
      ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X) =
      (Polynomial.X - 1) ^ n * ((Polynomial.X + 1) ^ n * q.comp (Polynomial.X ^ 2 - 1)) := by
    have hfac : (Polynomial.X ^ 2 - 1 : Polynomial R) ^ n =
        (Polynomial.X - 1) ^ n * (Polynomial.X + 1) ^ n := by
      rw [← mul_pow]; congr 1; ring
    linear_combination hcomp + hfac * q.comp (Polynomial.X ^ 2 - 1)
  let J : Ideal (Polynomial R) := Ideal.span {(Polynomial.X - 1 : Polynomial R) ^ n}
  have hzero : Ideal.Quotient.mk J
      (((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) - Polynomial.X) *
       ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X)) = 0 := by
    rw [hprod, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [map_mul] at hzero
  have hev1 : ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X).eval 1 = 2 := by
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    have h1 : (Polynomial.X ^ 2 - 1 : Polynomial R).eval 1 = 0 := by simp
    rw [h1, ← Polynomial.coeff_zero_eq_eval_zero, sqrtPoly_coeff, if_pos (by omega),
      Polynomial.eval_X, sqrtCoeff]
    norm_num
  have hfac : (Polynomial.X - 1 : Polynomial R) ∣
      (sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X - 2 := by
    rw [show (Polynomial.X - 1 : Polynomial R) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hev1]
    simp
  obtain ⟨r, hr⟩ := hfac
  have hunit_q : IsUnit (Ideal.Quotient.mk J
      ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X)) := by
    have hrew : (sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) + Polynomial.X =
        Polynomial.C 2 * (1 - (-(Polynomial.C half * (Polynomial.X - 1) * r))) := by
      have h2h : Polynomial.C (2 : R) * Polynomial.C half = 1 := by
        rw [← map_mul, h2, map_one]
      have hC2 : Polynomial.C (2 : R) = (2 : Polynomial R) := map_ofNat Polynomial.C 2
      linear_combination hr - h2h * (Polynomial.X - 1) * r - hC2
    rw [hrew, map_mul]
    refine IsUnit.mul ?_ ?_
    · exact h2u.map ((Ideal.Quotient.mk J).comp Polynomial.C)
    · have hmem : -(Polynomial.C half * (Polynomial.X - 1) * r) ∈
          Ideal.span {(Polynomial.X - 1 : Polynomial R)} :=
        (Ideal.span {(Polynomial.X - 1 : Polynomial R)}).neg_mem
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      have hpow : Ideal.span {(Polynomial.X - 1 : Polynomial R)} ^ n = J :=
        Ideal.span_singleton_pow _ n
      have hu := unit_of_one_sub_mem_pow (Ideal.span {(Polynomial.X - 1 : Polynomial R)}) n
        (1 - -(Polynomial.C half * (Polynomial.X - 1) * r)) (by simpa using hmem)
      rwa [hpow] at hu
  have hq0 : Ideal.Quotient.mk J
      ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1) - Polynomial.X) = 0 :=
    hunit_q.mul_right_eq_zero.mp (by rw [mul_comm]; exact hzero)
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq0

private lemma mapsToFormal_zero_of_seq {H A : Type} [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] {G : CommHopfAlg R H} (act : RightCoaction G A) (m : Ideal A)
    (seq : ℕ → invariantSubalgebra act)
    (g : AdicCompletion (m.comap (invariantSubalgebra act).val.toRingHom) (invariantSubalgebra act))
    (hg : ∀ n, AdicCompletion.eval (m.comap (invariantSubalgebra act).val.toRingHom)
      (invariantSubalgebra act) n g = Submodule.Quotient.mk (seq n))
    (hseq : ∀ n, (seq n).val ∈ m ^ n) : MapsToFormal act m g 0 := by
  let m' := m.comap (invariantSubalgebra act).val.toRingHom
  intro n b hb
  rw [map_zero]
  have hdiff : b - seq n ∈ m' ^ n := by
    rw [← mk_eq_mk_iff_sub_mem, ← hb, hg n]
  have hmap : (b - seq n).val ∈ m ^ n := by
    have hm : (m' ^ n).map (invariantSubalgebra act).val.toRingHom ≤ m ^ n := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le n
    exact hm (Ideal.mem_map_of_mem _ hdiff)
  symm
  rw [show (0 : A ⧸ (m ^ n • (⊤ : Submodule A A))) = Submodule.Quotient.mk 0 from rfl,
    mk_eq_mk_iff_sub_mem, sub_zero]
  have hsum : b.val = (b - seq n).val + (seq n).val := by
    change b.val = (b.val - (seq n).val) + (seq n).val; ring
  rw [hsum]; exact (m ^ n).add_mem hmap (hseq n)

private lemma eval_zero_imp_mem {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ)
    {x : AdicCompletion I S} {a : S}
    (hx : x = 0) (ha : AdicCompletion.eval I S n x = Submodule.Quotient.mk a) :
    a ∈ I ^ n := by
  subst hx
  rw [map_zero] at ha
  have h : (0 : S) - a ∈ I ^ n := (mk_eq_mk_iff_sub_mem (I ^ n) 0 a).mp ha
  rw [zero_sub] at h
  exact (I ^ n).neg_mem_iff.mp h

private lemma poly_step_sub {S : Type*} [CommRing S] [Algebra R S]
    (u v : S) (c : ℕ → R) (n : ℕ) :
    (v - u * Polynomial.aeval u (∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (c k))) -
    (v - u * Polynomial.aeval u (∑ k ∈ Finset.range n, Polynomial.monomial k (c k))) =
    algebraMap R S (-(c n)) * u ^ (n + 1) := by
  rw [Finset.sum_range_succ, map_add, Polynomial.aeval_monomial, map_neg]
  ring

private lemma dual_phi_xi_snd (toF3 : R →+* ZMod 3) (half : R) :
    (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![-1 + DualNumber.eps, 0]
      (vB R - uB R * polyToB R ((sqrtPoly R half 2).comp (Polynomial.X ^ 2 - 1)))).snd = 1 := by
  let φ : MvPolynomial (Fin 2) R →+* DualNumber (ZMod 3) :=
    MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![-1 + DualNumber.eps, 0]
  have hφ_s : φ (sB R) = -1 + DualNumber.eps := by
    change MvPolynomial.eval₂ _ ![-1 + DualNumber.eps, 0] (MvPolynomial.X 0) = _
    simp
  have hφ_u : φ (uB R) = DualNumber.eps := by
    dsimp [uB]; rw [map_sub, map_pow, map_one, hφ_s]
    ext
    · simp [sq, TrivSqZeroExt.fst_mul]
    · simp [sq, TrivSqZeroExt.snd_mul]; decide
  have hφ_v : φ (vB R) = -DualNumber.eps := by
    change φ (sB R * uB R) = -DualNumber.eps
    rw [map_mul, hφ_s, hφ_u]
    ext
    · simp [TrivSqZeroExt.fst_mul]
    · simp [TrivSqZeroExt.snd_mul]
  have hsp : sqrtPoly R half 2 = Polynomial.C 1 + Polynomial.C half * Polynomial.X := by
    rw [sqrtPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sqrtCoeff, ← Polynomial.C_mul_X_eq_monomial]
  change (φ (vB R - uB R * polyToB R ((sqrtPoly R half 2).comp (Polynomial.X ^ 2 - 1)))).snd = 1
  rw [hsp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_add, map_mul, polyToB_X2_sub_one]
  have hC1 : polyToB R (Polynomial.C (1 : R)) = 1 := by rw [map_one, map_one]
  have hCh : polyToB R (Polynomial.C half) = MvPolynomial.C half := by
    rw [polyToB, Polynomial.aeval_C]; rfl
  rw [hC1, hCh, map_sub, map_mul, map_add, map_one, map_mul, hφ_v, hφ_u]
  have he2 : (DualNumber.eps : DualNumber (ZMod 3)) * DualNumber.eps = 0 :=
    DualNumber.eps_mul_eps
  have hmul : (DualNumber.eps : DualNumber (ZMod 3)) *
      (1 + φ (MvPolynomial.C half) * DualNumber.eps) = DualNumber.eps := by
    rw [mul_add, mul_one, mul_left_comm, he2, mul_zero, add_zero]
  rw [hmul]
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_neg, DualNumber.snd_eps]
  decide

private lemma dual_phi_fst (toF3 : R →+* ZMod 3) (p : MvPolynomial (Fin 2) R) :
    (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![-1 + DualNumber.eps, 0] p).fst = toF3 (MvPolynomial.eval ![-1, 0] p) := by
  let φ := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
    ![-1 + DualNumber.eps, 0]
  have hfhom : (TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)).toRingHom.comp φ =
      toF3.comp (MvPolynomial.eval ![-1, 0]) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; fin_cases i <;> simp [φ]
  exact RingHom.congr_fun hfhom p

private lemma toF3_eval11_eq (toF3 : R →+* ZMod 3) (p : MvPolynomial (Fin 2) R) :
    toF3 (MvPolynomial.eval ![1, 1] p) = MvPolynomial.eval₂Hom toF3 ![1, 1] p := by
  have hfhom : toF3.comp (MvPolynomial.eval ![1, 1]) =
      MvPolynomial.eval₂Hom toF3 ![1, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hfhom p

private lemma not_mem_sq_via_dual {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* DualNumber (ZMod 3)) (hI : ∀ x ∈ I, (φ x).fst = 0)
    {a : S} (ha : (φ a).snd = 1) : a ∉ I ^ 2 := by
  intro hmem
  have hz : φ a = 0 := map_eq_zero_of_mem_pow_dual I φ hI hmem
  rw [hz, TrivSqZeroExt.snd_zero] at ha
  exact zero_ne_one ha

private lemma xi_val_eq (half : R) (n : ℕ) :
    (⟨vA R, vA_mem_inv R⟩ - ⟨uA R, uA_mem_inv R⟩ *
      Polynomial.aeval (⟨uA R, uA_mem_inv R⟩ : invariantSubalgebra (injAct R))
        (sqrtPoly R half n) : invariantSubalgebra (injAct R)).val.val =
      vB R - uB R * polyToB R ((sqrtPoly R half n).comp (Polynomial.X ^ 2 - 1)) := by
  let uInv : invariantSubalgebra (injAct R) := ⟨uA R, uA_mem_inv R⟩
  have h : ∀ p : Polynomial R,
      (Polynomial.aeval uInv p).val.val = polyToB R (p.comp (Polynomial.X ^ 2 - 1)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Polynomial.add_comp, map_add]
      change (Polynomial.aeval uInv p).val.val + (Polynomial.aeval uInv q).val.val = _
      rw [hp, hq]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow,
        polyToB_X2_sub_one]
      have hC : polyToB R (Polynomial.C c) = MvPolynomial.C c := by
        rw [polyToB, Polynomial.aeval_C]; rfl
      rw [hC]; rfl
  change vB R - uB R * (Polynomial.aeval uInv (sqrtPoly R half n)).val.val = _
  rw [h]

private lemma xi_val_mem_pow (toF3 : R →+* ZMod 3) (half : R)
    (h2 : (2 : R) * half = 1) (h2u : IsUnit (2 : R)) (n : ℕ) :
    (⟨vA R, vA_mem_inv R⟩ - ⟨uA R, uA_mem_inv R⟩ *
      Polynomial.aeval (⟨uA R, uA_mem_inv R⟩ : invariantSubalgebra (injAct R))
        (sqrtPoly R half n) : invariantSubalgebra (injAct R)).val ∈
      (RingHom.ker ((MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom)) ^ n := by
  let evI : AInj R →+* ZMod 3 := (MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom
  let mI : Ideal (AInj R) := RingHom.ker evI
  have hs1 : MvPolynomial.eval₂Hom toF3 ![1, 1] (sB R) = 1 := by
    change MvPolynomial.eval₂ toF3 ![1, 1] (MvPolynomial.X 0) = 1; simp
  have hz1 : MvPolynomial.eval₂Hom toF3 ![1, 1] (zB R) = 1 := by
    change MvPolynomial.eval₂ toF3 ![1, 1] (MvPolynomial.X 1) = 1; simp
  cases n with
  | zero => simp
  | succ k =>
    obtain ⟨q, hq⟩ := sqrtPoly_sub_X_dvd R half h2 h2u (k + 1) (Nat.succ_pos k)
    have hqB : polyToB R ((sqrtPoly R half (k + 1)).comp (Polynomial.X ^ 2 - 1)) - sB R =
        (sB R - 1) ^ (k + 1) * polyToB R q := by
      have h := congrArg (polyToB R) hq
      simpa [polyToB, map_sub, map_mul, map_pow] using h
    let remB : MvPolynomial (Fin 2) R := -((sB R + 1) * (wB R - zB R) * polyToB R q)
    have hrem_mem : remB ∈ AInj R := by
      have : remB = (-(sB R + 1) * (sB R - 1) * polyToB R q) * zB R := by
        dsimp [remB, wB]; ring
      rw [this]; exact mul_z_mem R _
    have hmul_eq : zA R ^ (k + 2) *
        (⟨vA R, vA_mem_inv R⟩ - ⟨uA R, uA_mem_inv R⟩ *
          Polynomial.aeval (⟨uA R, uA_mem_inv R⟩ : invariantSubalgebra (injAct R))
            (sqrtPoly R half (k + 1)) : invariantSubalgebra (injAct R)).val =
        (wA R - zA R) ^ (k + 1) * ⟨remB, hrem_mem⟩ := by
      apply Subtype.ext
      change zB R ^ (k + 2) * _ = (wB R - zB R) ^ (k + 1) * remB
      rw [xi_val_eq R half (k + 1)]
      have hxiB : vB R - uB R * polyToB R
          ((sqrtPoly R half (k + 1)).comp (Polynomial.X ^ 2 - 1)) =
          -((sB R + 1) * (sB R - 1) ^ (k + 2) * polyToB R q) := by
        dsimp [vB, uB]; linear_combination -(sB R ^ 2 - 1) * hqB
      have hpow : (sB R * zB R - zB R) ^ (k + 1) = zB R ^ (k + 1) * (sB R - 1) ^ (k + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [hxiB]; dsimp [remB, wB]; rw [hpow]; ring
    have hwz : wA R - zA R ∈ mI := by
      change MvPolynomial.eval₂Hom toF3 ![1, 1] (sB R * zB R - zB R) = 0
      rw [map_sub, map_mul, hs1, hz1, one_mul, sub_self]
    have hprod : zA R ^ (k + 2) *
        (⟨vA R, vA_mem_inv R⟩ - ⟨uA R, uA_mem_inv R⟩ *
          Polynomial.aeval (⟨uA R, uA_mem_inv R⟩ : invariantSubalgebra (injAct R))
            (sqrtPoly R half (k + 1)) : invariantSubalgebra (injAct R)).val ∈ mI ^ (k + 1) := by
      rw [hmul_eq]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hwz (k + 1))
    have h1z : 1 - zA R ∈ mI := by
      change MvPolynomial.eval₂Hom toF3 ![1, 1] (1 - zB R) = 0
      rw [map_sub, map_one, hz1, sub_self]
    have hz_unit : IsUnit (Ideal.Quotient.mk (mI ^ (k + 1)) (zA R ^ (k + 2))) := by
      rw [map_pow]; exact (unit_of_one_sub_mem_pow mI (k + 1) (zA R) h1z).pow (k + 2)
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hprod ⊢
    rw [map_mul] at hprod
    exact hz_unit.mul_right_eq_zero.mp hprod

private lemma xi_compat_gen {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (u v : S) (hu : u ∈ I) (half : R) (n : ℕ) :
    (v - u * Polynomial.aeval u (sqrtPoly R half (n + 1))) -
    (v - u * Polynomial.aeval u (sqrtPoly R half n)) ∈ I ^ n := by
  have hdiff : (v - u * Polynomial.aeval u (sqrtPoly R half (n + 1))) -
      (v - u * Polynomial.aeval u (sqrtPoly R half n)) =
      algebraMap R S (-(sqrtCoeff R half n)) * u ^ (n + 1) :=
    poly_step_sub R u v (sqrtCoeff R half) n
  rw [hdiff]
  exact Ideal.mul_mem_left (I ^ n) _
    (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hu (n + 1)))

private lemma meet_of_domain {H A : Type} [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] (hdom : IsDomain A) {G : CommHopfAlg R H}
    (act : RightCoaction G A) (m : Ideal A) (hm : m.IsMaximal) :
    MeetsOrbitClosureImpliesMem act m hm := by
  have : IrreducibleSpace (PrimeSpectrum A) := @PrimeSpectrum.irreducibleSpace A _ hdom
  intro C hC _
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  rw [hC]; trivial

private lemma refute_alwaysInjective {H A : Type} [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing H] [Algebra R H] (G : CommHopfAlg R H) (hG : IsReductiveConnected G)
    [CommRing A] [Algebra R A] (hred : IsReduced A) (hft : Algebra.FiniteType R A)
    (act : RightCoaction G A) (m : Ideal A) (hm : IsSpecialFiberRationalPoint R m)
    (hmeet : MeetsOrbitClosureImpliesMem act m hm.1)
    (u v : invariantSubalgebra act) (hu : u.val ∈ m) (half : R)
    (hpow : ∀ n, (v - u * Polynomial.aeval u (sqrtPoly R half n)).val ∈ m ^ n)
    (φ : A →+* DualNumber (ZMod 3))
    (hφ : ∀ b : invariantSubalgebra act, b.val ∈ m → (φ b.val).fst = 0)
    (hφ2 : (φ (v - u * Polynomial.aeval u (sqrtPoly R half 2)).val).snd = 1) :
    ¬ AlwaysInjective := by
  intro hinj
  let m' := m.comap (invariantSubalgebra act).val.toRingHom
  let seq : ℕ → invariantSubalgebra act :=
    fun n => v - u * Polynomial.aeval u (sqrtPoly R half n)
  have hcompat : ∀ n, seq (n + 1) - seq n ∈ m' ^ n :=
    fun n => xi_compat_gen R m' u v hu half n
  have hnot : seq 2 ∉ m' ^ 2 :=
    not_mem_sq_via_dual m' (φ.comp (invariantSubalgebra act).val.toRingHom)
      (fun b hb => hφ b hb) hφ2
  obtain ⟨xi, hxi⟩ := eval_mk_adic m' seq hcompat
  have h1 : MapsToFormal act m xi 0 := mapsToFormal_zero_of_seq R act m seq xi hxi hpow
  have h0 : MapsToFormal act m 0 0 :=
    mapsToFormal_zero_of_seq R act m (fun _ => 0) 0
      (fun n => by rw [map_zero]; rfl) (fun n => (m ^ n).zero_mem)
  have heq : xi = 0 := hinj R H G hG A hred hft act m hm hmeet xi 0 0 h1 h0
  exact hnot (eval_zero_imp_mem m' 2 heq (hxi 2))

private lemma mInj_isRat [IsDomain R] [IsDiscreteValuationRing R]
    (toF3 : R →+* ZMod 3) (htoF3 : Function.Surjective toF3) :
    IsSpecialFiberRationalPoint R
      (RingHom.ker ((MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom)) := by
  have hker : RingHom.ker toF3 = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ htoF3)
  let evI : AInj R →+* ZMod 3 := (MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom
  have hevC : ∀ r : R, evI (algebraMap R (AInj R) r) = toF3 r :=
    fun r => MvPolynomial.eval₂Hom_C _ _ r
  have hevI_surj : Function.Surjective evI := fun z =>
    let ⟨r, hr⟩ := htoF3 z; ⟨algebraMap R (AInj R) r, (hevC r).trans hr⟩
  refine ⟨RingHom.ker_isMaximal_of_surjective _ hevI_surj, ?_, ?_⟩
  · ext r
    change evI (algebraMap R (AInj R) r) = 0 ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [hevC, ← hker, RingHom.mem_ker]
  · intro a
    obtain ⟨r, hr⟩ := htoF3 (evI a)
    exact ⟨r, by
      change evI (a - algebraMap R (AInj R) r) = 0
      rw [map_sub, hevC, hr, sub_self]⟩

private lemma uA_mem_mInj (toF3 : R →+* ZMod 3) :
    uA R ∈ RingHom.ker ((MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom) := by
  change MvPolynomial.eval₂Hom toF3 ![1, 1] (sB R ^ 2 - 1) = 0
  have hs1 : MvPolynomial.eval₂Hom toF3 ![1, 1] (sB R) = 1 := by
    change MvPolynomial.eval₂ toF3 ![1, 1] (MvPolynomial.X 0) = 1; simp
  rw [map_sub, map_pow, map_one, hs1, one_pow, sub_self]

private lemma not_alwaysInjective_of [IsDomain R] [IsDiscreteValuationRing R]
    (toF3 : R →+* ZMod 3) (htoF3 : Function.Surjective toF3) : ¬ AlwaysInjective := by
  have hker : RingHom.ker toF3 = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ htoF3)
  have h2u : IsUnit (2 : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← hker, RingHom.mem_ker, map_ofNat]
    decide
  let half : R := ((h2u.unit⁻¹ : Rˣ) : R)
  have h2 : (2 : R) * half = 1 := h2u.mul_val_inv
  have hdom : IsDomain (AInj R) := Subalgebra.isDomain (AInj R)
  have hred : IsReduced (AInj R) :=
    isReduced_of_injective (AInj R).val.toRingHom Subtype.val_injective
  have hm := mInj_isRat R toF3 htoF3
  let φB : MvPolynomial (Fin 2) R →+* DualNumber (ZMod 3) :=
    MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom (ZMod 3) (ZMod 3)).comp toF3)
      ![-1 + DualNumber.eps, 0]
  have hφ : ∀ b : invariantSubalgebra (injAct R),
      b.val ∈ RingHom.ker ((MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom) →
      (φB b.val.val).fst = 0 := by
    intro b hb
    rw [dual_phi_fst, ← inv_eval_eq R b, toF3_eval11_eq]
    exact hb
  have hφ2 : (φB (⟨vA R, vA_mem_inv R⟩ - ⟨uA R, uA_mem_inv R⟩ *
      Polynomial.aeval (⟨uA R, uA_mem_inv R⟩ : invariantSubalgebra (injAct R))
        (sqrtPoly R half 2) : invariantSubalgebra (injAct R)).val.val).snd = 1 := by
    rw [xi_val_eq R half 2]
    exact dual_phi_xi_snd R toF3 half
  exact refute_alwaysInjective R (gmHopf R) (gm_reductive_connected R)
    hred (aInj_finiteType R h2u) (injAct R)
    (RingHom.ker ((MvPolynomial.eval₂Hom toF3 ![1, 1]).comp (AInj R).val.toRingHom))
    hm (meet_of_domain R hdom (injAct R) _ hm.1)
    ⟨uA R, uA_mem_inv R⟩ ⟨vA R, vA_mem_inv R⟩ (uA_mem_mInj R toF3) half
    (fun n => xi_val_mem_pow R toF3 half h2 h2u n)
    (φB.comp (AInj R).val.toRingHom) hφ hφ2

end AbstractDVR

private lemma toZMod3_surjective : Function.Surjective (PadicInt.toZMod (p := 3)) := fun x =>
  ⟨(x.val : ℤ_[3]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

end MO114549Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114549.main) :=
  fun h => h.elim
    (MO114549Proof.not_alwaysInjective_of ℤ_[3] (PadicInt.toZMod (p := 3))
      MO114549Proof.toZMod3_surjective)
    (MO114549Proof.not_alwaysSurjective_of ℤ_[3] (PadicInt.toZMod (p := 3))
      MO114549Proof.toZMod3_surjective)
