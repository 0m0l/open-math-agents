import OMAStatements.S_mo_133791

noncomputable section

namespace OMA.S_mo_133791

open Polynomial
open scoped LaurentPolynomial nonZeroDivisors

private abbrev H := Polynomial ℚ
private abbrev E := Polynomial H
private abbrev D := LaurentPolynomial E
private abbrev K := FractionRing R
private abbrev G := FractionRing D
private abbrev F := FractionRing E

private def evalZero (A : Type*) [CommRing A] : Polynomial A →+* A := evalRingHom 0

private def asPoly : R →+* Polynomial E where
  toFun r := r
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def evalR : R →+* E := (evalZero E).comp asPoly

private def pIdeal : Ideal R := RingHom.ker evalR

private instance : pIdeal.IsPrime := RingHom.ker_isPrime evalR

private abbrev Local := Localization.AtPrime (R := R) pIdeal
private abbrev Residue := Ideal.ResidueField (R := R) pIdeal

private def xR : R := (X : Polynomial E)
private def wR : R := (C (C X) : Polynomial E)
private def vR : R := (C X : Polynomial E)

@[simp] private theorem asPoly_x : asPoly xR = X := rfl
@[simp] private theorem asPoly_w : asPoly wR = C (C X) := rfl
@[simp] private theorem asPoly_v : asPoly vR = C X := rfl

private theorem wR_ne_zero : wR ≠ 0 := by
  intro h
  have hh := congrArg asPoly h
  simp at hh

private def w : E := X
private def y : E := C X

private def transform : E →+* E :=
  (Bivariate.swap (R := ℚ)).toRingHom.comp (compRingHom (C (X : H) * X))

@[simp] private theorem transform_cx : transform (C (X : H)) = w := by
  simp [transform, compRingHom, w, Bivariate.swap_X]

@[simp] private theorem transform_x : transform (X : E) = w * y := by
  simp [transform, compRingHom, w, y, Bivariate.swap_X, Bivariate.swap_Y]

private theorem transform_injective : Function.Injective transform := by
  apply (Bivariate.swap (R := ℚ)).injective.comp
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro p hp
  change p.comp (C (X : H) * X) = 0 at hp
  rcases comp_eq_zero_iff.mp hp with h | ⟨_, h⟩
  · exact h
  · have hc := congrArg (fun q : E => q.coeff 1) h
    simp at hc

private def transformPoly : R →+* Polynomial E := (Polynomial.mapRingHom transform).comp asPoly

private def embedLaurent : R →+* D := Polynomial.toLaurent.comp transformPoly

private def includeFrac (A : Type*) [CommRing A] : A →+* FractionRing A := algebraMap _ _

private theorem includeFrac_inj (A : Type*) [CommRing A] [IsDomain A] :
    Function.Injective (includeFrac A) := IsFractionRing.injective A _

private abbrev iD := includeFrac D
private abbrev iE := includeFrac E
private abbrev iR := includeFrac R

private theorem iD_injective : Function.Injective iD := includeFrac_inj D
private theorem iE_injective : Function.Injective iE := includeFrac_inj E

private noncomputable def embedFrac : K →+* G :=
  IsFractionRing.lift (A := R) (K := K) (g := iD.comp embedLaurent) (by
    change Function.Injective (fun x => iD (Polynomial.toLaurent (Polynomial.map transform (asPoly x))))
    exact iD_injective.comp (Polynomial.toLaurent_injective.comp
      ((Polynomial.map_injective transform transform_injective).comp (fun _ _ h => h))))

@[simp] private theorem embedFrac_base (f : R) :
    embedFrac (iR f) = iD (embedLaurent f) :=
  IsFractionRing.lift_algebraMap _ _

private noncomputable def yK : K := iR vR / iR wR
private noncomputable def zK : K := iR wR / iR xR
private noncomputable def S : Subalgebra R K := Algebra.adjoin R {yK + zK, yK * zK}
private noncomputable def T : Subalgebra R Local := S.comap (localEmbedding (A := R) pIdeal)

private def uL : D := LaurentPolynomial.C y
private def zL : D := LaurentPolynomial.C w * LaurentPolynomial.T (-1)

@[simp] private theorem embedLaurent_x : embedLaurent xR = LaurentPolynomial.T 1 := by
  simp [embedLaurent, transformPoly]

@[simp] private theorem embedLaurent_w : embedLaurent wR = LaurentPolynomial.C w := by
  simp [embedLaurent, transformPoly]

@[simp] private theorem embedLaurent_v :
    embedLaurent vR = LaurentPolynomial.C (w * y) := by
  simp [embedLaurent, transformPoly]

@[simp] private theorem embedFrac_y : embedFrac yK = iD uL := by
  rw [yK, map_div₀, embedFrac_base, embedFrac_base, embedLaurent_v, embedLaurent_w, map_mul, map_mul]
  apply mul_div_cancel_left₀
  apply (map_ne_zero_iff iD iD_injective).2
  rw [← toLaurent_C, Polynomial.toLaurent_ne_zero]
  simp [w]

@[simp] private theorem embedFrac_z : embedFrac zK = iD zL := by
  rw [zK, map_div₀, embedFrac_base, embedFrac_base, embedLaurent_x, embedLaurent_w,
    zL, map_mul, div_eq_mul_inv]
  congr 1
  apply inv_eq_of_mul_eq_one_left
  rw [← map_mul, ← LaurentPolynomial.T_add]
  norm_num

private def evalCoeffs (f : H →+* H) (a : Polynomial H) : E →+* Polynomial H :=
  eval₂RingHom (Polynomial.C.comp f) a

private def subPoly (f : H →+* H) (a : Polynomial H) : Polynomial E →+* Polynomial H :=
  eval₂RingHom (evalCoeffs f a) X

private def tUnit : (LaurentPolynomial H)ˣ :=
  Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) (by
    rw [← LaurentPolynomial.T_add]
    norm_num)

private def subLaurent (f : H →+* H) (a : Polynomial H) : D →+* LaurentPolynomial H :=
  LaurentPolynomial.eval₂ (Polynomial.toLaurent.comp (evalCoeffs f a)) tUnit

private theorem subLaurent_poly (f : H →+* H) (a : Polynomial H) (p : Polynomial E) :
    subLaurent f a (Polynomial.toLaurent p) = Polynomial.toLaurent (subPoly f a p) := by
  rw [subLaurent, LaurentPolynomial.eval₂_toLaurent]
  simpa [subPoly, tUnit] using (Polynomial.hom_eval₂ p (evalCoeffs f a) Polynomial.toLaurent X).symm

private def rightCoeffs : H →+* H := Polynomial.C.comp (evalZero ℚ)
private abbrev subLeft := subLaurent (RingHom.id H) 0
private abbrev subRight := subLaurent rightCoeffs (C X * X)

private theorem evalZero_subPoly (f : H →+* H) (a : Polynomial H) (p : Polynomial E) :
    evalZero H (subPoly f a p) = eval₂ f (evalZero H a) (evalZero E p) := by
  change evalZero H (p.eval₂ (evalCoeffs f a) X) = _
  rw [Polynomial.hom_eval₂]
  simp only [evalZero, coe_evalRingHom, eval_X]
  rw [eval₂_at_zero]
  rw [coeff_zero_eq_eval_zero]
  simp only [RingHom.comp_apply, evalCoeffs, coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun q => by simp

private theorem ev_left (p : Polynomial E) :
    evalZero H (subPoly (RingHom.id H) 0 p) = evalZero H (evalZero E p) := by
  rw [evalZero_subPoly]
  simp [evalZero, coeff_zero_eq_eval_zero]

private theorem ev_right (p : Polynomial E) :
    evalZero H (subPoly rightCoeffs (C X * X) p) =
      C (evalZero ℚ (evalZero H (evalZero E p))) := by
  rw [evalZero_subPoly]
  simp [evalZero, rightCoeffs, coeff_zero_eq_eval_zero]

private def compatible : Subring D where
  carrier := {d | ∃ p q : Polynomial H, Polynomial.toLaurent p = subLeft d ∧
    Polynomial.toLaurent q = subRight d ∧ evalZero H p = evalZero H q}
  zero_mem' := ⟨0, 0, by simp, by simp, rfl⟩
  one_mem' := ⟨1, 1, by simp, by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨p, q, hp, hq, he⟩ ⟨p', q', hp', hq', he'⟩
    exact ⟨p + p', q + q', by simp [hp, hp'], by simp [hq, hq'], by simp [he, he']⟩
  mul_mem' := by
    rintro a b ⟨p, q, hp, hq, he⟩ ⟨p', q', hp', hq', he'⟩
    exact ⟨p * p', q * q', by simp [hp, hp'], by simp [hq, hq'], by simp [he, he']⟩
  neg_mem' := by
    rintro a ⟨p, q, hp, hq, he⟩
    exact ⟨-p, -q, by simp [hp], by simp [hq], by simp [he]⟩

private theorem transform_eval (p : E) :
    evalZero H (transform p) = C (evalZero ℚ (evalZero H p)) := by
  have heq : (evalZero H).comp transform = Polynomial.C.comp ((evalZero ℚ).comp (evalZero H)) := by
    ext <;> simp [transform, compRingHom, evalZero, Bivariate.swap_X, Bivariate.swap_Y,
      Bivariate.swap_C_C]
  exact RingHom.congr_fun heq p

private theorem base_compatible (r : R) : embedLaurent r ∈ compatible := by
  refine ⟨subPoly (RingHom.id H) 0 (transformPoly r), subPoly rightCoeffs (C X * X) (transformPoly r),
    (subLaurent_poly _ _ _).symm, (subLaurent_poly _ _ _).symm, ?_⟩
  rw [ev_left, ev_right]
  have h : evalZero E (transformPoly r) = transform (evalR r) := by
    simp [transformPoly, evalR, evalZero, ← coeff_zero_eq_eval_zero, coeff_map]
  rw [h, transform_eval]
  simp [evalZero]

@[simp] private theorem left_y : subLeft uL = toLaurent (C (X : H)) := by
  simp [subLaurent, evalCoeffs, uL, y]

@[simp] private theorem right_y : subRight uL = 0 := by
  simp [subLaurent, evalCoeffs, uL, y, rightCoeffs, evalZero]

@[simp] private theorem left_z : subLeft zL = 0 := by
  simp [subLaurent, evalCoeffs, zL, w]

@[simp] private theorem right_z : subRight zL = toLaurent (C (X : H)) := by
  simp only [zL, map_mul, subLaurent, LaurentPolynomial.eval₂_C, RingHom.comp_apply, evalCoeffs,
    coe_eval₂RingHom, w, eval₂_X]
  rw [toLaurent_X]
  have ht : LaurentPolynomial.eval₂ (toLaurent.comp (evalCoeffs rightCoeffs (C X * X))) tUnit
      (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) := by
    change LaurentPolynomial.eval₂ _ tUnit (LaurentPolynomial.T (-(↑(1 : ℕ) : ℤ))) = _
    rw [LaurentPolynomial.eval₂_T_neg_n, pow_one]
    rfl
  change toLaurent (C X) * LaurentPolynomial.T 1 *
    LaurentPolynomial.eval₂ (toLaurent.comp (evalCoeffs rightCoeffs (C X * X))) tUnit
      (LaurentPolynomial.T (-1)) = toLaurent (C X)
  rw [ht, LaurentPolynomial.mul_T_assoc]
  simp

private theorem of_mem_S {r : K} (hr : r ∈ S) :
    ∃ d ∈ compatible, embedFrac r = iD d := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with h | h
    · subst r
      refine ⟨uL + zL, ?_, by simp⟩
      exact ⟨C X, C X, by simp, by simp, rfl⟩
    · have hh : r = yK * zK := Set.mem_singleton_iff.mp h
      subst r
      refine ⟨uL * zL, ?_, by simp⟩
      exact ⟨0, 0, by simp, by simp, rfl⟩
  | algebraMap r => exact ⟨embedLaurent r, base_compatible r, embedFrac_base r⟩
  | add r s _ _ hr hs =>
    obtain ⟨d, hd, he⟩ := hr
    obtain ⟨e, he', hf⟩ := hs
    exact ⟨d + e, compatible.add_mem hd he', by simp [he, hf]⟩
  | mul r s _ _ hr hs =>
    obtain ⟨d, hd, he⟩ := hr
    obtain ⟨e, he', hf⟩ := hs
    exact ⟨d * e, compatible.mul_mem hd he', by simp [he, hf]⟩

private theorem laurent_regular (d : D) (a b : Polynomial E) (hb : b.coeff 0 ≠ 0)
    (h : d * toLaurent b = toLaurent a) : ∃ p, toLaurent p = d ∧ p * b = a := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow d
  have he : q * b = a * X ^ n := Polynomial.toLaurent_injective (by
    rw [map_mul, map_mul, hq, toLaurent_X_pow]
    calc
      d * LaurentPolynomial.T (n : ℤ) * toLaurent b =
          d * toLaurent b * LaurentPolynomial.T (n : ℤ) := by ring
      _ = _ := by rw [h])
  have hnd : ¬ (X : Polynomial E) ∣ b := fun hh => hb (Polynomial.X_dvd_iff.mp hh)
  obtain ⟨p, hp⟩ := Polynomial.prime_X.pow_dvd_of_dvd_mul_left n hnd
    (show X ^ n ∣ b * q by
      rw [mul_comm b, he]
      exact ⟨a, by ring⟩)
  have heq : toLaurent p = d := by
    apply (LaurentPolynomial.isUnit_T (R := E) n).mul_left_inj.mp
    rw [← hq, hp, map_mul, toLaurent_X_pow]
    ring
  exact ⟨p, heq, Polynomial.toLaurent_injective (by rw [map_mul, heq, h])⟩

private theorem constant_at_w0 {d : D} (hd : d ∈ compatible) {p : Polynomial E}
    (hp : toLaurent p = d) : ∃ c : ℚ, evalZero H (evalZero E p) = C c := by
  obtain ⟨a, b, ha, hb, he⟩ := hd
  have ha' : a = subPoly (RingHom.id H) 0 p := Polynomial.toLaurent_injective (by
    rw [ha, ← hp, subLaurent_poly])
  have hb' : b = subPoly rightCoeffs (C X * X) p := Polynomial.toLaurent_injective (by
    rw [hb, ← hp, subLaurent_poly])
  rw [ha', hb', ev_left, ev_right] at he
  exact ⟨_, he⟩

private def reduceBase : R →+* F := iE.comp (transform.comp evalR)

private theorem reduceBase_ne_zero {b : R} (hb : b ∉ pIdeal) : reduceBase b ≠ 0 := by
  exact (map_ne_zero_iff iE iE_injective).2 ((map_ne_zero_iff transform transform_injective).2 hb)

private def resHom {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime] :
    Localization.AtPrime I →ₐ[A] I.ResidueField := IsScalarTower.toAlgHom A _ _

private def liftResidue {A L : Type*} [CommRing A] [Field L] (I : Ideal A) [I.IsPrime]
    (f : A →+* L) (hz : ∀ a ∈ I, f a = 0) (hnz : ∀ a ∉ I, f a ≠ 0) :
    I.ResidueField →+* L :=
  Ideal.ResidueField.lift I f hz (fun a ha => isUnit_iff_ne_zero.mpr (hnz a ha))

@[simp] private theorem liftResidue_base {A L : Type*} [CommRing A] [Field L]
    (I : Ideal A) [I.IsPrime] (f : A →+* L) (hz : ∀ a ∈ I, f a = 0)
    (hnz : ∀ a ∉ I, f a ≠ 0) (a : A) :
    liftResidue I f hz hnz (algebraMap A I.ResidueField a) = f a :=
  Ideal.ResidueField.lift_algebraMap ..

private def reduce :=
  liftResidue (A := R) (L := F) pIdeal reduceBase (by
    intro a ha
    change evalR a = 0 at ha
    simp [reduceBase, ha]) (fun _ hb => reduceBase_ne_zero hb)

private abbrev resAlg := resHom (A := R) pIdeal
private abbrev embedding := localEmbedding (A := R) pIdeal

private def localBase {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime] :
    A →+* Localization.AtPrime I := algebraMap _ _

private abbrev loc := localBase (A := R) pIdeal

private theorem localSurj {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime]
    (t : Localization.AtPrime I) : ∃ a : A, ∃ b : I.primeCompl,
    t * algebraMap A (Localization.AtPrime I) b = algebraMap A (Localization.AtPrime I) a := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj I.primeCompl t
  exact ⟨a, b, h⟩

private def localMk {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime]
    (a : A) (b : I.primeCompl) : Localization.AtPrime I := IsLocalization.mk' _ a b

private theorem localMk_spec {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime]
    (a : A) (b : I.primeCompl) : localMk I a b * algebraMap A (Localization.AtPrime I) b =
    algebraMap A (Localization.AtPrime I) a := IsLocalization.mk'_spec _ _ _

private theorem resHom_base {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime] (a : A) :
    resHom I (localBase I a) = algebraMap A I.ResidueField a := (resHom I).commutes a

private theorem embed_base {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] (a : A) : localEmbedding I (localBase I a) = includeFrac A a :=
  (localEmbedding I).commutes a

private def localReduce {A L : Type*} [CommRing A] [Field L] (I : Ideal A) [I.IsPrime]
    (f : I.ResidueField →+* L) : Localization.AtPrime I →+* L := f.comp (resHom I).toRingHom

private def redLoc := localReduce (A := R) (L := F) pIdeal reduce
private def embLoc := embedFrac.comp embedding.toRingHom

@[simp] private theorem redLoc_base (r : R) : redLoc (loc r) = reduceBase r := by
  change reduce (resAlg (loc r)) = _
  have he := resHom_base (A := R) pIdeal r
  exact (congrArg reduce he).trans (liftResidue_base (A := R) (L := F) pIdeal reduceBase _ _ r)

@[simp] private theorem embLoc_base (r : R) : embLoc (loc r) = iD (toLaurent (transformPoly r)) := by
  change embedFrac (embedding (loc r)) = _
  have h := embed_base (A := R) pIdeal r
  exact (congrArg embedFrac h).trans (embedFrac_base r)

private theorem regular_residue_aux {A : Type*} [CommRing A] (I : Ideal A) [I.IsPrime]
    (atG : Localization.AtPrime I →+* G) (atF : Localization.AtPrime I →+* F)
    (j : A →+* Polynomial E)
    (hG : ∀ r, atG (localBase I r) = iD (toLaurent (j r)))
    (hF : ∀ r, atF (localBase I r) = iE (evalZero E (j r)))
    (hnz : ∀ r ∉ I, (j r).coeff 0 ≠ 0)
    (t : Localization.AtPrime I) (d : D) (hd : d ∈ compatible) (he : atG t = iD d) :
    ∃ f : E, atF t = iE f ∧ ∃ c : ℚ, evalZero H f = C c := by
  obtain ⟨a, b, hfrac⟩ := localSurj I t
  have heq : d * toLaurent (j b) = toLaurent (j a) := by
    apply iD_injective
    have hh := congrArg atG hfrac
    change atG (t * localBase I b) = atG (localBase I a) at hh
    rw [map_mul, he, hG, hG] at hh
    exact (map_mul iD _ _).trans hh
  have hb : (j (b : A)).coeff 0 ≠ 0 := hnz _ b.2
  obtain ⟨p, hp, hmul⟩ := laurent_regular d (j a) (j b) hb heq
  refine ⟨evalZero E p, ?_, constant_at_w0 hd hp⟩
  have hg := congrArg atF hfrac
  change atF (t * localBase I b) = atF (localBase I a) at hg
  rw [map_mul, hF, hF] at hg
  have hp' := congrArg (fun p : Polynomial E => iE (evalZero E p)) hmul
  simp only [map_mul] at hp'
  have hb' : iE (evalZero E (j b)) ≠ 0 := (map_ne_zero_iff iE iE_injective).2 (by
    change (j (b : A)).eval 0 ≠ 0
    rwa [← coeff_zero_eq_eval_zero])
  exact mul_right_cancel₀ hb' (hg.trans hp'.symm)

private theorem transformPoly_zero (r : R) : (transformPoly r).coeff 0 = transform (evalR r) := by
  simp [transformPoly, evalR, evalZero, ← coeff_zero_eq_eval_zero, coeff_map]

private theorem residue_regular {t : Local} (ht : t ∈ T) :
    ∃ f : E, redLoc t = iE f ∧ ∃ c : ℚ, evalZero H f = C c := by
  obtain ⟨d, hd, he⟩ := of_mem_S (r := embedding t) ht
  apply regular_residue_aux (A := R) pIdeal embLoc redLoc transformPoly embLoc_base _ _ t d hd he
  · intro r
    rw [redLoc_base]
    change iE (transform (evalR r)) = iE ((transformPoly r).eval 0)
    rw [← coeff_zero_eq_eval_zero, transformPoly_zero]
  · intro r hr
    rw [transformPoly_zero]
    exact (map_ne_zero_iff transform transform_injective).2 hr

private theorem w_not_mem : wR ∉ pIdeal := by
  change evalR wR ≠ 0
  simp [evalR, evalZero]

private theorem w_mem_S (n : ℕ) : iR wR * yK ^ n ∈ S := by
  have hw : iR wR ≠ 0 := (map_ne_zero_iff iR (includeFrac_inj R)).2 wR_ne_zero
  have h₀ : iR wR * yK ^ 0 ∈ S := by
    rw [pow_zero, mul_one]
    exact S.algebraMap_mem wR
  have h₁ : iR wR * yK ^ 1 ∈ S := by
    rw [pow_one, yK, mul_comm (iR wR), div_mul_cancel₀ _ hw]
    exact S.algebraMap_mem vR
  have hadd : yK + zK ∈ S := Algebra.subset_adjoin (by simp)
  have hmul : yK * zK ∈ S := Algebra.subset_adjoin (by simp)
  induction n using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more n hn hn' =>
    have h : iR wR * yK ^ (n + 2) =
        (yK + zK) * (iR wR * yK ^ (n + 1)) - yK * zK * (iR wR * yK ^ n) := by
      simp only [pow_succ]
      ring
    rw [h, sub_eq_add_neg, ← neg_one_mul]
    have hneg : (-1 : K) ∈ S := by
      rw [← map_one iR, ← map_neg]
      exact S.algebraMap_mem (-1)
    exact S.add_mem (S.mul_mem hadd hn') (S.mul_mem hneg (S.mul_mem hmul hn))

private theorem map_localMk {A L : Type*} [CommRing A] [CommRing L] (I : Ideal A)
    [I.IsPrime] (f : Localization.AtPrime I →+* L) (a : A) (b : I.primeCompl) :
    f (localMk I a b) * f (localBase I b) = f (localBase I a) := by
  rw [← map_mul]
  exact congrArg f (localMk_spec I a b)

private theorem residue_contains (n : ℕ) :
    ∃ t ∈ T, redLoc t = iE (w * y ^ n) := by
  let d : pIdeal.primeCompl := ⟨wR ^ n, pow_mem w_not_mem n⟩
  let t := localMk (A := R) pIdeal (wR * vR ^ n) d
  have hw : iR wR ≠ 0 := (map_ne_zero_iff iR (includeFrac_inj R)).2 wR_ne_zero
  have htK : embedding t = iR wR * yK ^ n := by
    have h := map_localMk (A := R) (L := K) pIdeal embedding.toRingHom (wR * vR ^ n) d
    change embedding t * embedding (loc (wR ^ n)) = embedding (loc (wR * vR ^ n)) at h
    rw [embed_base (A := R), embed_base (A := R), map_pow, map_mul, map_pow] at h
    apply mul_right_cancel₀ (pow_ne_zero n hw)
    rw [h, yK, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hw)]
  refine ⟨t, ?_, ?_⟩
  · change embedding t ∈ S
    rw [htK]
    exact w_mem_S n
  · have h := map_localMk (A := R) (L := F) pIdeal redLoc (wR * vR ^ n) d
    change redLoc t * redLoc (loc (wR ^ n)) = redLoc (loc (wR * vR ^ n)) at h
    rw [redLoc_base, redLoc_base, map_pow, map_mul, map_pow] at h
    have hwF : reduceBase wR = iE w := by simp [reduceBase, evalR, evalZero]
    have hvF : reduceBase vR = iE (w * y) := by simp [reduceBase, evalR, evalZero]
    rw [hwF, hvF] at h
    have hw' : iE w ≠ 0 := (map_ne_zero_iff iE iE_injective).2 (show w ≠ 0 by simp [w])
    apply mul_right_cancel₀ (pow_ne_zero n hw')
    rw [h]
    simp only [map_mul, map_pow, mul_pow]
    ring

private theorem coeff_mul_at_one (a b : E) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

private theorem not_fg_of_coefficients (U : Subalgebra ℚ E)
    (hzero : ∀ p ∈ U, ∃ c : ℚ, p.coeff 0 = C c)
    (hpow : ∀ n : ℕ, w * y ^ n ∈ U) : ¬ U.FG := by
  rintro ⟨g, hg⟩
  let N := g.sup fun p => (p.coeff 1).natDegree
  have vanishes : ∀ p ∈ U, (p.coeff 1).coeff (N + 1) = 0 := by
    intro p hp
    rw [← hg] at hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (Finset.le_sup (f := fun p : E => (p.coeff 1).natDegree) hp))
    | algebraMap c => simp [Polynomial.algebraMap_apply]
    | add p q _ _ hp hq => simp [hp, hq]
    | mul p q hp hq hp' hq' =>
      obtain ⟨c, hc⟩ := hzero p (hg ▸ hp)
      obtain ⟨d, hd⟩ := hzero q (hg ▸ hq)
      rw [coeff_mul_at_one, hc, hd, mul_comm (p.coeff 1) (C d)]
      simp [hp', hq']
  have h := vanishes _ (hpow (N + 1))
  rw [w, y, ← Polynomial.C_pow, coeff_X_mul, coeff_C_zero, coeff_X_pow_self] at h
  exact one_ne_zero h

private theorem residue_fg_of_fg {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] (U : Subalgebra A (Localization.AtPrime I))
    (h : U.FG) : residueFG I U := by
  have h' : Algebra.FiniteType A (imageInResidue I U) :=
    (Subalgebra.fg_iff_finiteType _).mp (h.map (resHom I))
  exact (Subalgebra.fg_iff_finiteType _).mpr (Algebra.FiniteType.of_restrictScalars_finiteType A _ _)

private def reduceAlg : Residue →ₐ[ℚ] F := reduce.toRatAlgHom
private def includeAlg : E →ₐ[ℚ] F := iE.toRatAlgHom

private def residueImageRat {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (I : Ideal A) [I.IsPrime] (U : Subalgebra A (Localization.AtPrime I)) :
    Subalgebra ℚ I.ResidueField := (U.map (resHom I)).restrictScalars ℚ

private theorem residueImageRat_fg {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] (I : Ideal A) [I.IsPrime] (U : Subalgebra A (Localization.AtPrime I))
    (h : residueFG I U) : (residueImageRat I U).FG := by
  have h' : Algebra.FiniteType (A ⧸ I) (imageInResidue I U) :=
    (Subalgebra.fg_iff_finiteType _).mp h
  have h'' : Algebra.FiniteType ℚ (imageInResidue I U) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ (A ⧸ I)) h'
  exact (Subalgebra.fg_iff_finiteType _).mpr h''

private theorem residue_not_fg_aux {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] [Algebra.FiniteType ℚ A] (I : Ideal A) [I.IsPrime]
    (T : Subalgebra A (Localization.AtPrime I)) (ρ : I.ResidueField →ₐ[ℚ] F)
    (hregular : ∀ {t}, t ∈ T → ∃ f : E, ρ (resHom I t) = iE f ∧
      ∃ c : ℚ, evalZero H f = C c)
    (hcontains : ∀ n : ℕ, ∃ t ∈ T, ρ (resHom I t) = iE (w * y ^ n)) : ¬ residueFG I T := by
  intro h
  let V := (residueImageRat I T).map ρ
  let U := V.comap includeAlg
  have hV : V.FG := (residueImageRat_fg I T h).map ρ
  have memV {b : F} : b ∈ V ↔ ∃ t ∈ T, ρ (resHom I t) = b := by
    constructor
    · rintro ⟨z, ⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ht, hz⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨resHom I t, ⟨t, ht, rfl⟩, rfl⟩
  have hEq : U.map includeAlg = V := by
    ext b
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hb
      obtain ⟨t, ht, hr⟩ := memV.mp hb
      obtain ⟨f, hf, _⟩ := hregular ht
      have he : includeAlg f = b := hf.symm.trans hr
      exact ⟨f, (show includeAlg f ∈ V by rwa [he]), he⟩
  have hU : U.FG := Subalgebra.fg_of_fg_map _ _ iE_injective (hEq.symm ▸ hV)
  refine not_fg_of_coefficients U ?_ ?_ hU
  · intro p hp
    obtain ⟨t, ht, hr⟩ := memV.mp (show includeAlg p ∈ V from hp)
    obtain ⟨f, hf, ⟨c, hc⟩⟩ := hregular ht
    have he : f = p := iE_injective (hf.symm.trans hr)
    exact ⟨c, by simpa [he, evalZero, coeff_zero_eq_eval_zero] using hc⟩
  · intro n
    exact memV.mpr (hcontains n)

private theorem residue_not_fg : ¬ residueFG (A := R) pIdeal T :=
  residue_not_fg_aux (A := R) pIdeal T reduceAlg (fun ht => residue_regular ht) residue_contains

end OMA.S_mo_133791

open OMA.S_mo_133791 in
theorem OMA.solution : type_of% @OMA.S_mo_133791.main := by
  classical
  refine ⟨inferInstance, inferInstance, pIdeal, inferInstance, S, ?_, ?_, residue_not_fg⟩
  · exact ⟨{yK + zK, yK * zK}, by simp [S]⟩
  · exact fun h => residue_not_fg (residue_fg_of_fg (A := R) pIdeal T h)
