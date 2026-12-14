import OMAStatements.S_mo_190557
import Mathlib

open Polynomial OMA.S_mo_190557

/-- Reduction of coefficients mod 2. -/
private noncomputable def red : HahnSeries ℚ ℤ →+* HahnSeries ℚ (ZMod 2) where
  toFun y := y.map (Int.castRingHom (ZMod 2)).toNonUnitalRingHom
  map_one' := by
    ext g
    by_cases h : g = 0 <;> simp [h, HahnSeries.coeff_one]
    exact map_one (Int.castRingHom (ZMod 2))
  map_mul' _ _ := HahnSeries.map_mul (Int.castRingHom (ZMod 2)).toNonUnitalRingHom
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp

private noncomputable def emb : LaurentSeries ℤ →+* HahnSeries ℚ ℤ :=
  HahnSeries.embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective (fun _ _ => Int.cast_le)

private noncomputable def φ : LaurentSeries ℤ →+* HahnSeries ℚ (ZMod 2) := red.comp emb

private noncomputable def τ : HahnSeries ℚ (ZMod 2) := HahnSeries.single (1 / 2 : ℚ) 1

private lemma emb_x : emb x = HahnSeries.single (1 : ℚ) (1 : ℤ) := by
  show HahnSeries.embDomain _ _ = _
  rw [x, HahnSeries.embDomain_single]
  rfl

private lemma red_single (q : ℚ) (a : ℤ) :
    red (HahnSeries.single q a) = HahnSeries.single q (a : ZMod 2) := by
  ext g
  by_cases h : g = q <;> simp [red, h, HahnSeries.coeff_single]
  rfl

private lemma hφx : φ x = τ ^ 2 := by
  rw [φ, RingHom.comp_apply, emb_x, red_single, τ, sq, HahnSeries.single_mul_single]
  norm_num

private lemma ττ : τ + τ = 0 := by
  ext g
  simp only [τ, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split_ifs <;> decide

private abbrev D := TrivSqZeroExt (HahnSeries ℚ (ZMod 2)) (HahnSeries ℚ (ZMod 2))

private noncomputable instance algD : Algebra (LaurentSeries ℤ) D :=
  ((TrivSqZeroExt.inlHom (HahnSeries ℚ (ZMod 2)) (HahnSeries ℚ (ZMod 2))).comp φ).toAlgebra

private lemma algD_x : algebraMap (LaurentSeries ℤ) D x = TrivSqZeroExt.inl (τ ^ 2) := by
  rw [← hφx]; rfl

private noncomputable def lift (s : D) (hs : s ^ 2 = TrivSqZeroExt.inl (τ ^ 2)) :
    AdjoinRoot (X ^ 2 - C x) →ₐ[LaurentSeries ℤ] D :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C x) (Algebra.ofId (LaurentSeries ℤ) D) s (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    rw [hs]
    erw [algD_x]
    exact sub_self _)

private lemma s1sq : (TrivSqZeroExt.inl τ : D) ^ 2 = TrivSqZeroExt.inl (τ ^ 2) := by
  rw [sq, sq, TrivSqZeroExt.inl_mul]

private lemma s2sq : (TrivSqZeroExt.inl τ + TrivSqZeroExt.inr 1 : D) ^ 2 =
    TrivSqZeroExt.inl (τ ^ 2) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [sq]
  · simp [sq, TrivSqZeroExt.snd_mul, ττ]

theorem OMA.solution : type_of% @OMA.S_mo_190557.main := by
  intro H
  let I : Ideal D := RingHom.ker (TrivSqZeroExt.fstHom (HahnSeries ℚ (ZMod 2)) (HahnSeries ℚ (ZMod 2)) (HahnSeries ℚ (ZMod 2)))
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    simp only [I, RingHom.mem_ker, TrivSqZeroExt.fstHom_apply] at ha hb
    rw [Ideal.mem_bot]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [ha]
    · simp [TrivSqZeroExt.snd_mul, ha, hb]
  let f1 := lift _ s1sq
  let f2 := lift _ s2sq
  have heq : (Ideal.Quotient.mkₐ (LaurentSeries ℤ) I).comp f1 =
      (Ideal.Quotient.mkₐ (LaurentSeries ℤ) I).comp f2 := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, f1, f2, lift, AdjoinRoot.liftAlgHom_root,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    simp [I, RingHom.mem_ker]
  have h12 := Algebra.FormallyUnramified.comp_injective I hI heq
  have := congrArg (fun f => TrivSqZeroExt.snd (f (AdjoinRoot.root _))) h12
  simp [f1, f2, lift, AdjoinRoot.liftAlgHom_root] at this
