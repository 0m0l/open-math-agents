import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2
import Mathlib.RingTheory.LaurentSeries

/-!
# Descent of Milnor symbol bounds along a coordinate

The (0, 1) entry of the matrix representation is the tame residue. Prepending
one uniformizer to a class from the coefficient field gives a section of the
residue. The expansion of a symbol contributes one term for each slot.

The coordinate descent is due to the plan in @perturbedmuffin's reduction.
See Milnor, *Algebraic K-theory and quadratic forms* (1970), §2, for the residue.
-/

-- Credit: @nixhound

namespace OMA.CoordinateResidue

noncomputable section

open MilnorK
open scoped LaurentSeries

section MilnorMaps

variable {F E A : Type*} [Field F] [Field E] [Ring A]

private def extendSymbols (p : ℕ) (f : Additive Eˣ →+ A)
    (hf : ∀ a b : Eˣ, (a : E) + b = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hp : (p : A) = 0) : MilnorK E p →+* A :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ f.toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b hab =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_zero,
        TensorAlgebra.lift_ι_apply]
      exact hf a b hab
    | natCast => simpa using hp⟩

private lemma extendSymbols_of {p : ℕ} (f : Additive Eˣ →+ A) (hf) (hp)
    (a : Eˣ) : extendSymbols p f hf hp (of p a) = f (Additive.ofMul a) := by
  simp [extendSymbols, of, RingQuot.lift_mkRingHom_apply]

private def restrictSymbols (p : ℕ) (f : F →+* E) : MilnorK F p →+* MilnorK E p :=
  extendSymbols p ((ofHom p).comp (Units.map f.toMonoidHom).toAdditive) (by
    intro a b hab
    apply of_mul_of_eq_zero
    simpa using congrArg f hab) (natCast_eq_zero p)

private lemma restrictSymbols_of {p : ℕ} (f : F →+* E) (a : Fˣ) :
    restrictSymbols p f (of p a) = of p (Units.map f.toMonoidHom a) := by
  unfold restrictSymbols
  exact extendSymbols_of _ _ _ a

private lemma restrictSymbols_symbol {p n : ℕ} (f : F →+* E) (a : Fin n → Fˣ) :
    restrictSymbols p f (symbol p a) = symbol p (fun i => Units.map f.toMonoidHom (a i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [symbol_succ, map_mul, restrictSymbols_of, ih]

private lemma symbol_zpow {p : ℕ} (a : Fˣ) (z : ℤ) :
    of p (a ^ z) = z • of p a := by
  change ofHom p (Additive.ofMul (a ^ z)) = z • ofHom p (Additive.ofMul a)
  rw [ofMul_zpow, map_zsmul]

private lemma neg_mul_K {p : ℕ} (a b : MilnorK F p) : -a * b = -(a * b) :=
  neg_mul a b

private lemma of_mul_self {p : ℕ} (halg : of p (-1 : Fˣ) = 0) (a : Fˣ) :
    of p a * of p a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have hval : (a : F) ≠ 1 := fun h => ha (Units.ext h)
  let b := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr hval.symm)
  have hc : (a : F)⁻¹ ≠ 1 := by
    intro h
    apply hval
    simpa using congrArg Inv.inv h
  let c := Units.mk0 (1 - (a : F)⁻¹) (sub_ne_zero.mpr hc.symm)
  have hb : (a : F) + b = 1 := by change (a : F) + (1 - (a : F)) = 1; ring
  have hd : (↑(a⁻¹) : F) + c = 1 := by
    simp [c, Units.val_inv_eq_inv_val]
  have he : b = (-1 : Fˣ) * a * c := by
    apply Units.ext
    change 1 - (a : F) = -1 * (a : F) * (1 - (a : F)⁻¹)
    field_simp [a.ne_zero]
    ring
  have h1 := of_mul_of_eq_zero p a b hb
  have h2 := of_mul_of_eq_zero p a⁻¹ c hd
  rw [of_inv] at h2
  have h2' : of p a * of p c = 0 := by
    have hn : -(of p a * of p c) = 0 := (neg_mul_K _ _).symm.trans h2
    exact neg_eq_zero.mp hn
  rw [he, of_mul, of_mul, halg, zero_add, mul_add, h2', add_zero] at h1
  exact h1

end MilnorMaps

private def tri {A : Type*} [Ring A] (a v : A) : Matrix (Fin 2) (Fin 2) A :=
  !![-a, v; 0, a]

private lemma tri_mul_eq_zero {A : Type*} [Ring A] {a b d e : A}
    (hab : a * b = 0) (hde : d * b = a * e) : tri a d * tri b e = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_two, hab, hde]

section LaurentResidue

variable {F : Type*} [Field F]

private def angular (u : F⸨X⸩ˣ) : Fˣ :=
  Units.mk0 (u : F⸨X⸩).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr u.ne_zero)

private lemma angular_one : angular (1 : F⸨X⸩ˣ) = 1 := by
  apply Units.ext
  exact HahnSeries.leadingCoeff_one

private lemma angular_mul (a b : F⸨X⸩ˣ) : angular (a * b) = angular a * angular b := by
  apply Units.ext
  exact HahnSeries.leadingCoeff_mul_of_ne_zero (mul_ne_zero (angular a).ne_zero (angular b).ne_zero)

private def residueGenerators (p : ℕ) : Additive (F⸨X⸩ˣ) →+ Matrix (Fin 2) (Fin 2) (MilnorK F p) where
  toFun x := tri (of p (angular x.toMul)) ((x.toMul : F⸨X⸩).order : ℤ)
  map_zero' := by
    change tri (of p (angular (1 : F⸨X⸩ˣ))) _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tri, angular_one]
  map_add' x y := by
    change tri (of p (angular (x.toMul * y.toMul))) (↑((↑(x.toMul * y.toMul) : F⸨X⸩).order)) = _
    rw [angular_mul, of_mul, Units.val_mul, HahnSeries.order_mul x.toMul.ne_zero y.toMul.ne_zero, Int.cast_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tri, add_comm]

private lemma orderTop_coe (u : F⸨X⸩ˣ) :
    (u : F⸨X⸩).orderTop = ((u : F⸨X⸩).order : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero u.ne_zero).symm

private lemma residueGenerators_steinberg {p : ℕ} (hneg : of p (-1 : Fˣ) = 0)
    (a b : F⸨X⸩ˣ) (hab : (a : F⸨X⸩) + b = 1) :
    residueGenerators p (Additive.ofMul a) * residueGenerators p (Additive.ofMul b) = 0 := by
  change tri (of p (angular a)) (↑((a : F⸨X⸩).order)) *
    tri (of p (angular b)) (↑((b : F⸨X⸩).order)) = 0
  have first {x y : F⸨X⸩ˣ} (hs : (x : F⸨X⸩) + y = 1)
      (hlt : (x : F⸨X⸩).order < (y : F⸨X⸩).order) :
      (x : F⸨X⸩).order = 0 ∧ angular x = 1 := by
    have hl : (x : F⸨X⸩).orderTop < (y : F⸨X⸩).orderTop := by
      simpa only [orderTop_coe, WithTop.coe_lt_coe] using hlt
    have ho := HahnSeries.orderTop_add_eq_left hl
    have hc := HahnSeries.leadingCoeff_add_eq_left hl
    rw [hs, HahnSeries.orderTop_one, orderTop_coe] at ho
    rw [hs, HahnSeries.leadingCoeff_one] at hc
    refine ⟨?_, Units.ext hc.symm⟩
    exact WithTop.coe_inj.mp ho.symm
  rcases lt_trichotomy (a : F⸨X⸩).order (b : F⸨X⸩).order with h | h | h
  · obtain ⟨hv, hc⟩ := first hab h
    apply tri_mul_eq_zero <;> simp [hv, hc]
  · have hsum : (angular a : F) + angular b = if (a : F⸨X⸩).order = 0 then 1 else 0 := by
      change (a : F⸨X⸩).leadingCoeff + (b : F⸨X⸩).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← HahnSeries.coeff_add,
        hab, HahnSeries.coeff_one]
      by_cases hz : (a : F⸨X⸩).order = 0 <;> simp [hz]
    by_cases hz : (a : F⸨X⸩).order = 0
    · have h0 := h.symm.trans hz
      apply tri_mul_eq_zero
      · exact of_mul_of_eq_zero p _ _ (by simpa [hz] using hsum)
      · simp [hz, h0]
    · have hu : angular b = (-1 : Fˣ) * angular a := by
        apply Units.ext
        change (angular b : F) = -1 * (angular a : F)
        have : (angular a : F) + angular b = 0 := by simpa [hz] using hsum
        linear_combination this
      have hs : of p (angular b) = of p (angular a) := by rw [hu, of_mul, hneg, zero_add]
      rw [hs, ← h]
      exact tri_mul_eq_zero (of_mul_self hneg _) (Int.cast_commute _ _).eq
  · obtain ⟨hv, hc⟩ := first (add_comm (a : F⸨X⸩) b ▸ hab) h
    apply tri_mul_eq_zero <;> simp [hv, hc]

private def tame {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) :
    MilnorK F⸨X⸩ p →+* Matrix (Fin 2) (Fin 2) (MilnorK F p) :=
  extendSymbols p (residueGenerators p) (residueGenerators_steinberg hneg) (by
    ext i j
    simp [Matrix.natCast_apply, apply_ite ((↑) : ℕ → MilnorK F p)])

private lemma tame_of {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) (a : F⸨X⸩ˣ) :
    tame hneg (of p a) = tri (of p (angular a)) (↑((a : F⸨X⸩).order)) := by
  rw [tame, extendSymbols_of]
  rfl

private def residue {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) :
    MilnorK F⸨X⸩ p →+ MilnorK F p where
  toFun x := tame hneg x 0 1
  map_zero' := by simp
  map_add' x y := by simp

private def specialize {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) (x : MilnorK F⸨X⸩ p) :
    MilnorK F p := tame hneg x 1 1

private lemma residue_of {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) (a : F⸨X⸩ˣ) :
    residue hneg (of p a) = ↑((a : F⸨X⸩).order) := by
  change tame hneg (of p a) 0 1 = _
  rw [tame_of]
  rfl

private lemma residue_mul {p : ℕ} (hneg : of p (-1 : Fˣ) = 0) (a : F⸨X⸩ˣ)
    (x : MilnorK F⸨X⸩ p) :
    residue hneg (of p a * x) = (a : F⸨X⸩).order • specialize hneg x - of p (angular a) * residue hneg x := by
  change tame hneg (of p a * x) 0 1 = _
  simp [map_mul, tame_of, Matrix.mul_apply, Fin.sum_univ_two, tri, specialize,
    residue, zsmul_eq_mul, sub_eq_add_neg, add_comm, neg_mul_K]

private lemma specialize_symbol {p n : ℕ} (hneg : of p (-1 : Fˣ) = 0)
    (x : Fin n → F⸨X⸩ˣ) :
    specialize hneg (symbol p x) = symbol p (fun i => angular (x i)) := by
  induction n with
  | zero => simp [specialize]
  | succ n ih =>
    simp [specialize, symbol_succ, map_mul, tame_of, tri, Matrix.mul_apply, Fin.sum_univ_two] at ih ⊢
    rw [ih]

private lemma symbol_first_zpow {p n : ℕ} (s : Fin (n + 1) → Fˣ) (z : ℤ) :
    symbol p (Fin.cons (s 0 ^ z) (Fin.tail s)) = z • symbol p s := by
  simp [symbol_succ, symbol_zpow, zsmul_eq_mul, mul_assoc, Fin.tail]

private lemma residue_symbol {p : ℕ} (hneg : of p (-1 : Fˣ) = 0)
    (n : ℕ) (s : Fin (n + 2) → F⸨X⸩ˣ) :
    ∃ t : Fin (n + 2) → Fin (n + 1) → Fˣ, residue hneg (symbol p s) = ∑ i, symbol p (t i) := by
  induction n with
  | zero =>
    let x := s 0
    let y := s 1
    let t : Fin 2 → Fin 1 → Fˣ := fun i _ =>
      if i = 0 then angular y ^ (x : F⸨X⸩).order else angular x ^ (-(y : F⸨X⸩).order)
    refine ⟨t, ?_⟩
    rw [Fin.sum_univ_two, symbol_succ, residue_mul, specialize_symbol]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [symbol_one, residue_of, t, if_neg hne]
    change (x : F⸨X⸩).order • of p (angular y) - of p (angular x) * ↑((y : F⸨X⸩).order) =
      of p (angular y ^ (x : F⸨X⸩).order) + of p (angular x ^ (-(y : F⸨X⸩).order))
    rw [symbol_zpow, symbol_zpow, neg_zsmul, sub_eq_add_neg, zsmul_eq_mul (of p (angular x)),
      (Int.cast_commute ((y : F⸨X⸩).order) (of p (angular x))).eq]
  | succ n ih =>
    let u : Fin (n + 2) → Fˣ := fun i => angular (s i.succ)
    let z := (s 0 : F⸨X⸩).order
    obtain ⟨t, ht⟩ := ih (fun i => s i.succ)
    refine ⟨Fin.cons (Fin.cons (u 0 ^ z) (Fin.tail u))
      (fun i => Fin.cons (angular (s 0))⁻¹ (t i)), ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, symbol_first_zpow, symbol_succ, residue_mul,
      specialize_symbol, ht, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.cons_succ, symbol_succ, Fin.cons_zero, of_inv, neg_mul_K]

end LaurentResidue

section Coordinates

private abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℂ
private abbrev Coord (m : ℕ) := MvRatFunc (Fin m) ℂ

private def constants (m : ℕ) : Coord m →+* Coord (m + 1) :=
  IsFractionRing.lift (K := Coord m) (L := Coord (m + 1))
    (g := (algebraMap (Poly (m + 1)) (Coord (m + 1))).comp
      (MvPolynomial.rename Fin.succ).toRingHom)
    ((IsFractionRing.injective (Poly (m + 1)) (Coord (m + 1))).comp
      (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m)))

private lemma constants_poly (m : ℕ) (f : Poly m) :
    constants m (algebraMap (Poly m) (Coord m) f) =
      algebraMap (Poly (m + 1)) (Coord (m + 1)) (MvPolynomial.rename Fin.succ f) :=
  IsFractionRing.lift_algebraMap _ f

private def widePoly (m : ℕ) : Poly (m + 1) →+* Polynomial (Coord m) :=
  (Polynomial.mapRingHom (algebraMap (Poly m) (Coord m))).comp
    (MvPolynomial.finSuccEquiv ℂ m).toRingHom

private lemma widePoly_rename (m : ℕ) (f : Poly m) :
    widePoly m (MvPolynomial.rename Fin.succ f) = Polynomial.C (algebraMap _ _ f) := by
  have h : (widePoly m).comp (MvPolynomial.rename Fin.succ).toRingHom =
      Polynomial.C.comp (algebraMap (Poly m) (Coord m)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [widePoly, MvPolynomial.finSuccEquiv_apply]
    · intro i
      simp [widePoly, MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun h f

private def toSeries (m : ℕ) : Coord (m + 1) →+* (Coord m)⸨X⸩ :=
  IsFractionRing.lift (K := Coord (m + 1)) (L := (Coord m)⸨X⸩)
    (g := (algebraMap (Polynomial (Coord m)) (Coord m)⸨X⸩).comp (widePoly m))
    ((Polynomial.algebraMap_hahnSeries_injective ℤ).comp
      ((Polynomial.map_injective _ (IsFractionRing.injective (Poly m) (Coord m))).comp
        (MvPolynomial.finSuccEquiv ℂ m).injective))

private lemma toSeries_poly (m : ℕ) (f : Poly (m + 1)) :
    toSeries m (algebraMap (Poly (m + 1)) (Coord (m + 1)) f) =
      algebraMap (Polynomial (Coord m)) (Coord m)⸨X⸩ (widePoly m f) := by
  exact IsFractionRing.lift_algebraMap _ f

private lemma toSeries_constants (m : ℕ) : (toSeries m).comp (constants m) = HahnSeries.C := by
  apply IsFractionRing.ringHom_ext (A := Poly m) (K := Coord m) (L := (Coord m)⸨X⸩)
  intro f
  rw [RingHom.comp_apply, constants_poly, toSeries_poly, widePoly_rename]
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

private def coordinate (m : ℕ) : (Coord (m + 1))ˣ :=
  Units.mk0 (algebraMap (Poly (m + 1)) (Coord (m + 1)) (MvPolynomial.X 0))
    (by
      intro h
      apply MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin (m + 1))
      apply IsFractionRing.injective (Poly (m + 1)) (Coord (m + 1))
      simpa only [map_zero] using h)

private lemma toSeries_coordinate (m : ℕ) :
    toSeries m (coordinate m : Coord (m + 1)) = HahnSeries.single (1 : ℤ) 1 := by
  rw [coordinate, Units.val_mk0, toSeries_poly]
  have h : widePoly m (MvPolynomial.X 0) = Polynomial.X := by
    simp [widePoly, MvPolynomial.finSuccEquiv_X_zero]
  rw [h, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

private lemma order_angular_const {F : Type*} [Field F] (a : Fˣ) :
    let x := Units.map (HahnSeries.C : F →+* F⸨X⸩).toMonoidHom a
    (x : F⸨X⸩).order = 0 ∧ angular x = a := by
  refine ⟨HahnSeries.order_C, ?_⟩
  apply Units.ext
  change (HahnSeries.C (a : F) : F⸨X⸩).leadingCoeff = _
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_C, HahnSeries.C_apply, HahnSeries.coeff_single_same]

private lemma order_angular_coordinate (m : ℕ) :
    let a := Units.map (toSeries m).toMonoidHom (coordinate m)
    (a : (Coord m)⸨X⸩).order = 1 ∧ angular a = 1 := by
  have h := toSeries_coordinate m
  change (toSeries m (coordinate m : Coord (m + 1))).order = 1 ∧ _
  have ho : (toSeries m (coordinate m : Coord (m + 1))).order = 1 := by
    rw [h, HahnSeries.order_single one_ne_zero]
  refine ⟨ho, Units.ext ?_⟩
  change (toSeries m (coordinate m : Coord (m + 1))).leadingCoeff = 1
  rw [HahnSeries.leadingCoeff_eq, ho, h, HahnSeries.coeff_single_same]

private lemma of_neg_one (m p : ℕ) (hp : 0 < p) : of p (-1 : (Coord m)ˣ) = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hp
  have hr0 : r ≠ 0 := by
    intro h
    simp [h, zero_pow hp.ne'] at hr
  let r' := Units.mk0 r hr0
  have hunit : r' ^ p = (-1 : ℂˣ) := by
    apply Units.ext
    exact hr
  have h : (Units.map (algebraMap ℂ (Coord m)).toMonoidHom r') ^ p = (-1 : (Coord m)ˣ) := by
    rw [← map_pow, hunit]
    apply Units.ext
    simp
  rw [← h, of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul]

private def liftClass (m p : ℕ) : MilnorK (Coord m) p →+ MilnorK (Coord (m + 1)) p where
  toFun x := of p (coordinate m) * restrictSymbols p (constants m) x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private def descendClass (m p : ℕ) (hneg : of p (-1 : (Coord m)ˣ) = 0) :
    MilnorK (Coord (m + 1)) p →+ MilnorK (Coord m) p :=
  (residue hneg).comp (restrictSymbols p (toSeries m)).toAddMonoidHom

private lemma liftClass_symbol {m p n : ℕ} (s : Fin n → (Coord m)ˣ) :
    liftClass m p (symbol p s) =
      symbol p (Fin.cons (coordinate m) (fun i => Units.map (constants m).toMonoidHom (s i))) := by
  change of p (coordinate m) * restrictSymbols p (constants m) (symbol p s) = _
  rw [restrictSymbols_symbol, symbol_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

private lemma liftClass_mem {m p n : ℕ} {x : MilnorK (Coord m) p}
    (hx : x ∈ grade (Coord m) p n) : liftClass m p x ∈ grade (Coord (m + 1)) p (n + 1) := by
  refine AddSubgroup.closure_induction (p := fun y _ => liftClass m p y ∈ grade _ p (n + 1))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    rw [liftClass_symbol]
    exact symbol_mem_grade _ p _
  · simp
  · intro a b _ _ ha hb
    simpa only [map_add] using (grade (Coord (m + 1)) p (n + 1)).add_mem ha hb
  · intro a _ ha
    simpa only [map_neg] using (grade (Coord (m + 1)) p (n + 1)).neg_mem ha

private lemma angular_constants {m : ℕ} (a : (Coord m)ˣ) :
    angular (Units.map (toSeries m).toMonoidHom (Units.map (constants m).toMonoidHom a)) = a := by
  have h : Units.map (toSeries m).toMonoidHom (Units.map (constants m).toMonoidHom a) =
      Units.map (HahnSeries.C : Coord m →+* (Coord m)⸨X⸩).toMonoidHom a := by
    apply Units.ext
    exact RingHom.congr_fun (toSeries_constants m) (a : Coord m)
  rw [h]
  exact (order_angular_const a).2

private lemma descend_lift_symbol {m p n : ℕ} (hneg : of p (-1 : (Coord m)ˣ) = 0)
    (s : Fin n → (Coord m)ˣ) : descendClass m p hneg (liftClass m p (symbol p s)) = symbol p s := by
  change residue hneg (restrictSymbols p (toSeries m) (liftClass m p (symbol p s))) = _
  rw [liftClass_symbol, restrictSymbols_symbol, symbol_succ, residue_mul, specialize_symbol]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h := order_angular_coordinate m
  rw [h.1, h.2, of_one, zero_mul, sub_zero, one_zsmul]
  simp only [angular_constants]

private lemma descend_lift {m p n : ℕ} (hneg : of p (-1 : (Coord m)ˣ) = 0)
    {x : MilnorK (Coord m) p} (hx : x ∈ grade (Coord m) p n) :
    descendClass m p hneg (liftClass m p x) = x := by
  refine AddSubgroup.closure_induction (p := fun y _ => descendClass m p hneg (liftClass m p y) = y)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    exact descend_lift_symbol hneg s
  · simp
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb]
  · intro a _ ha
    simp only [map_neg, ha]

private lemma descend_symbol {m p : ℕ} (hneg : of p (-1 : (Coord m)ˣ) = 0)
    (n : ℕ) (s : Fin (n + 2) → (Coord (m + 1))ˣ) :
    ∃ t : Fin (n + 2) → Fin (n + 1) → (Coord m)ˣ,
      descendClass m p hneg (symbol p s) = ∑ i, symbol p (t i) := by
  change ∃ t : Fin (n + 2) → Fin (n + 1) → (Coord m)ˣ,
    residue hneg (restrictSymbols p (toSeries m) (symbol p s)) = ∑ i, symbol p (t i)
  rw [restrictSymbols_symbol]
  exact residue_symbol hneg n _

private theorem descent (m n p B : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hB : B ∈ symbolLengthBounds (Coord (m + 1)) p (n + 1)) :
    (n + 1) * B ∈ symbolLengthBounds (Coord m) p n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  intro x hx
  let hneg := of_neg_one m p hp.pos
  obtain ⟨k, hk, s, hs⟩ := hB (liftClass m p x) (liftClass_mem hx)
  have hEach (i : Fin k) := descend_symbol hneg n (s i)
  choose t ht using hEach
  let e : Fin k × Fin (n + 2) ≃ Fin (k * (n + 2)) := finProdFinEquiv
  have h := congrArg (descendClass m p hneg) hs
  rw [descend_lift hneg hx, map_sum] at h
  refine ⟨k * (n + 2), ?_, fun i => t (e.symm i).1 (e.symm i).2, ?_⟩
  · simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (n + 2) hk
  calc
    x = ∑ i, descendClass m p hneg (symbol p (s i)) := h
    _ = ∑ i, ∑ j, symbol p (t i j) := by simp only [ht]
    _ = ∑ i : Fin k × Fin (n + 2), symbol p (t i.1 i.2) :=
      (Fintype.sum_prod_type (fun i : Fin k × Fin (n + 2) => symbol p (t i.1 i.2))).symm
    _ = ∑ i, symbol p (t (e.symm i).1 (e.symm i).2) := by
      simpa only [Equiv.symm_apply_apply] using
        e.sum_comp (fun i => symbol p (t (e.symm i).1 (e.symm i).2))

end Coordinates

end

end OMA.CoordinateResidue

theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2.H1 :=
  OMA.CoordinateResidue.descent
