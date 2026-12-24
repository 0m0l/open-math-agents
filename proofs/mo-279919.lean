import OMAStatements.S_mo_279919

open scoped NumberField

namespace OMA.P_mo_279919

/-- Explicit model of the real quadratic field `ℚ(√15)`. -/
private structure QSqrt15 where
  re : ℚ
  im : ℚ
  deriving DecidableEq

private lemma QSqrt15.ext {x y : QSqrt15} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero QSqrt15 := ⟨⟨0, 0⟩⟩
private instance : One QSqrt15 := ⟨⟨1, 0⟩⟩
private instance : Add QSqrt15 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg QSqrt15 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub QSqrt15 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul QSqrt15 :=
  ⟨fun x y => ⟨x.re * y.re + 15 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] private lemma QSqrt15.zero_re : (0 : QSqrt15).re = 0 := rfl
@[simp] private lemma QSqrt15.zero_im : (0 : QSqrt15).im = 0 := rfl
@[simp] private lemma QSqrt15.one_re : (1 : QSqrt15).re = 1 := rfl
@[simp] private lemma QSqrt15.one_im : (1 : QSqrt15).im = 0 := rfl
@[simp] private lemma QSqrt15.add_re (x y : QSqrt15) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma QSqrt15.add_im (x y : QSqrt15) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma QSqrt15.neg_re (x : QSqrt15) : (-x).re = -x.re := rfl
@[simp] private lemma QSqrt15.neg_im (x : QSqrt15) : (-x).im = -x.im := rfl
@[simp] private lemma QSqrt15.sub_re (x y : QSqrt15) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma QSqrt15.sub_im (x y : QSqrt15) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma QSqrt15.mul_re (x y : QSqrt15) :
    (x * y).re = x.re * y.re + 15 * x.im * y.im := rfl
@[simp] private lemma QSqrt15.mul_im (x y : QSqrt15) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private instance : CommRing QSqrt15 where
  add_assoc a b c := by apply QSqrt15.ext <;> simp <;> ring
  zero_add a := by apply QSqrt15.ext <;> simp
  add_zero a := by apply QSqrt15.ext <;> simp
  add_comm a b := by apply QSqrt15.ext <;> simp <;> ring
  neg_add_cancel a := by apply QSqrt15.ext <;> simp
  sub_eq_add_neg a b := by apply QSqrt15.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply QSqrt15.ext <;> simp <;> ring
  one_mul a := by apply QSqrt15.ext <;> simp
  mul_one a := by apply QSqrt15.ext <;> simp
  mul_comm a b := by apply QSqrt15.ext <;> simp <;> ring
  left_distrib a b c := by apply QSqrt15.ext <;> simp <;> ring
  right_distrib a b c := by apply QSqrt15.ext <;> simp <;> ring
  zero_mul a := by apply QSqrt15.ext <;> simp
  mul_zero a := by apply QSqrt15.ext <;> simp

private def normL (x : QSqrt15) : ℚ := x.re ^ 2 - 15 * x.im ^ 2

private lemma sq_ne_fifteen (q : ℚ) : q ^ 2 ≠ 15 := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q.pos)
  have h1 : (q.num : ℚ) ^ 2 = 15 * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have h2 : q.num ^ 2 = 15 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast h1
  have h3 : (3 : ℤ) ∣ q.num ^ 2 := ⟨5 * (q.den : ℤ) ^ 2, by linarith⟩
  have h3_dvd_of_sq : ∀ z : ℤ, (3 : ℤ) ∣ z ^ 2 → (3 : ℤ) ∣ z := by
    intro z hz
    rcases hz with ⟨c, hc⟩
    have hz_eq : z = 3 * (z / 3) + z % 3 := by omega
    have hrem : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · exact ⟨z / 3, by omega⟩
    · exfalso
      have : (3 * (z / 3) + 1) ^ 2 = 3 * c := by rw [hz_eq, h1] at hc; exact hc
      have : 3 * (3 * (z / 3) ^ 2 + 2 * (z / 3) - c) = -1 := by linarith
      omega
    · exfalso
      have : (3 * (z / 3) + 2) ^ 2 = 3 * c := by rw [hz_eq, h2] at hc; exact hc
      have : 3 * (3 * (z / 3) ^ 2 + 4 * (z / 3) + 1 - c) = -1 := by linarith
      omega
  have h3num : (3 : ℤ) ∣ q.num := h3_dvd_of_sq q.num h3
  rcases h3num with ⟨k, hk⟩
  have h4 : 3 * k ^ 2 = 5 * (q.den : ℤ) ^ 2 := by
    rw [hk] at h2
    linarith
  have h3den2 : (3 : ℤ) ∣ (q.den : ℤ) ^ 2 := ⟨2 * (q.den : ℤ) ^ 2 - k ^ 2, by linarith⟩
  have h3den : (3 : ℤ) ∣ (q.den : ℤ) := h3_dvd_of_sq (q.den : ℤ) h3den2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hd1 : 3 ∣ q.num.natAbs := ⟨k.natAbs, by omega⟩
  have hd2 : 3 ∣ q.den := by
    rcases h3den with ⟨m, hm⟩
    exact ⟨m.natAbs, by omega⟩
  have hd3 : 3 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
  rw [hcop.gcd_eq_one] at hd3
  omega

private lemma normL_ne_zero {x : QSqrt15} (hx : x ≠ 0) : normL x ≠ 0 := by
  intro h
  unfold normL at h
  by_cases him : x.im = 0
  · rw [him] at h
    have hre : x.re = 0 := by nlinarith
    exact hx (QSqrt15.ext hre him)
  · apply sq_ne_fifteen (x.re / x.im)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
    linarith

private instance : Inv QSqrt15 := ⟨fun x => ⟨x.re / normL x, -x.im / normL x⟩⟩

@[simp] private lemma QSqrt15.inv_re (x : QSqrt15) : x⁻¹.re = x.re / normL x := rfl
@[simp] private lemma QSqrt15.inv_im (x : QSqrt15) : x⁻¹.im = -x.im / normL x := rfl

private noncomputable instance : Field QSqrt15 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hn : normL a ≠ 0 := normL_ne_zero ha
    apply QSqrt15.ext <;> simp [normL] at hn ⊢ <;> field_simp [hn] <;> ring
  inv_zero := by apply QSqrt15.ext <;> simp [normL]
  nnqsmul := _
  qsmul := _

private lemma natCast_QSqrt15 (n : ℕ) : (n : QSqrt15) = ⟨(n : ℚ), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    push_cast
    rw [ih]
    apply QSqrt15.ext <;> simp

private instance : CharZero QSqrt15 := by
  refine ⟨fun a b h => ?_⟩
  rw [natCast_QSqrt15, natCast_QSqrt15] at h
  have hre : (a : ℚ) = (b : ℚ) := congrArg QSqrt15.re h
  exact Nat.cast_injective hre

private lemma ratCast_QSqrt15 (q : ℚ) : (q : QSqrt15) = ⟨q, 0⟩ := by
  have h : (Rat.castHom QSqrt15 : ℚ →+* QSqrt15) =
      { toFun := fun r => ⟨r, 0⟩
        map_one' := rfl
        map_mul' := fun a b => by apply QSqrt15.ext <;> simp
        map_zero' := rfl
        map_add' := fun a b => by apply QSqrt15.ext <;> simp } :=
    Subsingleton.elim _ _
  exact congrArg (fun f => f q) h

private lemma intCast_QSqrt15 (n : ℤ) : (n : QSqrt15) = ⟨(n : ℚ), 0⟩ := by
  rw [← Rat.cast_intCast, ratCast_QSqrt15]

private lemma finiteDimensional_QSqrt15 : FiniteDimensional ℚ QSqrt15 := by
  refine Module.Finite.of_fg_top ?_
  refine ⟨{⟨1, 0⟩, ⟨0, 1⟩}, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = x.re • (⟨1, 0⟩ : QSqrt15) + x.im • (⟨0, 1⟩ : QSqrt15) := by
    change x = (x.re : QSqrt15) * ⟨1, 0⟩ + (x.im : QSqrt15) * ⟨0, 1⟩
    rw [ratCast_QSqrt15, ratCast_QSqrt15]
    apply QSqrt15.ext <;> simp
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private instance : NumberField QSqrt15 where
  to_charZero := inferInstance
  to_finiteDimensional := finiteDimensional_QSqrt15

private lemma all_places_real_QSqrt15 :
    ∀ w : NumberField.InfinitePlace QSqrt15, w.IsReal := by
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  let f := w.embedding
  have h15 : (f ⟨0, 1⟩) ^ 2 = 15 := by
    have hsq : (⟨0, 1⟩ : QSqrt15) ^ 2 = ((15 : ℚ) : QSqrt15) := by
      rw [ratCast_QSqrt15]
      apply QSqrt15.ext <;> simp [pow_two]
    rw [← map_pow, hsq, map_ratCast]
    norm_num
  have him : (f ⟨0, 1⟩).im = 0 := by
    have hre_eq : (f ⟨0, 1⟩).re ^ 2 - (f ⟨0, 1⟩).im ^ 2 = 15 := by
      have := congrArg Complex.re h15
      simpa [pow_two, Complex.mul_re] using this
    have him_eq : 2 * (f ⟨0, 1⟩).re * (f ⟨0, 1⟩).im = 0 := by
      have h := congrArg Complex.im h15
      simp [pow_two, Complex.mul_im] at h
      linarith
    by_contra hne
    have hre0 : (f ⟨0, 1⟩).re = 0 := by
      rcases mul_eq_zero.mp him_eq with h | h
      · linarith
      · exact (hne h).elim
    nlinarith
  have hx : x = (x.re : QSqrt15) + (x.im : QSqrt15) * ⟨0, 1⟩ := by
    rw [ratCast_QSqrt15, ratCast_QSqrt15]
    apply QSqrt15.ext <;> simp
  change (starRingEnd ℂ) (f x) = f x
  rw [hx, map_add, map_mul, map_ratCast, map_ratCast, map_add, map_mul,
    map_ratCast, map_ratCast, Complex.conj_eq_iff_im.mpr him]

/-- Explicit model of the CM field `F = QSqrt15(√(-3))`. -/
private structure CMField where
  re : QSqrt15
  im : QSqrt15
  deriving DecidableEq

private lemma CMField.ext {x y : CMField} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero CMField := ⟨⟨0, 0⟩⟩
private instance : One CMField := ⟨⟨1, 0⟩⟩
private instance : Add CMField := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg CMField := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub CMField := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private noncomputable instance : Mul CMField :=
  ⟨fun x y => ⟨x.re * y.re - 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] private lemma CMField.zero_re : (0 : CMField).re = 0 := rfl
@[simp] private lemma CMField.zero_im : (0 : CMField).im = 0 := rfl
@[simp] private lemma CMField.one_re : (1 : CMField).re = 1 := rfl
@[simp] private lemma CMField.one_im : (1 : CMField).im = 0 := rfl
@[simp] private lemma CMField.add_re (x y : CMField) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma CMField.add_im (x y : CMField) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma CMField.neg_re (x : CMField) : (-x).re = -x.re := rfl
@[simp] private lemma CMField.neg_im (x : CMField) : (-x).im = -x.im := rfl
@[simp] private lemma CMField.sub_re (x y : CMField) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma CMField.sub_im (x y : CMField) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma CMField.mul_re (x y : CMField) :
    (x * y).re = x.re * y.re - 3 * x.im * y.im := rfl
@[simp] private lemma CMField.mul_im (x y : CMField) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private noncomputable instance : CommRing CMField where
  add_assoc a b c := by apply CMField.ext <;> simp <;> ring
  zero_add a := by apply CMField.ext <;> simp
  add_zero a := by apply CMField.ext <;> simp
  add_comm a b := by apply CMField.ext <;> simp <;> ring
  neg_add_cancel a := by apply CMField.ext <;> simp
  sub_eq_add_neg a b := by apply CMField.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply CMField.ext <;> simp <;> ring
  one_mul a := by apply CMField.ext <;> simp
  mul_one a := by apply CMField.ext <;> simp
  mul_comm a b := by apply CMField.ext <;> simp <;> ring
  left_distrib a b c := by apply CMField.ext <;> simp <;> ring
  right_distrib a b c := by apply CMField.ext <;> simp <;> ring
  zero_mul a := by apply CMField.ext <;> simp
  mul_zero a := by apply CMField.ext <;> simp

private noncomputable def normF (z : CMField) : QSqrt15 := z.re ^ 2 + 3 * z.im ^ 2

private lemma normF_ne_zero {z : CMField} (hz : z ≠ 0) : normF z ≠ 0 := by
  intro h
  have hre : (normF z).re = 0 := congrArg QSqrt15.re h
  have h3 : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  have hre' : (z.re.re ^ 2 + 15 * z.re.im ^ 2) + 3 * (z.im.re ^ 2 + 15 * z.im.im ^ 2) = 0 := by
    rw [normF, h3] at hre
    simp [pow_two] at hre
    linarith
  have h1 : z.re.re = 0 := by nlinarith
  have h2 : z.re.im = 0 := by nlinarith
  have h3' : z.im.re = 0 := by nlinarith
  have h4 : z.im.im = 0 := by nlinarith
  exact hz (CMField.ext (QSqrt15.ext h1 h2) (QSqrt15.ext h3' h4))

private noncomputable instance : Inv CMField := ⟨fun z => ⟨z.re / normF z, -z.im / normF z⟩⟩

@[simp] private lemma CMField.inv_re (z : CMField) : z⁻¹.re = z.re / normF z := rfl
@[simp] private lemma CMField.inv_im (z : CMField) : z⁻¹.im = -z.im / normF z := rfl

private noncomputable instance : Field CMField where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hn : normF a ≠ 0 := normF_ne_zero ha
    apply CMField.ext <;> simp [normF] at hn ⊢ <;> field_simp [hn] <;> ring
  inv_zero := by apply CMField.ext <;> simp [normF]
  nnqsmul := _
  qsmul := _

private noncomputable def embLF : QSqrt15 →+* CMField where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply CMField.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply CMField.ext <;> simp

private noncomputable instance : Algebra QSqrt15 CMField := embLF.toAlgebra

private lemma algebraMap_LF (a : QSqrt15) : algebraMap QSqrt15 CMField a = ⟨a, 0⟩ := rfl

private instance : CharZero CMField := by
  refine ⟨fun a b h => ?_⟩
  have h1 : (a : CMField) = embLF (a : QSqrt15) := (map_natCast embLF a).symm
  have h2 : (b : CMField) = embLF (b : QSqrt15) := (map_natCast embLF b).symm
  rw [h1, h2] at h
  exact Nat.cast_injective (congrArg CMField.re h)

private lemma ratCast_CMField (q : ℚ) : (q : CMField) = ⟨⟨q, 0⟩, 0⟩ := by
  have h : (q : CMField) = embLF (q : QSqrt15) := (map_ratCast embLF q).symm
  rw [h, ratCast_QSqrt15]
  rfl

private lemma finiteDimensional_CMField : FiniteDimensional ℚ CMField := by
  refine Module.Finite.of_fg_top ?_
  refine ⟨{⟨⟨1, 0⟩, 0⟩, ⟨⟨0, 1⟩, 0⟩, ⟨0, ⟨1, 0⟩⟩, ⟨0, ⟨0, 1⟩⟩}, ?_⟩
  rw [eq_top_iff]
  intro z _
  have hz : z = z.re.re • (⟨⟨1, 0⟩, 0⟩ : CMField) + z.re.im • (⟨⟨0, 1⟩, 0⟩ : CMField) +
      z.im.re • (⟨0, ⟨1, 0⟩⟩ : CMField) + z.im.im • (⟨0, ⟨0, 1⟩⟩ : CMField) := by
    change z = (z.re.re : CMField) * ⟨⟨1, 0⟩, 0⟩ + (z.re.im : CMField) * ⟨⟨0, 1⟩, 0⟩ +
      (z.im.re : CMField) * ⟨0, ⟨1, 0⟩⟩ + (z.im.im : CMField) * ⟨0, ⟨0, 1⟩⟩
    rw [ratCast_CMField, ratCast_CMField, ratCast_CMField, ratCast_CMField]
    apply CMField.ext <;> apply QSqrt15.ext <;> simp
  rw [hz]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private instance : NumberField CMField where
  to_charZero := inferInstance
  to_finiteDimensional := finiteDimensional_CMField

private def zeta3 : CMField := ⟨⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩⟩

private lemma isPrimitiveRoot_zeta3 : IsPrimitiveRoot zeta3 3 := by
  rw [IsPrimitiveRoot.iff_def]
  have h3q : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  have h3 : zeta3 ^ 3 = 1 := by
    apply CMField.ext <;> apply QSqrt15.ext <;> simp [zeta3, pow_succ, h3q] <;> norm_num
  refine ⟨h3, ?_⟩
  intro l hl
  have hrem : zeta3 ^ (l % 3) = 1 := by
    have hdiv := Nat.div_add_mod l 3
    have : zeta3 ^ (3 * (l / 3) + l % 3) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, h3, one_pow, one_mul] at this
    exact this
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  have hmod0 : l % 3 = 0 := by
    interval_cases l % 3
    · rfl
    · rw [pow_one] at hrem
      have := congrArg (fun z : CMField => z.re.re) hrem
      simp [zeta3] at this
      norm_num at this
    · have := congrArg (fun z : CMField => z.re.re) hrem
      simp [zeta3, pow_two, h3q] at this
      norm_num at this
  exact Nat.dvd_of_mod_eq_zero hmod0

private lemma adjoin_zeta3_eq_top :
    IntermediateField.adjoin QSqrt15 ({zeta3} : Set CMField) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have h2q : (2 : QSqrt15) = ⟨2, 0⟩ := by simpa using intCast_QSqrt15 2
  have h3q : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  have hz : z = algebraMap QSqrt15 CMField (z.re + z.im) +
      algebraMap QSqrt15 CMField (2 * z.im) * zeta3 := by
    rw [algebraMap_LF, algebraMap_LF]
    apply CMField.ext <;> apply QSqrt15.ext <;> simp [zeta3, h2q, h3q] <;> ring
  rw [hz]
  exact add_mem (IntermediateField.algebraMap_mem _ _)
    (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zeta3)))

private lemma zeta3_add_inv_mem :
    ∃ c : QSqrt15, algebraMap QSqrt15 CMField c = zeta3 + zeta3⁻¹ := by
  refine ⟨-1, ?_⟩
  have h3q : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  have hinv : zeta3⁻¹ = ⟨⟨-1 / 2, 0⟩, ⟨-1 / 2, 0⟩⟩ := by
    apply inv_eq_of_mul_eq_one_right
    apply CMField.ext <;> apply QSqrt15.ext <;> simp [zeta3, h3q] <;> norm_num
  rw [algebraMap_LF, hinv]
  apply CMField.ext <;> apply QSqrt15.ext <;> (simp [zeta3]; try norm_num)

private def conjL : QSqrt15 →+* QSqrt15 where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by apply QSqrt15.ext <;> simp
  map_mul' a b := by apply QSqrt15.ext <;> (simp; try ring)
  map_zero' := by apply QSqrt15.ext <;> simp
  map_add' a b := by apply QSqrt15.ext <;> (simp; try ring)

private noncomputable def conjF : CMField →+* CMField where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by apply CMField.ext <;> simp
  map_mul' a b := by apply CMField.ext <;> (simp; try ring)
  map_zero' := by apply CMField.ext <;> simp
  map_add' a b := by apply CMField.ext <;> (simp; try ring)

private lemma isIntegral_rat_of_QSqrt15 {q : ℚ} (hq : IsIntegral ℤ (⟨q, 0⟩ : QSqrt15)) :
    ∃ n : ℤ, (n : ℚ) = q := by
  have hq' : IsIntegral ℤ q := by
    have hinj : Function.Injective (algebraMap ℚ QSqrt15) := (algebraMap ℚ QSqrt15).injective
    have hmap : algebraMap ℚ QSqrt15 q = ⟨q, 0⟩ := ratCast_QSqrt15 q
    rw [← hmap] at hq
    rcases hq with ⟨p, hp_monic, hp_eval⟩
    refine ⟨p, hp_monic, ?_⟩
    apply hinj
    rw [map_zero]
    have hcomp : Polynomial.eval₂ (algebraMap ℤ QSqrt15) (algebraMap ℚ QSqrt15 q) p =
        algebraMap ℚ QSqrt15 (Polynomial.eval₂ (algebraMap ℤ ℚ) q p) := by
      rw [Polynomial.hom_eval₂]
      congr 1
      exact Subsingleton.elim _ _
    rw [← hcomp]
    exact hp_eval
  exact IsIntegrallyClosed.isIntegral_iff.mp hq'

private lemma isIntegral_QSqrt15_coords {x : QSqrt15} (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, x = ⟨(a : ℚ), (b : ℚ)⟩ := by
  have hconj : IsIntegral ℤ (conjL x) := hx.map conjL.toIntAlgHom
  have htr : IsIntegral ℤ (x + conjL x) := hx.add hconj
  have hnm : IsIntegral ℤ (x * conjL x) := hx.mul hconj
  have htr_eq : x + conjL x = ⟨2 * x.re, 0⟩ := by apply QSqrt15.ext <;> (simp [conjL]; try ring)
  have hnm_eq : x * conjL x = ⟨x.re ^ 2 - 15 * x.im ^ 2, 0⟩ := by
    apply QSqrt15.ext <;> (simp [conjL]; try ring)
  rw [htr_eq] at htr
  rw [hnm_eq] at hnm
  rcases isIntegral_rat_of_QSqrt15 htr with ⟨t, ht⟩
  rcases isIntegral_rat_of_QSqrt15 hnm with ⟨n, hn⟩
  let r : ℚ := 2 * x.im
  have hr_sq : 15 * r ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) := by
    push_cast
    rw [ht, hn]
    dsimp [r]
    ring
  have hr_den1 : r.den = 1 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt r.pos)
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have h1 : 15 * (r.num : ℚ) ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by
      rw [hr, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden)] at hr_sq
      exact hr_sq
    have h2 : 15 * r.num ^ 2 = (t ^ 2 - 4 * n) * (r.den : ℤ) ^ 2 := by
      exact_mod_cast h1
    have h3 : (r.den : ℕ) ^ 2 ∣ 15 * r.num.natAbs ^ 2 := by
      have : (r.den : ℤ) ^ 2 ∣ 15 * r.num ^ 2 := ⟨t ^ 2 - 4 * n, by linarith⟩
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr this
    have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
      (r.reduced.symm).pow 2 2
    have h4 : r.den ^ 2 ∣ 15 := hcop.dvd_of_dvd_mul_right h3
    have hle : r.den ^ 2 ≤ 15 := Nat.le_of_dvd (by decide) h4
    have hlt : r.den < 4 := by nlinarith
    have hpos : 0 < r.den := r.pos
    interval_cases h : r.den
    · rfl
    · omega
    · omega
  have hr_int : ∃ s : ℤ, (s : ℚ) = r := ⟨r.num, by
    have hr := Rat.num_div_den r
    rw [hr_den1] at hr
    simpa using hr⟩
  rcases hr_int with ⟨s, hs⟩
  have hmod : t ^ 2 - 15 * s ^ 2 = 4 * n := by
    have hq : ((t ^ 2 - 15 * s ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      rw [ht, hs, hn]
      dsimp [r]
      ring
    exact_mod_cast hq
  have hts_even : 2 ∣ t ∧ 2 ∣ s := by
    have ht_eq : t = 2 * (t / 2) + t % 2 := by omega
    have hs_eq : s = 2 * (s / 2) + s % 2 := by omega
    have ht_cases : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have hs_cases : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases ht_cases with ht0 | ht1 <;> rcases hs_cases with hs0 | hs1
    · exact ⟨⟨t / 2, by omega⟩, ⟨s / 2, by omega⟩⟩
    · exfalso
      have : (2 * (t / 2)) ^ 2 - 15 * (2 * (s / 2) + 1) ^ 2 = 4 * n := by
        rw [ht_eq, hs_eq, ht0, hs1] at hmod
        simpa using hmod
      have h4 : 4 * ((t / 2) ^ 2 - 15 * (s / 2) ^ 2 - 15 * (s / 2) - n) = 15 := by linarith
      omega
    · exfalso
      have : (2 * (t / 2) + 1) ^ 2 - 15 * (2 * (s / 2)) ^ 2 = 4 * n := by
        rw [ht_eq, hs_eq, ht1, hs0] at hmod
        simpa using hmod
      have h4 : 4 * ((t / 2) ^ 2 + (t / 2) - 15 * (s / 2) ^ 2 - n) = -1 := by linarith
      omega
    · exfalso
      have : (2 * (t / 2) + 1) ^ 2 - 15 * (2 * (s / 2) + 1) ^ 2 = 4 * n := by
        rw [ht_eq, hs_eq, ht1, hs1] at hmod
        simpa using hmod
      have h4 : 4 * ((t / 2) ^ 2 + (t / 2) - 15 * (s / 2) ^ 2 - 15 * (s / 2) - n) = 14 := by linarith
      omega
  rcases hts_even with ⟨ht_even, hs_even⟩
  rcases ht_even with ⟨a, ha⟩
  rcases hs_even with ⟨b, hb⟩
  refine ⟨a, b, ?_⟩
  apply QSqrt15.ext
  · have : (2 : ℚ) * x.re = 2 * (a : ℚ) := by rw [← ht, ha]; push_cast; ring
    linarith
  · have : (2 : ℚ) * x.im = 2 * (b : ℚ) := by change r = _; rw [← hs, hb]; push_cast; ring
    linarith

private lemma isIntegral_QSqrt15_of_CMField {a : QSqrt15}
    (ha : IsIntegral ℤ (⟨a, 0⟩ : CMField)) : IsIntegral ℤ a := by
  rcases ha with ⟨p, hp_monic, hp_eval⟩
  refine ⟨p, hp_monic, ?_⟩
  have hinj : Function.Injective embLF := fun x y h => congrArg CMField.re h
  apply hinj
  rw [map_zero]
  have hcomp : Polynomial.eval₂ (algebraMap ℤ CMField) (embLF a) p =
      embLF (Polynomial.eval₂ (algebraMap ℤ QSqrt15) a p) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hcomp]
  exact hp_eval

private lemma adjoin_linear_span (α : 𝓞 CMField)
    (z : 𝓞 CMField) (hz : z ∈ Algebra.adjoin (𝓞 QSqrt15) ({α} : Set (𝓞 CMField))) :
    ∃ u v : 𝓞 QSqrt15, z.val = ⟨u.val, 0⟩ + ⟨v.val, 0⟩ * α.val := by
  have hα_int : IsIntegral ℤ α.val := α.prop
  have hconj : IsIntegral ℤ (conjF α.val) := hα_int.map conjF.toIntAlgHom
  have htr : IsIntegral ℤ (2 * α.val.re) := by
    apply isIntegral_QSqrt15_of_CMField
    have h := hα_int.add hconj
    have heq : α.val + conjF α.val = ⟨2 * α.val.re, 0⟩ := by
      apply CMField.ext <;> (simp [conjF]; try ring)
    rwa [heq] at h
  have hnm : IsIntegral ℤ (α.val.re ^ 2 + 3 * α.val.im ^ 2) := by
    apply isIntegral_QSqrt15_of_CMField
    have h := hα_int.mul hconj
    have heq : α.val * conjF α.val = ⟨α.val.re ^ 2 + 3 * α.val.im ^ 2, 0⟩ := by
      apply CMField.ext <;> (simp [conjF]; try ring)
    rwa [heq] at h
  let tL : 𝓞 QSqrt15 := ⟨2 * α.val.re, htr⟩
  let nL : 𝓞 QSqrt15 := ⟨α.val.re ^ 2 + 3 * α.val.im ^ 2, hnm⟩
  have hα_sq : α.val * α.val = ⟨tL.val, 0⟩ * α.val - ⟨nL.val, 0⟩ := by
    change α.val * α.val = ⟨2 * α.val.re, 0⟩ * α.val - ⟨α.val.re ^ 2 + 3 * α.val.im ^ 2, 0⟩
    apply CMField.ext <;> simp <;> ring
  refine Algebra.adjoin_induction
    (p := fun w _ => ∃ u v : 𝓞 QSqrt15, w.val = ⟨u.val, 0⟩ + ⟨v.val, 0⟩ * α.val)
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by apply CMField.ext <;> simp⟩
  · intro r
    refine ⟨r, 0, ?_⟩
    change algebraMap QSqrt15 CMField r.val = ⟨r.val, 0⟩ + ⟨0, 0⟩ * α.val
    rw [algebraMap_LF]
    apply CMField.ext <;> simp
  · rintro x y _ _ ⟨u1, v1, h1⟩ ⟨u2, v2, h2⟩
    refine ⟨u1 + u2, v1 + v2, ?_⟩
    change x.val + y.val = ⟨u1.val + u2.val, 0⟩ + ⟨v1.val + v2.val, 0⟩ * α.val
    rw [h1, h2]
    apply CMField.ext <;> simp <;> ring
  · rintro x y _ _ ⟨u1, v1, h1⟩ ⟨u2, v2, h2⟩
    refine ⟨u1 * u2 - v1 * v2 * nL, u1 * v2 + v1 * u2 + v1 * v2 * tL, ?_⟩
    change x.val * y.val = _
    rw [h1, h2]
    calc (⟨u1.val, 0⟩ + ⟨v1.val, 0⟩ * α.val) * (⟨u2.val, 0⟩ + ⟨v2.val, 0⟩ * α.val)
        = ⟨u1.val * u2.val, 0⟩ + ⟨u1.val * v2.val + v1.val * u2.val, 0⟩ * α.val +
            ⟨v1.val * v2.val, 0⟩ * (α.val * α.val) := by apply CMField.ext <;> simp <;> ring
      _ = ⟨u1.val * u2.val, 0⟩ + ⟨u1.val * v2.val + v1.val * u2.val, 0⟩ * α.val +
            ⟨v1.val * v2.val, 0⟩ * (⟨tL.val, 0⟩ * α.val - ⟨nL.val, 0⟩) := by rw [hα_sq]
      _ = ⟨(u1 * u2 - v1 * v2 * nL).val, 0⟩ +
            ⟨(u1 * v2 + v1 * u2 + v1 * v2 * tL).val, 0⟩ * α.val := by
          change _ = ⟨u1.val * u2.val - v1.val * v2.val * nL.val, 0⟩ +
            ⟨u1.val * v2.val + v1.val * u2.val + v1.val * v2.val * tL.val, 0⟩ * α.val
          apply CMField.ext <;> simp <;> ring

private lemma zeta3_isIntegral : IsIntegral ℤ zeta3 := by
  have h3q : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, ?_, ?_⟩
  · have hdeg : (Polynomial.X + (1 : Polynomial ℤ)).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [Polynomial.degree_X, Polynomial.degree_one, Polynomial.degree_X_pow]
      exact max_lt (by decide) (by decide)
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    apply CMField.ext <;> apply QSqrt15.ext <;> simp [zeta3, pow_two, h3q] <;> norm_num

private def elemZ2 : CMField := ⟨⟨0, 1 / 2⟩, ⟨0, -1 / 6⟩⟩

private lemma elemZ2_isIntegral : IsIntegral ℤ elemZ2 := by
  have h3q : (3 : QSqrt15) = ⟨3, 0⟩ := by simpa using intCast_QSqrt15 3
  have h5f : (algebraMap ℤ CMField 5) = ⟨⟨5, 0⟩, 0⟩ := by
    have : (algebraMap ℤ CMField 5) = ((5 : ℚ) : CMField) := by norm_cast
    rw [this, ratCast_CMField]
  have h25f : (algebraMap ℤ CMField 25) = ⟨⟨25, 0⟩, 0⟩ := by
    have : (algebraMap ℤ CMField 25) = ((25 : ℚ) : CMField) := by norm_cast
    rw [this, ratCast_CMField]
  refine ⟨Polynomial.X ^ 4 - Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 25, ?_, ?_⟩
  · have h1 : (Polynomial.C (5 : ℤ) * Polynomial.X ^ 2).degree <
        (Polynomial.X ^ 4 : Polynomial ℤ).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hc : (Polynomial.C (5 : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
      have hadd : (Polynomial.C (5 : ℤ)).degree + (2 : WithBot ℕ) ≤ 0 + (2 : WithBot ℕ) :=
        add_le_add_left hc 2
      exact lt_of_le_of_lt hadd (by decide)
    have hmon : (Polynomial.X ^ 4 - Polynomial.C (5 : ℤ) * Polynomial.X ^ 2).Monic :=
      (Polynomial.monic_X_pow 4).sub_of_left h1
    have h2 : (Polynomial.C (25 : ℤ)).degree <
        (Polynomial.X ^ 4 - Polynomial.C (5 : ℤ) * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact hmon.add_of_left h2
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, h5f, h25f]
    apply CMField.ext <;> apply QSqrt15.ext <;> simp [elemZ2, pow_succ, h3q] <;> norm_num

private lemma not_monogenic_CMField :
    ¬ ∃ α : 𝓞 CMField, Algebra.adjoin (𝓞 QSqrt15) ({α} : Set (𝓞 CMField)) = ⊤ := by
  rintro ⟨α, hα⟩
  have hz1 : (⟨zeta3, zeta3_isIntegral⟩ : 𝓞 CMField) ∈
      Algebra.adjoin (𝓞 QSqrt15) ({α} : Set (𝓞 CMField)) := by rw [hα]; trivial
  have hz2 : (⟨elemZ2, elemZ2_isIntegral⟩ : 𝓞 CMField) ∈
      Algebra.adjoin (𝓞 QSqrt15) ({α} : Set (𝓞 CMField)) := by rw [hα]; trivial
  rcases adjoin_linear_span α ⟨zeta3, zeta3_isIntegral⟩ hz1 with ⟨u1, v1, hv1⟩
  rcases adjoin_linear_span α ⟨elemZ2, elemZ2_isIntegral⟩ hz2 with ⟨u2, v2, hv2⟩
  have hb1 : (⟨1 / 2, 0⟩ : QSqrt15) = v1.val * α.val.im := by
    have := congrArg CMField.im hv1
    simpa [zeta3] using this
  have hb2 : (⟨0, -1 / 6⟩ : QSqrt15) = v2.val * α.val.im := by
    have := congrArg CMField.im hv2
    simpa [elemZ2] using this
  have hd_int : IsIntegral ℤ ((-12 : QSqrt15) * α.val.im ^ 2) := by
    apply isIntegral_QSqrt15_of_CMField
    have hdiff : IsIntegral ℤ (α.val - conjF α.val) := α.prop.sub (α.prop.map conjF.toIntAlgHom)
    have hsq := hdiff.mul hdiff
    have heq : (α.val - conjF α.val) * (α.val - conjF α.val) =
        ⟨(-12 : QSqrt15) * α.val.im ^ 2, 0⟩ := by
      apply CMField.ext <;> (simp [conjF, pow_two]; try ring)
    rwa [heq] at hsq
  let d : QSqrt15 := (-12 : QSqrt15) * α.val.im ^ 2
  have h12 : (-12 : QSqrt15) = ⟨-12, 0⟩ := by simpa using intCast_QSqrt15 (-12)
  have heq1 : v1.val ^ 2 * d = ⟨-3, 0⟩ := by
    have hmul : v1.val ^ 2 * d = (-12 : QSqrt15) * (v1.val * α.val.im) ^ 2 := by
      dsimp [d]; ring
    rw [hmul, ← hb1, h12]
    apply QSqrt15.ext <;> (simp [pow_two]; try norm_num)
  have heq2 : v2.val ^ 2 * d = ⟨-5, 0⟩ := by
    have hmul : v2.val ^ 2 * d = (-12 : QSqrt15) * (v2.val * α.val.im) ^ 2 := by
      dsimp [d]; ring
    rw [hmul, ← hb2, h12]
    apply QSqrt15.ext <;> (simp [pow_two]; try norm_num)
  rcases isIntegral_QSqrt15_coords v1.prop with ⟨x1, y1, hx1⟩
  rcases isIntegral_QSqrt15_coords v2.prop with ⟨x2, y2, hx2⟩
  rcases isIntegral_QSqrt15_coords hd_int with ⟨xd, yd, hxd⟩
  have hnorm_mul : ∀ p q : QSqrt15, normL (p * q) = normL p * normL q := by
    intro p q
    simp [normL]
    ring
  have hN1_q : normL v1.val ^ 2 * normL d = 9 := by
    have h := congrArg normL heq1
    rw [hnorm_mul, pow_two, hnorm_mul, ← pow_two] at h
    have h9 : normL ⟨-3, 0⟩ = 9 := by norm_num [normL]
    linarith
  have hN2_q : normL v2.val ^ 2 * normL d = 25 := by
    have h := congrArg normL heq2
    rw [hnorm_mul, pow_two, hnorm_mul, ← pow_two] at h
    have h25 : normL ⟨-5, 0⟩ = 25 := by norm_num [normL]
    linarith
  let N1 : ℤ := x1 ^ 2 - 15 * y1 ^ 2
  let N2 : ℤ := x2 ^ 2 - 15 * y2 ^ 2
  let D : ℤ := xd ^ 2 - 15 * yd ^ 2
  have hnv1 : normL v1.val = (N1 : ℚ) := by
    have h1 : v1.val = ⟨(x1 : ℚ), (y1 : ℚ)⟩ := hx1
    rw [h1]
    simp [normL, N1]
  have hnv2 : normL v2.val = (N2 : ℚ) := by
    have h2 : v2.val = ⟨(x2 : ℚ), (y2 : ℚ)⟩ := hx2
    rw [h2]
    simp [normL, N2]
  have hnd : normL d = (D : ℚ) := by
    change normL ((-12 : QSqrt15) * α.val.im ^ 2) = (D : ℚ)
    rw [hxd]
    simp [normL, D]
  have hN1 : N1 ^ 2 * D = 9 := by
    have : ((N1 ^ 2 * D : ℤ) : ℚ) = (9 : ℚ) := by
      push_cast
      rw [← hnv1, ← hnd]
      exact hN1_q
    exact_mod_cast this
  have hN2 : N2 ^ 2 * D = 25 := by
    have : ((N2 ^ 2 * D : ℤ) : ℚ) = (25 : ℚ) := by
      push_cast
      rw [← hnv2, ← hnd]
      exact hN2_q
    exact_mod_cast this
  have hD_dvd1 : D ∣ 1 := by
    refine ⟨14 * N1 ^ 2 - 5 * N2 ^ 2, ?_⟩
    linarith
  have hD_pos : 0 < D := by nlinarith
  have hD_eq1 : D = 1 := by
    rcases hD_dvd1 with ⟨k, hk⟩
    have hk_pos : 0 < k := by nlinarith
    nlinarith
  have hN1_sq : N1 ^ 2 = 9 := by rw [hD_eq1, mul_one] at hN1; exact hN1
  have hN1_cases : x1 ^ 2 - 15 * y1 ^ 2 = 3 ∨ x1 ^ 2 - 15 * y1 ^ 2 = -3 := by
    change N1 = 3 ∨ N1 = -3
    have : (N1 - 3) * (N1 + 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  have hmod5 : (x1 % 5) ^ 2 % 5 = 3 ∨ (x1 % 5) ^ 2 % 5 = 2 := by
    have hxmod : x1 = 5 * (x1 / 5) + x1 % 5 := by omega
    have hsq5 : x1 ^ 2 % 5 = (x1 % 5) ^ 2 % 5 := by
      have : x1 ^ 2 = (x1 % 5) ^ 2 + 5 * (5 * (x1 / 5) ^ 2 + 2 * (x1 / 5) * (x1 % 5)) := by
        calc x1 ^ 2 = (5 * (x1 / 5) + x1 % 5) ^ 2 := by rw [← hxmod]
          _ = (x1 % 5) ^ 2 + 5 * (5 * (x1 / 5) ^ 2 + 2 * (x1 / 5) * (x1 % 5)) := by ring
      rw [this, Int.add_mul_emod_self_left]
    rcases hN1_cases with h | h
    · left
      rw [← hsq5]
      have : x1 ^ 2 = 3 + 5 * (3 * y1 ^ 2) := by linarith
      rw [this, Int.add_mul_emod_self_left]
      decide
    · right
      rw [← hsq5]
      have : x1 ^ 2 = -3 + 5 * (3 * y1 ^ 2) := by linarith
      rw [this, Int.add_mul_emod_self_left]
      decide
  have hlt5_lo : 0 ≤ x1 % 5 := Int.emod_nonneg x1 (by decide)
  have hlt5_hi : x1 % 5 < 5 := Int.emod_lt_of_pos x1 (by decide)
  interval_cases x1 % 5 <;> simp at hmod5

end OMA.P_mo_279919

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279919.main) := by
  intro hmain
  have h := hmain 3 (by decide) (by decide)
    OMA.P_mo_279919.QSqrt15 OMA.P_mo_279919.all_places_real_QSqrt15
    OMA.P_mo_279919.CMField OMA.P_mo_279919.zeta3
    OMA.P_mo_279919.isPrimitiveRoot_zeta3
    OMA.P_mo_279919.adjoin_zeta3_eq_top
    OMA.P_mo_279919.zeta3_add_inv_mem
  exact OMA.P_mo_279919.not_monogenic_CMField h
