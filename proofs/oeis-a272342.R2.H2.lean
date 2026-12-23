import OMAReductions.R_oeis_a272342_R2

/-!
# oeis-a272342.R2.H2, from the accepted proof of oeis-a272342.R1.H2

R2.H2 is the case d % 3 = 1 of R1.H2, which assumes only d % 3 ≠ 0. The accepted
proof of R1.H2 does not use the residue of d, so it applies as it stands. The
namespace BinCubes below is copied without change from proofs/oeis-a272342.R1.H2.lean
by @vavo (pull request 295217), adapted there from @cheniverse (pull request 271867).
Only the import and the closing theorem are new.
-/
-- Adapted from @cheniverse, https://github.com/lefttosolve2/open-math-agents/pull/271867
-- R1.H2 already starts at the odd cube, so we omit the general normalization.
namespace BinCubes
abbrev E := QuadraticAlgebra ℤ (-1) (-1)
def W : E := ⟨0, 1⟩

open QuadraticAlgebra

lemma nformula (x : E) : x.norm = x.re ^ 2 - x.re * x.im + x.im ^ 2 := by
  rw [norm_def]
  ring

lemma normNonneg (x : E) : 0 ≤ x.norm := by
  rw [nformula]
  nlinarith [sq_nonneg (x.re - x.im), sq_nonneg x.re, sq_nonneg x.im]

lemma normZero (x : E) : x.norm = 0 ↔ x = 0 := by
  rw [nformula]
  constructor
  · intro h
    have h1 := sq_nonneg (x.re - x.im)
    have h2 := sq_nonneg x.re
    have h3 := sq_nonneg x.im
    ext <;> simp only [re_zero, im_zero] <;> nlinarith
  · rintro rfl
    simp

instance domE : IsDomain E := by
  have : NoZeroDivisors E := ⟨by
    intro a b hab
    have h := (normZero _).mpr hab
    rw [map_mul, mul_eq_zero, normZero, normZero] at h
    exact h⟩
  exact NoZeroDivisors.to_isDomain _

lemma wSq : W ^ 2 = -1 - W := by
  ext <;> norm_num [W, sq]

lemma wCube : W ^ 3 = 1 := by
  ext <;> norm_num [W, pow_succ]

lemma primW : IsPrimitiveRoot W 3 := by
  apply IsPrimitiveRoot.mk_of_lt W (by decide : 0 < 3) wCube
  intro l hl hu
  interval_cases l <;> decide

lemma normMul (x : E) : (x.norm : E) = x * star x := by
  simpa using (algebraMap_norm_eq_mul_star x)

lemma wStar : star W = W ^ 2 := by
  ext <;> norm_num [W, sq]

lemma cardSpan {x : E} (hx : x ≠ 0) :
    Nat.card (E ⧸ Ideal.span {x}) = x.norm.natAbs := by
  let e := (LinearEquiv.coord E E x hx).symm
  have h := Submodule.natAbs_det_equiv ((Ideal.span {x}).restrictScalars ℤ) e
  rw [← QuadraticAlgebra.det_toLinearMap_eq_norm]
  refine h.symm.trans ?_
  congr 2
  ext1 y
  exact mul_comm y x

section Residue

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
lemma injRoots {f : E →+* F} (hf : IsPrimitiveRoot (f W) 3)
    {x y : E} (hx : x = 0 ∨ x ^ 3 = 1) (hy : y = 0 ∨ y ^ 3 = 1)
    (h : f x = f y) : x = y := by
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · rfl
    · have hy' := congrArg f hy
      rw [map_pow, ← h, map_zero, zero_pow (by decide : 3 ≠ 0), map_one] at hy'
      exact (zero_ne_one hy').elim
  rcases hy with rfl | hy
  · have hx' := congrArg f hx
    rw [map_pow, h, map_zero, zero_pow (by decide : 3 ≠ 0), map_one] at hx'
    exact (zero_ne_one hx').elim
  obtain ⟨i, hi, rfl⟩ := primW.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := primW.eq_pow_of_pow_eq_one hy
  rw [map_pow, map_pow] at h
  exact congrArg (W ^ ·) (hf.pow_inj hi hj h)

lemma thirdCard {f : E →+* F} (hf : IsPrimitiveRoot (f W) 3) :
    3 ∣ Fintype.card F - 1 :=
  hf.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (hf.ne_zero (by decide)))

lemma posThird {f : E →+* F} (hf : IsPrimitiveRoot (f W) 3) :
    0 < (Fintype.card F - 1) / 3 := by
  have := thirdCard hf
  have := Fintype.one_lt_card (α := F)
  omega

structure Cubic (K : Type) [Field K] [Fintype K] where
  red : E →+* K
  prim : IsPrimitiveRoot (red W) 3
  chi : MulChar K E
  third : chi ^ 3 = 1
  euler : ∀ x, red (chi x) = x ^ ((Fintype.card K - 1) / 3)

lemma makeCubic (f : E →+* F) (hf : IsPrimitiveRoot (f W) 3) :
    ∃ c : Cubic F, c.red = f := by
  let k := (Fintype.card F - 1) / 3
  have hk : k ≠ 0 := (posThird hf).ne'
  have ex (x : F) : ∃ y : E, (y = 0 ∨ y ^ 3 = 1) ∧ f y = x ^ k := by
    by_cases hx : x = 0
    · exact ⟨0, .inl rfl, by rw [hx, zero_pow hk, map_zero]⟩
    have hp : (x ^ k) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (thirdCard hf)]
      exact FiniteField.pow_card_sub_one_eq_one _ hx
    obtain ⟨i, _, hi⟩ := hf.eq_pow_of_pow_eq_one hp
    refine ⟨W ^ i, .inr ?_, by rw [map_pow, hi]⟩
    rw [← pow_mul, mul_comm i, pow_mul, wCube, one_pow]
  choose r hr he using ex
  have r0 : r 0 = 0 := injRoots hf (hr 0) (.inl rfl) (by rw [he, zero_pow hk, map_zero])
  have r1 : r 1 = 1 := injRoots hf (hr 1) (.inr (one_pow _)) (by rw [he, one_pow, map_one])
  have rm (x y : F) : r (x * y) = r x * r y := by
    refine injRoots hf (hr _) ?_ (by rw [he, map_mul, he, he, mul_pow])
    rcases hr x with hx | hx
    · exact .inl (by rw [hx, zero_mul])
    rcases hr y with hy | hy
    · exact .inl (by rw [hy, mul_zero])
    exact .inr (by rw [mul_pow, hx, hy, one_mul])
  let χ : MulChar F E := ⟨⟨⟨r, r1⟩, rm⟩, by
    intro a ha
    rw [isUnit_iff_ne_zero, not_not] at ha
    subst a
    exact r0⟩
  refine ⟨⟨f, hf, χ, ?_, he⟩, rfl⟩
  ext1 u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  rcases hr u with hx' | hx'
  · have hzero := he u
    rw [hx', map_zero] at hzero
    exact (pow_ne_zero k u.ne_zero hzero.symm).elim
  exact hx'

namespace Cubic

variable (c : Cubic F)

lemma roots (x : F) : c.chi x = 0 ∨ c.chi x ^ 3 = 1 := by
  by_cases hx : x = 0
  · left
    rw [hx, MulChar.map_zero]
  right
  rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0), c.third,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

lemma chiNe {x : F} (hx : x ≠ 0) : c.chi x ≠ 0 := by
  have hu := (isUnit_iff_ne_zero.mpr hx).map c.chi
  exact hu.ne_zero

lemma root {x : F} (hx : x ≠ 0) : c.chi x ^ 3 = 1 := (c.roots x).resolve_left (c.chiNe hx)

lemma notTrivial : c.chi ≠ 1 := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have h := c.euler g
  rw [hc, MulChar.one_apply_coe, map_one] at h
  have hg' : orderOf g ∣ (Fintype.card F - 1) / 3 :=
    orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h.symm))
  rw [hg, Nat.card_units, Nat.card_eq_fintype_card] at hg'
  have := Nat.le_of_dvd (posThird c.prim) hg'
  have := Fintype.one_lt_card (α := F)
  omega

lemma sumAux (a b : ℕ) (h : a + b < Fintype.card F - 1) :
    ∑ x : F, x ^ a * (1 - x) ^ b = 0 := by
  induction b generalizing a with
  | zero => simpa using FiniteField.sum_pow_lt_card_sub_one F a (by omega)
  | succ b ih =>
    have he (x : F) : x ^ a * (1 - x) ^ (b + 1) =
        x ^ a * (1 - x) ^ b - x ^ (a + 1) * (1 - x) ^ b := by
      rw [pow_succ, pow_succ]
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ih a (by omega), ih (a + 1) (by omega), sub_zero]

def gen : E := -jacobiSum c.chi c.chi

lemma genZero : c.red c.gen = 0 := by
  rw [gen, map_neg, jacobiSum, map_sum]
  simp_rw [map_mul, c.euler]
  rw [sumAux, neg_zero]
  have := Fintype.one_lt_card (α := F)
  omega

lemma starRoot {x : E} (hx : x = 0 ∨ x ^ 3 = 1) : star x = x ^ 2 := by
  rcases hx with rfl | hx
  · simp
  obtain ⟨i, _, rfl⟩ := primW.eq_pow_of_pow_eq_one hx
  rw [star_pow, wStar, ← pow_mul, ← pow_mul, mul_comm 2]

lemma chiStar : c.chi.ringHomComp (starRingEnd E) = c.chi⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext1 u
  rw [MulChar.mul_apply, MulChar.one_apply_coe, MulChar.ringHomComp_apply,
    starRingEnd_apply, starRoot (c.roots _)]
  convert c.root u.ne_zero using 1
  ring

lemma compNe {T : Type} [Field T] (f : E →+* T) (hf : IsPrimitiveRoot (f W) 3) :
    c.chi.ringHomComp f ≠ 1 := by
  intro hh
  apply c.notTrivial
  ext1 u
  rw [MulChar.one_apply_coe]
  apply injRoots hf (c.roots _) (.inr (one_pow _))
  rw [← MulChar.ringHomComp_apply, hh, MulChar.one_apply_coe, map_one]

lemma normGen : c.gen.norm = Fintype.card F := by
  let T := FractionRing E
  let f := algebraMap E T
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have hχ := c.compNe f (primW.map_of_injective hi)
  have hχχ : c.chi.ringHomComp f * c.chi.ringHomComp f ≠ 1 := by
    intro he
    have h : c.chi.ringHomComp f ^ 3 = 1 := by
      rw [MulChar.ringHomComp_pow, c.third, MulChar.ringHomComp_one]
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, he, one_mul] at h
    exact hχ h
  have hp : ringChar T ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite _).symm
  have key := jacobiSum_mul_jacobiSum_inv hp hχ hχ hχχ
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp] at key
  apply Int.cast_injective (α := E)
  rw [normMul, gen, star_neg, neg_mul_neg, Int.cast_natCast]
  apply hi
  rw [map_natCast, show star (jacobiSum c.chi c.chi) = jacobiSum c.chi⁻¹ c.chi⁻¹ by
      rw [← starRingEnd_apply, ← jacobiSum_ringHomComp, c.chiStar], map_mul]
  exact key

lemma primaryGen : (3 : E) ∣ c.gen - 1 := by
  obtain ⟨z, _, hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3)
    c.third c.third (thirdCard c.prim) primW
  refine ⟨z * W, ?_⟩
  rw [gen, hz, sub_sq, wSq]
  ring

end Cubic
end Residue

section Gauss
variable {F K T : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field T]

lemma gaussPow (χ : MulChar F T) (ψ : AddChar F T) (p n : ℕ)
    [Fact p.Prime] [CharP T p] :
    gaussSum χ ψ ^ (p ^ n) = gaussSum (χ ^ (p ^ n)) (ψ ^ (p ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, gaussSum_frob, pow_mul, pow_mul]

lemma gaussThird (χ : MulChar F T) (hχ : χ ^ 3 = 1) (h1 : χ ≠ 1)
    (ψ : AddChar F T) (hp : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (Fintype.card F : T) * jacobiSum χ χ := by
  have ho : orderOf χ = 3 := orderOf_eq_prime hχ h1
  have h := gaussSum_pow_eq_prod_jacobiSum
    (χ := χ) (by rw [ho]; decide) hp
  have hn : χ (-1) = 1 := by
    rw [← show (-1 : F) ^ 3 = -1 by ring, map_pow,
      ← MulChar.pow_apply' _ (by decide : 3 ≠ 0), hχ, MulChar.one_apply isUnit_neg_one]
  rw [ho, hn, one_mul, show Finset.Ico 1 (3 - 1 : ℕ) = {1} by decide,
    Finset.prod_singleton, pow_one] at h
  exact h

lemma gaussPair (χ : MulChar F T) (hχ : χ ^ 3 = 1) (h1 : χ ≠ 1)
    (ψ : AddChar F T) (hp : ψ.IsPrimitive)
    (hc : (Fintype.card F : T) ≠ 0) (q : ℕ) (hq : IsUnit (q : F))
    (h3 : 3 ∣ q - 1) (p n : ℕ) [Fact p.Prime] [CharP T p] (he : q = p ^ n) :
    χ (q : F) * ((Fintype.card F : T) * jacobiSum χ χ) ^ ((q - 1) / 3) = 1 := by
  have hq' : q ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hq
    exact hq.ne_zero rfl
  have hx : χ ^ q = χ := by
    obtain ⟨m, hm⟩ := h3
    rw [show q = 3 * m + 1 by omega, pow_succ, pow_mul, hχ, one_pow, one_mul]
  have hpow : gaussSum χ ψ ^ q = gaussSum (χ ^ q) (ψ ^ q) := by
    rw [he, gaussPow]
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial hc h1 hp)
  rw [one_mul, mul_assoc, ← gaussThird χ hχ h1 ψ hp, ← pow_mul,
    Nat.mul_div_cancel' h3, ← pow_succ, Nat.sub_add_cancel (by omega), hpow,
    hx, AddChar.pow_mulShift]
  exact gaussSum_mulShift χ ψ hq.unit

lemma cardUnit (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    (h : ringChar K ≠ ringChar F) : IsUnit (Fintype.card K : F) := by
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  obtain ⟨n, hq, he⟩ := FiniteField.card K (ringChar K)
  have := Fact.mk hq
  rw [he, Nat.cast_pow]
  exact ((isUnit_iff_not_dvd_char F _).mpr
    (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow _


lemma characterPair (χ : MulChar F K) (hχ : χ ^ 3 = 1) (h1 : χ ≠ 1)
    (h : ringChar K ≠ ringChar F) (h3 : 3 ∣ Fintype.card K - 1) :
    χ (Fintype.card K : F) * ((Fintype.card F : K) * jacobiSum χ χ) ^
      ((Fintype.card K - 1) / 3) = 1 := by
  let ψ := AddChar.FiniteField.primitiveChar F K h
  let L := CyclotomicField ψ.n K
  let f := algebraMap K L
  have hi : Function.Injective f := RingHom.injective _
  have hu := cardUnit K F h.symm
  have hcn : (Fintype.card F : L) ≠ 0 := by
    simpa using (hu.map f).ne_zero
  obtain ⟨n, hq, he⟩ := FiniteField.card K (ringChar K)
  have he' : Fintype.card K = ringChar L ^ (n : ℕ) := by
    rwa [← Algebra.ringChar_eq K L]
  have : Fact (ringChar L).Prime := ⟨by rwa [← Algebra.ringChar_eq K L]⟩
  apply hi
  rw [map_mul, map_one, map_pow, map_mul, map_natCast f,
    ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_apply]
  apply gaussPair _ _ ((MulChar.ringHomComp_ne_one_iff hi).mpr h1)
    ψ.char ψ.prim hcn _ (cardUnit _ _ h) h3 _ (n : ℕ) he'
  rw [MulChar.ringHomComp_pow, hχ, MulChar.ringHomComp_one]

namespace Cubic

def v (c : Cubic F) : E →*₀ E where
  toFun x := c.chi (c.red x)
  map_zero' := by rw [map_zero, MulChar.map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

lemma valNeg (c : Cubic F) (x : E) : c.v (-x) = c.v x := by
  have h : c.v (-1) = 1 := by
    rw [← show (-1 : E) ^ 3 = -1 by ring, map_pow]
    exact c.root (by simp)
  rw [← neg_one_mul x, map_mul, h, one_mul]

lemma valuePair (c : Cubic F) (d : Cubic K) (h : ringChar K ≠ ringChar F) :
    c.v (d.gen.norm : E) * d.v ((c.gen.norm : E) * c.gen) = 1 := by
  have ht : (c.chi.ringHomComp d.red) ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, c.third, MulChar.ringHomComp_one]
  have hp := characterPair _ ht (c.compNe _ d.prim) h (thirdCard d.prim)
  rw [← d.valNeg, ← mul_neg, c.normGen, d.normGen, Int.cast_natCast,
      Int.cast_natCast, gen, neg_neg]
  apply injRoots d.prim _ (.inr (one_pow _))
  · rw [map_one, map_mul]
    unfold v
    change d.red (c.chi (c.red (Fintype.card K))) *
      d.red (d.chi (d.red ((Fintype.card F : E) * jacobiSum c.chi c.chi))) = 1
    rw [d.euler, map_mul, map_natCast c.red, map_natCast d.red,
      ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_apply]
    exact hp
  · have v₁ (x : E) : c.v x = 0 ∨ c.v x ^ 3 = 1 := c.roots _
    have v₂ (x : E) : d.v x = 0 ∨ d.v x ^ 3 = 1 := d.roots _
    rw [mul_pow, mul_eq_zero]
    exact or_iff_not_imp_left.mpr fun h0 => by
      rw [(v₁ _).resolve_left (fun h1 => h0 (.inl h1)),
        (v₂ _).resolve_left (fun h2 => h0 (.inr h2)), one_mul]

lemma gaussReciprocity (c : Cubic F) (d : Cubic K) (h : ringChar K ≠ ringChar F) :
    c.v d.gen = d.v c.gen := by
  have h₁ := c.valuePair d h
  have h₂ := d.valuePair c h.symm
  rw [map_mul, ← mul_assoc] at h₁
  rw [map_mul, ← mul_assoc, mul_comm (d.v (c.gen.norm : E))] at h₂
  exact mul_left_cancel₀ (left_ne_zero_of_mul (h₁ ▸ one_ne_zero : _)) (h₂.trans h₁.symm)

end Cubic
end Gauss

def Primary (d : E) := (3 : E) ∣ d - 1

lemma primaryIff (d : E) :
    Primary d ↔ (3 : ℤ) ∣ d.re - 1 ∧ (3 : ℤ) ∣ d.im := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨⟨q.re, by simpa using congrArg re h⟩, ⟨q.im, by simpa using congrArg im h⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r, i⟩, ?_⟩
    ext <;> simp [hr, hi]

namespace Primary
variable {d e : E}

lemma one : Primary 1 := by simp [Primary]
lemma mul (hd : Primary d) (he : Primary e) : Primary (d * e) := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨u, hu⟩ := he
  exact ⟨t * e + u, by linear_combination e * ht + hu⟩

lemma of_mul (hd : Primary d) (h : Primary (d * e)) : Primary e := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨u, hu⟩ := h
  exact ⟨u - t * e, by linear_combination hu - e * ht⟩

lemma conj (hd : Primary d) : Primary (star d) := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨star t, by simpa [mul_comm] using congrArg star ht⟩

lemma ne (hd : Primary d) : d ≠ 0 := by
  rintro rfl
  rw [primaryIff] at hd
  norm_num at hd

lemma unit_eq (hd : Primary d) (h : IsUnit d) : d = 1 := by
  have h1 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
  rw [Int.isUnit_iff] at h1
  have hn := normNonneg d
  have hh : d.norm = 1 := by omega
  rw [nformula] at hh
  have hb : d.im ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (2 * d.re - d.im)]
  have hb' : -1 ≤ d.im ∧ d.im ≤ 1 := by constructor <;> nlinarith
  rw [primaryIff] at hd
  have hzero : d.im = 0 := by omega
  rw [hzero] at hh
  have ha' : -1 ≤ d.re ∧ d.re ≤ 1 := by constructor <;> nlinarith
  ext <;> simp only [re_one, im_one] <;> omega

lemma of_equal_norm (hd : Primary d) (he : Primary e) (hdiv : d ∣ e)
    (h : d.norm = e.norm) : d = e := by
  obtain ⟨x, rfl⟩ := hdiv
  have hn : d.norm ≠ 0 := mt (normZero d).mp hd.ne
  rw [map_mul] at h
  have hx : x.norm = 1 := mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)
  have hu := (hd.of_mul he).unit_eq (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (hx.symm ▸ isUnit_one))
  rw [hu, mul_one]

lemma redNe {K : Type} [Field K] (hd : Primary d) (f : E →+* K)
    (h : f d = 0) : (3 : K) ≠ 0 := by
  intro h3
  obtain ⟨t, ht⟩ := hd
  have he := congrArg f ht
  rw [map_sub, map_one, h, map_mul, map_ofNat, h3, zero_mul, zero_sub, neg_eq_zero] at he
  exact one_ne_zero he
end Primary

lemma redPrim {K : Type} [Field K] (f : E →+* K) (h3 : (3 : K) ≠ 0) :
    IsPrimitiveRoot (f W) 3 := by
  have hpow : (f W) ^ 3 = 1 := by rw [← map_pow, wCube, map_one]
  have hne : f W ≠ 1 := by
    intro he
    have h := congrArg f wSq
    rw [map_pow, map_sub, map_neg, map_one, he] at h
    apply h3
    linear_combination h
  exact ⟨hpow, fun l hl => (orderOf_eq_prime hpow hne) ▸ orderOf_dvd_iff_pow_eq_one.mpr hl⟩

def Atom (d : E) (v : E →* E) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (c : Cubic F),
    d = c.gen ∧ v = c.v.toMonoidHom ∧ ∀ x, c.red x = 0 ↔ c.gen ∣ x

lemma finiteSpan {x : E} (hx : x ≠ 0) : Finite (E ⧸ Ideal.span {x}) := by
  apply Nat.finite_of_card_ne_zero
  rw [cardSpan hx, Ne, Int.natAbs_eq_zero, normZero]
  exact hx

lemma atomFactor {x : E} (hx : Primary x) (h : x ≠ 1) :
    ∃ d v, Atom d v ∧ d ∣ x := by
  have hn : Ideal.span {x} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp (mt hx.unit_eq h)
  obtain ⟨I, hI, le⟩ := Ideal.exists_le_maximal _ hn
  let F := E ⧸ I
  let : Field F := Ideal.Quotient.field I
  have := finiteSpan hx.ne
  have : Finite F := Finite.of_surjective _ (Ideal.Quotient.factor_surjective le)
  let : Fintype F := Fintype.ofFinite _
  let f : E →+* F := Ideal.Quotient.mk I
  have hz : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span_singleton_le_iff_mem I).mp le)
  obtain ⟨c, hc⟩ := makeCubic f (redPrim f (hx.redNe f hz))
  have hp : Primary c.gen := c.primaryGen
  have hmem : c.gen ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (hc ▸ c.genZero : f c.gen = 0)
  have hle := (Ideal.span_singleton_le_iff_mem I).mpr hmem
  have hf := finiteSpan hp.ne
  have he : Nat.card (E ⧸ Ideal.span {c.gen}) = Nat.card F := by
    rw [cardSpan hp.ne, c.normGen, Int.natAbs_natCast, Nat.card_eq_fintype_card]
  have hi := (Nat.bijective_iff_surjective_and_card (Ideal.Quotient.factor hle)).mpr
    ⟨Ideal.Quotient.factor_surjective hle, he⟩
  have hk (t : E) : c.red t = 0 ↔ c.gen ∣ t := by
    rw [hc, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      ← hi.injective.eq_iff, map_zero, Ideal.Quotient.factor_mk]
  exact ⟨c.gen, c.v.toMonoidHom, ⟨F, inferInstance, inferInstance, c, rfl, rfl, hk⟩,
    (hk _).mp (hc ▸ hz)⟩

namespace Atom
variable {d e : E} {v u : E →* E}

lemma prim (ha : Atom d v) : Primary d := by
  obtain ⟨_, _, _, c, rfl, _, _⟩ := ha
  exact c.primaryGen

lemma nonunit (ha : Atom d v) : 1 < d.norm := by
  obtain ⟨F, _, _, c, rfl, _, _⟩ := ha
  rw [c.normGen]
  exact_mod_cast Fintype.one_lt_card (α := F)

lemma zero (ha : Atom d v) (x : E) : v x = 0 ↔ d ∣ x := by
  obtain ⟨_, _, _, c, rfl, rfl, hk⟩ := ha
  change c.chi (c.red x) = 0 ↔ _
  rw [← hk]
  exact ⟨fun h => by_contra fun hn => c.chiNe hn h, fun h => by rw [h, MulChar.map_zero]⟩

lemma cong (ha : Atom d v) {x y : E} (h : d ∣ x - y) : v x = v y := by
  obtain ⟨_, _, _, c, rfl, rfl, hk⟩ := ha
  rw [← hk, map_sub, sub_eq_zero] at h
  exact congrArg c.chi h

lemma roots (ha : Atom d v) (x : E) : v x = 0 ∨ v x ^ 3 = 1 := by
  obtain ⟨_, _, _, c, _, rfl, _⟩ := ha
  exact c.roots _

lemma negate (ha : Atom d v) (x : E) : v (-x) = v x := by
  obtain ⟨_, _, _, c, _, rfl, _⟩ := ha
  exact c.valNeg _

end Atom

inductive Jac : E → (E →* E) → Prop
  | one : Jac 1 1
  | step {d e : E} {v u : E →* E} (a : Atom d v) (rest : Jac e u) : Jac (d * e) (v * u)

lemma getJac (d : E) (hd : Primary d) : ∃ v, Jac d v := by
  by_cases h : d = 1
  · exact ⟨1, h.symm ▸ Jac.one⟩
  obtain ⟨p, v, hp, e, rfl⟩ := atomFactor hd h
  have he := hp.prim.of_mul hd
  obtain ⟨u, hu⟩ := getJac e he
  exact ⟨_, .step hp hu⟩
termination_by d.norm.natAbs
decreasing_by
  have hn := normNonneg e
  have hn' : e.norm ≠ 0 := mt (normZero _).mp he.ne
  have := hp.nonunit
  subst d
  rw [map_mul, Int.natAbs_mul]
  exact lt_mul_of_one_lt_left (by omega) (by omega)

namespace Jac
variable {d e : E} {v u : E →* E}

lemma prim (h : Jac d v) : Primary d := by
  induction h with
  | one => exact Primary.one
  | step a _ ih => exact a.prim.mul ih

lemma congr (h : Jac d v) {x y : E} (hxy : d ∣ x - y) : v x = v y := by
  induction h with
  | one => rfl
  | step a _ ih =>
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply,
      a.cong (dvd_of_mul_right_dvd hxy), ih (dvd_of_mul_left_dvd hxy)]

lemma root (h : Jac d v) (x : E) : v x = 0 ∨ v x ^ 3 = 1 := by
  induction h with
  | one => exact .inr (one_pow _)
  | step a _ ih =>
    rw [MonoidHom.mul_apply, mul_pow, mul_eq_zero]
    rcases a.roots x with h₁ | h₁
    · exact .inl (.inl h₁)
    rcases ih with h₂ | h₂
    · exact .inl (.inr h₂)
    exact .inr (by rw [h₁, h₂, one_mul])

lemma neg (h : Jac d v) (x : E) : v (-x) = v x := by
  induction h with
  | one => rfl
  | step a _ ih => rw [MonoidHom.mul_apply, MonoidHom.mul_apply, a.negate, ih]

end Jac

lemma conjDiv {d e : E} (h : d ∣ e) : star d ∣ star e := by
  obtain ⟨y, rfl⟩ := h
  rw [star_mul]
  exact dvd_mul_left _ _

namespace Atom
variable {d e : E} {v u : E →* E}

lemma prime (ha : Atom d v) : Prime d := by
  refine ⟨ha.prim.ne, fun h => ?_, fun x y h => ?_⟩
  · have hne := ha.nonunit
    rw [ha.prim.unit_eq h, QuadraticAlgebra.norm_one] at hne
    exact lt_irrefl _ hne
  · rwa [← ha.zero, map_mul, mul_eq_zero, ha.zero, ha.zero] at h

lemma equal (ha : Atom d v) (hb : Atom e u) (h : d ∣ e) : d = e := by
  obtain ⟨t, ht⟩ := ha.prime.associated_of_dvd hb.prime h
  have hp : Primary (d * ↑t) := ht.symm ▸ hb.prim
  rw [← ht, (ha.prim.of_mul hp).unit_eq t.isUnit, mul_one]

lemma eqConj (ha : Atom d v) (hb : Atom e u) (h : d ∣ star e) : d = star e := by
  have he : Prime (star e) := (MulEquiv.prime_iff (starRingAut (R := E))).mpr hb.prime
  obtain ⟨t, ht⟩ := ha.prime.associated_of_dvd he h
  have hp : Primary (d * ↑t) := ht.symm ▸ hb.prim.conj
  rw [← ht, (ha.prim.of_mul hp).unit_eq t.isUnit, mul_one]

lemma pair (ha : Atom d v) (hb : Atom e u) (hn : ¬d ∣ e * star e) :
    v e = u d := by
  obtain ⟨F, _, _, c, rfl, rfl, hc⟩ := ha
  obtain ⟨K, _, _, b, rfl, rfl, _⟩ := hb
  apply c.gaussReciprocity b
  intro h
  apply hn
  rw [← hc, ← normMul, b.normGen, Int.cast_natCast, map_natCast]
  obtain ⟨n, _, he⟩ := FiniteField.card K (ringChar K)
  rw [he, Nat.cast_pow, h, ringChar.Nat.cast_ringChar, zero_pow n.ne_zero]

lemma pairJac (ha : Atom d v) (hb : Jac e u) (hn : ¬d ∣ e * star e) :
    v e = u d := by
  induction hb with
  | one => exact map_one v
  | @step p r f g ap ar ih =>
    rw [star_mul, show p * r * (star r * star p) = p * star p * (r * star r) by ring] at hn
    rw [map_mul, MonoidHom.mul_apply, ha.pair ap (fun h => hn (dvd_mul_of_dvd_left h _)),
      ih (fun h => hn (dvd_mul_of_dvd_right h _))]

lemma reciprocity (ha : Atom d v) (hb : Atom e u) : v e = u d := by
  by_cases h : d ∣ e * star e
  · rcases ha.prime.dvd_or_dvd h with h | h
    · obtain rfl := ha.equal hb h
      rw [(ha.zero d).mpr dvd_rfl, (hb.zero d).mpr dvd_rfl]
    have he := ha.eqConj hb h
    by_cases hde : d = e
    · subst e
      rw [(ha.zero d).mpr dvd_rfl, (hb.zero d).mpr dvd_rfl]
    let t := -(d + e)
    have ht : Primary t := by
      obtain ⟨a, h1⟩ := ha.prim
      obtain ⟨b, h2⟩ := hb.prim
      refine ⟨-a - b - 1, ?_⟩
      unfold t
      linear_combination -h1 - h2
    have hc : star t = t := by simp [t, he, add_comm]
    have hn : ¬d ∣ t * star t := by
      rw [hc]
      intro hm
      have hdt := (ha.prime.dvd_or_dvd hm).elim id id
      apply hde
      apply ha.equal hb
      convert dvd_sub (dvd_neg.mpr hdt) (dvd_refl d) using 1
      simp [t]
    have hm : ¬e ∣ t * star t := by
      rw [hc]
      intro hm
      have het := (hb.prime.dvd_or_dvd hm).elim id id
      apply hde
      symm
      apply hb.equal ha
      convert dvd_sub (dvd_neg.mpr het) (dvd_refl e) using 1
      simp [t]
    obtain ⟨s, hs⟩ := getJac t ht
    have hv := ha.pairJac hs hn
    have hu := hb.pairJac hs hm
    have hse : s d = s e := by
      rw [← hs.neg e]
      apply hs.congr
      rw [sub_neg_eq_add]
      exact neg_dvd.mpr dvd_rfl
    rw [show v e = v t by
          rw [show t = -(d + e) from rfl, ha.negate]
          exact ha.cong (by simp),
        show u d = u t by
          rw [show t = -(d + e) from rfl, hb.negate]
          exact hb.cong (by simp), hv, hu, hse]
  exact ha.pair hb h

end Atom

namespace Jac
variable {d e : E} {v u : E →* E}

lemma atom (h : Jac d v) (b : Atom e u) : v e = u d := by
  induction h with
  | one => exact (map_one u).symm
  | step a _ ih => rw [MonoidHom.mul_apply, a.reciprocity b, ih, map_mul]

lemma reciprocity (h : Jac d v) (b : Jac e u) : v e = u d := by
  induction b with
  | one => exact map_one v
  | step a _ ih => rw [MonoidHom.mul_apply, map_mul, h.atom a, ih]

end Jac

def rot (i : ℤ) : E := W ^ (i % 3).toNat
def L : E := 1 - W

lemma rotNat (i : ℕ) : rot i = W ^ i := by
  have h : orderOf W = 3 := orderOf_eq_prime wCube (primW.ne_one (by decide))
  rw [rot, show ((i : ℤ) % 3).toNat = i % 3 by omega, ← h, pow_mod_orderOf]

lemma rotAdd (i j : ℤ) : rot (i + j) = rot i * rot j := by
  unfold rot
  rw [← pow_add, ← rotNat ((i % 3).toNat + (j % 3).toNat)]
  unfold rot
  congr 1
  omega

lemma rotShift (i j : ℤ) : rot (i + 3 * j) = rot i := by
  simp [rot]

lemma rotCong {i j : ℤ} (h : 3 ∣ i - j) : rot i = rot j := by
  unfold rot
  congr 1
  omega

lemma rotZero : rot 0 = 1 := by decide
lemma rotOne : rot 1 = W := by decide
lemma rotInv (i : ℤ) : rot (-i) * rot i = 1 := by
  rw [← rotAdd, neg_add_cancel, rotZero]

lemma rotNe (i : ℤ) : rot i ≠ 0 := right_ne_zero_of_mul
  ((rotInv i).trans_ne one_ne_zero)

lemma rotNorm (i : ℤ) : (rot i).norm = 1 := by
  rw [rot, map_pow, show W.norm = 1 by decide, one_pow]

lemma rotCube (i : ℤ) : rot i ^ 3 = 1 := by
  rw [rot, ← pow_mul, mul_comm _ 3, pow_mul, wCube, one_pow]

def theta (d : E) : ℤ := (d.norm - 1) / 3

lemma Primary.norm_three {d : E} (h : Primary d) : d.norm = 1 + 3 * theta d := by
  have hh := h.mul h.conj
  rw [← normMul, primaryIff, re_intCast, Int.cast_id] at hh
  unfold theta
  omega

lemma Jac.charW {d : E} {v : E →* E} (h : Jac d v) : v W = rot (theta d) := by
  induction h with
  | one => exact (show (1 : E →* E) W = rot (theta 1) by decide)
  | @step p r f g a b ih =>
    have hp : f W = rot (theta p) := by
      obtain ⟨F, _, _, c, rfl, rfl, _⟩ := a
      refine injRoots c.prim (c.roots _) (.inr (rotCube _)) ?_
      change c.red (c.chi (c.red W)) = _
      have := Fintype.one_lt_card (α := F)
      rw [c.euler, theta, c.normGen, show ((Fintype.card F : ℤ) - 1) / 3 =
        (((Fintype.card F - 1) / 3 : ℕ) : ℤ) by omega, rotNat, map_pow]
    rw [MonoidHom.mul_apply, hp, ih, ← rotAdd]
    apply rotCong
    have hpr := (a.prim.mul b.prim).norm_three
    rw [map_mul, a.prim.norm_three, b.prim.norm_three] at hpr
    refine ⟨-(theta p * theta r), ?_⟩
    nlinarith

lemma Jac.charRot {d : E} {v : E →* E} (h : Jac d v) (i : ℤ) :
    v (rot i) = rot (theta d * i) := by
  conv_lhs => rw [rot, map_pow, h.charW]
  unfold rot
  rw [← pow_mul, ← rotNat]
  apply rotCong
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ) ≠ 0))]
  exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.mul_emod, sub_self]; decide)

lemma primaryRotate (x : E) : Primary
    (rot (-(x.re + x.im)) * (1 + (2 + W) * x)) := by
  rw [primaryIff, rot]
  have he : (-(x.re + x.im)) % 3 = 0 ∨ (-(x.re + x.im)) % 3 = 1 ∨
      (-(x.re + x.im)) % 3 = 2 := by omega
  rcases he with he | he | he <;> rw [he] <;> norm_num [show (2 : ℤ).toNat = 2 by rfl, W, sq] <;> omega

lemma thetaLink (x : E) :
    let d := 1 + 3 * x
    let a := rot (-(x.re + x.im)) * (1 + (2 + W) * x)
    rot x.re * (rot (theta d * (x.re + x.im)) * rot (theta a)) = rot (theta d) := by
  dsimp only
  rw [← rotAdd, ← rotAdd]
  apply rotCong
  have h1 : theta (1 + 3 * x) = 2 * x.re - x.im + 3 * x.norm := by
    have hh : (1 + 3 * x).norm = 1 + 3 * (2 * x.re - x.im + 3 * x.norm) := by
      simp only [nformula]
      norm_num
      ring
    rw [theta, hh]
    omega
  have h2 : theta (rot (-(x.re + x.im)) * (1 + (2 + W) * x)) =
      x.re - x.im + x.norm := by
    have hh : (1 + (2 + W) * x).norm = 1 + 3 * (x.re - x.im + x.norm) := by
      simp only [nformula]
      norm_num [W]
      ring
    rw [theta, map_mul, rotNorm, one_mul, hh]
    omega
  rw [h1, h2]
  refine ⟨x.re ^ 2 + x.norm * (x.re + x.im) - x.norm, ?_⟩
  rw [nformula]
  ring

lemma Jac.charL {d : E} {v : E →* E} (h : Jac d v) :
    v L = rot ((d.re - 1) / 3) := by
  obtain ⟨x, hx⟩ := h.prim
  let s := x.re + x.im
  let a := rot (-s) * (1 + (2 + W) * x)
  have hd : d = 1 + 3 * x := by linear_combination hx
  have hx' : (d.re - 1) / 3 = x.re := by rw [hd]; norm_num
  have hfac : d - W = L * (rot s * a) := by
    have hL : L * (2 + W) = 3 := by decide
    unfold a
    rw [← mul_assoc (rot s), mul_comm (rot s), rotInv, one_mul, mul_add,
      ← mul_assoc, hL, hd, L]
    ring
  obtain ⟨u, hu⟩ := getJac a (primaryRotate x)
  have hv : v a = rot (theta a) := by
    rw [h.reciprocity hu, ← hu.charW]
    exact hu.congr (by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hb : v (d - W) = v W := by
    rw [← h.neg W]
    exact h.congr (by simp)
  rw [hfac, map_mul, map_mul, h.charRot, hv, h.charW] at hb
  rw [hx']
  apply mul_right_cancel₀ (mul_ne_zero (rotNe (theta d * s)) (rotNe (theta a)))
  rw [hb, hd]
  exact (thetaLink x).symm

/-! ## Matching cubic symbols across congruence classes -/

lemma Jac.unit {v : E →* E} {d : E} (h : Jac d v) (hd : IsUnit d) : v = 1 := by
  cases h with
  | one => rfl
  | step a _ => exact (a.prime.not_isUnit (isUnit_of_mul_isUnit_left hd)).elim

lemma Jac.three {d : ℤ} {v : E →* E} (h : Jac (d : E) v) : v 3 = 1 := by
  have hp := h.prim
  rw [primaryIff, re_intCast, Int.cast_id] at hp
  obtain ⟨a, ha⟩ := hp.1
  rw [show (3 : E) = -(W ^ 2 * L ^ 2) by decide, h.neg, map_mul, map_pow, map_pow,
    h.charW, h.charL, re_intCast, Int.cast_id, theta, norm_intCast, Int.cast_id]
  have he : d = 1 + 3 * a := by omega
  have ht : (d ^ 2 - 1) / 3 = 2 * a + 3 * a ^ 2 := by
    rw [he, show (1 + 3 * a) ^ 2 - 1 = 3 * (2 * a + 3 * a ^ 2) by ring]
    omega
  rw [ht, show (d - 1) / 3 = a by omega, rotShift, ← mul_pow, ← rotAdd,
    show 2 * a + a = 0 + 3 * a by ring, rotShift, rotZero, one_pow]

lemma signPrim {n : ℤ} (h : ¬ 3 ∣ n) : Primary (n : E) ∨ Primary (-n : E) := by
  rw [primaryIff, primaryIff]
  simp
  omega

lemma intValSmall (m : ℕ) (d : ℤ) (v : E →* E) (h : Jac (d : E) v) (hm : m < d.natAbs) :
    v (m : E) = 0 ∨ v (m : E) = 1 := by
  by_cases h0 : m = 0
  · rw [h0, Nat.cast_zero]
    by_cases hz : v 0 = 0
    · exact .inl hz
    right
    apply mul_left_cancel₀ hz
    rw [← map_mul, zero_mul, mul_one]
  by_cases h3 : 3 ∣ m
  · obtain ⟨k, rfl⟩ := h3
    rw [Nat.cast_mul, Nat.cast_ofNat, map_mul, h.three, one_mul]
    exact intValSmall k d v h (by omega)
  have aux (n : ℤ) (hn : Primary (n : E)) (ha : n.natAbs = m) :
      v (n : E) = 0 ∨ v (n : E) = 1 := by
    obtain ⟨u, hu⟩ := getJac _ hn
    rw [h.reciprocity hu]
    have ht : ((d % n : ℤ) : E) = ((d % n).toNat : E) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg d (by omega))]
    rw [hu.congr (y := ((d % n : ℤ) : E)) (by
      rw [← Int.cast_sub, Int.emod_def, sub_sub_cancel, Int.cast_mul]
      exact dvd_mul_right _ _), ht]
    have hl := Int.emod_lt_abs d (show n ≠ 0 by omega)
    rw [← Int.natCast_natAbs] at hl
    exact intValSmall _ n u hu (by omega)
  rcases signPrim (n := m) (by omega) with hp | hp
  · simpa using aux _ hp (by simp)
  · simpa [h.neg] using aux (-(m : ℤ)) (by simpa using hp) (by simp)
termination_by m
decreasing_by
  · omega
  · rw [← Int.natCast_natAbs] at *
    omega


lemma Jac.intVal {d : ℤ} {v : E →* E} (h : Jac (d : E) v) (m : ℤ) :
    v (m : E) = 0 ∨ v (m : E) = 1 := by
  have hd : d ≠ 0 := by intro he; apply h.prim.ne; rw [he, Int.cast_zero]
  have he := Int.emod_lt_abs m hd
  rw [← Int.natCast_natAbs] at he
  have ht : ((m % d : ℤ) : E) = ((m % d).toNat : E) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hd)]
  rw [h.congr (y := ((m % d : ℤ) : E)) (by
    rw [← Int.cast_sub, Int.emod_def, sub_sub_cancel, Int.cast_mul]
    exact dvd_mul_right _ _), ht]
  exact intValSmall _ d v h (by omega)

lemma Jac.intCoprime {d : ℤ} {v : E →* E} (h : Jac (d : E) v)
    {m : ℤ} (hg : m.gcd d = 1) : v (m : E) = 1 := by
  apply (h.intVal m).resolve_left
  intro hz
  have he := Int.gcd_eq_gcd_ab m d
  rw [hg, Nat.cast_one] at he
  have hm := h.congr (x := (m : E) * (m.gcdA d : E)) (y := 1) (by
    rw [← Int.cast_mul, ← Int.cast_one (R := E), ← Int.cast_sub]
    have hh : m * m.gcdA d - 1 = -(d * m.gcdB d) := by omega
    rw [hh, Int.cast_neg, Int.cast_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _))
  rw [map_mul, hz, zero_mul, map_one] at hm
  exact zero_ne_one hm

lemma Jac.nonzeroOfGCD {d : E} {v : E →* E} (h : Jac d v) (x : E)
    (hg : (x.norm.gcd d.norm : ℤ) ∣ 3 ^ 32) : v x ≠ 0 := by
  have ht : v 3 ≠ 0 := by
    rw [show (3 : E) = -(W ^ 2 * L ^ 2) by decide, h.neg, map_mul, map_pow, map_pow,
      h.charW, h.charL]
    exact mul_ne_zero (pow_ne_zero _ (rotNe _)) (pow_ne_zero _ (rotNe _))
  intro hz
  obtain ⟨u, hu⟩ := hg
  rw [Int.gcd_eq_gcd_ab] at hu
  have he := congrArg (Int.cast (R := E)) hu
  simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_mul] at he
  rw [normMul, normMul] at he
  have hm := h.congr (x := (3 : E)^32) (y := x * (star x * (x.norm.gcdA d.norm : E) * u))
    (by refine ⟨star d * (x.norm.gcdB d.norm : E) * u, ?_⟩; rw [he]; ring)
  rw [map_pow, map_mul, hz, zero_mul] at hm
  exact pow_ne_zero _ ht hm

def Balanced (z : E) : Prop := ∀ {p r : E} {v u : E →* E},
  Jac p v → Jac r u → (9 : E) ∣ p - r → v z = u z ∧ v z ≠ 0

lemma congrNine {p r : E} (h : (9 : E) ∣ p - r) :
    (9 : ℤ) ∣ p.norm - r.norm ∧ (9 : ℤ) ∣ p.re - r.re := by
  obtain ⟨t, ht⟩ := h
  have he : p = r + 9 * t := by linear_combination ht
  refine ⟨⟨2 * r.re * t.re - r.re * t.im - r.im * t.re + 2 * r.im * t.im + 9 * t.norm,
    ?_⟩, ⟨t.re, by simpa using congrArg re ht⟩⟩
  rw [he, nformula, nformula, nformula]
  norm_num
  ring

lemma balW : Balanced W := by
  intro p r v u h j hd
  rw [h.charW, j.charW]
  exact ⟨rotCong (by have := (congrNine hd).1; unfold theta; omega), rotNe _⟩

lemma balL : Balanced L := by
  intro p r v u h j hd
  rw [h.charL, j.charL]
  exact ⟨rotCong (by have := (congrNine hd).2; omega), rotNe _⟩

lemma Balanced.mul {a b : E} (ha : Balanced a) (hb : Balanced b) : Balanced (a*b) := by
  intro p r v u h j hd
  obtain ⟨h1, hn⟩ := ha h j hd
  obtain ⟨h2, hm⟩ := hb h j hd
  rw [map_mul, map_mul]
  exact ⟨by rw [h1,h2], mul_ne_zero hn hm⟩

lemma Balanced.pow {a : E} (ha : Balanced a) (n : ℕ) : Balanced (a^n) := by
  intro p r v u h j hd
  obtain ⟨h1, hn⟩ := ha h j hd
  rw [map_pow, map_pow]
  exact ⟨by rw [h1], pow_ne_zero _ hn⟩

lemma Balanced.neg {a : E} (ha : Balanced a) : Balanced (-a) := by
  intro p r v u h j hd
  rw [h.neg, j.neg]
  exact ha h j hd

/-- Two moduli with fixed unit and ramified factors, and close primary parts. -/
def MatchPair (a b : E) (v u : E →* E) : Prop :=
  ∃ p r z, Jac p v ∧ Jac r u ∧ (9 : E) ∣ p - r ∧ Balanced z ∧ a = z * p ∧ b = z * r

namespace MatchPair

variable {a b c d : E} {v u f g : E →* E}

lemma swap (h : MatchPair a b v u) (j : MatchPair c d f g)
    (he : f a = g b) : v c = u d := by
  obtain ⟨p, r, z, hp, hr, hd, hZ, rfl, rfl⟩ := h
  obtain ⟨p', r', z', hp', hr', hd', hZ', rfl, rfl⟩ := j
  obtain ⟨hz, hn⟩ := hZ hp' hr' hd'
  rw [map_mul, map_mul, ← hz] at he
  rw [map_mul, map_mul, (hZ' hp hr hd).1, hp.reciprocity hp', hr.reciprocity hr',
    mul_left_cancel₀ hn he]

lemma left (h : MatchPair a b v u) {x y : E} (he : a ∣ x - y) : v x = v y := by
  obtain ⟨_, _, _, hp, _, _, _, rfl, _⟩ := h
  exact hp.congr (dvd_of_mul_left_dvd he)

lemma right (h : MatchPair a b v u) {x y : E} (he : b ∣ x - y) : u x = u y := by
  obtain ⟨_, _, _, _, hr, _, _, _, rfl⟩ := h
  exact hr.congr (dvd_of_mul_left_dvd he)

lemma stable (h : MatchPair a b v u) {x : E} (hs : Balanced x) : v x = u x := by
  obtain ⟨_, _, _, hp, hr, hd, _⟩ := h
  exact (hs hp hr hd).1

lemma scalarPrim (h : MatchPair a b v u) {s : E} (hs : Primary s)
    (hd : s ∣ (3 * (a-b))^32) : v s = u s := by
  obtain ⟨t, ht⟩ := getJac _ hs
  have hc : MatchPair s s t t := by
    refine ⟨s, s, 1, ht, ht, by simp, ?_, by simp, by simp⟩
    intro p q f g _ _ _
    simp
  apply h.swap hc
  clear hs hc
  induction ht with
  | one => rfl
  | @step p q x y hp hq ih =>
    have hn : ¬ p ∣ (3 : E) := by
      obtain ⟨K, _, _, r, rfl, _, hz⟩ := hp
      rw [← hz, map_ofNat]
      exact (show Primary r.gen from r.primaryGen).redNe r.red r.genZero
    have h₁ := hp.prime.dvd_of_dvd_pow (dvd_of_mul_right_dvd hd)
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply,
      hp.cong ((hp.prime.dvd_or_dvd h₁).resolve_left hn), ih (dvd_of_mul_left_dvd hd)]

lemma scalarNat (h : MatchPair a b v u) (s : ℕ) (hs : s ≠ 0)
    (hd : (s : E) ∣ (3 * (a-b))^32) : v (s : E) = u (s : E) := by
  by_cases ht : 3 ∣ s
  · obtain ⟨s, rfl⟩ := ht
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd ⊢
    have he : Balanced 3 := by
      rw [show (3 : E) = -(W ^ 2 * L ^ 2) by decide]
      apply Balanced.neg
      apply Balanced.mul
      · exact balW.pow _
      · exact balL.pow _
    rw [map_mul, map_mul, h.stable he, h.scalarNat s (by omega) (dvd_of_mul_left_dvd hd)]
  · rcases signPrim (n := s) (by omega) with hx | hx
    · rw [Int.cast_natCast] at hx
      exact h.scalarPrim hx hd
    · rw [Int.cast_natCast] at hx
      have hm := h.scalarPrim hx (neg_dvd.mpr hd)
      obtain ⟨_, _, _, hp, hr, _⟩ := h
      rwa [hp.neg, hr.neg] at hm
termination_by s
decreasing_by omega

lemma scalar (h : MatchPair a b v u) (s : ℤ) (hs : s ≠ 0)
    (hd : (s : E) ∣ (3 * (a-b))^32) : v (s : E) = u (s : E) := by
  rcases le_total 0 s with ht | ht
  · have he : (s : E) = (s.toNat : E) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
    rw [he] at hd ⊢
    exact h.scalarNat _ (by omega) hd
  · have he : (s : E) = -((-s).toNat : E) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -s), Int.cast_neg, neg_neg]
    rw [he] at hd ⊢
    have hm := h.scalarNat _ (by omega : (-s).toNat ≠ 0) (neg_dvd.mp hd)
    obtain ⟨_, _, _, hp, hr, _⟩ := h
    rw [hp.neg, hr.neg, hm]
end MatchPair

def Projective (a b : E) (q : ℤ) : Prop :=
  ∃ (z : E) (r : ℤ), (q : E) ∣ a * star b * z^3 - r ∧ r.gcd q = 1 ∧ b.norm.gcd q = 1

lemma Projective.one (a b : E) : Projective a b 1 := ⟨0, 0, by simp⟩

lemma Projective.value {a b : E} {q : ℤ} (h : Projective a b q)
    {s : ℤ} {t : E →* E} (ht : Jac (s : E) t) (hs : s ∣ q) : t a = t b := by
  obtain ⟨z, r, hd, hr, hb⟩ := h
  have he : (s : E) ∣ (q : E) := by obtain ⟨j, hj⟩ := hs; rw [hj, Int.cast_mul]; exact dvd_mul_right _ _
  have g₁ : r.gcd s = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hr, Int.gcd_def, Int.gcd_def]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Int.natAbs_dvd_natAbs.mpr hs)
  have g₂ : b.norm.gcd s = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hb, Int.gcd_def, Int.gcd_def]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Int.natAbs_dvd_natAbs.mpr hs)
  have he₁ := (ht.congr (he.trans hd)).trans (ht.intCoprime g₁)
  have he₂ := ht.intCoprime g₂
  rw [map_mul, map_mul, map_pow] at he₁
  rw [normMul, map_mul] at he₂
  have hz : t z ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 3 ≠ 0), mul_zero] at he₁
    exact zero_ne_one he₁
  rw [(ht.root _).resolve_left hz, mul_one] at he₁
  exact mul_right_cancel₀ (right_ne_zero_of_mul (he₂.trans_ne one_ne_zero))
    (he₁.trans he₂.symm)

lemma MatchPair.project {a b : E} {v u : E →* E} (h : MatchPair a b v u)
    {q : ℤ} (hq : ¬3 ∣ q) (hp : Projective a b q) : v (q : E) = u (q : E) := by
  have aux (s : ℤ) (h' : Primary (s : E)) (hd : s ∣ q) : v (s : E) = u (s : E) := by
    obtain ⟨t, ht⟩ := getJac _ h'
    have hc : MatchPair (s : E) (s : E) t t := by
      refine ⟨_, _, 1, ht, ht, by simp, ?_, by simp, by simp⟩
      intro p r f g _ _ _
      simp
    exact h.swap hc (hp.value ht hd)
  rcases signPrim hq with hj | hj
  · exact aux _ hj dvd_rfl
  · have hm := aux (-q) (by simpa using hj) (neg_dvd.mpr dvd_rfl)
    obtain ⟨_, _, _, hf, hg, _⟩ := h
    rwa [Int.cast_neg, hf.neg, hg.neg] at hm

/-! ## A bounded evaluator. Exhausted fuel and failed checks supply no evidence. -/

def eRem (a b : E) : E :=
  let t := a * star b
  let n := b.norm
  a - b * ⟨(t.re + n/2)/n, (t.im + n/2)/n⟩

def makeP (x : E) : ℕ × E :=
  let j : ℕ := if x.im % 3 = 0 then 0 else if x.re % 3 = 0 then 1 else 2
  let u := rot (-(j : ℤ)) * x
  (j, if u.re % 3 = 1 then u else -u)

def strip : ℕ → E → ℕ × E
  | 0, x => (0, x)
  | n+1, x =>
    if (x.re + x.im) % 3 = 0 then
      let t := strip n ⟨(2 * x.re - x.im)/3, (x.re + x.im)/3⟩
      (t.1 + 1, t.2)
    else (0, x)

def mainPart (x : E) : E := (makeP (strip 14 x).2).2

def primaryB (x : E) : Bool := decide ((x.re - 1) % 3 = 0 ∧ x.im % 3 = 0)

lemma primaryCheck (x : E) : primaryB x = true ↔ Primary x := by
  rw [primaryB, decide_eq_true_eq, primaryIff]
  omega

lemma stripEq (x : E) (n : ℕ) : x = L ^ (strip n x).1 * (strip n x).2 := by
  induction n generalizing x with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip]
    split
    · rename_i h
      let t : E := ⟨(2 * x.re - x.im)/3, (x.re + x.im)/3⟩
      change x = L ^ ((strip n t).1 + 1) * (strip n t).2
      rw [pow_succ', mul_assoc, ← ih]
      ext <;> norm_num [L, W, t] <;> omega
    · simp

lemma makePart (x : E) :
    x = rot (makeP x).1 * (makeP x).2 ∨ x = -(rot (makeP x).1 * (makeP x).2) := by
  let j := (makeP x).1
  have hi : rot (j : ℤ) * (rot (-(j : ℤ)) * x) = x := by
    rw [← mul_assoc, mul_comm (rot (j : ℤ)), rotInv, one_mul]
  change x = rot (j : ℤ) * (ite ((rot (-(j : ℤ)) * x).re % 3 = 1) (rot (-(j : ℤ)) * x) (-(rot (-(j : ℤ)) * x))) ∨
    x = -(rot (j : ℤ) * (ite ((rot (-(j : ℤ)) * x).re % 3 = 1) (rot (-(j : ℤ)) * x) (-(rot (-(j : ℤ)) * x))))
  split
  · exact .inl hi.symm
  · exact .inr (by rw [mul_neg, neg_neg, hi])

lemma Jac.partEval {v : E →* E} {b : E} (h : Jac b v) (x : E) :
    v x = rot (theta b * (makeP (strip 14 x).2).1 +
      (b.re - 1) / 3 * (strip 14 x).1) * v (mainPart x) := by
  let t := strip 14 x
  have he : v t.2 = v (rot (makeP t.2).1 * (makeP t.2).2) := by
    rcases makePart t.2 with hh | hh
    · exact congrArg v hh
    · exact (congrArg v hh).trans (h.neg _)
  have hh (m : ℕ) (k : ℤ) : rot k ^ m = rot (k * m) := by
    induction m with
    | zero => simp [rotZero]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, rotAdd]
  conv_lhs => rw [stripEq x 14]
  change v (L ^ t.1 * t.2) = _
  rw [map_mul, map_pow, h.charL, hh, he, map_mul, h.charRot,
    ← mul_assoc, ← rotAdd, add_comm]
  rfl

def ec : ℕ → E → E → Option ℤ
  | 0, _, _ => none
  | n+1, a, b =>
    if b.re = 1 ∧ b.im = 0 then some 0
    else
      let x := eRem a b
      let t := strip 14 x
      let y := makeP t.2
      if primaryB y.2 then
        (ec n b y.2).map (fun c => theta b * y.1 + (b.re-1)/3 * t.1 + c)
      else none

lemma evalSound (n : ℕ) {a b : E} {v : E →* E} (h : Jac b v)
    {i : ℤ} (he : ec n a b = some i) : v a = rot i := by
  induction n generalizing a b v i with
  | zero => simp [ec] at he
  | succ n ih =>
    rw [ec] at he
    split at he
    · rename_i hh
      obtain ⟨h1, h2⟩ := hh
      have hb : b = 1 := by ext <;> simp [h1, h2]
      subst b
      rw [h.unit isUnit_one, MonoidHom.one_apply]
      injection he with hi
      rw [← hi, rotZero]
    · let x := eRem a b
      dsimp only at he
      split at he
      · rename_i hp
        have hh : Primary (mainPart x) := (primaryCheck _).mp hp
        obtain ⟨u,hu⟩ := getJac _ hh
        obtain ⟨j, hj, hi⟩ := Option.map_eq_some_iff.mp he
        have h₁ := ih (a := b) hu hj
        have h₂ : b ∣ a - x := by unfold x eRem; dsimp; rw [sub_sub_cancel]; apply dvd_mul_right
        rw [h.congr h₂, h.partEval x, h.reciprocity hu, h₁, ← rotAdd]
        exact congrArg rot hi
      · contradiction

def rejects (a b : E) : Bool :=
  match ec 110 a (mainPart b) with
  | some k => k % 3 != 0
  | none => false

lemma rejectsSound {a b : E} {u : E →* E} (h : Jac (mainPart b) u)
    (hr : rejects a b = true) : u a ≠ 0 ∧ u a ≠ 1 := by
  unfold rejects at hr
  split at hr
  · rename_i i he
    rw [evalSound _ h he]
    refine ⟨rotNe _, ?_⟩
    intro ht
    have := primW.dvd_of_pow_eq_one _ ht
    simp at hr
    omega
  · contradiction

def ready (m : ℕ) (x : E) : Bool :=
  primaryB (mainPart x) && decide (9 * 3 ^ (((strip 14 x).1 + 1) / 2) ∣ m)

lemma splitCofactor (m : ℕ) (x : E) (h : ready m x = true) :
    ∃ z : E, Balanced z ∧ x = z * mainPart x ∧ (9 * z : E) ∣ (m : E) := by
  rw [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  let k := (strip 14 x).1
  let j := (makeP (strip 14 x).2).1
  let z := L ^ k * rot j
  have hb : Balanced z := by
    apply Balanced.mul
    · exact balL.pow _
    · exact balW.pow _
  have hd : (9 * z : E) ∣ (m : E) := by
    have hL : L ^ 2 ∣ (3 : E) := ⟨-W^2, by decide⟩
    have h1 : L ^ k ∣ (3 : E) ^ ((k + 1) / 2) := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd hL ((k + 1) / 2))
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    have h2 : z ∣ L ^ k := ⟨rot (-(j : ℤ)), by
      rw [show z = L^k * rot j from rfl, mul_assoc, mul_comm (rot (j : ℤ)),
        rotInv, mul_one]⟩
    obtain ⟨u, hu⟩ := h.2
    rw [hu, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (h2.trans h1)) _
  have hh : x = L ^ k * (strip 14 x).2 := stripEq x 14
  rcases makePart (strip 14 x).2 with hs | hs
  · exact ⟨z, hb, by rw [hs, ← mul_assoc] at hh; exact hh, hd⟩
  · refine ⟨-z, ?_, ?_, ?_⟩
    · exact Balanced.neg hb
    · rw [hs, mul_neg, ← mul_assoc] at hh
      rw [neg_mul]
      exact hh
    · rw [mul_neg, neg_dvd]
      exact hd

lemma getPair {m : ℕ} {x x₀ : E} (h : ready m x₀ = true)
    (hd : (m : E) ∣ x - x₀) :
    ∃ v u, MatchPair x x₀ v u ∧ Jac (mainPart x₀) u := by
  obtain ⟨z, hb, he, hz⟩ := splitCofactor _ _ h
  obtain ⟨t, ht⟩ := hz.trans hd
  have hp := (primaryCheck _).mp (Bool.and_eq_true_iff.mp h).1
  let d := mainPart x₀ + 9 * t
  have hd' : Primary d := by
    obtain ⟨r, hr⟩ := hp
    refine ⟨r + 3 * t, ?_⟩
    unfold d
    linear_combination hr
  obtain ⟨v, hv⟩ := getJac _ hd'
  obtain ⟨u, hu⟩ := getJac _ hp
  refine ⟨v, u, ⟨d, mainPart x₀, z, hv, hu, ?_, hb, ?_, he⟩, hu⟩
  · unfold d
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · unfold d
    linear_combination ht + he

lemma MatchPair.cube {a b : E} {v u : E →* E} (h : MatchPair a b v u)
    {x y : E} (he : a ∣ x - y^3) : v x = 0 ∨ v x = 1 := by
  rw [h.left he, map_pow]
  obtain ⟨_, _, _, hp, _⟩ := h
  rcases hp.root y with hy | hy
  · exact .inl (by rw [hy, zero_pow (by decide : 3 ≠ 0)])
  exact .inr hy

/-! ## Pseudodivision certificates over the integers -/

abbrev IP := List ℤ

def ev : IP → E → E
  | [], _ => 0
  | r :: rs, x => r + x * ev rs x

def scale (k : ℤ) (P : IP) : IP := P.map fun a => k*a

def plus : IP → IP → IP
  | [], t => t
  | r::rs, [] => r::rs
  | r::rs, s::ss => (r+s) :: plus rs ss

def times : IP → IP → IP
  | [], _ => []
  | r::rs, t => plus (scale r t) (0 :: times rs t)

def checkEq (P Q : IP) : Bool :=
  (plus P (scale (-1) Q)).all (fun x => x == 0)

lemma evPlus (P Q : IP) (x : E) : ev (plus P Q) x = ev P x + ev Q x := by
  induction P generalizing Q with
  | nil => simp [plus,ev]
  | cons p P ih =>
    cases Q with
    | nil => simp [plus,ev]
    | cons q Q =>
      rw [plus, ev, ih, ev, ev, Int.cast_add]
      ring

lemma evScale (k : ℤ) (P : IP) (x : E) : ev (scale k P) x = k * ev P x := by
  induction P with
  | nil => simp [scale,ev]
  | cons p P ih =>
    change ev ((k*p) :: scale k P) x = _
    rw [ev, ev, ih, Int.cast_mul]
    ring

lemma evTimes (P Q : IP) (x : E) : ev (times P Q) x = ev P x * ev Q x := by
  induction P with
  | nil => simp [times,ev]
  | cons p P ih =>
    rw [times, evPlus, evScale, ev, ev, ih, Int.cast_zero]
    ring

lemma evZeros (P : IP) (x : E) (h : P.all (fun i => i == 0) = true) : ev P x = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev, h.1, Int.cast_zero, ih h.2, mul_zero, add_zero]

lemma evEq {P Q : IP} (x : E) (h : checkEq P Q = true) : ev P x = ev Q x := by
  have he := evZeros _ x h
  rw [evPlus, evScale, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
    sub_eq_zero] at he
  exact he

def contentNat : IP → ℕ
  | [] => 0
  | p::ps => p.natAbs.gcd (contentNat ps)

lemma contentDvd {P : IP} {g : ℕ} (hg : g ∣ contentNat P)
    {x y : E} {m : ℕ} (hm : (m : E) ∣ x-y) :
    (g:E) ∣ ev P x ∧ (m : E)*g ∣ ev P x - ev P y := by
  induction P with
  | nil => simp [ev]
  | cons p ps ih =>
    rw [contentNat, Nat.dvd_gcd_iff] at hg
    have hd : (g:E) ∣ (p:E) := by
      have hh : (g:ℤ) ∣ p := Int.natAbs_dvd_natAbs.mp (by simpa using hg.1)
      obtain ⟨k, hk⟩ := hh
      rw [hk, Int.cast_mul, Int.cast_natCast]
      exact dvd_mul_right _ _
    obtain ⟨h1, h2⟩ := ih hg.2
    rw [ev, ev]
    refine ⟨dvd_add hd (dvd_mul_of_dvd_right h1 _), ?_⟩
    rw [show (p : E) + x * ev ps x - (p + y * ev ps y) =
      (x-y) * ev ps x + y * (ev ps x - ev ps y) by ring]
    exact dvd_add (mul_dvd_mul hm h1) (dvd_mul_of_dvd_right h2 _)

lemma evCong {x y : E} {m : ℕ} (hm : (m : E) ∣ x-y) (P : IP) :
    (m : E)*contentNat P.tail ∣ ev P x - ev P y := by
  cases P with
  | nil => simp [ev]
  | cons p ps =>
    obtain ⟨h1, h2⟩ := contentDvd (dvd_refl (contentNat ps)) hm
    rw [List.tail_cons, ev, ev, show (p : E) + x * ev ps x - (p + y * ev ps y) =
      (x-y) * ev ps x + y * (ev ps x - ev ps y) by ring]
    exact dvd_add (mul_dvd_mul hm h1) (dvd_mul_of_dvd_right h2 _)

def boundedBy (m : ℕ) (P : IP) (k : ℤ) : Bool :=
  decide (k ≠ 0 ∧ k ∣ (3 * m * (contentNat P.tail : ℤ)) ^ 32)

lemma boundedValue {x y : E} {v u : E →* E} {P : IP} {m : ℕ} {k : ℤ}
    (hm : (m:E) ∣ x-y) (h : MatchPair (ev P x) (ev P y) v u) (hk : boundedBy m P k) :
    v (k:E) = u (k:E) := by
  rw [boundedBy, decide_eq_true_eq] at hk
  apply h.scalar k hk.1
  apply dvd_trans _ (pow_dvd_pow_of_dvd (mul_dvd_mul_left (3:E) (evCong hm P)) 32)
  obtain ⟨z,hz⟩ := hk.2
  refine ⟨z, ?_⟩
  have he := congrArg (Int.cast (R := E)) hz
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at he
  rwa [← mul_assoc]

/-- One pseudodivision identity. The next row supplies the remainder. -/
structure Link where
  poly : IP
  k : ℤ
  c : ℤ
  quot : IP

def nextP : List Link → IP
  | [] => [1]
  | r::_ => r.poly

def lastP : List Link → IP
  | [] => [1]
  | r::rs => if rs.isEmpty then r.poly else lastP rs

def tag (q : ℕ) (rs : List Link) : ℤ := if rs.isEmpty then q else 1

def chainOK (m q : ℕ) : IP → List Link → Bool
  | _, [] => true
  | A, b::bs =>
    checkEq (scale b.k A)
      (plus (scale (b.c * tag q bs) (nextP bs)) (times b.poly b.quot)) &&
    boundedBy m b.poly b.k && boundedBy m b.poly b.c && chainOK m q b.poly bs

def atPoint (m : ℕ) (y : E) : List Link → Bool
  | [] => true
  | b::bs =>
    ready m (ev b.poly y) &&
    decide (((b.k ^ 2).gcd (mainPart (ev b.poly y)).norm : ℤ) ∣ 3 ^ 32) &&
    atPoint m y bs

lemma evLink {A : IP} {b : Link} {C : IP} {q : ℤ}
    (h : checkEq (scale b.k A) (plus (scale (b.c * q) C) (times b.poly b.quot))) (x : E) :
    ev b.poly x ∣ b.k * ev A x - ((b.c : E) * q * ev C x) := by
  have he := evEq x h
  rw [evScale, evPlus, evScale, Int.cast_mul, evTimes] at he
  rw [he, add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma linkTag {x y : E} {q : ℕ} {r : Link} {rs : List Link}
    {f g : E →* E} (hf : MatchPair (ev r.poly x) (ev r.poly y) f g)
    (h3 : ¬ 3 ∣ q)
    (hp : Projective (ev (lastP (r::rs)) x) (ev (lastP (r::rs)) y) q) :
    f (tag q rs : E) = g (tag q rs : E) := by
  rw [lastP] at hp
  unfold tag
  split
  · rename_i he
    rw [if_pos he] at hp
    exact hf.project (by omega) hp
  simp

lemma chainEq (m q : ℕ) (x y : E) (h3 : ¬ 3 ∣ q) (hm : (m:E) ∣ x-y)
    (rs : List Link) (A : IP) {v u : E →* E} (ha : MatchPair (ev A x) (ev A y) v u)
    (hs : chainOK m q A rs) (hr : atPoint m y rs)
    (hp : Projective (ev (lastP rs) x) (ev (lastP rs) y) q) :
    v (ev (nextP rs) x) = u (ev (nextP rs) y) := by
  induction rs generalizing A v u with
  | nil => simp [nextP,ev]
  | cons b bs ih =>
    simp only [chainOK, Bool.and_eq_true] at hs
    simp only [atPoint, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨he, hk⟩, hc⟩, hs⟩ := hs
    obtain ⟨⟨hb, hn⟩, hr⟩ := hr
    obtain ⟨f, g, hf, hg⟩ := getPair hb (dvd_of_mul_right_dvd (evCong hm b.poly))
    rw [nextP]
    apply ha.swap hf
    have hnz : g (b.k:E) ≠ 0 := hg.nonzeroOfGCD _ (by rw [norm_intCast, Int.cast_id]; exact hn)
    have hk' := boundedValue hm hf hk
    have hc' := boundedValue hm hf hc
    have ht := linkTag hf h3 hp
    have hnext : f (ev (nextP bs) x) = g (ev (nextP bs) y) := by
      cases bs with
      | nil => simp [nextP,ev]
      | cons c cs => exact ih b.poly hf hs hr (by simpa [lastP] using hp)
    apply mul_left_cancel₀ hnz
    conv_lhs => rw [← hk', ← map_mul, hf.left (evLink he x)]
    conv_rhs => rw [← map_mul, hf.right (evLink he y)]
    rw [map_mul, map_mul, map_mul, map_mul, ht, hc', hnext]

/-! ## Reference values and short modular certificates -/

def projectB (a b : E) (q z : ℕ) : Bool :=
  if q = 1 then true
  else
    let c := a * star b * (⟨1, z⟩ : E)^3
    decide ((q : ℤ) ∣ c.im ∧ c.re.gcd q = 1 ∧ b.norm.gcd q = 1)

lemma projectBSound {q z : ℕ} {a b : E} (h : projectB a b q z) :
    Projective a b (q:ℤ) := by
  rw [projectB] at h
  split at h
  · rename_i he
    rw [he, Nat.cast_one]
    exact Projective.one _ _
  dsimp only at h
  rw [decide_eq_true_eq] at h
  let t : E := ⟨1,z⟩
  let c := a * star b * t^3
  refine ⟨t,c.re,?_,h.2⟩
  obtain ⟨k,hk⟩ := h.1
  refine ⟨⟨0,k⟩,?_⟩
  change c - (c.re : E) = _
  ext <;> simp [show c.im = (q : ℤ) * k from hk]

lemma Projective.replace {a a' b : E} {q : ℤ} (hp : Projective a b q)
    (h : (q : E) ∣ a' - a) : Projective a' b q := by
  obtain ⟨z,r,hz,hg⟩ := hp
  refine ⟨z,r,?_,hg⟩
  rw [show a' * star b * z^3 - (r:E) =
    (a' - a) * star b * z^3 + (a * star b * z^3 - (r:E)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) hz

structure Table where
  m : ℕ
  q : ℕ
  rows : List Link
  refs : List ℤ

def point (t : ℤ) : E := (t:E) * W

def Table.verify (t : Table) (D : IP) : Bool :=
  decide (¬ 3 ∣ t.q) && chainOK t.m t.q D t.rows &&
  t.refs.all fun b =>
    let y := point b
    ready t.m (ev D y) && atPoint t.m y t.rows &&
    rejects (ev (nextP t.rows) y) (ev D y)

/-- The last polynomial in most chains is linear. For this case we
evaluate the projective test directly in integer coordinates. -/
def fastProject (P : IP) (x y : ℤ) (q z : ℕ) : Bool :=
  match P with
  | [a,b] =>
    if q = 1 then true
    else
      let c := b*x
      let d := b*y
      let r := a*(a-d) + c*d
      let s := a*(c-d)
      let t : ℤ := z
      let u := 1 + t*(t-3)*t
      let v := 3*t*(1-t)
      decide ((q:ℤ) ∣ r*v + s*(u-v) ∧ (r*u-s*v).gcd q = 1 ∧ (a*(a-d)+d*d).gcd q = 1)
  | _ => projectB (ev P (point x)) (ev P (point y)) q z

lemma fastProject_eq (P : IP) (x y : ℤ) (q z : ℕ) :
    fastProject P x y q z = projectB (ev P (point x)) (ev P (point y)) q z := by
  unfold fastProject
  split
  · rename_i a b
    rw [projectB]
    by_cases h : q = 1
    · simp only [h, ↓reduceIte]
    simp only [h, ↓reduceIte]
    let c := b*x
    let d := b*y
    let r := a*(a-d) + c*d
    let s := a*(c-d)
    let t : ℤ := z
    let u := 1 + t*(t-3)*t
    let v := 3*t*(1-t)
    have he : ev [a,b] (point x) * star (ev [a,b] (point y)) * (⟨1,z⟩ : E)^3 =
        (⟨r*u-s*v,r*v+s*(u-v)⟩ : E) := by
      ext <;> simp [r,s,c,d,u,v,t,point,W,ev,pow_succ] <;> ring
    have hn : (ev [a,b] (point y)).norm = a*(a-d)+d*d := by
      simp [nformula,d,point,W,ev]
      ring
    rw [he, hn]
  · rfl

def Table.test (t : Table) (x : ℤ) (idx z : ℕ) : Bool :=
  match t.refs[idx]? with
  | none => false
  | some b =>
    let P := lastP t.rows
    decide ((t.m : ℤ) ∣ x-b) && fastProject P x b t.q z

def IsCubeMod (a d : E) : Prop := ∃ x : E, d ∣ a - x^3

lemma pointCong {x y : ℤ} {m : ℕ} (h : (m : ℤ) ∣ x - y) :
    (m : E) ∣ point x - point y := by
  obtain ⟨k,hk⟩ := h
  unfold point
  rw [← sub_mul, ← Int.cast_sub, hk, Int.cast_mul, Int.cast_natCast]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma Table.sound {t : Table} {D : IP} {a x : ℤ} {idx z : ℕ}
    (h : t.verify D) (ht : t.test x idx z) (ha : (t.m : ℤ) ∣ a-x) (hq : (t.q : ℤ) ∣ a-x) :
    ¬ IsCubeMod (ev (nextP t.rows) (point a)) (ev D (point a)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h3, hc⟩, h⟩ := h
  rw [test] at ht
  split at ht
  · contradiction
  rename_i b hb
  dsimp only at ht
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht
  specialize h b (List.mem_of_getElem? hb)
  obtain ⟨⟨hr, hm⟩, hu⟩ := h
  have he : (t.m:E) ∣ point a - point b := by
    apply pointCong
    rw [← sub_add_sub_cancel a x b]
    exact dvd_add ha ht.1
  rw [fastProject_eq] at ht
  have hp := (projectBSound ht.2).replace (a' := ev (lastP t.rows) (point a))
    (by rw [Int.cast_natCast]; exact dvd_of_mul_right_dvd (evCong (pointCong hq) _))
  obtain ⟨v, u, hf, hg⟩ := getPair hr (dvd_of_mul_right_dvd (evCong he D))
  have hs := chainEq t.m t.q _ _ h3 he t.rows D hf hc hm hp
  obtain ⟨h0,h1⟩ := rejectsSound hg hu
  rintro ⟨y, hy⟩
  have hx := hf.cube hy
  rw [hs] at hx
  exact hx.elim h0 h1

/-! ## Finite orbits

The last value of every block is the first value of some verified block.
This covers transients as well as periodic tails. The word at each step
encodes witnesses only. Every congruence is checked again.
-/

structure Block where
  start : ℕ
  stop : ℕ
  len : ℕ
  digits : ℕ

def blockCheck (f : ℕ → ℕ) (p : ℕ → ℕ → Bool) (rad stop : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, x, _ => x == stop
  | n+1, x, w => p x (w % rad) && blockCheck f p rad stop n (f x) (w / rad)

def cover (f : ℕ → ℕ) (p : ℕ → ℕ → Bool) (rad x : ℕ) (blocks : List Block) : Bool :=
  (blocks.any fun b => b.start == x) &&
  blocks.all fun b =>
    decide (0 < b.len) && blockCheck f p rad b.stop b.len b.start b.digits &&
    blocks.any fun c => c.start == b.stop

lemma blockSound {f : ℕ → ℕ} {p : ℕ → ℕ → Bool} {rad stop n x w : ℕ}
    (h : blockCheck f p rad stop n x w) :
    f^[n] x = stop ∧ ∀ i < n, ∃ z, p (f^[i] x) z := by
  induction n generalizing x w with
  | zero => exact ⟨by simpa [blockCheck] using h, by simp⟩
  | succ n ih =>
    rw [blockCheck, Bool.and_eq_true] at h
    obtain ⟨hs,ht⟩ := ih h.2
    rw [Function.iterate_succ_apply]
    refine ⟨hs, ?_⟩
    rintro (_ | i) hi
    · exact ⟨_,h.1⟩
    rw [Function.iterate_succ_apply]
    exact ht i (by omega)

lemma coverSound {f : ℕ → ℕ} {p : ℕ → ℕ → Bool} {rad x : ℕ} {blocks : List Block}
    (h : cover f p rad x blocks) (i : ℕ) : ∃ z, p (f^[i] x) z := by
  simp only [cover, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hx,ha⟩ := h
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨⟨hn,hc⟩,hs⟩ := ha b hb
    obtain ⟨he,ht⟩ := blockSound hc
    by_cases hi : i < b.len
    · exact ht _ hi
    rw [← Nat.sub_add_cancel (le_of_not_gt hi), Function.iterate_add_apply, he]
    exact ih (i - b.len) (by omega) hs

/-! ## The fifth-root test -/

abbrev Row := ℕ × ℕ × ℕ

def scaleRow (p i : ℕ) (w : Row) : Row :=
  (i*w.1%p, i*w.2.1%p, i*w.2.2%p)

def phi5 : IP := [1,1,1,1,1]

def mono (k : ℕ) (a : ℤ) : IP := List.replicate k 0 ++ [a]

def source5 (j : Row) : IP :=
  plus (plus (plus [1] (mono j.1 2)) (mono j.2.1 8)) (mono j.2.2 16)

structure Variant where
  j : Row
  k : ℕ
  quot : IP
  table : Table

def Variant.verify (o : Variant) (N : ℕ) : Bool :=
  decide (o.table.m ∣ N ∧ o.table.q ∣ N) &&
  checkEq (times (mono o.k 1) (source5 o.j))
    (plus (nextP o.table.rows) (times phi5 o.quot)) && o.table.verify phi5

structure Line where
  w : Row
  modulus : ℕ
  opts : List Variant
  blocks : List Block

def signed (s n : ℕ) : ℤ := if s = 0 then n else -(n:ℤ)

def ell (u : ℕ) : ℕ := u / 256 % 1400

def Line.tick (l : Line) (w : Row) (x u : ℕ) : Bool :=
  match l.opts[u % 2]? with
  | none => false
  | some o =>
    decide (ell u ∣ 1386) &&
    decide (scaleRow 5 (ell u) o.j = scaleRow 5 2 w) &&
    o.table.test (signed (u/128%2) (x^(ell u) % l.modulus)) (u/2%64) (u/358400)

def oneWord : ℕ := 1000000000000

def Line.four (l : Line) (x u : ℕ) : Bool :=
  l.tick (scaleRow 5 1 l.w) x (u%oneWord) &&
  l.tick (scaleRow 5 2 l.w) x (u/oneWord%oneWord) &&
  l.tick (scaleRow 5 3 l.w) x (u/oneWord^2%oneWord) &&
  l.tick (scaleRow 5 4 l.w) x (u/oneWord^3%oneWord)

def fiveStep (N x : ℕ) : ℕ := x^5 % N

def Line.verify (l : Line) : Bool :=
  (l.opts.all fun o => o.verify l.modulus) &&
  cover (fiveStep l.modulus) l.four (oneWord^4) (32%l.modulus) l.blocks

lemma orbit5 (n i : ℕ) :
    (fiveStep n)^[i] (32%n) = 2^(5^(i+1)) % n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, fiveStep, ← Nat.pow_mod, ← pow_mul,
      ← pow_succ]

lemma signedCong {m a b : ℕ} (h : a ≡ b [MOD m]) (s : ℕ) :
    (m : ℤ) ∣ signed s a - signed s b := by
  unfold signed
  split
  · exact h.symm.dvd
  rw [neg_sub_neg]
  exact h.dvd

lemma Line.choose {l : Line} (hl : l.verify) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4)
    {a : ℕ} (ha : 1 ≤ a) :
    ∃ (o : Variant) (r s : ℕ), r ∣ 1386 ∧
      scaleRow 5 r o.j = scaleRow 5 2 (scaleRow 5 i l.w) ∧ o.verify l.modulus ∧
      let y := point (signed s (2^(5^a*r)))
      ¬IsCubeMod (ev (nextP o.table.rows) y) (ev phi5 y) := by
  rw [verify, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨u,hu⟩ := coverSound hl.2 (a-1)
  rw [orbit5, Nat.sub_add_cancel ha] at hu
  simp only [four, Bool.and_eq_true] at hu
  obtain ⟨z,hz⟩ : ∃ z, l.tick (scaleRow 5 i l.w) (2^(5^a)%l.modulus) z := by
    interval_cases i
    · exact ⟨_,hu.1.1.1⟩
    · exact ⟨_,hu.1.1.2⟩
    · exact ⟨_,hu.1.2⟩
    · exact ⟨_,hu.2⟩
  rw [tick] at hz
  split at hz
  · contradiction
  rename_i o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  have hv := hl.1 o (List.mem_of_getElem? ho)
  refine ⟨o,ell z,z/128%2,hz.1.1,hz.1.2,hv,?_⟩
  simp only [Variant.verify, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hn : (2^(5^a*ell z)) ≡ (2^(5^a)%l.modulus)^(ell z)%l.modulus [MOD l.modulus] := by
    rw [pow_mul, Nat.ModEq, Nat.mod_mod, Nat.pow_mod]
  exact Table.sound hv.2 hz.2 (signedCong (hn.of_dvd hv.1.1.1) _)
    (signedCong (hn.of_dvd hv.1.1.2) _)

/-! ## Lifting the common shift

All exponents in a row are nonnegative. Differences of shifts are handled by
congruences, so the distinguished shift need not be the smallest one.
-/

def multiple := 41580

def Fits (b : ℕ) (e : Row) : Prop :=
  multiple ∣ b ∧ multiple ∣ e.1 ∧ multiple ∣ e.2.1 ∧ multiple ∣ e.2.2

def SumCube (r : Row) (b : ℕ) (e : Row) : Prop :=
  ∃ y : ℕ, y^3 = 2^b + r.1 * 2^e.1 + r.2.1 * 2^e.2.1 + r.2.2 * 2^e.2.2

def Close (p h a b : ℕ) (e : Row) : Prop :=
  e.1 ≡ b [MOD h*p^a] ∧ e.2.1 ≡ b [MOD h*p^a] ∧ e.2.2 ≡ b [MOD h*p^a]

def Digit (p h a b t j : ℕ) : Prop := t ≡ b + h*p^a*j [MOD h*p^(a+1)]

def Digits (p h a b : ℕ) (e w : Row) : Prop :=
  Digit p h a b e.1 w.1 ∧ Digit p h a b e.2.1 w.2.1 ∧ Digit p h a b e.2.2 w.2.2

def Small (p : ℕ) (w : Row) : Prop := w.1 < p ∧ w.2.1 < p ∧ w.2.2 < p

lemma firstDigit {p h a b t : ℕ} (hp : 0 < p) (ht : t ≡ b [MOD h*p^a]) :
    ∃ j < p, Digit p h a b t j := by
  let m := h*p^a
  let c := (b/m) % p
  let j := ((t/m) + p - c)%p
  refine ⟨j, Nat.mod_lt _ hp, ?_⟩
  have he : t/m ≡ b/m + j [MOD p] := by
    change t/m % p = (b/m + ((t/m + p - c)%p))%p
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod (b/m) p]
    have hc : c < p := Nat.mod_lt _ hp
    rw [show b/m % p + (t/m+p-c) = t/m+p by
        exact Nat.add_sub_of_le ((Nat.le_of_lt hc).trans (Nat.le_add_left _ _)), Nat.add_mod_right]
  have hm := (he.mul_left' m).add_left (t%m)
  rw [Nat.mod_add_div t m, mul_add, ← add_assoc,
    show t%m = b%m from ht, Nat.mod_add_div b m] at hm
  unfold Digit
  rw [pow_succ, ← mul_assoc]
  exact hm

lemma nextDigits {p h a b : ℕ} {e : Row} (hp : 0 < p) (ht : Close p h a b e) :
    ∃ w, Small p w ∧ Digits p h a b e w := by
  obtain ⟨i,hi,h₁⟩ := firstDigit hp ht.1
  obtain ⟨j,hj,h₂⟩ := firstDigit hp ht.2.1
  obtain ⟨k,hk,h₃⟩ := firstDigit hp ht.2.2
  exact ⟨(i,j,k),⟨hi,hj,hk⟩,h₁,h₂,h₃⟩

lemma liftAll {p h s b : ℕ} {e : Row} (hp : 1 < p) (hh : 0 < h)
    (hf : Fits b e) (hb : h*p^s ∣ multiple)
    (step : ∀ a ≥ s, ∀ w, Small p w → Digits p h a b e w → w = (0,0,0)) :
    e = (b,b,b) := by
  have all (i : ℕ) : Close p h (s+i) b e := by
    induction i with
    | zero =>
      have hm (x : ℕ) (hx : multiple ∣ x) : x ≡ b [MOD h*p^s] :=
        (Nat.modEq_zero_iff_dvd.mpr (hb.trans hx)).trans
          (Nat.modEq_zero_iff_dvd.mpr (hb.trans hf.1)).symm
      exact ⟨hm _ hf.2.1, hm _ hf.2.2.1, hm _ hf.2.2.2⟩
    | succ i ih =>
      obtain ⟨w,hw,hd⟩ := nextDigits (by omega : 0 < p) ih
      obtain rfl := step _ (by omega) _ hw hd
      simpa [Close, Digits, Digit, ← Nat.add_assoc] using hd
  let i := e.1 + e.2.1 + e.2.2 + b
  have ht : s+i < h*p^(s+i) := (Nat.lt_pow_self hp).trans_le (Nat.le_mul_of_pos_left _ hh)
  obtain ⟨h₁,h₂,h₃⟩ := all i
  exact Prod.ext (h₁.eq_of_lt_of_lt (by omega) (by omega))
    (Prod.ext (h₂.eq_of_lt_of_lt (by omega) (by omega)) (h₃.eq_of_lt_of_lt (by omega) (by omega)))

lemma combineMod {x y n m : ℕ} (h : x ≡ y [MOD n]) (g : x ≡ y [MOD m]) :
    x ≡ y [MOD n.lcm m] := by
  rw [Nat.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.lcm_dvd (by simpa using Int.natAbs_dvd_natAbs.mpr h.dvd)
    (by simpa using Int.natAbs_dvd_natAbs.mpr g.dvd)

lemma Digit.toPeriod {p h a b t i c r j : ℕ} (hd : Digit p (h*c) a b t i)
    (hb : multiple ∣ b) (ht : multiple ∣ t) (hl : h*r ∣ multiple) (hr : p.Coprime r)
    (hj : (r*j)%p = (c*i)%p) :
    t ≡ b + (h*(r*p^a))*j [MOD (h*(r*p^a))*p] := by
  have h1 : t ≡ b + h * (r*p^a) * j [MOD h*p^(a+1)] := by
    have ht₁ := Nat.ModEq.of_dvd
      (mul_dvd_mul_right (dvd_mul_right h c) (p^(a+1))) hd
    have h2 := ((show c*i ≡ r*j [MOD p] from hj.symm).mul_left' (h*p^a)).add_left b
    rw [mul_assoc h (p^a) p, ← pow_succ,
      show h*p^a*(c*i) = h*c*p^a*i by ring, show h*p^a*(r*j)= h*(r*p^a)*j by ring] at h2
    exact ht₁.trans h2
  have h2 : t ≡ b + h*(r*p^a)*j [MOD h*r] := by
    apply (Nat.modEq_zero_iff_dvd.mpr (hl.trans ht)).trans
    symm
    rw [Nat.modEq_zero_iff_dvd, ← mul_assoc h r]
    exact dvd_add (hl.trans hb) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have he := combineMod h1 h2
  rw [Nat.lcm_mul_left, (hr.pow_left _).lcm_eq_mul, show h * (p^(a+1)*r) =
    h * (r*p^a) * p by ring] at he
  exact he

def weighted {R : Type} [CommRing R] (r j : Row) (u : R) : R :=
  1 + (r.1 : R) * u^j.1 + r.2.1 * u^j.2.1 + r.2.2 * u^j.2.2

lemma shiftCube {R : Type} [CommRing R] {p h a b c l : ℕ} {e w r j : Row}
    (hf : Fits b e) (hy : SumCube r b e) (hd : Digits p (h*c) a b e w)
    (hl : h*l ∣ multiple) (hr : p.Coprime l) (hj : scaleRow p l j = scaleRow p c w)
    (hn : h*(l*p^a)*p ≠ 0) (u : R) (hu : (2:R)^(h*(l*p^a)) = u) (hp : u^p = 1) :
    ∃ z : R, weighted r j u = z^3 := by
  obtain ⟨y,he⟩ := hy
  let m := h*(l*p^a)
  have hm : (2:R)^(m*p) = 1 := by rw [pow_mul, hu, hp]
  have term {x i k : ℕ} (hx : multiple ∣ x) (hi : Digit p (h*c) a b x i)
      (hk : (l*k)%p = (c*i)%p) : (2:R)^x = 2^b*u^k := by
    rw [pow_eq_pow_of_modEq (hi.toPeriod hf.1 hx hl hr hk) hm,
      pow_add, pow_mul (2:R) (h*(l*p^a)), hu]
  simp only [scaleRow, Prod.mk.injEq] at hj
  have he' := congrArg (Nat.cast (R := R)) he
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    term hf.2.1 hd.1 hj.1, term hf.2.2.1 hd.2.1 hj.2.1, term hf.2.2.2 hd.2.2 hj.2.2] at he'
  have hprod : (y:R)^3 = (2:R)^b * weighted r j u := by
    rw [he', weighted]
    ring
  obtain ⟨d,hb⟩ := (show 3 ∣ multiple by decide).trans hf.1
  obtain ⟨z,hz⟩ := ((IsUnit.of_pow_eq_one hm hn).pow d).exists_left_inv
  refine ⟨z*y, ?_⟩
  rw [mul_pow, hprod, ← mul_assoc, hb, mul_comm 3 d, pow_mul, ← mul_pow, hz, one_pow, one_mul]

abbrev Residue (d : E) := E ⧸ Ideal.span {d}
def red (d : E) : E →+* Residue d := Ideal.Quotient.mk _

lemma redZero (d : E) : red d d = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)

lemma cubeByRed {a d : E} {z : Residue d} (he : red d a = z^3) : IsCubeMod a d := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨x, Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ?_)⟩
  rw [map_pow, hx]
  exact he

lemma evMono (k : ℕ) (c : ℤ) (x : E) : ev (mono k c) x = c * x^k := by
  induction k with
  | zero => simp [mono,ev]
  | succ k ih =>
    rw [show mono (k+1) c = 0 :: mono k c by simp [mono, List.replicate_succ], ev, ih,
      pow_succ, Int.cast_zero, zero_add]
    ring

lemma evPhi (x : E) : x^5 - 1 = (x-1) * ev phi5 x := by
  norm_num [phi5,ev]
  ring

lemma redSource (d x : E) (j : Row) :
    red d (ev (source5 j) x) = weighted (2,8,16) j (red d x) := by
  simp [source5, evPlus, evMono, ev, weighted, map_ofNat]

lemma signSix (d : E) (s n : ℕ) :
    red d (point (signed s (2^n))) ^ 6 = (2:Residue d)^(6*n) := by
  have hw : W^6 = 1 := by rw [show (6:ℕ)=3*2 from rfl, pow_mul, wCube, one_pow]
  rw [← map_pow, point, mul_pow, hw, mul_one, mul_comm 6 n, pow_mul]
  unfold signed
  split <;> simp [map_ofNat, show Even 6 by decide]

lemma normalObstruction {a b : ℕ} {e w : Row}
    (hf : Fits b e) (hy : SumCube (2,8,16) b e) (hd : Digits 5 12 a b e w)
    (l : Line) (hl : l.verify) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4)
    (hw : w = scaleRow 5 i l.w) (ha : 1 ≤ a) : False := by
  obtain ⟨o,r,s,hr,hj,ho,hno⟩ := l.choose hl hi hi' ha
  rw [← hw] at hj
  let x := point (signed s (2^(5^a*r)))
  let d := ev phi5 x
  let u := red d x
  have hu : u ^ 5 = 1 := by
    have he := congrArg (red d) (evPhi x)
    rw [map_sub, map_one, map_pow, map_mul, show ev phi5 x = d from rfl,
      redZero, mul_zero, sub_eq_zero] at he
    exact he
  have ht : (2 : Residue d) ^ (6 * (r*5^a)) = u := by
    rw [mul_comm r (5^a), ← signSix d s, show red d x = u from rfl,
      show (6:ℕ) = 5+1 by rfl, pow_succ, hu, one_mul]
  have hp := Nat.pos_of_dvd_of_pos hr (by decide)
  obtain ⟨z, hz⟩ := shiftCube (h := 6) (c := 2) hf hy hd
    (mul_dvd_mul_left 6 hr |>.trans (by decide : 6*1386 ∣ multiple))
    (Nat.Coprime.of_dvd_right hr (by decide : Nat.Coprime 5 1386)) hj
    (by positivity) u ht hu
  simp only [Variant.verify, Bool.and_eq_true] at ho
  have he := evEq x ho.1.2
  rw [evTimes, evPlus, evTimes, evMono, Int.cast_one, one_mul] at he
  have hs := congrArg (red d) he
  rw [map_mul, map_pow, redSource, map_add, map_mul, show ev phi5 x = d from rfl,
    redZero, zero_mul, add_zero, hz] at hs
  apply hno
  apply cubeByRed (z := u^(2*o.k)*z)
  rw [hs.symm, mul_pow, ← pow_mul]
  change u^o.k * z^3 = _
  rw [show 2*o.k*3 = 5*o.k + o.k by ring, pow_add, pow_mul, hu, one_pow, one_mul]

abbrev Certified := {l : Line // l.verify = true}

def includes (F : List Certified) (w : Row) : Bool :=
  F.any fun l => [1,2,3,4].any fun i => w == scaleRow 5 i l.val.w

def grid (p : ℕ) (check : Row → Bool) : Bool :=
  (List.range p).all fun i => (List.range p).all fun j =>
    (List.range p).all fun k => check (i,j,k)

lemma gridSound {p : ℕ} {check : Row → Bool} (hg : grid p check)
    {w : Row} (hw : Small p w) : check w := by
  simp only [grid, List.all_eq_true, List.mem_range] at hg
  exact hg _ hw.1 _ hw.2.1 _ hw.2.2

def exhausts (F : List Certified) : Bool :=
  grid 5 fun w => decide (w.1 = 0 ∧ w.2.1 = w.2.2) || includes F w

lemma forceSpecial {a b : ℕ} {e w : Row}
    (hf : Fits b e) (hy : SumCube (2,8,16) b e) (hd : Digits 5 12 a b e w)
    (F : List Certified) (he : exhausts F) (hw : Small 5 w) (ha : 1 ≤ a) :
    w.1 = 0 ∧ w.2.1 = w.2.2 := by
  unfold exhausts at he
  have hh := gridSound he hw
  simp only [Bool.or_eq_true, decide_eq_true_eq, includes, List.any_eq_true, beq_iff_eq] at hh
  apply hh.resolve_right
  rintro ⟨l, _, i, hi, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  exact normalObstruction hf hy hd l.val l.property (by omega : 1 ≤ i) (by omega) h ha

/-! ## The remaining fifth-root direction and the cubic directions -/

def level (p a : ℕ) := (p^a - 1)/2

lemma levelKey {p : ℕ} (hp : Odd p) (a : ℕ) :
    2 * level p a + 1 = p^a := by
  have : Odd (p ^ a) := hp.pow
  obtain ⟨k,hk⟩ := this
  unfold level
  omega

lemma levelStep {p : ℕ} (hp : Odd p) (a : ℕ) :
    2^level p (a+1) = 2^((p-1)/2) * (2^level p a)^p := by
  rw [← pow_mul, ← pow_add]
  congr 1
  have h := congrArg (· * p) (levelKey hp a)
  have h' := levelKey hp (a+1)
  obtain ⟨k,hk⟩ := hp
  rw [pow_succ] at h'
  rw [add_mul, one_mul, mul_assoc] at h
  omega

lemma levelMul {p l : ℕ} (hp : Odd p) (hl : Odd l) (a : ℕ) :
    2^((l*p^a-1)/2) = 2^((l-1)/2) * (2^level p a)^l := by
  rw [← pow_mul, ← pow_add]
  congr 1
  have h := congrArg (· * l) (levelKey hp a)
  rw [add_mul, one_mul, mul_assoc, mul_comm (p^a) l] at h
  obtain ⟨k,hk⟩ := hl
  omega

def orbitClosed (p m low : ℕ) (xs : List ℕ) : Bool :=
  xs.contains (2^level p low % m) &&
  xs.all fun x => xs.contains (2^((p-1)/2) * x^p % m)

lemma inOrbit {p m low a : ℕ} {xs : List ℕ} (hp : Odd p)
    (hc : orbitClosed p m low xs) (ha : low ≤ a) : (2^level p a % m) ∈ xs := by
  simp only [orbitClosed, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hc
  induction a, ha using Nat.le_induction with
  | base => exact hc.1
  | succ a _ ih =>
    rw [levelStep hp, Nat.mul_mod, Nat.pow_mod (2^level p a)]
    simpa only [Nat.mul_mod, Nat.mod_mod] using hc.2 _ ih

def denC : IP := [1,0,0,0,0,8,0,0,0,0,32]

def specialTable : Table :=
  ⟨196614, 1, [⟨[3,0,0,0,-96],-96,3,[0,8,1,0,0,0,32]⟩,
    ⟨[-32,-8,-1],-1,-98307,[-3072,768,-96]⟩],
    [128,4096,61442,65410,65666,69634,126980,135172,192518]⟩

def specialOrbit : List ℕ := [4,4096,65542,135172,131080,69634]

def specialTry (x j : ℕ) : Bool :=
  [1,3,7,9,11,77].any fun l =>
    decide (l % 5 = j) && (List.range 9).any fun i =>
      specialTable.test (↑(2^((l-1)/2) * x^l % 196614 : ℕ)) i 0

def specialCheck : Bool :=
  specialTable.verify denC && orbitClosed 5 196614 1 specialOrbit &&
  specialOrbit.all fun x => [1,2,3,4].all fun j => specialTry x j

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma specialGood : specialCheck = true := by decide +kernel

lemma specialReject {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) (hj' : j < 5) :
    ∃ l : ℕ, l ∣ 693 ∧ Odd l ∧ l%5 = j ∧
      let t := point (↑(2^((l*5^a-1)/2) : ℕ))
      ¬ IsCubeMod (ev [3,0,0,0,-96] t) (ev denC t) := by
  have h := specialGood
  rw [specialCheck, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hx := inOrbit (by decide : Odd 5) h.1.2 ha
  have ht := List.all_eq_true.mp (h.2 _ hx) j
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [specialTry, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨l,hl,he,i,_,hci⟩ := ht
  have hv : l ∣ 693 ∧ Odd l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨l,hv.1,hv.2,he,?_⟩
  dsimp only
  have hcon : (2^((l*5^a-1)/2)) ≡ 2^((l-1)/2) * (2^level 5 a % 196614)^l %
      196614 [MOD 196614] := by
    rw [levelMul (by decide : Odd 5) hv.2, Nat.ModEq, Nat.mod_mod]
    exact ((Nat.mod_modEq (2^level 5 a) 196614).symm.pow l).mul_left _
  exact Table.sound h.1.1 hci hcon.symm.dvd (by change (1 : ℤ) ∣ _; exact one_dvd _)

lemma pointSquare {n : ℕ} (hn : Odd n) (s : ℕ) (d : E) :
    2 * red d (point (signed s (2^((n-1)/2)))) ^ 2 =
      red d W ^ 2 * 2^n := by
  have ht : 2 * (2^((n-1)/2) : Residue d)^2 = 2^n := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    obtain ⟨r, hr⟩ := hn
    omega
  rw [point, map_mul, mul_pow, ← mul_assoc, mul_comm _ (red d W ^ 2)]
  congr 1
  unfold signed
  split <;> simpa [map_ofNat] using ht

lemma redW (d : E) : red d W ^ 3 = 1 := by rw [← map_pow, wCube, map_one]

lemma specialIdent (u : E) :
    (2*u^2)^10 + 1 = ev denC u * ev denC (-u) := by
  norm_num [denC, ev]
  ring

lemma specialPower {n : ℕ} (hn : Odd n) :
    let t := point (↑(2^((n-1)/2) : ℕ))
    let d := ev denC t
    let x := (2:Residue d)^n
    x^12 = -4 * red d t ^ 4 ∧ (x^12)^5 = 1 := by
  let t := point (↑(2^((n-1)/2) : ℕ))
  let d := ev denC t
  let x := (2:Residue d)^n
  let w := red d W
  have hw : w^3 = 1 := redW _
  have h1 : 2 * red d t ^ 2 = w^2 * x := pointSquare hn 0 d
  have h2 := congrArg (red d) (specialIdent t)
  rw [map_add, map_one, map_pow, map_mul, map_ofNat, map_pow, h1, map_mul,
    show ev denC t = d from rfl, redZero, zero_mul, mul_pow] at h2
  have hw' : (w^2)^10 = w^2 := by
    rw [← pow_mul, show (2:ℕ)*10 = 3*6+2 by decide, pow_add, pow_mul, hw, one_pow, one_mul]
  rw [hw'] at h2
  have h3 : x^10 = -w := by
    have hm := congrArg (w * ·) h2
    rw [mul_add, ← mul_assoc, ← pow_succ', hw, one_mul, mul_one, mul_zero] at hm
    exact eq_neg_of_add_eq_zero_left hm
  change x^12 = -4 * red d t ^ 4 ∧ (x^12)^5 = 1
  constructor
  · have h4 := congrArg (· ^ 2) h1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (2:ℕ)*2 = 3+1 by decide,
      pow_succ w, hw, one_mul] at h4
    rw [show (12:ℕ) = 10+2 by decide, pow_add, h3]
    linear_combination h4
  · rw [← pow_mul, show (12:ℕ)*5 = 10*6 by decide, pow_mul, h3, Even.neg_pow (by decide),
      show (6:ℕ) = 3*2 by decide, pow_mul, hw, one_pow]

lemma specialObstruction {a b j : ℕ} {e : Row}
    (hf : Fits b e) (hy : SumCube (2,8,16) b e)
    (hd : Digits 5 12 a b e (0,j,j)) (ha : 1 ≤ a) (hj : 1 ≤ j) (hj' : j < 5) : False := by
  obtain ⟨l, hl, ho, he, hno⟩ := specialReject ha hj hj'
  let n := l * 5^a
  let t := point (↑(2^((n-1)/2) : ℕ))
  let d := ev denC t
  let x := (2:Residue d)^n
  obtain ⟨hx, hx'⟩ := specialPower (n := n) (ho.mul ((by decide : Odd 5).pow))
  have hrow : scaleRow 5 l (0,1,1) = scaleRow 5 1 (0,j,j) := by
    simp [scaleRow,he,Nat.mod_eq_of_lt hj']
  have hp := Nat.pos_of_dvd_of_pos hl (by decide)
  obtain ⟨z, hz⟩ := shiftCube (h := 12) (c := 1) hf hy hd
    ((mul_dvd_mul_left 12 hl).trans (by decide : 12*693 ∣ multiple))
    (Nat.Coprime.of_dvd_right hl (by decide : Nat.Coprime 5 693)) hrow
    (by positivity) (x^12) (by rw [mul_comm 12, pow_mul]) hx'
  apply hno
  apply cubeByRed (z := z)
  rw [← hz]
  change red d (ev [3,0,0,0,-96] t) = weighted (2,8,16) (0,1,1) (x^12)
  change x^12 = -4 * red d t ^ 4 at hx
  rw [hx]
  norm_num [ev, weighted, map_ofNat]
  ring

lemma forceC {b : ℕ} {e : Row} (hf : Fits b e) (hy : SumCube (2,8,16) b e)
    (F : List Certified) (he : exhausts F) : e = (b,b,b) := by
  refine liftAll (p := 5) (h := 12) (s := 1) (by decide) (by decide) hf (by decide) ?_
  rintro a ha ⟨i,j,k⟩ hw hd
  obtain ⟨rfl : i = 0, rfl : j = k⟩ := forceSpecial hf hy hd F he hw ha
  by_cases hj : j = 0
  · simp [hj]
  exact (specialObstruction hf hy hd ha (by omega) hw.2.1).elim

def denA : IP := [1,2,2]
def numA (j : Row) : E := weighted (1,2,4) j W

def orbitA : List ℕ :=
  [16,8192,8714176,2497952,186732016,248984192,214119376,214127552,
    62244016,56027792,133202176,195454352]

def modulusA : ℕ := 267649200

def checkA (P : E) (t l s : ℕ) : Bool :=
  let m := 9 * P.norm.natAbs
  let x := signed s (2^((l-1)/2) * t^l % m)
  let d := ev denA (point x)
  decide (m ∣ modulusA ∧ P ≠ 0) && ready 0 P && ready m d && rejects P d

def tryA (w : Row) (t : ℕ) : Bool :=
  [1,5].any fun l => [0,1].any fun s => checkA (numA (scaleRow 3 l w)) t l s

def checkGridA : Bool :=
  orbitClosed 3 modulusA 2 orbitA &&
  grid 3 fun w => (w == (0,0,0)) || orbitA.all (tryA w)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
lemma checkedA : checkGridA = true := by decide +kernel

lemma checkASound {P : E} {t l s r : ℕ} (h : checkA P t l s)
    (he : r ≡ 2^((l-1)/2)*t^l [MOD modulusA]) :
    ¬IsCubeMod P (ev denA (point (signed s r))) := by
  let m := 9 * P.norm.natAbs
  let u := signed s (2^((l-1)/2)*t^l % m)
  simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, _⟩,hp⟩,hr⟩,hu⟩ := h
  have ht : (m:ℤ) ∣ signed s r - u :=
    signedCong ((he.of_dvd hm).trans (Nat.mod_modEq _ m).symm) _
  have hd := dvd_of_mul_right_dvd (evCong (pointCong ht) denA)
  obtain ⟨v,f,hv,hf⟩ := getPair hr hd
  obtain ⟨z, hz⟩ := getJac (mainPart P) ((primaryCheck _).mp (Bool.and_eq_true_iff.mp hp).1)
  obtain ⟨a,ha,he,_⟩ := splitCofactor 0 P hp
  have hh : MatchPair P P z z := ⟨_, _, _, hz, hz, by simp, ha, he, he⟩
  have hP : P ∣ (m:E) := by
    unfold m
    rw [Nat.cast_mul, ← Int.cast_natCast P.norm.natAbs, Int.natCast_natAbs, abs_of_nonneg (normNonneg _),
      normMul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hx := hv.swap hh (hh.left (hP.trans hd))
  obtain ⟨h0,h1⟩ := rejectsSound hf hu
  rintro ⟨y,hy⟩
  have hc := hv.cube hy
  rw [hx] at hc
  exact hc.elim h0 h1

lemma pickA {a : ℕ} {w : Row} (ha : 2 ≤ a) (hw : Small 3 w) (hne : w ≠ (0,0,0)) :
    ∃ l s : ℕ, (l = 1 ∨ l = 5) ∧
      ¬IsCubeMod (numA (scaleRow 3 l w))
        (ev denA (point (signed s (2^((l*3^a-1)/2))))) := by
  have h := checkedA
  rw [checkGridA, Bool.and_eq_true] at h
  have h1 := gridSound h.2 hw
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h1
  have hx := (h1.resolve_left hne) _ (inOrbit (by decide : Odd 3) h.1 ha)
  simp only [tryA, List.any_eq_true] at hx
  obtain ⟨l,hl,s,_,hs⟩ := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  have ho : Odd l := by rcases hl with rfl | rfl <;> decide
  refine ⟨l,s,hl,checkASound hs ?_⟩
  rw [levelMul (by decide : Odd 3) ho]
  exact ((Nat.mod_modEq _ modulusA).symm.pow l).mul_left _

lemma smallPower {n : ℕ} (hn : Odd n) (s : ℕ) :
    let t := point (signed s (2^((n-1)/2)))
    let d := ev denA t
    (2:Residue d) ^ (4 * n) = red d W := by
  let t := point (signed s (2^((n-1)/2)))
  let d := ev denA t
  let u := red d W
  let x := (2:Residue d)^n
  have hm : (2*t^2)^2 + 1 = ev denA t * ev denA (-t) := by
    norm_num [denA,ev]
    ring
  have h1 : 2 * red d t ^ 2 = u^2*x := pointSquare hn s d
  have h2 := congrArg (red d) hm
  rw [map_add, map_one, map_pow, map_mul, map_ofNat, map_pow, h1, map_mul,
    show ev denA t = d from rfl, redZero, zero_mul, mul_pow, ← pow_mul,
    show (2:ℕ)*2 = 3+1 by decide, pow_succ u, show u^3 = 1 from redW _, one_mul] at h2
  have h3 : u * x^2 = -1 := eq_neg_of_add_eq_zero_left h2
  have h4 : u^2 * x^4 = 1 := by
    have ht := congrArg (· ^ 2) h3
    rw [mul_pow, ← pow_mul, neg_sq, one_pow] at ht
    exact ht
  change (2:Residue d) ^ (4 * n) = u
  rw [mul_comm, pow_mul]
  change x^4 = u
  calc
    x^4 = u^3 * x^4 := by rw [show u ^ 3 = 1 from redW _,one_mul]
    _ = u := by rw [pow_succ', mul_assoc, h4, mul_one]

lemma forceA {b : ℕ} {e : Row} (hf : Fits b e) (hy : SumCube (1,2,4) b e) :
    e = (b,b,b) := by
  refine liftAll (p := 3) (h := 4) (s := 2) (by decide) (by decide) hf (by decide) ?_
  intro a ha w hw hd
  by_contra hne
  obtain ⟨l,s,hl,hno⟩ := pickA ha hw hne
  let n := l * 3^a
  let t := point (signed s (2^((n-1)/2)))
  let d := ev denA t
  have hv : 4*l ∣ multiple ∧ Nat.Coprime 3 l ∧ Odd l ∧ 0 < l := by
    rcases hl with rfl | rfl <;> decide
  have hj : scaleRow 3 l (scaleRow 3 l w) = scaleRow 3 1 w := by
    rcases hl with rfl | rfl <;> simp [scaleRow]
    omega
  have hp := hv.2.2.2
  obtain ⟨z,hz⟩ := shiftCube (h := 4) (c := 1) hf hy hd hv.1 hv.2.1 hj
    (by positivity) (red d W)
    (smallPower (n := n) (hv.2.2.1.mul ((by decide : Odd 3).pow)) s) (redW _)
  apply hno
  apply cubeByRed (z := z)
  rw [← hz]
  simp [numA,weighted,d,t,n,map_ofNat]

/-! ## The initial residue sieve

The first four lifts use the same three-coordinate sieve as in the earlier
work on the two reduced targets. For the larger periods we certify each
lift separately. Repeated residues are allowed throughout.
-/
namespace Sieve
def bits (r : Row) : ℕ := 1 + 2^r.1 + 2^r.2.1 + 2^r.2.2

def cubeTest (p x : ℕ) : Bool :=
  let u := x % p
  decide (u = 0 ∨ u^((p-1)/3) % p = 1)

def accepts (ps : List ℕ) (r : Row) : Bool :=
  ps.all (fun p => cubeTest p (bits r))

def liftRows (m k : ℕ) (ps : List ℕ) (rs : List Row) : List Row :=
  (rs.flatMap fun r => (List.range k).flatMap fun i => (List.range k).flatMap fun j =>
    (List.range k).map fun s =>
      (r.1 + 3*m*i, r.2.1 + 3*m*j, r.2.2 + 3*m*s)).filter (accepts ps)

def proj (m b c t : ℕ) : Row := (b % (3*m), c % (3*m), t%(3*m))

lemma periodic (p m v : ℕ) (h : 2^m % p = 1) (hp : 1 < p) :
    2^v % p = 2^(v%m) % p := by
  have h' : 2^m ≡ 1 [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using h
  have he := (h'.pow (v/m)).mul_left (2^(v%m))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at he
  exact he

def validFor (m p : ℕ) : Prop :=
  1 < p ∧ 2^(3*m) % p = 1 ∧ ∀ j : Fin p, cubeTest p (j.val^3)

instance (m p : ℕ) : Decidable (validFor m p) := by unfold validFor; infer_instance

lemma accept_true {m b c t y : ℕ} {ps : List ℕ} (e : y^3 = bits (b,c,t))
    (h : ∀ p ∈ ps, validFor m p) : accepts ps (proj m b c t) := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hp1, hpw, hv⟩ := h p hp
  have hc : bits (proj m b c t) % p = (y%p)^3 % p := by
    rw [← Nat.pow_mod, e]
    unfold proj bits
    dsimp
    have et : 2^t ≡ 2^(t%(3*m)) [MOD p] := periodic p (3*m) t hpw hp1
    have eb : 2^b ≡ 2^(b%(3*m)) [MOD p] := periodic p (3*m) b hpw hp1
    have ec : 2^c ≡ 2^(c%(3*m)) [MOD p] := periodic p (3*m) c hpw hp1
    exact (((eb.add_left 1).add ec).add et).symm
  have hh := hv ⟨y%p, Nat.mod_lt _ (by omega)⟩
  unfold cubeTest at *
  rw [hc]
  exact hh

lemma lift_index (x m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ j ∈ List.range k, x%(m*k) = x%m + m*j := by
  refine ⟨(x%(m*k))/m, List.mem_range.mpr ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm k]
    exact Nat.mod_lt _ (by positivity)
  · have he := Nat.mod_add_div (x%(m*k)) m
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k)] at he
    exact he.symm

lemma lift_good {m k b c t y : ℕ} {rs : List Row} {ps : List ℕ}
    (hm : 0 < m) (hk : 0 < k) (e : y^3 = bits (b,c,t))
    (h : ∀ p ∈ ps, validFor (m*k) p) (hr : proj m b c t ∈ rs) :
    proj (m*k) b c t ∈ liftRows m k ps rs := by
  refine List.mem_filter.mpr ⟨?_, accept_true e h⟩
  obtain ⟨i,hi,hb⟩ := lift_index b (3*m) k (by omega) hk
  obtain ⟨j,hj,hc⟩ := lift_index c (3*m) k (by omega) hk
  obtain ⟨s,hs,ht⟩ := lift_index t (3*m) k (by omega) hk
  refine List.mem_flatMap.mpr ⟨_,hr,List.mem_flatMap.mpr
    ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨s,hs,?_⟩⟩⟩⟩
  simp [proj,← Nat.mul_assoc,hb,hc,ht]

def initial : List Row := (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
  (List.range 3).map fun l => (i,j,l)
def level2 := liftRows 1 2 [7,9] initial
def level4 := liftRows 2 2 [13] level2
def level12 := liftRows 4 3 [19,37,73,109] level4
def level60 := liftRows 12 5 [31,61,151,181,331,631,1321] level12


def permute (i j k : ℕ) : List Row :=
  [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]

def survivors (m : ℕ) : List Row :=
  permute 0 1 2 ++ permute 0 1 (m/2+2) ++ permute 1 3 4 ++ permute 1 (m-3) (m-2)

def centers (m : ℕ) : List Row :=
  [(0,1,2),(0,1,m/2+2),(1,3,4),(1,m-3,m-2)]

def liftCheck (m k : ℕ) (ps : List ℕ) : Bool :=
  (centers (3*m)).all fun r =>
    grid k fun a =>
      let t := (r.1+3*m*a.1,r.2.1+3*m*a.2.1,r.2.2+3*m*a.2.2)
      !accepts ps t || (survivors (3*(m*k))).contains t

lemma swapFirst {x y z m : ℕ} (h : (x,y,z) ∈ survivors m) : (y,x,z) ∈ survivors m := by
  have aux : ∀ a b c, (x,y,z) ∈ permute a b c → (y,x,z) ∈ permute a b c := by
    intro a b c h0
    simpa only [permute, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      and_assoc, and_comm, and_left_comm, or_assoc, or_left_comm, or_comm] using h0
  simp only [survivors, List.mem_append] at h ⊢
  exact h.imp (fun h1 => h1.imp (fun h2 => h2.imp (aux _ _ _) (aux _ _ _)) (aux _ _ _)) (aux _ _ _)

lemma swapLast {x y z m : ℕ} (h : (x,y,z) ∈ survivors m) : (x,z,y) ∈ survivors m := by
  have aux : ∀ a b c, (x,y,z) ∈ permute a b c → (x,z,y) ∈ permute a b c := by
    intro a b c h0
    simpa only [permute, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      and_assoc, and_comm, and_left_comm, or_assoc, or_left_comm, or_comm] using h0
  simp only [survivors, List.mem_append] at h ⊢
  exact h.imp (fun h1 => h1.imp (fun h2 => h2.imp (aux _ _ _) (aux _ _ _)) (aux _ _ _)) (aux _ _ _)

lemma liftCenter {m k x y z u : ℕ} {ps : List ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : u^3 = bits (x,y,z)) (hv : ∀ p ∈ ps, validFor (m*k) p)
    (hl : liftCheck m k ps) (hr : proj m x y z ∈ centers (3*m)) :
    proj (m*k) x y z ∈ survivors (3*(m*k)) := by
  rw [liftCheck, List.all_eq_true] at hl
  obtain ⟨i,hi,hx⟩ := lift_index x (3*m) k (by omega) hk
  obtain ⟨j,hj,hy⟩ := lift_index y (3*m) k (by omega) hk
  obtain ⟨s,hs,hz⟩ := lift_index z (3*m) k (by omega) hk
  have hg := gridSound (hl _ hr) (w := (i,j,s))
    ⟨List.mem_range.mp hi, List.mem_range.mp hj, List.mem_range.mp hs⟩
  have he := accept_true h hv
  simp only [proj, ← Nat.mul_assoc, hx,hy,hz] at he hg ⊢
  simpa [he] using hg

lemma liftCheckSound {m k x y z u : ℕ} {ps : List ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : u^3 = bits (x,y,z)) (hv : ∀ p ∈ ps, validFor (m*k) p)
    (hl : liftCheck m k ps) (hr : proj m x y z ∈ survivors (3*m)) :
    proj (m*k) x y z ∈ survivors (3*(m*k)) := by
  have aux : ∀ i j s, (i,j,s) ∈ centers (3*m) → proj m x y z ∈ permute i j s →
      proj (m*k) x y z ∈ survivors (3*(m*k)) := by
    intro i j s hc hp
    simp only [proj, permute, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨r,t,v⟩|⟨r,t,v⟩|⟨r,t,v⟩|⟨r,t,v⟩|⟨r,t,v⟩|⟨r,t,v⟩
    · exact liftCenter hm hk h hv hl (by simpa only [proj,r,t,v] using hc)
    · exact swapLast (liftCenter (x:=x) (y:=z) (z:=y) hm hk
        (h.trans (by simp only [bits]; ac_rfl)) hv hl (by simpa only [proj,r,t,v] using hc))
    · exact swapFirst (liftCenter (x:=y) (y:=x) (z:=z) hm hk
        (h.trans (by simp only [bits]; ac_rfl)) hv hl (by simpa only [proj,r,t,v] using hc))
    · exact swapLast (swapFirst (liftCenter (x:=z) (y:=x) (z:=y) hm hk
        (h.trans (by simp only [bits]; ac_rfl)) hv hl (by simpa only [proj,r,t,v] using hc)))
    · exact swapFirst (swapLast (liftCenter (x:=y) (y:=z) (z:=x) hm hk
        (h.trans (by simp only [bits]; ac_rfl)) hv hl (by simpa only [proj,r,t,v] using hc)))
    · exact swapLast (swapFirst (swapLast (liftCenter (x:=z) (y:=y) (z:=x) hm hk
        (h.trans (by simp only [bits]; ac_rfl)) hv hl (by simpa only [proj,r,t,v] using hc))))
  simp only [survivors, List.mem_append] at hr
  rcases hr with ((h1|h1)|h1)|h1 <;> exact aux _ _ _ (by simp [centers]) h1

def validList (m : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => decide (validFor m p)

lemma validListSound {m : ℕ} {ps : List ℕ} (h : validList m ps) :
    ∀ p ∈ ps, validFor m p := by simpa [validList, List.all_eq_true] using h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma startOK : level60.all (survivors 180).contains = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma start {x y z u : ℕ} (h : u ^ 3 = bits (x,y,z)) : proj 60 x y z ∈ survivors 180 := by
  have h0 : proj 1 x y z ∈ initial := by
    exact List.mem_flatMap.mpr ⟨x%3,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨y%3,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨z%3,List.mem_range.mpr (by omega),by simp [proj]⟩⟩⟩
  have h2 : proj 2 x y z ∈ level2 :=
    lift_good (m:=1) (k:=2) (ps:=[7,9]) (by decide) (by decide) h
      (validListSound (by decide +kernel)) h0
  have h4 : proj 4 x y z ∈ level4 :=
    lift_good (m:=2) (k:=2) (ps:=[13]) (by decide) (by decide) h
      (validListSound (by decide +kernel)) h2
  have h12 : proj 12 x y z ∈ level12 :=
    lift_good (m:=4) (k:=3) (ps:=[19,37,73,109]) (by decide) (by decide) h
      (validListSound (by decide +kernel)) h4
  have h60 : proj 60 x y z ∈ level60 :=
    lift_good (m:=12) (k:=5) (ps:=[31,61,151,181,331,631,1321])
      (by decide) (by decide) h (validListSound (by decide +kernel)) h12
  exact List.contains_iff_mem.mp (List.all_eq_true.mp startOK _ h60)

def p11 : List ℕ := [67,199,397,661,991,2113]
def p7 : List ℕ := [43,127,211,337,421]
def p3 : List ℕ := [271,379,541]
def p2 : List ℕ := [241,433,1009]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
lemma mult11 : liftCheck 60 11 p11 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
lemma mult7 : liftCheck 660 7 p7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma mult3 : liftCheck 4620 3 p3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma mult2 : liftCheck 13860 2 p2 = true := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 10000 in
lemma residues {x y z u : ℕ} (h : u^3 = bits (x,y,z)) :
    (x%83160,y%83160,z%83160) ∈ survivors 83160 := by
  have h1 := liftCheckSound (m:=60) (k:=11) (ps:=p11) (by decide) (by decide)
    h (validListSound (by decide +kernel)) mult11 (start h)
  have h2 := liftCheckSound (m:=660) (k:=7) (ps:=p7) (by decide) (by decide)
    h (validListSound (by decide +kernel)) mult7 h1
  have h3 := liftCheckSound (m:=4620) (k:=3) (ps:=p3) (by decide) (by decide)
    h (validListSound (by decide +kernel)) mult3 h2
  exact liftCheckSound (m:=13860) (k:=2) (ps:=p2) (by decide) (by decide)
    h (validListSound (by decide +kernel)) mult2 h3
end Sieve

/-! ## Putting the translates back in order -/
open Sieve

def pattern (F : List Certified) (i j k : ℕ) : Prop :=
  exhausts F → ∀ x y z u : ℕ, 0 < x → 0 < y → 0 < z →
    x%83160 = i → y%83160 = j → z%83160 = k → u^3 = bits (x,y,z) → u^3 = 27

lemma fromPerm {F : List Certified} {i j k x y z u : ℕ}
    (h : pattern F i j k) (he : exhausts F) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : u^3 = bits (x,y,z)) (hr : (x%83160,y%83160,z%83160) ∈ permute i j k) :
    u^3 = 27 := by
  simp only [permute, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩
  · exact h he _ _ _ _ hx hy hz r s t hu
  · exact h he _ _ _ _ hx hz hy r t s (hu.trans (by simp only [bits]; ac_rfl))
  · exact h he _ _ _ _ hy hx hz s r t (hu.trans (by simp only [bits]; ac_rfl))
  · exact h he _ _ _ _ hz hx hy t r s (hu.trans (by simp only [bits]; ac_rfl))
  · exact h he _ _ _ _ hy hz hx s t r (hu.trans (by simp only [bits]; ac_rfl))
  · exact h he _ _ _ _ hz hy hx t s r (hu.trans (by simp only [bits]; ac_rfl))

lemma bitShift {n k : ℕ} (h : k ≤ n) : 2^k * 2^(n-k) = (2:ℕ)^n := by
  rw [← pow_add,Nat.add_sub_of_le h]

lemma rowA (F : List Certified) (k : ℕ) (hk : k = 2 ∨ k = 41582) :
    pattern F 0 1 k := by
  intro _ x y z u hx hy hz h1 h2 h3 hu
  have hf : Fits 0 (x,y-1,z-2) := by simp only [Fits,multiple]; omega
  have h : SumCube (1,2,4) 0 (x,y-1,z-2) := by
    refine ⟨u, ?_⟩
    rw [hu]
    simp only [bits,pow_zero,one_mul]
    rw [show 2 * 2^(y-1) = (2:ℕ)^y from bitShift hy,
      show 4 * 2^(z-2) = (2:ℕ)^z from bitShift (by omega : 2 ≤ z)]
  have he := congrArg Prod.fst (forceA hf h)
  exact (hx.ne' he).elim

lemma rowC (F : List Certified) : pattern F 1 3 4 := by
  intro hr x y z u hx hy hz h1 h2 h3 hu
  have hf : Fits 0 (x-1,y-3,z-4) := by simp only [Fits,multiple]; omega
  have h : SumCube (2,8,16) 0 (x-1,y-3,z-4) := by
    refine ⟨u, ?_⟩
    rw [hu]
    simp only [bits,pow_zero]
    rw [show 2 * 2^(x-1) = (2:ℕ)^x from bitShift hx,
      show 8 * 2^(y-3) = (2:ℕ)^y from bitShift (by omega : 3 ≤ y),
      show 16 * 2^(z-4) = (2:ℕ)^z from bitShift (by omega : 4 ≤ z)]
  have he := forceC hf h F hr
  simp only [Prod.mk.injEq] at he
  rw [hu, show x=1 by omega, show y=3 by omega, show z=4 by omega]
  decide

lemma rowTranslated (F : List Certified) : pattern F 1 83157 83158 := by
  intro hr x y z u hx hy hz h1 h2 h3 hu
  have hf : Fits (y+3) (z+2,0,x-1) := by simp only [Fits,multiple]; omega
  have h : SumCube (2,8,16) (y+3) (z+2,0,x-1) := by
    refine ⟨2*u, ?_⟩
    rw [mul_pow, hu]
    simp only [bits,pow_zero,pow_add]
    have he : 2 * 2^(x-1) = (2:ℕ)^x := bitShift hx
    rw [← he]
    ring
  have he := forceC hf h F hr
  simp only [Prod.mk.injEq] at he
  omega

lemma oddCase (F : List Certified) (he : exhausts F) {x y z u : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : u^3 = bits (x,y,z)) : u^3 = 27 := by
  have hs := residues hu
  simp only [survivors,List.mem_append] at hs
  rcases hs with ((h|h)|h)|h
  · exact fromPerm (rowA F 2 (by decide)) he hx hy hz hu h
  · exact fromPerm (rowA F 41582 (by decide)) he hx hy hz hu h
  · exact fromPerm (rowC F) he hx hy hz hu h
  · exact fromPerm (rowTranslated F) he hx hy hz hu h

/-! ## Finite fifth-root certificates

Each block represents up to 40 consecutive residues. Its first and last
states are written explicitly. A base-10^12 word contains an index into
the list of variants, a reference index, a sign, a multiplier and the
coefficient z of 1+zW used in the projective test. The four words at a
state correspond to the four nonzero multiples of the indicated vector.
The numerical data can be changed arbitrarily without affecting soundness
because Line.verify checks every obligation.
-/


def line001 : Line :=
  ⟨(0,0,1),2419254,[⟨(0,0,1),0,[],⟨54,44801,[⟨[11,16],65536,1,[1885,3216,1280,4096]⟩],[-272,242,32,874,136,-128,-28,-418,92]⟩⟩],[
    ⟨32,32,6,231893382000700672384000055912716001411381130001627499016000025090832001535769346002340352656001136494982002512742672000296757506003057157642001627545096000171673870000097487116000247654922002445367816001357263620001427509506000601759232002276557702000000000260001535746306001054054912⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line001ok : line001.verify = true := by decide +kernel


def line010 : Line :=
  ⟨(0,1,0),5017734,[⟨(0,1,0),0,[],⟨54,92921,[⟨[19,8],4096,1,[-4675,2184,-704,512]⟩],[218,-74,44,-26,142,26,32,-28,-92,-50,20,122,22,-242,52,-52,-32,-142,86,58,-16,146,16,148,-40]⟩⟩],[
    ⟨32,2221394,40,18579819146020906906000001268379918003066113792001908843150000645481352001089538314000804972056006445828614004655616276003688655114002909491736007794846350003925916416012725352718008063285014015988228746010250598656003775029638009654581122001818884750011111113222001393819914014606239382005399670542001844685200010121218314004578221458001852215950020590112394002337846800003227392520003930219146001486285186002572978958008829548160010413675150012692019468013941762318002163304214011642270350004515126162006009295114007643955730024762935946009052125828020189032718002383003404009137771150005930446468013471899918005472051862021348455172023751529346007689474318027259187860011392465550002135347592000126875918013520645760000587422214005702161028003420930438002771507840005688171014005822598794005363458318004285032328001576964746013630342798011274191238010821190912008269726350002987981200005925429518005311489792013910583814009302633346006648345358013010278914014303031814012323257862001414988558009750631052002711659150030496288262000346216838009610157442000141572614032000851598002297346318007741798930000116496138021373901202020394754314003457845004002437483150002216704400005965211918005732972034005804338826008958927746000136552714002215270914006299601414008025651586014958543238017837937284016619729550009668201216000058779918006655847040017819652614000994204562007737141518008941363730007811687172006926443780010364571914001440051728024183044614000943699462017018267918000463412992004719415946008377963780004851663114008311301772007489489414001441485186021410101514012656538252000114334214012762624268004411549186011381468804001190254852002096283268005639784714020987189122020521271946012688798980001660469514007850037004001561553414004529102468006755507078019882600192000120958342002563309062002346805514003349248514005368123652010704691592007893404038003595832960001737165572001336118016000277046786001762611840⟩,
    ⟨2221394,797270,40,230097414000477030792011332968718002806272652008836715014000958720268002435330438012915666450001608145414009942733056003531317514006318234130000422199834006294221202019172251914008798005004001492023814003252123268024184834318009339556484003151774234003828787478017794920718014625587860003667870234021980313986003082242314005009358736003798686214002109897222000955496838005059891840002128542350003910502656009848476058002190899730007946807950009357466002009499035914013948947712011435118852001312461200019419547918003404800662001598827150001440054036007452930318005795686914005919697434011063808392012989135114014845655684003003392772023230771608005482805514004962049814003438494214008905165056008463976718005117595522002425655834002647517828009988610314012114638744001795588750011682438662000281704718022567016192008901943814002810934036022842626314003755679256009238839834004445593876012866920718000268442252008282987014008752486668011063810314000645121814005450551814004979611268012813160714009475379730007893406234009230967428000952629638000694581144011461278214010910772868012189544714005254504192000410731146005472409878004272130318011510374914007405982214009517670792011475612038008798014084000016491034016053453068004456347918008998349440010459908746001714944256008142491918001853288212014352132634008126362002007027151114005329768344004521579034012199636740001645058314000481331862021074999814004295426836000124725514010582119060002059058694010171750792002780827918010223718936014889015834003367170816003742415118015392582932008186219014018026804868015367835918006972333464015683947034009746720282007825666318020156774928007551134214010081792400006018613518004234496662002506665738001728563478006922139914007961139720006507831814010045952276022785282458003417345936001296333572005214720268003011637658003800479250003886494346009382227462009575016858013297018264009293316746004455661194016682088718005898208512⟩,
    ⟨797270,3615494,40,2850012938007612057856001774440718020863181330005638349572002721692560005286760718002586214928014674334346005703219600003664283918008024218262012619268634018322841878001485928714021037722120011839390346012363725186023201026314004342733336003979678234011992422808011647285658001036851840004516923652002265805086004736618008004621928212008122782214000697090960006617141518005171717782009475025550003577581082006583451918000498898434008517392142017521459478002139650314005281402256003194423950009035264276007449346314009668200336001915294350003328463646012168757518011017933340003601924746007736781212011880245638023329350924017542605572010962383760002661862154007485920542003039953550004971008400002979739918016006145792008271518350016443392278000749058314015927296660014118467342003376845186004818331918014675405336000654801434009204431616010838376858024182682140018328222214006394214812003847067914009837006612021704704772002872934802026831976714000957286928013624939014009682895638000351234314018076621462003571102346006482383752004442011918004519900804003956382214022260941186007624604058010933709452023185259014009896499468002197711118001040794140008037483146005348761856008089113354003658190722001506718234010801491482008804815258003425230744005118315034007135776262011776667918000624693022014224542350002015286146011293544718000465208856000404996746004694323476014572546458007832475536013269043972006592409868017042640386004435917470006634705550006859449882013530677518006368410130006108215950001867296282005728309514012268749328006262327834001395968400005399679758000391016222007328567834019840668552007726747918011675238920024202756614020705126792000135835918009678592536005477069572011346588572012161231238004207974940000049475342007462278794009273243914006223258130000849054214001600288262013527451918001798451728002084459014016307558800009988610318009427717634022890291972008987602180005349839114019735296520⟩,
    ⟨3615494,4926200,40,1503851014012201012868011121512838009824103062004948433434010359913250006853327238001670503074014291204614014907289876000249090314002858598944012639339034006232578846014770024714005130855040015233079834016301824286000520399258017101057928006678430234002105244560004250984838000097486752003589022214009685044868006836840714022589953822004259584772005962703650001701685514012326810274004202603034005548749076009417679114002813082136002078003972001759749380016998914318008980429440023796331014006171289856006416796038005605376530003204459014008949606802002767567258004725147544003922334214003820905238001855439258000535091862013119953546000703213194016954831118010482125320010340561434000592435476008362549518003814093344009417681414001061939468015743797514012268749340007298462214013948211486001308520718017942590084012275563014014311625242002142875914003814093328005825079946009797583638007780149514003205173022007295953550004735539478016145563914022344448514012475550350008425270168007614210318002842830736011961246346022837606668021845557518001584845470004474987014008047156868000687413514009429505928007492715146000587062160009446709518000765544344001980164614003267177238009954205202002441422622000384926234001860454678002962536838014989368972007212099338018150451586004413698314008204493452007857924614005084979608005472770318000023296640001566212750000559853198000182069514002582630930013361511172002142890628022491395712023750453144003249259150004264246038001368731914000356609792005481015834009047808278001031835918007580519060000607492634027239836568012239720838019136410136009712644634004263526808008339970318025902286614019032836634015698998162010214402314010922241812008492292614009963895428006414645518012203539712004401873414027604329238019525994002019095552662023450829572001203151752004774248858003238861320001270544142005175328282013774389518002043238936019290884634010963097868011189967118002505934614⟩,
    ⟨4926200,3832178,40,8180484634014252493192001381635734014866790944012752593414002227814816013405955586024564741650010351671946000894568068014987215238005340518950008227431172010691430822000625052038009985384204005740497434013088051600007438236058012107470622004296858372013770806050003950645518002581914120009448145550011126169992011021877638001397760544012171627014010883891492005574555914011126533650000880951834007892685086003718760714002961101350008848179972008783667602006414645514010606848528006649399946019264358800025268277514012606721792014628459034005234073878009557096718004212634120003496555014014592614786002580840718009966387852005301457546011210035492009674293514000514305814002532459150013318502686012982325514002968270626003092275972003714102160012719978012013359003428000711428614008871835268002148610318007900212992010709724938018495232278009338114314004455270920009731281414016211149090010630146314003899750944004242739972000442624268001907765514015350989340002969707014011430809856007976911118000899226130005860561414000766618002013187688714005911809828001758315150002798390038000670568714002394471062001205658372007656860450002836021658008843520520000207159834001289165090001270553358006219674144019486212634009542758808012802050438007378381470023320379652013709518468023564802318010063514130020749927172002693737360012992719114002114920228005802859034007540051462000849411622002890856222001954371342004879260450002522802954007403469314004330193434013829939476015537382158014147123876008107008772007122842016016125493638019566848640019019934214018776576256015824079114000154112530002035716614004295787780003824130318002794106142022403947034011546246682004554549518020113408662006746167834003916953878004430543114017294950920001761540746005370624290010724047114024472269344014450334214008375449868001825333658002438931848011297847834000764467456007271221658003542785826006076314372017086362002000871989518006694197004⟩,
    ⟨3832178,3601022,40,17109662346001209600286002719541518019880448550001853287172014107341202000629711114007254017944006470199814005665261082006223260058004734465822015282180614008038912278001655811600000526848520000889553414001408153890015766376714012326810136001936798350003480781092009708341658024749312640010890705550003603712256001809563914008992256550028741534214003311258002013944987914005029786128006935403034007760794000016974543114004113000222020504068634003644930836000937576838000229376514000677022350000626844428015256038154003441715876012583424772008030669092005944783114007811687040008832414214009197619456003673602438011763048226003357137414009707981202009314102942003122381328020113412746009905818000004019458314009634152222000272030214005325824278001954380558017754778120021605073414026261760290013768655114003124173452013294131972004919398692014030645514013763637014014797623950008596585382001756879114001267302930000880231172003121306002014028136838000512154128011256631814012227565062002994794002002717747862009920516750017305346850013997695754020245658120001330743814008773632392013893736858004280730136001512807172013231411492004914024858007970118946005032657550021984973086006658357518020686848550022585651972007065498022000399976714021329461144000863390350012675923482020496540038007727822622002875100942008005939478001168744714020442778114002542494234007171225986022992079114002941030936007061555972005232640292008579381514005863424670001268740634014685082012005140175118003933082150005083191834006341176580005556994314003248538128005629393546002879388438001344360838001757599234009795793434015666739478000226511114014417357314003470750214000423987490016946946438007352934944020051405572008645683616002826703114002265805440012372689434002547149212006577359258000751928848002367953414003973581222000639388058003775744528000224363034010586419600003797608718016092161792020568939034011721830678002374783754011709645314⟩,
    ⟨3601022,4728398,40,1945758350005285683600017766965518005027278748013699482372001517824278018624258318004969933474020443152138004714035490008293019914018744320652007707392772000192102668000877724058012258719250013170129414008881510656003521282314008496230930006769459972008111667602005673115918000943669152010954500746010492518800000319696402001184872348002584064772007163341078010241640714010681395714014444245252000806758690004919042318006520371744010765619972005103257892001327515914000219341470001738961414007168717056019679029518013320654728014217027342021401139622012955445518001760462604022115076634011570586000007064783114002264373022005875614350005336578946007213877638007042202120008356828938000555161992015333430934012661555736003866423834012141158692011790287114011869491840020327019034003294415782023427893658000180275730011575607814001541122960004011215118009274677004001500267034012977664400013653608858018910976662001921745414001740390678000903170318006098893314004280375834000770918676013403087114009618381336003575399172002352896292008715931918006511770240021670302214008349286656018237903258005082829350011594240772010849485202013957531914000825397028005807876750006691360394004634472714011159502622001244369414014502658946014220955918000673434260010355614214010045235490006511771914001902387852003507307034004536269068010520476058003227034240003932369550009583257886006627535118003479347750017640090372004046336422001157992714003617333028000197124614001867265668011089256714014571111062002159006346005391414152002725275918010025523714006197457550003553894676013166184714013667584652019491588750003620198692011877378314007740007040012914590214003466806182024875471258003289037330009432375814000525414822005300739612001821390604013461867014000658413062005846223258004271053462002502711834006744729878007683023114009809051538009606916614022221517090011540840718004488248990006439019150020875725092019404853518021031992850⟩,
    ⟨4728398,89276,40,1064094214006691328290000465205518008435302944011542993414010564557216013916674318014767514140007842524942009378643462002065819914005410048530004413353882003995443602011406082318015155662604007044356614016608614800015941992714001805619862005410052614004664220436020817307914011321139714003037086234002429952276000353026314011720397344021111556614016545536292003916956038009067879070013137156614013671168286008925955616015702938130007758647834013011000580010455247114006189568528006140830234010264218000010683189514021373902622003711595146003969643780002449666438001626061320006309278346000687411490005827586314004676403744017680947972018702387468009783248546005274592546004367467034006713907612002890139914001798094626009770343172002848922022008565763742014478643728018383057434026911929882002587291914006410702748018322857882001313180436004005480718004864205320008940651014004655257876000429723918010127309344013929220750004678912408011014351118019616666140012152990214007614210982005863068058023995597330011589943834004824422802018124648858005182106128010015134346000101069200006291714318002236059422014521651972008658946850005508610458012725709320004344529546011116134690002075496718013477991052007143633414005002905892008050741514016198963840005596062214018887680286005442664718000548710930007382682372010977794960010994997514005935822604018150814234000501404438003905845514012504219422018534302214007071949078013997672718013283738120011464145546008879360290013709519118002818816536010138778372003034931492009571074318005429421332004968503946001675878686003449602438008644608550014467895950007084851602007078402314007921717028014861060634010352027268001767272718004702930580010014775950012911721352011077787918023185254914004385387014006375577890006287772038004539494936004904350214001735373068003853878946004596838940006500305434008678299268010049896858002746778150007438955014004896461202008927387918023801345804⟩,
    ⟨89276,3975728,40,3028137742006110361886002482280858008748544550001392388634012791296422004564226314007779432352001146171652026567834000003480066458007322472192004955243014007139328278010255618318001657600520026487556614004743782786001638607114012362651536002897664772019270451616016874191258004019461650015394001546002943181086001239708038008690125350013827435014000534735760007625320718010037352204005314718214006843292438022595331602013459354262012504935172001471234850011611803914007835699720017498884746005681357186008870043914005006131852024183040772008416307492004155650314012145101440019707345550007848601856008271874318010685338150022804279834024692326822004169627914006200321828026153886350017168794000018669775118000404639240010430878214012662274850012410677518016895693314009499038234001282713992004838402318011474893452003024542214010608640268013789443586009059277340025847454350021989634962010017282318010038069012017237252634009222349222003711951114003396198928010917227014000708558468004071068038005805006592001508510234003859254152010304720400001598823060004355998214005650893192009192641032005576346136002724203014011116493068003026331918003114138140000908190234004495769856000745474318003434547730011815377434019555379622008612354458002132480528016910044938008073320068010201522954009192961948009015915146005203968278004156008714013925990920014649246350008748185876008058268058015535206944003833447172003953152416001206376718017274522240000453739014004249549086010431951118004015157026001347226372004285389222017997058314017242984352000173115652002005997062016425115918000031182748000382787342005289270050006283112714003087616520006601732746002003814676005907867914013796613660008543185434008572572572002495183118013095578240024997687834000709632286009335605514009797581330008700519172006456934822003848859918011767349004019893355014000799949200023112501518016598957458002770791172013196290836006149787918016594995860⟩,
    ⟨3975728,34340,40,9711211146003356417668021866367754003875380992011461278234010201142036012827138314001367296674002770078214001441126676006263759118007179469452001896299146003230976268020185807114015181466240012656183834020686848256011799247118000455526930014556062214006925722022002171548058019315253144004000107150013582317062022903195914015231283862007658291972004516557078009518747918006578432520000399979034000445491476018512079114001610650252006351923972002546073868002742120858010300058140004321595652002733876868008792271238007233229330004945207814003273626002012268751118013660059428004226974214011149466000003273269518016047003392005236228750007431424278022147688718006559437314006727172750000714649876024932456838010304000544004941265414013413120292025718786318003819827840025847099652013229261056019193039114011113267750007034317572003138509202002410959118001343642128002006015494022260941200007368347918005045915422019270108938000339405078003001602318006773402260023230417546003088691490002951426314000808550936001873357572000029747468013694466438016026573470019505924750006563379486019219919114010322278930004768154372007722450180004761347612009833421328005164190350002438585882023800987914023329695394020624849434012703490946016839068058000534374914018162283014000307149090010290383258006725740190004019815172000227942692006122909332001311027870004491115014019894067456004920834314006122549122017537591814005596058022000106447258006490982928008319189252011260960394002797672714015620865822001255475972021536614678021507967898011871642120009542763014001381632290009706191258004092928536003396915972009180418846000783464718004332698140021331614234004287181056008542824718002186240550009850983172018798797222023091714438000473466142000702827034008614502800004754895118008069377948001970125572000276687650008544975118005172070920011388164614000716083586005889948038013513472536006592410372004732316416004266754318021246311040⟩,
    ⟨34340,3956270,40,4816183950007449344392010825474318000286362136014147486214018226073892001966184718003431680540029649003014002225305856008277967238005462374930000102507014001105306002003007338012001495605028011171332634001717454468017873410314008037837462014422737414007504182036009609781514000215398920003742059034011708569876007631055114000875930136005782426372002002022668000073115918012964405014002287313550001469798656005169922318014269339412008188727814002930995602003110197514012294195728002300932746021865299482003547445518000074190592025238528772003359644552007770114318002255770260003735249414002305945890004603650458010864896536007382323972000140851616002251471118014351053470007759364634002232832286008200911118001695949350028717879814013150776580007930677518005429403404009724113414013901619600010813288718005392133640004457067146008748546836004092571914014597991074023619281550001364070690005743720858003335270936014796190346012610304268017637584392002464717440018314961434004615475456016088936714005983848322008040361738005051648402007315663114008900507552001142942346008536013200003914805518000043725462016238033414011453391636013567234318010298984358012830724614008066150676012087759114006433280676019525995014001851136292005586024838000659457814001041156614005670246686010080719114007581595426000256619034004573901202007762229514004412622604020601911834010262426000014428469514004655616662002943185414006426114952015219099914012945408520000736158234000240128290009398325514006306048544011453751834013846426016000977359118014804792870014425963014007930317056017298178458011760181026001757235972007030048262002551810314006468046628002946052746001312134682001785192718002005608348000783467014001298125078002422786318012107469314006972318234003779328276005131215258008762899734005508608772001395251616003837032714001116058240010861316614008356096286009277186318001341491750000918225546003770368402007285915914006201754128⟩,
    ⟨3956270,1442102,40,11802475034014185830656006828597518006531840530012710298372000441907622006936118812010287514128010258129414002024601896002467586458015267841792006177387034022742274946000882024714004337715720002711659034003655680276007503106318000205005344007701303946009981440416010911848718004635546140000024017414004337715486008058267914009377178130023211433742010415104422009367504412000601397004010697886234003861760296013960399118006529695240006275230346000014338850006102837518002889062920000549073434001434317076002436428558001463706136010221572614007459023646004383592838016961280640011988126346008857139486005873461514005362024328019917722372002827778856016574211612002196635544020206596614014224179496006158747914010876365462006901351172007108508552015048143118002751078914005303253252002046464276003991503118028761960232000990263834001398477092017338677514004303667740010889630214009623398656016343759238011552667412001141150350020442061202015010152858012673384228010445214350005131571600004849154438009352807062008630276746004956672278005301096838000338331558021180011014013031065876007401679238005993523876001560119814000552294816007212443918007524972050004950942214003353549086000394600718001762970130006627351822009895066002020671080714004277882142001516395034007773728262015630543114004861696662017714641414014325606678000084584718009353882274004257438214001569075586001835727114003584000544001722833414016286413068012302082318009575014940007074820634012291328256003754960416007702733350001696307972008649984402010009039114006122907428012845060614000872377862022341583114002603776662006228638346003802626850012035791114000131891720006367697414003967488276000623618318016854835744004252416772013357926692005967720714013733530140013834244614003774310812001822824718002993717122007931751172021448090002001038288542003778989342003965700750002058651268000327221514004359937822009340263172011038006152001864757514008894413474⟩,
    ⟨1442102,3611246,40,14087991834000656262662003307677222007278388992011564855814006406041878005756623114005262746120003134571034023032576276003601922318007708826252008388352772026299392416006216091918008916992640006646532614010271744412006447976714018743963426017285991172000871631760007599874318005238733328009134903814003424902682012066613514010687135240016617937414014708377878003345666458001960448514003649591946005787085192009857435918007081626136007677291034001398118692004587163918006516429440020840968452003733453056012942184838005166337812002903040772005751245222025046786318012196352528012488811014019048633994008658611098000217191062003092279834007085568278011570946318014618061320014529899034023726797076017284559118005068862084002484071172006629686016015539151114006163052070008798377862012459059486000635445514004896819730021751659146000215398802002248603918001300635544012262302214001006029096005466677514017673426434009473950234011337625878011874152718016447334914019591223946001181286676025820213514027278182944021663851014005303245208013631747586006319667870001213188614012774093086018887682314009045659522000464491150001296691622000011829514005409333004004455995652002396262800017192808714004651674262002361860634000573442850001429324678011856589320006870532750001285224068011486722458006856550944006824299014000916070808004436277638001254042140002156139034000521830686002112411918014351413012005613623814012290974980017819291918018623899544011494609546006018643482004430543118002465075862005083546372002642844436002846773518019618816520004018743814007256525076014605160838000749414944011088542346004805427468000554088838000425779870008674001434012407091456001665845518017031526950002747499014005077094802016479234314017368424204014607671834003916954000010562767238003939534592006434359834004242739478006377730314022318285320023175223950008996557090010663835918002580840336016017975814019365427492004879976714021990349440⟩,
    ⟨3611246,266018,40,24183044614001078067490017018267918006783078944002035716634007896627608004851663114000128307840007489489414017170588582021410101514001486643750000114334214002889065360015520155918008808416512009199415834014747443600005639784714016015105792009122001434004533046146001660469514014784364056001561553414019528141090019505564058000244070944000486711834010419405092002346805514023517133470005400734234000041933212007893404038012773734950001737165572000491725202000749798278014343168680009434884614007213878038005192143238009214106262011475968772000337988228012166248714008277606914006388126214005732610976001902747914020833075852005925427972003470387468000182786458006233651840001228241434011736525086012266600838006707456530000915712772014710170002012209973518000738305804001835729434004025549200003576834318002128179862004282880772002195558678000909979914009208730274007330718214001409945890011830786314000318259744002645713434018264422692005284610314017593861650000304644750024712397086009404778016007911680550014149995034004058163622007348635914006752614928023605303834018950401668009769986314007610267422000398541572005485312278024847516058006163047074011013995034007368345986004144562954013272986276000664836634016620442008005884930438010392525440003716971034008646044562013120309658004735181330006662298372003059302802000719311118018203494928002282110218006241894800009767119118003127404040010092918682006565890946008513794318019514522114001695595014018967603490006944360714003841691432009197982234013347891468008449282314000632935040003381150346000179200256004538421518008362906150008804813572015894323622006071298438003101595428001067319834026623417882004877826314006807092992006648320772011559119650006825036558017960858120004829086234012519987586023526811918005254862632003412689434005334784292000189237518012704923414004204036746001311744256001297410314001849345826012388817546001574810022025374005514006378805028⟩,
    ⟨266018,5001890,40,2059058694007822080412002780827918004440934950014889015834003252124456003742415118005096449804008186219014003227034000015367835918000656236194015683947034009981440278007825666318017702451714007551134214013960397090006018613518004768871076002506665738009580032292006922139914015344538140006507831814004672102656022785282458007134312212001296333572005934746002003011637658013357926928003886494346005128348438009575016858006378446622009293316746001723548552016682088718008854631060018579819146003229184386001268379918015117312544001908843150010704333068001089538314013933517470006445828614003577190656003688655114002167603750007794846350002389453222012725352718002221723428015988228746022210765096003775029638019791928840000663761434007178038152001393819914005589249938005772036634008762163586010121218314007521382936005381022234003647795468014332061186003300506140003930219146006985216286014656412058012800256550010413675150003837747622013941762318003757467428011642270350007178035600006009295114015974964992024762935946009052125828020189032718000205006738009137771150013348966690013471899918001751859876021348455172003837033246007689474318003535975040004544158234004197581212000126875918007062272530000587422214018031821202003420930438000869837480005688171014001254432282005363458318012102094748001576964746008040704278011274191238005983130120005254148634006487757186005925429518006129715736013910583814009267865892021895733658006544743040014303031814012323257862008179408408015965645350002711659150030496288262000346216838002495541144000141572614007297056282002297346318003738113822006084203034024182681878020394754314020975002120000252318234009162854676005965211918000676659744001398123034003929497868000136552714004846285440006299601414001918515456014958543238008309146130016619729550011998157202000058779918013046835880017819652614010081824262007737141518004062464662007811687172003736322952010364571914006622515714⟩,
    ⟨5001890,4309196,40,6634705550006859449882013530677518006019692034006108215950020299778850005728309514017620019714006262327834004041318676008525981334002221006736007328567834003146035616007726747918007227853340024202756614004763136286000135835918006951885350005477069572002042553998012161231238012607080204000049475342007462278794009273243914013538565634000849054214006029366036013527451918015513702914002084459014009665331476009988610318004226970136022890291972008987602180005349839114005976320540000230097414020438118812011332968718020982888226008836715014000174557828002435330438001342926604001608145414011607142696003531317514002834228992000422199834007328566146019172251914004303667720001492023814004454195476024184834318006075955744003151774234006915328292017794920718003278285440003667870234000841555482003082242314006110363522003798686214001349020560000955496838005127987880002128542350008226713896009848476058008703027862007946807950008090524436009499035914015813344552011435118852000450509186019419547918009780736536001598827150012490957068007452930318006838272670005919697434001763686686012989135114007715994130003003392772007610266022005482805514003921256228003438494214013126400296008463976718012560487062002425655834010625846050009988610314002431386120001795588750002104166792000281704718014380800652008901943814001630006016022842626314005658783270009238839834001138278656012866920718015493633826008282987014008987597202011063810314019719528228005450551814004979611268012813160714004448461462007893406234005887078678000952629638017563393958011461278214000387430676012189544714004568525344000410731146002128179492004272130318003925555870007405982214003637043612011475612038004368538130000016491034004071068456004456347918016689613480010459908746007303475496008142491918007463323392014352132634001760463650007027151114009272883720004521579034016977766676001645058314000594227744021074999814015367119616000124725514005403239040⟩,
    ⟨4309196,4355654,40,3249259150012312832276001368731914000723610144005481015834003202662692001031835918001184512640000607492634008690841886012239720838004170342950009712644634002922394022008339970318014203750928019032836634005267437082010214402314001642906262008492292614008538163478006414645518004401869460004401873414006641152392007593446154016307558944023450829572002265446668004774248858020749926940001270544142008347494686013774389518000367002150019290884634000918582058011189967118018192027428002850012938004757401896001774440718003220225792005638349572021582131478005286760718005779558914014674334346009855283490003664283918010209024676012619268634017515366692001485928714003224883740011839390346009284352286023201026314002068326950003979678234002865766822011647285658000325427728004516923652011600333098016842294822006824654592008122782214007329282946006617141518007422822920009475025550000469145890006583451918017018982936008517392142006113229092002139650314000070605470003194423950004014438656007449346314004166758930001915294350001868698002012168757518016620085028003601924746003442075268011880245638004763514278017542605572000998863650013087696400000052332064003039953550003702989076002979739918003875738252008271518350002009549092000749058314008048231040014118467342001724622468004818331918000346214950000654801434007207782802010838376858005522944680018328222214000325101082003847067914007510273792021704704772003987202850026831976714023678413314013624939014007573350676000351234314007152230944003571102346006839705868004442011918003837747870003956382214001271961886007624604058000397824530023185259014001153331622002197711118009547419544008037483146011171686696009193322002006422887062001506718234011782758678008804815258010564558758005118315034017250509192011776667918011016499852014224542350016489267468011293544718000078853670000404996746015863859456014572546458018298470930013269043972009604045222002449309342000215757482⟩,
    ⟨4355654,3327512,40,4330193434013787648256001759389208002339637026008107008772007800218002016125493638003397632680019019934214002301645096015824079114004841267862002035716614002037865250003824130318026044928520022403947034009204787476004554549518008112742944006746167834007129651492004430543114019800883740001761540746003371827486010724047114002325658130014450334214000067379602001825333658000952986128011297847834007144704296007271221658001805262622006076314372015698639650000871989518005941198758001503851014001180569876011121512838001723187744004948433434002703411468006853327238025036032670014291204614011652659456000249090314000708198930012639339034013098089258014770024714008494080680015233079834008790118698000520399258004461723548006678430234011352678678004250984838008246067874003589022214000282777890006836840714017099981344004259584772012381286816001701685514001488435870004202603034004950221056009417679114001773363750002078003972019366146960016998914318015107277480023796331014001679462696006416796038008469356040003204459014007687321878002767567258001278413320003922334214004061030676001855439258020263219876013119953546015014451468016954831118020855296540010340561434010480691456008362549518013426022930009417681414006111795622015743797514020564993804007298462214000082432298001308520718009568923422012275563014003131341078002142875914009352090114005825079946024908083490007780149514020008038936007295953550003044608292016145563914003495117470012475550350018714573086007614210318000224360226011961246346008684390802021845557518006190285482004474987014007879782800000687413514025013454622007492715146000940444450009446709518002147175074001980164614001831065876008880102158000547994144000384926234021102950692002962536838007648973470007212099338004386460562004413698314006837914130007857924614016596070822005472770318001838234128001566212750000559853198000182069514001397402262013361511172003595827478012083101200005539789474⟩,
    ⟨3327512,1119740,40,1268740634008772557228005140175118000059853462005083191834010135196450005556994314012223949314005629393546007069081876001344360838017702451736009795793434010178918692000226511114012932864640003470750214011997798686016946946438009521254930020051405572009843098002002826703114015424102928012372689434000749056428006577359258007717791234002367953414000641897346000639388058006878413314000224363034006394214786003797608718002452531852020568939034013416345892002374783754001254400670008180484634015228416412004032362148002279782930012752593414006008218002003699766942004179661328010351671946000894568068014987215238023299227392008227431172016238390036000625052038023299226274005740497434007777638786007438236058008756429344004296858372017989171468003950645518000278835740009448145550018509568412011021877638021654886930012171627014009902592402005574555914019905178128000880951834002131405098003718760714001025741462008848179972007845020546006414645514003939891714006649399946003344589186025268277514000359834144014628459034017775565092009557096718000356250140003496555014012002102182002580840718030831003426005301457546004742707602009674293514003148904228002532459150003163238698012982325514005684941462003092275972001276621078009314124698001666560520000711428614012447232290002148610318014591898144010709724938013819187492009338114314001855078940009731281414003531315486010630146314005799629330004242739972016740506002001907765514002555053312002969707014002585497896007976911118002717389462005860561414011282076552013187688714001824256660001758315150012262300452000670568714014646374936001205658372004660636446002836021658001188813340000207159834003210189086001912426008007572275730019486212634007452211622012802050438009848474128023320379652013709518468023564802318024928513792020749927172018592358678012992719114001533237138005802859034006238310690017749046934000510362136001954371342001718172446013851446792001022515870⟩,
    ⟨1119740,696398,40,197124614006939699476011089256714001084160544002159006346011088896268002725275918007769754270006197457550021748429056013166184714008959643426019491588750009987896580011877378314007599872680012914590214004490425882024875471258008337818262009432375814010141647636006781290028002136782758013461867014004006195490005846223258003378995744002502711834014239590692007683023114003416270614009606916614008913049886011540840718008110235426006439019150016255590802019404853518003907654942017109662346000534733098002719541518013134285462001853287172008880435478000629711114024749313958006470199814000761958676006223260058006943642252015282180614010378547492005410768386009395098140000889553414000086374686015766376714019167949350001936798350002547149222009708341658023245107728010890705550011562342696001809563914010501837462028741534214016532275478013944987914000024371714006935403034009959219490016974543114010364570144020504068634004786073868000937576838010304005670000677022350003432787462024743581216001687349026012583424772007031450022005944783114002755379880008832414214001375181096003673602438001413173022003357137414005240169250000107165200017681664514020113412746011960166690004019458314003248179744000272030214001630003492000817513992013259008540021605073414001648640286013768655114007329281812013294131972018423196458014030645514016225845028014797623950016289997200001756879114011812865948000880231172001270528278014028136838003991501314011256631814010996787490006232938134007475149344009920516750020099789068013997695754005945139740001330743814026831974812013893736858009348506150001512807172023245107602004914024858005429761804005032657550008547481898006658357518000406427422022585651972001544345878000399976714011117569958000863390350003627366792020496540038005611827736002875100942001924249892001168744714015741645440002542494234005046273668022992079114018802381350007061555972001696307622008579381514022283520528⟩,
    ⟨696398,2450930,40,11464145546016545536286013709519118009393306150010138778372019508431656009571074318000107521804004968503946019071539498003449602438024378011392014467895950005221529878007078402314006363034120014861060634001979443476001767272718007090586144010014775950002874009868011077787918004452045440004385387014004764569886006287772038023526810150004904350214002839603602000071683742003242803756006500305434008678299268010049896858000650138262007438955014005565235478008927387918005778483720001945758350006140825986017766965518010861312544013699482372008267929892018624258318000790631070020443152138018996633886008293019914000910337812007707392772010430874022000877724058000486349328013170129414012452608296003521282314014484024840006769459972001411740450005673115918017876992674010954500746007480166690009094783758002743910944002584064772016601805092010241640714023790234240014444245252000843315486004919042318004882125330010765619972008686182802001327515914006572698282001738961414008836710696019679029518015233077148014217027342007494146946012955445518002880824864022115076634012298854690007064783114005755546144005875614350001323930008007213877638012742554140008356828938000467354012009411587616008039629350003866423834005486746002011790287114007380890128020327019034005258118798023427893658004726221462011575607814005444454678004011215118003289037460001500267034004965990786013653608858010649139744001921745414007751833892000903170318004672461470004280375834002388736256013403087114008390861350003575399172008538522002008715931918009276109480021670302214000206797096018237903258006031155862011594240772008418460436013957531914002679040674005807876750010509007628004634472714004042394144001244369414015367117068014220955918012412826240010355614214007213875486006511771914002842830728003507307034020099789202010520476058006130432680003932369550027608985898006627535118005880987392017640090372004333414678001157992714003006259860⟩,
    ⟨2450930,2803298,40,453739014012694528298010431951118004398643862001347226372011111478152017997058314018890189320000173115652012941824290016425115918006443674252000382787342002193766668006283112714000893133340006601732746004842342656005907867914000299624212008543185434000926108588002495183118017874483728024997687834005082829098009335605514010192897792008700519172016672768278003848859918012569806738019893355014004971366676023112501518009200128544002770791172012313190668006149787918005907866240001064094214005613261086000465205518012895949330011542993414005061325202013916674318013369395756007842524942000610714000002065819914001538613148004413353882012083817236011406082318000671642120007044356614011631513890015941992714022247322276005410052614001673011468020817307914001157275414003037086234005149133056000353026314008234598930021111556614010509722022003916956038000662323882013137156614016883507498009584336402005314714262007758647834007812045078010455247114017810688514006140830234006145126676010683189514000971981452003711595146012766925216002449666438002414182940006309278346002244659486005827586314002791578130017680947972000890626856001399197342017702811404004367467034021895373228002890139914002313832222009770343172004706870050000969834154025315226114018383057434000013263768002587291914001750784544018322857882031465728416004005480718000687053340008940651014003605862656000429723918004768154130013929220750009334170022011014351118013772954156012152990214008441395600005863068058014646734592011589943834019508431636018124648858024537856514010015134346009970329986006291714318000244789034014521651972011850854816005508610458016166707740004344529546010110105886002075496718013276213012007143633414007936056580008050741514008734208528005596062214009931981098005442664718013726721822007382682372011900674946010994997514014710170260018150814234009525555490003905845514007701658136018534302214019824537892013997672718001305651740⟩,
    ⟨2803298,4063730,40,8319189252014616269076002797672714011329741336001255475972001411737892004940189346015941990940009542763014015216589086009706191258015349197350003396915972012373404458000783464718002370816556021331614234003547085096008542824718000814643758009850983172003110912430023091714438004416205320000702827034007822797076004754895118004241664536001970125572008893340446008544975118017188864540011388164614011077428868005889948038004340941350006592410372002739254056004266754318002653952528003028137742004335206698002482280858011902822958001392388634014503014678004564226314003816243860001146171652015518003586003480066458005637990936004955243014013318144292010255618318000928614940026487556614000101787268001638607114004997889922002897664772001021082002016874191258008329216528015394001546028865177898001239708038008353947422013827435014011511091478007625320718005724006920005314718214014324173076004026627734006743654936012504935172007702374668011611803914006671974940017498884746007193806468008870043914005077813122024183040772012583424422004155650314025324544528019707345550006373785896008271874318017933978262022804279834001204585236004169627914016845875720026153886350014675405186018669775118018383053452010430878214018480896268012410677518003416986240009499038234007012813212004838402318003783989026003024542214010697167656003222399758001287014956025847454350016409734662010017282318002047899392017237252634021658473250003711951114000067738114010917227014006793830676004071068038001707061032001508510234006805657868000904963586016952320640004355998214005101107612006319670924004113357350002724203014012577690022003026331918001168742956000908190234006466253096000745474318000868050440011815377434024066921236008612354458000991334914016910044938007779430690002389814934000442266136009015915146001098854692004156008714012409242140014649246350003890432256008058268058003180083730003833447172006334720402001206376718007786599080⟩,
    ⟨4063730,715208,40,736158234007608473886009398325514008303411730011453751834009645978002000977359118004753101328014425963014004934093096017298178458012500277022001757235972002142518036002551810314013523867538002946052746000362701090001785192718008580455052000783467014013441075492002422786318009612288670006972318234001782681856005131215258008796571528005508608772009961011602003837032714021450599080010861316614023036877098009277186318019884749358000918225546000420403478007285915914004972442114009711211146003087616290009554230934002407374632011461278234000780956416012827138314013957530270002770078214002283725056006263759118012923905826001896299146011224015656020185807114011399987880012656183834012023245096011799247118004110849792014556062214006506752430002171548058015874253320004000107150000011113228022903195914002581555736007658291972007277312292009518747918018550067740000399979034009245286656018512079114022041601826006351923972005655910822002742120858014828442156004321595652002733876868008792271238007146855062004945207814002064028436012268751118001684840358004226974214011472742786003273269518005679208232005236228750000439040292022147688718005124781332006727172750000436889856024932456838013201664530004941265414002916659622025718786318001236122280025847099652008283341096019193039114004974950958007034317572015003341078002410959118006965862914002006015494000940441986007368347918014788659852019270108938006159104292003001602318005965927040023230417546002234624286002951426314004558131750001873357572008546767656013694466438008092672528019505924750020545280298019219919114010300059392004768154372008304847636008467920428022165606914005164190350008106291592023800987914001903822736020624849434010276403468016839068058003101957650018162283014000616806686010290383258013099880226004019815172006377372588011129757312001338266282004491115014001325363496004920834314026030239234017537591814007018189078000106447258003134208514⟩,
    ⟨715208,2850548,40,7074820634011596390696005980624402024214938158001696307972012543286146010009039114010051328520012845060614018227868428022341583114006301747736006228638346006734694816012035791114006057677340006367697414002517760256000623618318009756006930004252416772011110758802005967720714002150400556013834244614001049754028001822824718012741842434007931751172029145090850016831184400002232115720003965700750005736550690000327221514008018483744009340263172003923763468001864757514002751795870004816183950007603814812010825474318005233357350014147486214007540019622001966184718022115072556029649003014019329587496008277967238008045006592000102507014002963614980004957392428020385434120011171332634001717454468017873410314001764762144014422737414000018278668009609781514013857894940003742059034002249677056007631055114008368282150005782426372001246876588000073115918000264142628002287313550021503283496005169922318018155828992008188727814008795855752003110197514000510362114002300932746010513666968003547445518008298394144025238528772006201756572007770114318000523623040003735249414001057997086004603650458005622938150007382323972000159130002002251471118014311629482007759364634002110259498008200911118004979610158028717879814013150776580007930677518018262630920009724113414010112973186010813288718004259226144004457067146003904409868004092571914003279719070023619281550012448665886005743720858015227699750014796190346000841882022003346742812005370624680018314961434004729805096016088936714000549427862008040361738007761869078007315663114026040269320001142942346012594534786003914805518001874432536016238033414004787865868013567234318004989288214012830724614005270272256012087759114015485032226019525995014010184653202005586024838000383131428001041156614019547853098010080719114005513626262000256619034006917122952007762229514012643994274020601911834002966835490014428469514011562701336002943185414015895757068015219099914007243622940⟩,
    ⟨2850548,1204160,40,11494609546015976755490004430543118020013773476005083546372004580352268002846773518012457626140004018743814011729357056014605160838021389312530011088542346005519002002000554088838003539200682008674001434008950681896001665845518013608090158002747499014004287183636016479234314008679020196014607671834011966617986010562767238002914150944006434359834009953126692006377730314001008896540023175223950017143347486010663835918007893045026016017975814014160026022004879976714014178663080011802475034023142605096006828597518008665397148012710298372000058777878006929667628003025613314010258129414002594099476002467586458010743040652006177387034004666009868000882024714006294221340002711659034019405568256007503106318007450778130007701303946006916762002010911848718002433536556000024017414008117760298008058267914009499393792023211433742013247539630004829085228010629427874010697886234011500697876013960399118004347392536006275230346003207682846006102837518005485312540000549073434012032921856002440349216008677939750010221572614010036994858004383592838004018022928011988126346019260057898005873461514001930702748019917722372001735373078000591005228004491112358020206596614017236531476006158747914015320883736006901351172011736883608015048143118019525992214005303253252002715955456003991503118004932302612000990263834014639206802017338677514008632064556010889630214001041152296016343759238026564968192001141150350008701596450015010152858000561254920010445214350015992883476004849154438007693415076008630276746006287411492005301096838005926504366021180011014005257728256007401679238020562126626001560119814001057638802007212443918012398491552004950942214003513395498000394600718000606772992006627351822007380534152020671080714006398874120001516395034002961101076015630543114014982195736017714641414004609741092000084584718003867495070004257438214011786702468001835727114007951462930001722833414011570946856012302082318024830310956⟩,
    ⟨1204160,3112484,40,1695595014002701619486006944360714004317288212009197982234008351081258008449282314006819635728003381150346009930547496004538421518000697805358008804813572016638003630006071298438001985536520001067319834005264179592004877826314001212467744006648320772026223769868010367798946004946278940004829086234007446121382023526811918002780469012003412689434007906662822000189237518014353920528004204036746007784448296001297410314012830720662012388817546001703117230025374005514011596033938014087991834007791616290002990493230000733288232011564855814013514905892005756623114028432589340003134571034004581427456003601922318010080360322008388352772005875251602006216091918009304423080006646532614001934643628006447976714003842408222017285991172002805916450007599874318005949082114009134903814020671437090012066613514004293990944016617937414015176806692003345666458008333875840003649591946011273830812009857435918004367821350007677291034009574298022004587163918003885415080020840968452006532915496012942184838018592001792002903040772015676416278025046786318008641024514012488811014005607526690008658611098000317542936003092279834012208537892011570946318001652941340014529899034017427917056017284559118001866190626002484071172008298396456015539151114001794867728008798377862003068979498000635445514010373893640021751659146011770575650002248603918006175232520012262302214004189696276005466677514009942733336009473950234005326182692011874152718004188621470019591223946002612019456025820213514001196698130021663851014002823117222000672003712001329664528001213188614016239462698018887682314008041421462000464491150021507942830000011829514004762061320004455995652000870912290017192808714010057062944002361860634008867891608013939254946010193971740006870532750001285224068011486722458019246080530006824299014001578035622004436277638020705126956002156139034004627302698002112411918005975962262005613623814020816233250017819291918000901735074⟩,
    ⟨3112484,541400,40,14303031814004009065238004411549222007837850158002711659150002663270678000346216838002755738274000141572614013777971490002297346318002232115744006084203034002176205092020394754314020722688540000252318234012542208256005965211918009706547730001398123034001460480422000136552714004778547728006299601414001139712296014958543238018122855062016619729550005239452436000058779918006322176660017819652614007958272392007737141518021023744544007811687172022956954008010364571914019525991070024183044614002428160286017018267918003415194130002035716634015576781222004851663114005742285480007489489414002775808400021410101514011527936558000114334214007926377346015520155918004335565474009199415834008848896290005639784714001824973344009122001434011868058008001660469514007722450470001561553414016816128286019505564058012124314130000486711834001392742802002346805514008678298128005400734234003420570028007893404038007489126958001737165572006584169236000960515600003942042260009434884614002623490852005192143238007027149344011475968772008567910668012166248714001414963840006388126214008187650962001902747914003894376212005925427972012175923622000182786458002020659728001228241434005742643498012266600838000722894622000915712772004454556546012209973518003009132056001835729434002036070786003576834318004297216676004282880772005548390692000909979914014262170270007330718214006802790686011830786314002053990930002645713434008828109202005284610314002165454604000304644750014541363498012732163602016543386158014149995034023204608278007348635914001375181314023605303834006968371592009769986314012070195736000398541572005918617892024847516058014634189470011013995034006298166182006525750816006536859522000664836634015960627622005884930438000170240528003716971034003823801882013120309658004686798622006662298372016736921878000719311118019909120514002282110218002092697890009767119118004700058144010092918682015745587468008513794318005463450240⟩,
    ⟨541400,2248412,40,5450551814002517401890012813160714003200512544007893406234015564595492000952629638003661057966011461278214018529638656012189544714008447846930000410731146014604083602004272130318003326310928007405982214024932454828011475612038004007271062000016491034015960627504004456347918023245466260010459908746003624141076008142491918004587878936014352132634011615385868007027151114001703117340004521579034007894118656001645058314009735578130021074999814001196700456000124725514002482279080002059058694026066790828002780827918001055846958014889015834007076969236003742415118000165581474008186219014013862195586015367835918001166592536015683947034005752678692007825666318001018215070007551134214006678784286006018613518003734171426002506665738006625382822006922139914000600320556006507831814007363686696022785282458000542977792001296333572001557248304003011637658012892006914003886494346002920243490009575016858008879718936009293316746015716559772016682088718004836967040018579819146000353743782001268379918002593024530001908843150003776461202001089538314004138087082006445828614009664256296003688655114012412826158007794846350006154445078012725352718018168371874015988228746002368307476003775029638019917723536000663761434002908058008001393819914004416923414005772036634003445331482010121218314006192077350005381022234000592435602000297497354008353946156003930219146000021504298014656412058006207130158010413675150001984461104013941762318023553331720011642270350006394931586006009295114003348173344024762935946009052125828020189032718007063707440009137771150002377984286013471899918008295169922021348455172015382172458007689474318011711437480004544158234013355776428000126875918008036045462000587422214001300994850003420930438005033370120005688171014013871155490005363458318007779431052001576964746021724416292011274191238029988403740005254148634009171817382005925429518018094899750013910583814005515062058021895733658004471757328⟩,
    ⟨2248412,2361992,40,13624939014004233421056000351234314021665638930003571102346007466191788004442011918002210970282003956382214002983680298007624604058011744768688023185259014018135040304002197711118018431437320008037483146001626061076001983030934008432794276001506718234006206054692008804815258004633397014005118315034004528384412011776667918006257307426014224542350004665651622011293544718000333676078000404996746014245683496014572546458006966226440013269043972010617958704008648195600000434739874006634705550011362716568013530677518000136909344006108215950001878016268005728309514004128053040006262327834001236480256012195997348002438913826007328567834003843840402007726747918012582349356024202756614009839872298000135835918006527898158005477069572004359936278012161231238000709990920000049475342006281318690009273243914005041254944000849054214001045453068013527451918002168679040002084459014000038349056009988610318003482214950022890291972008987602180005349839114008172237356000230097414014503014828011332968718020280064688008836715014002561126704002435330438010609357474001608145414012951859476003531317514006034739744000422199834014331699616019172251914009430221340001492023814013025331456024184834318005295718930003151774234005098242858017794920718006724659880003667870234000770202000003082242314002913075862003798686214004507599746000955496838002886912660002128542350003335270676009848476058016533709344007946807950015825510668009499035914006245121814011435118852001549395594019419547918010014771750001598827150025029225256007452930318002058650128005919697434000353024298012989135114016710764034003003392772006575206830005482805514008547487264003438494214013922406676008463976718010784973476002425655834004121602846009988610314013245747740001795588750003322368412000281704718006976974612008901943814009802601256022842626314001032552204009238839834000226867496012866920718006470554288008282987014005731174704011063810314012803483558⟩,
    ⟨2361992,348944,40,12475550350011631513898007614210318020035995422011961246346012156569904021845557518009177191074004474987014000541901186000687413514006691686936007492715146002780467608009446709518000583834270001980164614005260595456002317418016016945152530000384926234009975708458002962536838007651840682007212099338002384077200004413698314006329703088007857924614023574477230005472770318005880627714001566212750011790287628000182069514001262643744013361511172000008601892003037801986003020595870003249259150015766374656001368731914007591987730005481015834011139430822001031835918011203943080000607492634000039424298012239720838016227277358009712644634012350464430008339970318013561139714019032836634003346025228010214402314008903015076008492292614001650432292006414645518002594816640004401873414017773056412013619203616012894874130023450829572000737587622004774248858018637875756001270544142019480832298013774389518007786240558019290884634006851891504011189967118003255707538002850012938007256883476001774440718000309658144005638349572002708787492005286760718008450714240014674334346003259289886003664283918011292469012012619268634020581120402001485928714004166758956011839390346000045517098023201026314006798848558003979678234002726707630011647285658007108147714004516923652021460275490022502864430008570062632008122782214003733094668006617141518007596288540009475025550002017792286006583451918002219571750008517392142002823834022002139650314001486285482003194423950005782067496007449346314013986202262001915294350012297062678012168757518000751565320003601924746006828953992011880245638007685888652017542605572014301596446009139920386010113691414003039953550003164313856002979739918019989045012008271518350007885519658000749058314001621043880014118467342005586739600004818331918011295334958000654801434020496896278010838376858004569958920018328222214014359296392003847067914008512000536021704704772008528128268026831976714015136307840⟩,
    ⟨348944,784850,40,2969707014000611072276007976911118003835238944005860561414006893824268013187688714003481498240001758315150017605715482000670568714006287411750001205658372018827471658002836021658007565107756000207159834009594368298015599722022004302592662019486212634004193638830012802050438004011213314023320379652013709518468023564802318004336998944020749927172000842957092012992719114007352219414005802859034001684121886005312925208009279693350001954371342006583094058006096029212007689472528004330193434003930931496005988150822009959219862008107008772009378611478016125493638007366195860019019934214004144537876015824079114011077786144002035716614002522777868003824130318010597888540022403947034010118707456004554549518013664717330006746167834013682637202004430543114018192384556001761540746004629094698010724047114002955008662014450334214011698893104001825333658003527731714011297847834011605709076007271221658006678784652006076314372005288550816000871989518016278888240001503851014007056537856011121512838002718822930004948433434014369331622006853327238001037568682014291204614010582477096000249090314014318798622012639339034000626127650014770024714007307059860015233079834014411981090000520399258008485837452006678430234001996288292004250984838016104704670003589022214013731379486006836840714013066906130004259584772011327590802001701685514000444416682004202603034013590886696009417679114005298586158002078003972001763686678016998914318013089843860023796331014000573081876006416796038008267930144003204459014002561485092002767567258003177574940003922334214003845990656001855439258027646619412013119953546000703213194016954831118007559373356010340561434008663245096008362549518006971955862009417681414008521677104015743797514016534067720007298462214001052262690001308520718012239361834012275563014006506752292002142875914022832231040005825079946013413478686007780149514008076902950007295953550014365030802016145563914004332698128⟩,
    ⟨784850,25250,40,11256631814006882355486005158096416000881306130009920516750009314458022013997695754016530842156001330743814007476941228013893736858017003930158001512807172004965273878004914024858015601512358005032657550006531481890006658357518011945830936022585651972017426841892000399976714000317544366000863390350004344166812020496540038007105638950002875100942005262746002001168744714021409024528002542494234001306368400022992079114002824550958007061555972011926835478008579381514013944627714001268740634000134400392005140175118006477363736005083191834014561436446005556994314002658611870005629393546024762931456001344360838006371994150009795793434000809986858000226511114014809088528003470750214002041805098016946946438001954714288020051405572013076943752002826703114018103501314012372689434000577382792006577359258017620019852002367953414010940160268000639388058004516557440000224363034001619612562003797608718002898382612020568939034002402714002002374783754006607104528008180484634005024768428008478335758001996647062012752593414001667996436000410013200011885978114010351671946000894568068014987215238010415104536008227431172005297510668000625052038000174899870005740497434006591337382007438236058002799104530004296858372003289037222003950645518019989043756009448145550001509581228011021877638014224896688012171627014000260915478005574555914006350848514000880951834022684211490003718760714009773210136008848179972004995737868006414645514016320461440006649399946009243137668025268277514002081587730014628459034017412147602009557096718007977984556003496555014009440614800002580840718004341299888005301457546002890496278009674293514007976197656002532459150004977817890012982325514004543079076003092275972010212249892007845737992016409702940000711428614001258701086002148610318005439437330010709724938005901414822009338114314002508083756009731281414000433664298010630146314003011277462004242739972001368729904001907765514001779814920⟩,
    ⟨25250,1387796,40,4280375834009759232296013403087114012175565358003575399172000223641878008715931918009115187860021670302214007951104276018237903258000050176536011594240772018099200416013957531914005837619870005807876750007045788562004634472714001236122130001244369414030794086822014220955918004476416680010355614214005988147498006511771914007837850288003507307034002147891504010520476058000529357460003932369550021810432290006627535118024902707736017640090372016255590692001157992714008367923840000197124614010566707456011089256714005162752530002159006346004862771602002725275918005252710928006197457550009325926696013166184714012228967088019491588750008088729878011877378314007056896660012914590214007755778968024875471258026145638944009432375814011167386008020358915592002060085040013461867014011848345886005846223258007938560530002502711834005953414662007683023114015566747428009606916614008436377898011540840718001187381022006439019150009709414678019404853518005987077664017109662346000090317090002719541518011515392536001853287172003767859492000629711114000282062766006470199814002625638656006223260058027724750626015282180614022014003602000310378142006378445356000889553414017563750698015766376714017038694958001936798350000318617878009708341658010919731714010890705550020425574676001809563914001615667736028741534214011485286692013944987914000762317440006935403034003593677086016974543114009185792530020504068634002505218856000937576838008388710928000677022350021967772464000024374802000887399062012583424772004204032278005944783114010541978260008832414214000608921876003673602438005080320652003357137414012175206668002669366786011725056670020113412746008534579486004019458314000186010130000272030214005952307622020305514012012220006956021605073414020580761898013768655114013629952688013294131972008586189078014030645514001034344358014797623950008601241986001756879114000315392544000880231172002512025892014028136838002146458270⟩,
    ⟨1387796,1410602,40,12152990214017117901186005863068058006990234144011589943834009905817868018124648858006311424640010015134346024462235268006291714318000006811426014521651972005478144402005508610458009626624556004344529546000736512298002075496718014554624688007143633414011139430678008050741514010374246914005596062214008161843490005442664718018438246944007382682372004362118794010994997514014592973440018150814234023316429086003905845514004743782950018534302214007657935788013997672718002913792556011464145546000133325098013709519118006097459758010138778372006028288278009571074318013837843752004968503946000269158690003449602438005117952536014467895950000415027492007078402314010534451740014861060634001122867456001767272718016476723730010014775950004830515622011077787918022711808528004385387014010959872298006287772038004619418158004904350214008083353904005303248554006251930120006500305434008678299268010049896858003406950936007438955014012330035492008927387918022837606940001945758350001359055782017766965518011607501330013699482372000323279656018624258318004010138282020443152138015336653098008293019914003778611888007707392772005718272304000877724058009052109314013170129414006727885076003521282314014176512544006769459972002198067616005673115918023837184670010954500746011098573086005561654816004630170130002584064772005117594002010241640714009051750928014444245252022650521898004919042318006718208688010765619972020835942678001327515914002787994274001738961414019529574676019679029518013766503052014217027342002855014668012955445518004045262640022115076634004715469086007064783114008129587730005875614350000269517222007213877638010343424556008356828938001670144428009743107602003807283758003866423834000972697878011790287114011295693314020327019034008808041228023427893658000054477344011575607814007391283492004011215118010844826240001500267034007750402982013653608858004280730130001921745414006005350822000903170318004019814928⟩,
    ⟨1410602,1873292,40,10917227014003659264256004071068038000256616212001508510234002171904402016521190278001254400680004355998214021338419628001678068268015354214958002724203014006171648304003026331918002240358920000908190234009574656276000745474318010263859744011815377434003952793868008612354458004294349470016910044938004205465886003766070948006339021350009015915146000154470802004156008714003778970156014649246350004965273896008058268058012376986288003833447172012955087636001206376718005522944660000453739014003664640290010431951118005909299876001347226372011663411468017997058314008010957340000173115652006665523486016425115918009723752328000382787342006657997202006283112714025553562156006601732746015382528296005907867914006194228992008543185434003247465352002495183118004382874114024997687834001402777890009335605514012418918944008700519172000732928292003848859918011788853040019893355014002642841856023112501518004899686930002770791172004272130856006149787918010590003880001064094214003023821098000465205518006183834262011542993414007952540450013916674318013721702920007842524942004681062786002065819914008516301344004413353882010662400416011406082318015786086940007044356614018929971486015941992714008082997128005410052614000377756456020817307914001935002128003037086234018890547496000353026314005758773022021111556614014816614678003916956038014492979874013137156614000369510690016525827760012659763744007758647834015059968292010455247114005267765014006140830234000621107456010683189514012619265826003711595146009869978002002449666438011907482156006309278346009506201898005827586314004285031088017680947972001554022704004757046954007759003538004367467034017675213192002890139914005333710634009770343172012268749208002955370146012450099870018383057434008651062182002587291914002674022930018322857882003941325202004005480718004848794156008940651014010659533096000429723918000278836992013929220750009021286830011014351118006313574920⟩,
    ⟨1873292,3811046,40,23230417546021664563498002951426314003566080558001873357572008782233904013694466438011223296514019505924750002060083490019219919114001807053344004768154372002552166668013830301192008812339840005164190350005971661212023800987914001871925122020624849434003312333222016839068058008929894928018162283014008913408298010290383258003889717022004019815172005461299478006083843752011363072674004491115014012053709076004920834314005500366736017537591814024092006692000106447258001945037440008319189252005164185856002797672714017294950950001255475972006055170858002187677342000200346156009542763014024701286698009706191258019315610158003396915972002800898850000783464718000696371720021331614234002548582676008542824718000121856536009850983172009482189208023091714438001411021340000702827034000749056256004754895118001009254950001970125572002027830058008544975118012362291756011388164614006276301200005889948038015678925358006592410372003376130836004266754318009157837314003028137742005453414690002482280858010122291736001392388634003526656292004564226314001153331840001146171652009272526468003480066458012025037350004955243014012992717202010255618318004380723756026487556614002048614800001638607114005988511234002897664772011515036546016874191258001743258114015394001546025431347490001239708038008839219736013827435014000926822692007625320718018854349340005314718214007118541056017520387616004660634150012504935172022991362858011611803914009385062956017498884746011241574800008870043914014621287088024183040772002917017878004155650314008537446914019707345550004107981076008271874318002909133336022804279834000036198668004169627914000140134940026153886350000174214662018669775118000131896876010430878214011997801258012410677518013498778128009499038234023519283628004838402318001981235888003024542214000682035504001259062800007989453320025847454350002429596428010017282318005193216652017237252634001039718668003711951114001250477346⟩,
    ⟨3811046,2211260,40,18314961434006528256276016088936714003349607076008040361738003014144292007315663114009849549340001142942346005320091268003914805518006142259750016238033414001459046802013567234318001344360228012830724614000846541096012087759114017873408662019525995014002223872278005586024838003057157656001041156614002716313890010080719114017706035876000256619034005314714016007762229514021025895070020601911834000300339486014428469514006023270950002943185414006458368402015219099914020732723756000736158234008541389098009398325514018777293462011453751834012055145236000977359118001347226114014425963014012144742676017298178458009560321834001757235972007070515468002551810314017434728214002946052746007559731486001785192718012172699528000783467014003181158822002422786318011791360528006972318234000158771496005131215258010788200348005508608772019781203462003837032714016604314260010861316614000746547490009277186318016992819736000918225546002555392292007285915914005907507840009711211146008948173086000226512548000657307412011461278234009428790056012827138314003261082282002770078214004015513896006263759118011083520688001896299146002180864304020185807114004424807060012656183834004039526676011799247118003334912544014556062214013417062808002171548058013514906140004000107150014804073362022903195914003263590950007658291972000879155602009518747918016989594156000399979034018553651496018512079114023122535088006351923972003754240304002742120858019315251720004321595652002733876868008792271238007341466144004945207814003733453068012268751118000278478614004226974214009395099268003273269518003813736212005236228750008692992402022147688718006699930128006727172750012360499496024932456838002574746262004941265414003085465878025718786318011105024660025847099652009917286676019193039114007062989336007034317572004321945892002410959118014989005470002006015494003251764868007368347918005916827426019270108938002696962988003001602318006135450280⟩,
    ⟨2211260,2595812,40,10445214350007983718656004849154438010786049928008630276746004562432422005301096838004037377944021180011014002517401896007401679238015250637462001560119814005356290850007212443918005769525138004950942214003172198690000394600718001524992544006627351822003028122016020671080714000649421340001516395034011333683456015630543114006272717350017714641414009567488402000084584718014628813482004257438214001036134800001835727114019462196992001722833414006349056304012302082318007786598920007074820634000396390676005864502960005837261336001696307972021430886668010009039114003829146140012845060614000872377862022341583114012354048550006228638346000983450002012035791114004190771756006367697414013415987496000623618318011541197462004252416772002190899478005967720714008119552520013834244614012350464392001822824718008863232652007931751172018641459468005568822786014363955740003965700750010478182686000327221514008883302930009340263172001314611602001864757514004811879082004816183950016585677228010825474318001947187758014147486214011875942678001966184718004052070920029649003014000451225876008277967238003887923744000102507014005326182668004615120392005999258140011171332634001717454468017873410314011995648530014422737414022869504422009609781514010379264556003742059034004654899496007631055114004150630958005782426372000865536304000073115918010950913938002287313550016999987476005169922318004352053032008188727814004649523616003110197514008746394270002300932746007612418982003547445518002980454930025238528772014491906988007770114318006901709480003735249414023773747498004603650458002445363758007382323972006814262050002251471118003182951074007759364634007922790690008200911118005980979736028717879814013150776580007930677518005666304540009724113414002067969668010813288718001250099730004457067146008153961256004092571914007175168682023619281550009015193898005743720858002924544558014796190346007572633904016142698028008631706260⟩,
    ⟨2595812,4248392,40,19591223946001027891496025820213514014813747888021663851014000861952430000869840400004901120514001213188614027832627490018887682314000411085476000464491150000061645068000011829514010192538140004455995652011515033886017192808714000288154130002361860634030114918822007108867742001960090156006870532750001285224068011486722458005477069488006824299014000608205230004436277638004352410120002156139034005826150690002112411918014156442276005613623814011791360268017819291918003780045470011494609546003537049886004430543118006744731412005083546372002907699602002846773518000237261356004018743814006228633896014605160838008523827862011088542346021885337904000554088838012578048674008674001434014771814676001665845518016192154136002747499014000624691616016479234314007363329840014607671834005036955268010562767238001894502930006434359834001934643602006377730314014957824556023175223950003522355498010663835918016345909022016017975814019310233878004879976714008004506260011802475034011722547476006828597518003403008544012710298372001421773092003561782792009587917440010258129414010897869056002467586458003811944212006177387034006267699622000882024714006824294956002711659034005292493096007503106318023921767088007701303946002677265028010911848718006682010120000024017414000590643490008058267914002127462944023211433742025178317068028432592392022238003870010697886234007927091456013960399118001101005350006275230346007734274858006102837518001023949356000549073434003300505896002470454802004891085358010221572614000070607650004383592838007324262914011988126346005339085090005873461514000260557452019917722372007342541092000513949192000809985966020206596614008052173056006158747914011416832550006901351172019491584422015048143118001482342928005303253252003786854696003991503118000307508992000990263834013020672278017338677514004356352520010889630214004379289876016343759238013835675432001141150350008842445068015010152858006880563740⟩,
    ⟨4248392,2870276,40,304644750005934745890008599116558003967130136014149995034003027046692007348635914010055987840023605303834009224141212009769986314003425587750000398541572004795394856024847516058002701619882011013995034017236890000001727491602002451456662000664836634008633139630005884930438001825690114003716971034006499586976013120309658004954163744006662298372004068915492000719311118005015091870002282110218004119449886009767119118018691994130010092918682013526016422008513794318017570918928001695595014012577331498006944360714011208244992009197982234013176217904008449282314003099085314003381150346003117005076004538421518006051584536008804813572004717977868006071298438005211494940001067319834003930573212004877826314001827840530006648320772006762650022003173277342005497856556004829086234024116736400023526811918008367208192003412689434001543987478000189237518016574208514004204036746002793369876001297410314013858253476012388817546001216768268025374005514008467918614014087991834005450547486002567581208012452609812011564855814003200873258005756623114002603059756003134571034002701619496003601922318002471527088008388352772011429378836006216091918008103424660006646532614007253299592006447976714000869121834017285991172003003753246007599874318009727335070009134903814006375577886012066613514001491302930016617937414008171881360003345666458009890765328003649591946000217549228009857435918000768768558007677291034017100339478004587163918016079975060020840968452002611302676012942184838008432795432002903040772021644134692025046786318012649011870012488811014004560281886000340483724010683904550003092279834010509363602011570946318011370957356014529899034005687449896017284559118002930638622002484071172001077353236015539151114009524838914008798377862002519552290000635445514002280141344021751659146000206080268002248603918000144077340012262302214001225011456005466677514012769075750009473950234006527898022011874152718002593741328⟩,
    ⟨2870276,32,10,9434884614000410364422005192143238007858995730011475968772010835149202012166248714004534835728006388126214012236525198001902747914027642317488005925427972001576601904000182786458018482330114001228241434004524083490012266600838002862541344000915712772002616320416012209973518023750453040001835729434006286697362003576834318009393307528004282880772014029926822000909979914010428007082007330718214005051648298011830786314003719475862002645713434003322368278005284610314022242664338⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line010ok : line010.verify = true := by decide +kernel


def line012 : Line :=
  ⟨(0,1,2),2101734,[⟨(0,1,2),0,[],⟨54,38921,[⟨[3,8,16],256,1,[9,8,16]⟩,⟨[229,160],1600,1,[-149,160]⟩],[-106,26,32,188,-88,-40,-70,28,112,-250,22,-38,56,-20]⟩⟩],[
    ⟨32,1165802,40,1082372738000998861206000455887106004753101450007584465542006970876430007928168706001889128336002089129734000828262674000301058310004157440644003074359822002095565060003932367110000986318602002067267334001194550160000796367110003351400210001173764622007347949186002868994306000824680340001622839822008251085206001675522446003304449792006311428738000741890824000578818306001232179858001546153730006630432270002075496846007632488342005100395138005810022660011817883906000516097802007045431822003355341056001471234310005088565000001147601542003218076566002736744710002981549312008293739142001487718806005193935106000975570578006601015822003351398666007922792706003301939858001823185542002483027590003702632706002970419732000129745422010646304386000780597646005395355402001709214222001579859590000387791106005539432210005345899022008069734800000181711106001731072652001126814222006579868426002970063110002600556178000849771022001697743624003151056406001236127364000196766222004873165064000478107910004253134604004745937542001441126660005680283910011194988048005430123142006729350786000923599246000289965316010777092742000370588428001257269510000013983370002722769422008093747468000515060364007852191368001809936130000336898834003306242446001098138248003350686222002001696390003500853510002736742932006077035138005506460416000282779906011227598602001736452742005062073870009135976846003321651728010462775822001712435600003708367106000630431370001470889734010462445070003482216706000878439050000209321734001635740434008353589506002374400658000187447942002718108420003166107910000654440204003461431942005992121870002422069510005724007040000375249542006244435586005317583106001173760528003912299142009250694670003533826446002793733770008105948934000873062668003723084546004049203850001809566342007735737986003018088710007137895048000297881222002498767620000092827910001230746244002809143938000000000260001398120706001154407040⟩,
    ⟨1165802,1869332,40,2934988302006970553870001448655110000018280204003420215822001385216404000380264706007497016848000209321734000143718680003026331910003319502610003814814338004323053190002735311106000456602134004782494222007238605206003425231106000565216656007016043138003032064266005494274310002559693458002133201538005684585220003623105160005806080644003077943822005627238660001213186306004792883840001831428622000850125080005457360404005705371410000793548418000260947470002938165510007178035734001295979142002084096406002791939600007545397016001966187022000076339466004994306310000406784658001082418818000338329874005317583246007593062932001614238342000007526660000920373510000124723840002331396622001694515456000808912404002306304528007377310338001441485200004649548550000591719052000711070222005359155468003882191106003014504216002023531022001662617866000610715910002824192648004517289734003521997064004939829506001138995732011196420622003480066816003863555720005143418120006348702222002446438656007597365646005056309000005504670222005332634000004209768710003413760534010479620738005950189186000518607106001771935378004363524742011284226834001014274310007818856336008210948742003581133064003332405510002719898132003070059138003572175616000431157510004040960640006602819330005216156560000020431106006346552972005097527822004315497228002855398286004542005140002934942222003112704268002178380550009958144650002082308622000459827466009219483906005657703048003940612738009941302164001697026310006994176644000849817102004282195470001901314306007628904202000396395022007378771470002324607750002628506128005600374530000732214166001050472710009400115852000892420622006174157206003513755906001686989450001130039942002661839634000693147906001342567048000851574534000503910664000043727106006086349332000793502338001179138816000853352706003358568202000333675022002066178960007063349510003318427400006892036738003267535628001876226446004551680534⟩,
    ⟨1869332,1870160,40,11473542002124595480002587650306006142261010000651575938000042681986002743914136003501210134002306308622004481434006002385154306007015681816001226807822002408089866003451035910006290637448005206123022004802201864002292330122007380531844005040900738003672166660003367528846000916787864004674627334002526006160000580968706003600488200001507435022009036339600007025740546008148582934000297835142007879066006000466997510006086350616002379063938004397600390001488437506008397312648000923959938002984755464000370610946002681191044002204164622001800243460004518709506004625516048000137988622003201948560002766134916003558913800001524279942010593229200006690971906005854822934002135351938000817184390008557877506009547419416000797086342000521472266003067906310000400333338005741942534001482701074000007887106011072411404003597982342002465792260001779495556000700319248001329680130007045430160002979739906004661710610001546153730004848079766011195343246004967425796005033374338001025382668002062594310002020661016005181393422001019289866005290367746003848499848000350519942003965337864002311323906003279002244005420804738000885965204002778677510001682330264002906628742009030246656003808719110000379189010000627921422000178125200006151221510010176051852002403793542010646304386000862312710005435853450003648516622001579859590008708405510007376231048001978014338005687481990000935427722002973288204002743926530000925030804001598107910001825333002004759568134001280921880001137205510002185166610003037444738006855834000008109519110002710579852006193873542004650272270001055490310005434061450003588663822003126681866006471989510001767271058000717521538006860166670001151899906002948917142005675996934005710029204001998440710003323802240001181291022005161677080001574453646000572365328009948830338002604851600001247951110007096698112004554551822000565587586005559861506004323738250005097573902002438556434003597621510002623130258⟩,
    ⟨1870160,32,18,378475142002762579470001635381506001122869000002204210702000110390166000803916550002241075852003076163330005239123586001835033346010542337816003353911822000541901066000162357506001080223364001101009538002725273864003199080710001027891844001361924622001160499460002547509646003223091864000340126222001394176256000216117510003880397328003985771022000587778966006140827910005503949334003980764934005773856386003342799110001501696650000136555142001894861066000651955086004704717448006722513422004018381074006317914770001682331542006493495942010700390660002018152706002519194264002636048134000504627456001187739906006449427716009649207942000194285190001839311246004540212996002113847942004970649868002520988046002051124992002727428738000554803466004990005506000413957652001837521542001781606674002834946310006230426244003257143942004212994816005021187720004573901464⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line012ok : line012.verify = true := by decide +kernel


def line013 : Line :=
  ⟨(0,1,3),1272294,[⟨(0,2,1),0,[],⟨54,23561,[⟨[3,16,8],64,1,[21,-8,8]⟩,⟨[1,-248],7688,1,[-497,-248]⟩],[-22,376,-98,-26,20,56,80,-146,104,-134,14]⟩⟩],[
    ⟨32,32,18,2947125650003075076614002979022600002212404740001103157516003805854214000817869326001600258958000712861328004417284614000875931522001825331598001823901198004539136900000082791048002493389076001464066438000437252626000609639040000968429074002772584716003919104900002525646612004271055746001577679116004232350348002925978256000879872266001031477638002439633414000589229442000232243472000932560528005282103826000040146568004401542662002947125650003075076614002868277008000324384262001103157516003805854214002136069634002060500868002523498120004417284614004497567376001902419462000549811078002759684614000154112656005922201866001464066438001055130500001462989326004556729996002772584716000386005380000440833802000946593668001166952838004651331462000250163848002157215108001031477638002439633414003300864640005680999940000686017152005348404100003114854914000988109056⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line013ok : line013.verify = true := by decide +kernel


def line014 : Line :=
  ⟨(0,1,4),238194,[⟨(0,2,3),0,[],⟨594,401,[⟨[3,0,8,16],32,1,[1,2]⟩,⟨[29,26,24],18,1,[-7,12]⟩,⟨[257,-166],6889,2178,[-2621,-996]⟩],[32,758,-1090,2078,562,-298]⟩⟩],[
    ⟨32,207272,1,12187910000048026372000006451842000000000256⟩,
    ⟨207272,207272,6,3227914000047683338000026998404000070605056000040143110000088533252000070624512000026881668000003227914000047683338000012187392000088530180000040143110000088533252000052328194000026881668000003227914000001484422000026998404000088530180000040143110000088533252000036915720000026881668⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line014ok : line014.verify = true := by decide +kernel


def line100 : Line :=
  ⟨(1,0,0),19531314,[⟨(1,0,0),0,[],⟨594,32881,[⟨[25,2],16,11,[-14467,1158,-92,8]⟩],[-1024,890,32,-4060,562,-6236,-3530,232,-4916]⟩⟩],[
    ⟨32,14023118,1,2330675974000000000260001853647106000000000640⟩,
    ⟨14023118,14023118,12,648361866000320412560002276200706001240781328001236484618000198585866000198556042000267368332001119646218000985244558000516815242000470579726003527065098000558419466000558389642000013266444000648361866004495414156002276200706000236186124001236484618001706701196000198556042000740456334001119646218000516845066000516815242001526803852003527065098000558419466000558389642000997432846000648361866000470582158002276200706000985242126001236484618000198585866000198556042002066540044001119646218000236188556000516815242004495411724003527065098000558419466000558389642000714291720⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line100ok : line100.verify = true := by decide +kernel


def line101 : Line :=
  ⟨(1,0,1),1782,[⟨(1,0,1),4,[-9,18],⟨1782,1,[⟨[9,-9,-9,-9],-9,9,[0,1]⟩,⟨[-1,-2],-8,-99,[-27,-18,-36]⟩],[-758,-32,34,-824,364,166,760,-164]⟩⟩,⟨(4,0,4),0,[18],⟨1782,1,[⟨[-9,-18,-18,-18],-18,9,[0,1]⟩,⟨[-2,-1],-1,-99,[-54,18,-18]⟩],[-32,-758,-824,34,364,166,760,-164]⟩⟩],[
    ⟨32,32,18,523000000000398000000000399000000000522000000005641000000039437000000039436000000005640000000000521000000003597000000003596000000000520000000001931000000002948000000002951000000001930000000019849000000000388000000000391000000019848000000001929000000002944000000002947000000001928000000000525000000000384000000000387000000000524000000005637000000000394000000000395000000005638000000000517000000002952000000002953000000000518000000005633000000000392000000000393000000005634000000000513000000039431000000039428000000000514000000001925000000003591000000003588000000001926000000019841000000039427000000039424000000019842000000001921000000003587000000003584000000001922000000005639000000002950000000002949000000005636000000000519000000000390000000000389000000000516000000005635000000002946000000002945000000005632000000000515000000000386000000000385000000000512⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line101ok : line101.verify = true := by decide +kernel


def line102 : Line :=
  ⟨(1,0,2),2618514,[⟨(1,0,2),0,[],⟨54,48491,[⟨[9,2,16],1024,1,[21,56,64]⟩,⟨[835,478],57121,64,[-3101,1912]⟩],[2,-28,-248,-224,-26,-40,50,-74,26,-130,92,-122,110,70,-16,52,-2,-80,-112]⟩⟩],[
    ⟨32,734666,40,576666502003528809366001600975106004760270616001802039952005606095758001866549520005925786126006545463952001783394824003490459906000620749458000355548930004324098816007234665998001966183064001371601416002026752280000424706306004129848980009111607952003832729868006802792840006081690260002021018502005588889876004498997520012196710934002716318338014159309066012943618440007213877004004128410502003137824264001582339606001896296212000545847938005321165188002753948040006477722264005128003464000170598656004792527106002050765452011319710352006058396436003658550936007045088512003261799302000603545876004447388040003545651734016273873416007461171606000084943120008767539726003123819016005270991634004721205506005857695360004881054338005106125074001301711106002475847054009651358216010955571456009081499920005460960644007488772616003542816264009357467906000463411860001084569096004592896276001111759106001699891734005874180616007655065866005599285520003108408978006640451344001373764102002851432840004042037012000848025218000251238788003854594306001919610254008786897538003953184400003337424388006059112334004071787152005107200268006155903760000437966724001225370502001414968710003777179920003679712524002520273538004103680266006425039106003296922126008638878352000702102024003109145346004527309458000170614530007671548560008123138320007779432202000706411016004121963910001941096706006167349134000393890182005492838668003288703880006197813124011241933702005343417864000317903106009185075850000075997064007980134666000279554440002519910926004839479816001732508548002528514440000351954560001765483138008764674816005797839240005472410240001748325896005530475910014883995906004344525452002541060616002978694664003690448512001923534724005010089730000849413510003187612040006219675392000548356616005114009866003928783240008895857158013421722502003527405186005507199746008496230916002932791938001262287616002405583106002364365440⟩,
    ⟨734666,673988,40,7638221702003625933198004536989206003029197458004288989064011816449542001873382280002076216972001322859152008877209880004853455120004178591258008156841730003163599770001551517312013364736538013364740752003073282826002240719120002673306134001195985538002509517066001099596680011296768526010016567952006640825864010078568706001382349316003710878352008764672388003931651598008053248640001154411016004011962000003816245640000215040652004130923016004283270664000531152512007539303060007989099152006638643476003880780546007549696534003984695952005454131466001660469520003172558604002899456902011783850502007645428238001542912516000307511952002170112274007837135120009636302742000990622216002625280256002981531906004986080644000716087816000919297542001710287120008034970138001182366338002533171476001441845506012718899734000306078216001153691142001032552706005935104526003975388944001090611598000689563920000642253316001630366352003269326342001319989506000264858240000900305538010920448280000048386306005090002580009001220616002409524742003682562320004298293010008492697218003739904276001631080840000326504192013064405382001215694342004513333506004121247378005133005702001231106834000600322320000066309760009653150216004115897864000513947906003811943064005778125702004137728256009834498320000778808980002808785416002881568400005780277520011527578260000847975302005544448276007430351106001570509450007392004738001906329866002095208706006027930126000296043152004865641348002566863120003042835862003789367938009086157074000332239106000082074240004790016902002078720256000132968706011091048334005797124752000444416268001960451736001920307860004150276752002373327766006758352524000491725450005990313744007634337670005770600720004655259404002084112144000707498502004735183106013302374916011115063816000182816264000468073998001183079040000021867138003799398680006021480720002719899534004061046530000411446036001320347906000804968210⟩,
    ⟨673988,576644,40,2242166544004525158680003078299920008642458252005046635138002758963468004498280706003039232538005058462216007272297226000779522320000580966934003925918338008770406666004524802306002216704526004035226502003974658834005021544840001598828160003559633538001103872388005921845506011619697158001704551302001252608256002403074320001321421452009795076616007655062024000653008512003004109468003191926530006964787484003693337480002221364992003834884616003993293206003780763906001935365636005970948738003948854034001952565506008348211716010640183952004650242840010795391746002858609158003414481538005933312280002894082320003540993934003170769538002728502036007668328720008815923738003939895938004081459484002418866960006377729816000126878216000207516558004034154140001970842126008814132102002311324548010605775106000553729812006142980752001345075588003303733640011492813440005862711952006349773056009234179588008436024988005248414352000185295636002842114306012389530268001476971016001762255766000673794320003665715734012034718338006719641866009166082320006467329804000563764102000911769998003749584406000867686916000709636752000958361874003136002320004807219864007016756102000109312280000977717640007356519052005882782216008676508436002310607120011973787410008553579016000332595476003628802320009481832216008404126216004791808406003329217046001305670932007318185864001907046798008749979906003075430916003498347016002086607616007010306306002329959040000076340102008102022786006469839106008476161934002922398338006446241670005410408706007591629338000126516102006321462166002098792720004002971392002858961416003018803606002875803920001567643404001538253702004062839302013377640706006907445012005313654530005114041864002279784706007014968972001382723464001233254656002430312720002893010580002057579016014230272268005461659906009372161924008053252616000446566676001308520840001483776650000972343816001819987600006179893520000199630604⟩,
    ⟨576644,314006,40,3420570502009424486676000393167240004792525450005908587138002242509066003126683906003167898126002908775302003069340548007058713480001940378116000048750982001476251142001141864706002804839040003169694338006525030680005118671120002225664652001044023938000266652436000063820546002505574938011084646032008569702684001777307920007852544650001841463816003285485064006050152706003578624526001542928144002770073998000913564040007099904516004316574338005013299474005751605520004680704542000436177416001164086028001544347906000405356188006822865538012649401986012143669640011090330138000449792902007738573084001978370306004352411392001108535938002678323606002865433346002879749636000130462338004901481348009650997640002614887058005704657416002006323474001666562320009321984664000259844752007880141056002215989520005962701452002680489744009161065244005678493336006585242138002369383302005284252426005830095106000244071050002066539152007717787142006759784706006166272526006520375816003925558034002190902806002455757316009090103938000858370816007708506628000017562240005188561416007377305880002140367240006341888652005735121538002591981200013006696706005630106260002978667138001509939476009690063106001914216192002255057416000984884742003325595920002296629004005970586502008537449348006462312706002178714116008077982352000689204742003743490320000293171864000001079816000187443456005559861520001020008334000300343952002509875468006806018440001993068170001453675016000131891476008934914306002563994134003700137864001453671942000618242440009940941326002350033538000070605198006325045506005479578116003801195138005954099588001251893520013428531864006325406216001988761880005481730320004309402252000136566544000282420742009078991240004171418268003101251330002786560276002581580546012805632534002326379016002886553866000147663106000745477636000939367302000320068102003007336720004992154116007141124616000586343942001398479240006221824664⟩,
    ⟨314006,2393132,40,6626462338001757235598004789324546000783822620000904964752005260598040009346357506006888807040006477009416003835597080002204185360001533235852001833220616001144374036000234395920007145779738000654443016002533529884000255541520003869288192003905489538002103450006011088539920011710008836010372817538002988697998001254402320003732737820004545233538002998377216009162856706000965888640001793091330011959449856001436469520002984397452007113897864002616681236004630888720001345439370009906539138010920448284009129526924001009256216010197201416003628083466000518608540003062533778004205828616006995247624001826431880003487233820000445495816011833293074004249192720000289946144009099422216006482022816005345919760002827777934000257335816003301582342004202600840006334720538001512094338002482637084003098730124006546893450004982123016007070932870006819995906004259584526000725059344005511833998000460546320000077773458007588049416006314291474000642971920001283072544004793963152008260761880009957787906000176691852003800478216004900403468010535887120013087334938006260535952004278579484000501403906004897537792009415531138003128506000002980098306004768512526000075268738005593554310001803112706006520373012003036727952002801613074001355471120001631078942003280809864008763955480008747471106002370816652000703543816000683471644001080578306000619315860000071322502002509875484003767861520002313473816001818526216003440998666003232053640000165222926007462964102004971727748004110134922000498176516001501342216003010201874002052559120007361536542003039248144000663040414005917567880000601042588007427127952004547023770003107331712003878246938003574686352000589209876011892431120014230272650012359428616006197811606003561423106002294118926001799184144000539033998002941032720002216347412000289233552003064681216001772648720005553055372003847787016002449664256001347587588002404152988004017310352002357916444001310671120000712868358⟩,
    ⟨2393132,730166,40,3939533702001329664416004096872706001713511076001650078242004822991636005803215266004532327060008733492102000626125084004387893506003689729816005740139042000704974342004767797666005216512526002633886216003508019598000011112866009287936658013506667042000769843474005962009360002960384544001474462216000739021056002523878160010657029658000358763042000816435468001766914306003495834138010606135952003813017876013788008706003807642250000804971016001510298006012444367106005260597004005333351302006337229198006781647106008337101316011313975938000050894342006997045666003755315744003162526242007566182656006138319120011255557788008367569416006428623644006145845640011525786138002390174338000216832284006016463106005315430934001563345416011115417866004177512720001036136204001969054242007125024400000709634306006560872212000168811042001442560388003299432840006160179744001499546502001541837080001912783106002328883852004571038242000420045068006136885666000696013460011738679842011326515476000264143106000823245334011128683138007009948558000817512720007741798926006598861702000163462690005524379906000701389316005403243016000356998664007702376866002095207064001817821064005177446656001497397520010228021134001728209538000276685068004448821520008886171410001524279816002527437084006351925506002886197150002010628738007876558342009945960720010408653326005754116642009557094798006544027906001713152516001286660616006656566016000955138466004411187742009824107016007163699456003915522440009288295052000386371330006142977542001051547920010477107738003049988616007156889884008733493666006422886934004747733382003905127942001603842306002857883404000673076102006220390798007737858306001087744516004381803152000998502788000553730440006477722144000816439816000196403480006326479120001332890252001135774338006170605200002841397640002393037460003631324930000475238676003479707920002122086934007738577552001911347466001387010440006807096978⟩,
    ⟨730166,817880,40,1974788642006999910684000083509520004668518934002765777416003558912266006366261506008523112204004581790242005170998148002346448522007960424220006039044616003335631640000612866320004168910602002414541702003441357056006950811906005007943044001778385442001631437068009263210014008235315738004673899138002166172426000937218320006689178250001453316642003209472266001962242306001002805004003220941702000142287748004560283906006730394116007160478352004237721874000993128720001400627744001705630216000105369880000123650466000556237452010040580642000527565068010036635906008932045338004437713552001700249884004021250320000250163734008998711842003437056406009417680540005282816526005147703816001159426834000734005520011140864658012412830338005525094788004021967120004084686602004704359302007445401880003889717506005391771534001575900944006235085068008123139616004049920660005311851042002712729876000685980040012726067734010785335816003305882006006510338320008123854628002375121442000299977224002305589520004731239058005896401552000242278788011960168720008997632544000885969442004803277056000152322306012879468180007145067016000454452742003429173520003999027860001952209552007054034310007034677506009631283850006496721442001761894666006945077520005319373326005570612102008266854798002174056720013004187546003043179016007578012576012237211906008605184542008080849552003704783652003585817360001451162252004316574242008696935942003483291920004268903060004069991302003472928264003805853348003022746134000431876752001607783942000869122306007023925028001229316616000711785234005335861640001749714464000143723138012867993874001743259906001311027744002611665552003084390680006815336720006677709476006275230242004206185244001556176512001086316054000755866502002162585884003207323906007089870616007959710242002477977866007188790940001950771726002185882502001395254148004097231106003792232212000278123152013870438788009906178320002505574942⟩,
    ⟨817880,386222,40,893495842001894863748000031183266001349736212000257694216005366684440002675816866000135117342007731047302003993293080001144374930003148191258000185297416003693673236006328629506007659008538002807710352002776166676002708072840004468533016001032196642002203804558000527567106009003368228000882743842000008607110009383631120008332083858011757675016006994925090004327705360000860877440001461918338000477747616000040859906008881869476002156855938004071065892000177410440011217563410004872094338001994154502004482869640000330805016010738027016002066893206009094043906000632934926000077056902001618176398001273757206004131635716007304196642004896461074001235765506008658586142006013598216006034739456002419919120003224883876001023595016010624409868012340072720014646016538003371115042010757734676004050280720000950477334002750007938006755840406000191746320006379521804003529169416001176269198008773634320004648448516004101892642005670966040008411292066004020890264002002385416005647667480006655131920006470197134012655829382003824845092009583260066004926567068003222737442002846413084000672719120003077939850004102609416000533299466002353973520012956882578004830161442010705771910008329935120006708178560002382651782001907049374001539330306012429676172005044126242006655130016005550184866000842604180002029623842003692595492000903887120000382056324013040758544001181647626013870799106010686414752011647299490012621056406000488143120000859448836003514829702003951721348002467227906004045621020007480171016012509953542002804123906002707712542009380766242003157145856000331522466011442038278000325431938008539238692008320616706007387341468000336183816007989094684007109941520002771866250000871633538000788153864000624335120001449370126004389684102001232537998010907189506007263694612002790507138011140864388004211560720000256256544005818270216002603417856001140072706012150120334003581507464001167309092000107165336000458035738⟩,
    ⟨386222,2467670,40,1199924102005259520256001437544720001078069134002331396616007938233864005977039106002652518938006971956102002786560284001869058320005408974592000237623842000565913866006325403920005001115404004070708102000438355464002041807266009716584220003328823952000777372576000198197640008438170264003067188102002458624256002037506466005797838734005934391816006390991770004763855266006504979736008294467344006888806810000193538320000092826134006857271816006712115466007549698306000342273804002091268642002179072398003634895240004476058116002814531330001407078674011077429520003827354264000732574216001905254680005618639120004965632652007474078242002381209868000350517506007924224538004232350242009735952902005396789520002304512534002266167816014057881866001294543106001050830628003931294216002587653510006850818320003424512658011084599842001717455640000635087106001709927064004533044102001083085214001008562960001349735076009292241442007635353892002661839106004053504660001211755016003337062684002502709520002896250124000926827042000182457890013556123906007640749332004352414216006393858948005429046922000779879058005404676616000730419588000211099920009292237342011966980616006138675480004657768720011389953934001349739016003839182342000974851736001989120538001664052102006009293084001774082306002533889816006526827016004434483606003436699906002111334926008203776902001946834310002416694806001578394258002371179016003104102788004951656840000557312544003191556616000477389056007771906440002207387534010602910352004672102668002741403906001213184538000712503952001103155484002090191106000141927050006063057552007546470806005079965210001548289804002485867138003020953998007082703106000551936658004798263842000317543942007497013506003171840542002859316102001834650014004762780066008747469452006380599842002750720292009621608720003415911068005497502242006266265884001609576720001228596992000220779016000939369358009810127120008576870926⟩,
    ⟨2467670,32,12,1135053702003332403456003179010320005242317452003273630216009491149068004618344840001428941468000599607842007629261210002912002320004168193816000592439816005778125206005654837506003839549958002077291016010040217998003294773520000699957012011241937538011995289874011721115906007088794240003956023816013009203480003140661506002660045476002198788642001693442844002301288720001107820170000291395344015046707484005396431106013918464534004956318242004414772742006446901520002323150628001162650502000625410834012217858320006513920658009203716616002458624274008366850320002265810572⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line102ok : line102.verify = true := by decide +kernel


def line103 : Line :=
  ⟨(1,0,3),1529874,[⟨(2,0,1),0,[],⟨54,28331,[⟨[9,16,2],4,1,[105,-14,2]⟩,⟨[-941,-1550],1201250,1,[-11459,-1550]⟩],[32,40,98,-128,-34,248,-170,404,200,-38,110,412,170,-136,70,-122,-140,-40,82,-218,-250,-50,76]⟩⟩],[
    ⟨32,1241348,40,3503720730000980587150001161216514003492640410000520757530001183079172002407014934001508896410000121858330000560896792000181351040002708429064000503555590003492612762004352053122000113645198002535323918001508868762001671579526001914948108002505935118000008652430000216474130000613942162003300866330000115047192004379290114000980937358000752285328002626359950001036856970000057705350001180571918001187738392000945459840000214355598000592795918001088103172001955432350000060928266000607490318000960154508000590290460001509218970000832925332000214327950000046234256000135478172000316469518000042291992000647992838001768704272000708202128000779520772001374469760000011113350001399949830000564126350001286656650000095689370000761245206000113663630000624333460000008633998001929986318001268736908002233926912001906684558000597814932000073114372004599711234001914932748000317903130001653658508001768704542000616089872000494235930000368077572002007757448000980614798000298907918000553732762001036851850001786265864001035061530000381696772000888833950000132249856003503720730000980587150000152321926003492640410000520757530001183079172000590285340001508896410000121858330000560896792002814991884000008956558000520042002003492612762000647987718003485442966002535323918001508868762001374464640001914948108002505935118000008652430002443940364000095366810003300866330000115047192002410259712000980937358000127594132002626359950004438072834000263068562001180571918001187738392004599706114001495245072000592795918001088103172000545126918000164508566000607490318000960154508000787047050001507072264001393104406000214327950002111335060003058585866000316469518000392811150001137208850000579533076002199504532000779520772002103450256001510658962000990298642000564126350006454789638001451161872000132289026000113663630002814884364000363778950001929986318001268736908000636519050000831129864000956573190000073114372000511797122000000000256⟩,
    ⟨1241348,32,26,317903130001653658508000134401942002595533076000494235930000368077572000169166752000980614798000298907918000553732762004438067714000509677210001035061530000381696772000005023360002618473366003503720730000980587150000048742956003208038664000520757530001183079172001158350722001508896410000121858330000560896792000737592976000008956558001722472868003492612762001137203730001118569372002535323918001508868762000145869342001914948108002505935118000008652430006454784518000219343750003300866330000115047192001797376556001679821064000148738468002626359950001736812074000112182182001180571918001187738392001851872512000979149076000592795918001088103172000126157330000944028572000607490318000960154508003644570274003235279746001657962012000214327950001854003880001964390690000316469518000042291992000005018240000567347496000306794152000779520772000139418260000350515466001149428262000564126350000216479250000623616276000868764068000113663630000737587856000248374162001929986318001268736908000264499874001839311746002827062802000073114372000945464960001914932748000317903130001653658508000596736544000309690010000494235930000368077572000359835550000980614798000298907918000553732762000569499526000509677210001035061530000381696772001132187552000047311772⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line103ok : line103.verify = true := by decide +kernel


def line104 : Line :=
  ⟨(1,0,4),2074194,[⟨(1,0,4),0,[16],⟨54,38411,[⟨[-7,-14,-16,-16],-16,1,[0,1]⟩,⟨[-16,-9,-2],1,1,[-28,8]⟩,⟨[-455,-138],4761,-1,[83,69]⟩],[392,-82,562,304,-296,-212,-74,-142,-490]⟩⟩],[
    ⟨32,32,18,707856264000466669186000256617988002381927056000591376130000466991746001051929480000503916160000707856264000330806016002336434946001004242574000591376130000466991746001736091906000810343054000707856264000466669186001324650112000788122116000591376130000466991746000572725506000368455046000707856264000466669186000513949188002483713926000591376130001439334794001051929480001304581760000707856264000466669186001704912394001639685644000591376130001931778950001736091906000088525324000707856264000466669186005462378112001051904516000591376130000466991746000572725506000444421642000707856264000466669186002651446788000490291722000591376130000466991746001051929480001676955524001154583810000466669186002336434946001679826438000591376130000466991746001736091906002261504518001154583810000466669186000841168512000445850116000591376130000466991746000572725506000944027392⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line104ok : line104.verify = true := by decide +kernel


def line110 : Line :=
  ⟨(1,1,0),3039714,[⟨(1,1,0),0,[],⟨54,56291,[⟨[17,10],10000,1,[-2723,2190,-700,1000]⟩],[106,-296,562,20,-412,-568,-2,-902,-4,220]⟩⟩],[
    ⟨32,32,6,4486987138001114978818004139163914003262515730000530795010001417472272001567644034001577318926000465022338004275385858003902978434000382773132004486987138001114978818004139163914001413530248000530795010003789721862001567644034000810342916000465022338004275385858003902978434001296691712⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line110ok : line110.verify = true := by decide +kernel


def line111 : Line :=
  ⟨(1,1,1),23762754,[⟨(1,1,1),0,[],⟨54,440051,[⟨[1,26],456976,1,[16925,16926,16900,17576]⟩],[214,404,32,28,130,236,-74,-38,176,-280,202,4,-400,350,118,-214,-28,-136,62,-14,80,220,20,-350,242,124,-20,-4,-794,328,248,-722,976,442,-988,-526,-242,184,22,568,-218,206,128]⟩⟩],[
    ⟨32,10106528,40,29736090404011577396764021516210984002537115422073884523176005611465392000325787952033977755562016030531502027958067466021672808744058134990734004654900124014868957842007440027906000901376670008068301604012533965086005500008736017809256332048145310338011145914024007817064738007815281316015171076776015434498964004857039238005211136550011632235168043626959756012610664706007081984564007766532770041506321060007964367144002596968370028181355138004636979480007324264752034579149470016449131014013410972586030373685544017278469646022583158530001287431972000298214184004620493362014801928466019784039964001716379936003654963732010818667138012060909224020849563936059148908164020320209414006507830040009725903278004133786120043701867054103913453210034292072706008076544512010785023534017067009564012999170336021766010116005045555986016416870806009970690352004897183376001235767938007848962832009597237544021605429022014893686562001492410018014023836078064546407084012371614376032512256396012818536736037506565790021986765586013934236544036722047746007304192670026753142554026251398662009516957192002328166954019183734662041678726818028726838942017737574926002890500770002471917210014185115944001695232550001154052738000699602194004702568736048441344524012320359204005673830666000061288738000710712990001514603168026058922524021729077536005079962270018141507330009629134364001874098946019903032846083111900930000994560406030148633346015071442452017751602818005870593564047690521370001871943062010040939162011184230804000645122330002420035218015230582530002267597196019596597638006798490264047858944786060916205186000679565832014442464522000503915138029361235586038184692224011527588498018849335938006167379462004548098306003613394576008220987666004600096386003738832406039802112532001629645586010363853072000777731598020823757324001303505414032258150666039092840838004349901320007223198214000000000260007198107906006751539712⟩,
    ⟨10106528,7038806,40,38751287970002049689996033806440744009765683900017172740738003818752316004849514046028762317470021497908004032678191746042992592572005398938176018696310554001589204772001952207152007048653368027243426066048688642832005544091952022947637022009352811162020320237062039941173678009896499774004219447814040949710364008243560706005905376528004521575186001483059460032918685356009005875870015211575938006935762212004087555592013115649836003128836776000145152406003033164584052351131452012979819138018250803634019524559278051701350932036413803138012371642024041926709530045152307884018242923014056291023640013647157552042256445980007247927854001736444592005433704744023404954270008662891170010053122870052789096730003490817972007955051014013795891606010740176384005798559252006748318376011544064434016746600744003890790950010132735656013008491794004781416752007457587724000921092738001514630816004580354478008411653632018568708784012006044446009130242336046652928670005000759968051197084586031524866352024404533132035301375618011255226018000043010352000559464196014099460614001505639964004462082306012525005350021354189586018838579604015893967130002116362916007713485604001812792612003385090352000540114590016249506084024175158144007724597536016412570112013580497562013706323502004250627592009760667572009029172124044266342806040828930330000777030942004252416804039558400434010832642352024656133644007106001454042565376272022000050970011496757178029115700004039725774482033394997530008286208520007562290848061783533224004171442946005983507852031997239976008421357186007884445336005609677370010982814338004875320594014758197638016943002168004299367204006344097554005562370344017094963732017517163184001224294804014995816736007057613324009201566214014092678786009944527152015420165632027951616786015756697880026262860570005362042252048653521576016173158784016313653506033057024694008094464924011454839324001622837530000540943900⟩,
    ⟨7038806,15932354,40,13002036004013364380566001919592736018058701376020825195176012979846786027901083952003931291452070430263938002359350032017633282338001429659422040320721562018242950662020648859906018203853364011634027014000982374700006011482686012874805170012950784786009775718680009070389538002369741470002855735814007955078662016794267906015746304570054604749762003048192406006832181506031195496252026654571176008982579634014594051606009129184566000422199938003882191626011289243936012798464684002178001414009115187466005562011938031134577180025927019168002009565762020271823278004714035870007326059184005394638364049385371936004238797376046752563986023681997206007727464752008887967252024961127204045785243202000802818306008133888550010410819362033475635604004877849378022993869484039362718338007024640396001655451936004628736700002214554386010726914944002179074336001482720652000658027162002847849386025045352738068724286018001660841762004419821218018131100078009850982926009298334214012158003634004280038178026991109804066741965586009955635604026268930438015384678924009721600804004813670666015349222146043415142920053713771168012465527324004404021530019193037312045403561768015324828566000889194172001033984554001227177730011982029206008655003936015113370168011222580004017517190832000734005538029670871580003344235168036660378004004373199136002433183420040991287984036636366482024794114336025390491570012948634386020282574500003336347952018783763722002795879204042467894202025298024730001625702970009447787054004078594994013470824706017611061016014831668004026474650034001870514984005355213332004410112786002744623792037550287136001460122250007090590338007233945866024585883938005357722244000329062050014211635460002718466306018251162112079702071976006679862166024579455778000426854976037111966254031044609700029196341638018637517362049120871204006669110164021992859906035773339422008584215840002192335756003781122478021488608690⟩,
    ⟨15932354,3105914,40,42975031976033087132432001190607138009999718950012527518362012275919626005103999770007625320378035267998214025927046816003366811944023794903618036260777754029352260124021406159152003839539870025099473414001232537886006892751278060847003436000919300738006601011606000554448384005862108700013524587176000697806364005674549530004738407110027300049538008837430156000911055130003599770284003403729538032184683812017199976752016229070660002710229284000658054810018727119278000311808512008862889902004745935802027287862972004547738176004944132738014259302806046646860576004890373776001481626404039317913924015448477206006761585180015535939362009223782804004679272738018628198924004559211176034602804882011805339930018082714300023563725724007159753346032946280730011218638740004970110210026661793730019327439138000668058154032622659462005456645394011368091952001363712708004373559814072420815782010703259944008057554484016866678554000920013204050271336736012604211724011717175984024856116802000856219952012234344370021282155162004849512100002729218336002129260096001488451368002161511964030420994330022306458154027488564124007515648448015528040730025266488852015397940004000786330034005580648752020899743244001153705862007090617986013945346336010694656564061726172930016324403596045193168422000077773444009047450562037274318500003048590012020689004090018157620004003227033886013550389536001446503094000885252654001476971794017089947944031772160568006307482404026552424082003577551106010568501120023050138562017927170956037703323930014049640384003235281576032047414076026439528738007593779720002240016154012976230680042934530438037724472874004380011138005553825692030007759144002105600576014231166256013617424924018069813536043126630962040305310214008531355164010149890478006115022622006762654338005310774060006041192752030606648964016353079970000959438402028613224706003008053134021646644124005360605724001724623106014494771870⟩,
    ⟨3105914,15472904,40,9556382280009592219164102624259622000338688700024536064786008727040260022462363952035513857958023565163080005687452586028828981544017138689836004428749762001087027606002352539906000698163908000812139176027608269124005867010336000411085332079249054338004559238824007450421638009400115884003328465414023789875466009652454344001333606920002850001568019001309762006023989506003092275712003256427170038650569222028297475772003730963848000251959880043497933206011824335152029848627768032109773604000201423782063396661544002178714310009786475184001096704326006403176752022137293324015226281754048286157100024403816736011655532032055030170386003878605116010413672736031152488340011036585902000776296002007896271278032186470954003090857762007920284600007100982942001089536526008487991880027759514034045298896442022665938604033221888786021707574196019068315936006916403850006723276294028689920266002996226338005141617180010648068654024776193700005340162330012396339712009057500968061266329886014283317536039649439428009216630568001182362048055018367746021480704568017406055204045779151764012541493638020288671244026365700768020602640962015747739930021353114164009111249570001317837196051367324104007359386120010220139138020536336962026352437552006856193862026190080804030189110070013528168878043464602294019212406530009849910084117993190178020953856568004574980768023463016082006681654848015678566932001011763986004493977872026426626336025866445450007347921414014278656436011367039770002617395720001228237586035991961860007981928706000727194112006697067138022216143766049654889992001592013376016434078376000305001358006626818336011907845670033471697538040320749210029723189544008016334622011670938562003284738860000588495278019059354284001523921570001399910796002690534178028993853980000110033538038020147516000989186344001083443870000573440804047424207808007414223130016861650488028081003014042961410994013540712878030097717052⟩,
    ⟨15472904,2536196,40,32061035080031663211812003207323944006051942970012497771138017104998806072940495238007798784562002321361538003623426886002687285678003506586132011230110280002639632924022314344736009695437484010828343814076320922046004089704752001399912260010670289562007635354060042502658478009334171540009126302370006659072384042130639130002563995572008457882386002086246848012729295238042099103252016928666404038005453234008823116584012802408222008970039970021738038196002155419952003949569962017736862338008395161996037000143278015665664586003540276124024827087646009157839130019929549470002732091666014141390402021078581552002469736332007980867362004645227794000498536738003989709508015940561414024312066886015772111106012273766950022673116960009111277218019090895130042225973184033628318370014457858876004849871138005415424520015454929562000566994194039029762336004495770270000855863962009834196754031628803772028080641982005034449480010486067510017923227936013635328568035502391984014752103964052382671152040690605462034601732762008535296272018010319136035455437374017067008804003214492440022736539930013229261320002943539986003699063362006353717638005491164738012836455204005668814402036784386336003079020082001665131176002847851794001134002978002472961816019801246362017051955634002278709544005664154132003330970562001523949218013914882330007914190742003949572614025696924476007470850352030188037790023928576786004171417880023355496744009152579100029808132776013295926208000403202306022350546488010874932124000024029724040996661530008108443594010887479880012527546010002841397544013577269022000706052738002943197724002951784752012058010124006743346734004941977866007392002344027841239580021119452930022921130524020763907646027624755870006081694384044045926686017085288736002043238976013107051080013524614824021266741552006733379218034016465576004006195598016925443626009521971750004186116762003783631756010909339906010619034164⟩,
    ⟨2536196,7790900,40,34605675138028304282034060569602336040733952532061278519880017736889986025654991136045117906584018192388680002110976266009216975138041098805060032734468654004700416460008573288706000816435712005883499170026091879964037336680736005802854976019425280786008866816448001751861538002498048568034117888804031713737376018257973506010254899750024152222384007899511362026072527278022495712580024420305576014491187596035705983746006838272700018548279880003106253116012683061536001279847070057881246362000704617386001099931938023630398018027397175984006034756162008538882352003680768708013023902214009538100764019508431310022974520884008506624786014339228460003739189536024877619850023287757604070668238402018117122478009122714120007841079854011896730058030551093530010555955712006416798362000965531164045932546336018019995572000245867080001356544406013213493536018924247716009745270554020711219634046907394338009898660380019927044654022965558060023794895130024584090164004774964004027755213196017575579936010148097970008813415186041290548900008182274338000880949062014844570404013834601270035956482330007495578170002643200962005457359794009027739906009269659416006349788962017167718834009062146344012036152894021353129730001932851472003168975136019742464524019376542214022288537866003732379938024878341632002472964680019927042846003548199432020262163852001505457582013107078728007706319310011239782976000938654338008508776100018829979936009302632394037768551204000440473998003140303106003162163910003422362562000519324460005487824580006856192684005642341934015334144396034381337378007995187786047903748776019784041344002026397246018170885690019644636930014358253186000976643772002352179776003480427138000812166824025083701678000224001852003739550376042973238032009734863152008571141804018231454362003328493062013796610344014424168378026186500614002850029216003254991106010398259900008498023362015369267460019119925678052203833014⟩,
    ⟨7790900,2352416,40,591364680000681679640011070619938000406784520009966033562003629158860064815590146017380608670011866316334006037967670038936220110020578253376037942737480003913011648002012059952013002035768000530798866009256755524077114421678017007872710032791824302003214134196007870824752009818029496012060881576044359887640001146882330020206593934011019367186016287846858015182184730004019098270103913425562021011918402015826587952038031621682014339230370029560478994008742095152005997824526005750891080012930355634016183912744007218540084008445342286021135926060009359259930004220161942032428749604009497960002001937512752021657038770006740075054002909133258001790570036023770880670032816195330014755686864019623835930019525990954014049639324000120781206016113666330049343800852041678699170020095130034018961512738002430688566002471889562074386278672007926018336012602421178006099610404002472992328002111359778003668951618003843497730020131689424011832219952038726197062000536529414014039961886017475586336004692531894010055991938026615862084033273881478023246900996003527015204008572960302008487272706001541479110013214925586035671194004004184322330016830107584000071684680033747663820000367362352002407373464035513856786031048550660021862045322003971072512060916177538003480454786001912783144005215437376024766516124016907880100017208219930002793016870002240359204014975745564038816895784010731213510007491639854026186528262023341519138000041933324000866615970004787507466046068379906022176359100035639296924006701738524014014875906040858677140005527607970017535081366004106549704023215720332010240209480003703722562016472424752000581325368003116651138011230137928014698344738022627948204011394615968010828371462015514780078002452895306016886020614000968038700009418037678003452110770001554023186023791309080027121563952005182822992011571665414009741672002002998376706009583258170003182234562014391910848008677224706055664179908⟩,
    ⟨2352416,32,16,61783505576002696244946024292354344024869736276008421329538028508228124035370498336029295974962006795981604012039734086001099573544019011328710007464771330021588582726016283189552009619098124010630148784015479656002034666959278005214720586002507367250004345600316000742965710014330982992020725556004000502867534004942696730007065861828002794087250028595663794009591504464000920014652016211153538002959668946004482869552047199489822023861914450018192416328013970076078012890214964019905899080032734496302026999349544004471409218009551719362029580544260002396264878056050535070003077585414010179635486000820739736003172200332004364599886044597862848007986587944000758733362011145886376035700584082008146075930034193874444011614315014016097538956017211445530043689678784⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line111ok : line111.verify = true := by decide +kernel


def line112 : Line :=
  ⟨(1,1,2),327690,[⟨(2,2,4),0,[16],⟨990,331,[⟨[-15,-16,-6,-16],128,1,[-5,-8]⟩,⟨[53,-72,-30],75,352,[-81,40]⟩,⟨[9,-26],338,25,[1071,390]⟩],[-32,34]⟩⟩,⟨(3,3,1),4,[-15,16,-10,10],⟨990,331,[⟨[15,-1,9,-1],1,1,[-10,-1]⟩,⟨[151,6,90],1350,11,[136,-15]⟩,⟨[-26,9],9,25,[266,90]⟩],[34]⟩⟩],[
    ⟨32,32,2,49140226000016133633000049106434000016167425000049104386000016128513000049101314000000000384⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line112ok : line112.verify = true := by decide +kernel


def line113 : Line :=
  ⟨(1,1,3),6979698,[⟨(4,4,2),4,[1,-16,16,-10,10],⟨198,35251,[⟨[-1,15,-1,9],81,1,[10,9]⟩,⟨[91,-60,-44],484,81,[146,-99]⟩,⟨[-170,309],95481,121,[-26020,-13596]⟩],[98,-560,-626,-956,296,-296]⟩⟩],[
    ⟨32,3112394,2,2434970116001545804544001287389824006867310848002077664642002491600386006253723264001025383168⟩,
    ⟨3112394,2279012,40,5445530116002166888704004131635590004230912768001298483718003839541512002641771776000814651656001961525122000689922312001340774790005364890506007851479562006393859590002303796746001700971018002160437126003083317504002795161986007013175818003113779718001069109504006659789188002406656776003520923526005288575752002406302976000853351168002664346118002166911744002101300746002641771136010693941126005605737988003291547146001452954376001886618114002101301642007350785672001099217536001847910916004171061512003853158790001695236744003020237314007350786312002192691588001700967306003113784838001913141512001631078790007013172106003520941446000204648704000425780864004346317568003765710722000814645512005064909190000863027976001700977162000425781504001808128388002641767168002944257926000480616704001961523586004935527176006393856518005002549512007851470346001099213568000118632326004224104704002160435590001695232776002641777280001067675904001631081350003839543944004935537288004230914304003520921990002406298368001099223680000814668552005064911750002482279168005605734916005364892042010693939590006797773568001159782914002354333190002406657672002303799818004607233922005002572552005915750790005059175306005444456324002406658312004770662788005288551176006797783680000853352704001452955272002166887168000611789318002170115590003520924550003839539976001959374726001452955912003765709186000689920776000676301314002051126786001700967946007350788744003940968326002354369030002944256390003083315968003839550088001700968842004346318464001069107968004131637126005445533188000118630790000814647944004152064514004346319104002641768064000425783936002357555716000863029512004935528072000480619136001069118080002641768704001099214464005002551944002795163522004935528712001119283590004171059976002354330118001099215104007265843588007350784776003839657608001695234312004607232386004230916736000282778118005445569028005444454788000204647168⟩,
    ⟨2279012,3112394,6,4152069634002406299904006797774464000814643976002170112518002482280704004935543432000425779968003853160326006797775104001959373190000480615168002051123714003020240386001049396746005002547976001631080326005059176842003940966790004224103168000425790080005288552712003839540872001067674368⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line113ok : line113.verify = true := by decide +kernel


def line114 : Line :=
  ⟨(1,1,4),2551554,[⟨(1,1,4),3,[10,0,-16,16],⟨54,47251,[⟨[-10,-10,6,-9],27,1,[-5,-3]⟩,⟨[-23,-53,27],81,1,[-35,-27]⟩,⟨[-1615,-3286],10797796,2187,[217763,-88722]⟩],[-160,-134,34,8,50,-40,-20]⟩⟩],[
    ⟨32,1709708,2,4599347974005776691588007292725634002021740160012684497410003215955458001199208834003883981440⟩,
    ⟨1709708,1709708,6,5844075010000323993996000014361474005147704960009964603654007830683270002725657474002271539840000014340610001997366024005844072834002210253448002725636610004768870664004831988360012933586570000025805574000025821830000014338434001046170250007830690054001292390666002725634434004831950600⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line114ok : line114.verify = true := by decide +kernel


def line120 : Line :=
  ⟨(1,2,0),44612838,[⟨(2,4,0),4,[17,-2,2,-8,8],⟨738,60451,[⟨[-17,-15,-17,-9],81,1,[8,-9]⟩,⟨[217,48,82],3362,81,[-481,-369]⟩,⟨[583,651],423801,1681,[-16558,53382]⟩],[-32,1024,296,-4714,-944,788,-278,-4880]⟩⟩],[
    ⟨32,32,30,853031426000182784772000721464834001209273864002301288844004598989572000778803726006799565184000721498626001406370188003673247234000299982344000335106444004926925572001421414914000830771584005669532044000709991172000852997634000985247116010132329998009083290372004987853326000737230344002301288844001406370188000721464834001078068744001005673986005495363332015566387714004094008716000335106444000425779972003673247234006086351626005669532044002415258372000415386114000650134024003673281026000182784772000852997634001209273864002301288844004598989572005272064526001443277184000853031426001406370188000721464834000299982344000335106444004926925572000044083714015566387584005669532044000709991172003673247234006086351626000673437318009083290372006799565314003957453184002301288844001406370188000852997634001078068744002261865998005495363332001599181326004094008716000335106444000425779972000721464834001999931140005669532044002415258372001399552514000650134024000721498626000182784772003673247234006086351626002301288844004598989572001387366926000503193984003673281026001406370188000852997634000299982344000335106444004926925572000940083714000175257984000853031426000709991172000721464834001999931140001552592386009083290372000646197002000737230344000721498626002393411332003673247234001999931140000979510918005495363332000413952646000896717184003673281026000425779972000852997634001999931140000480976386002415258372000000000514000000000384⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line120ok : line120.verify = true := by decide +kernel


def line121 : Line :=
  ⟨(1,2,1),3389634,[⟨(1,2,1),0,[],⟨54,62771,[⟨[1,18,8],128,1,[59,-20,16]⟩,⟨[69,-914],208849,8,[-4251,-1828]⟩],[52,188,-442,-568,-74,38,-286,-58,-260,-344,-140,20,-308,230,-232,-862,-508,-16,652,-106,-304,448,28,-86,172,-268]⟩⟩],[
    ⟨32,388958,40,4797003014000141927984005982773506000066664320005657344772010944822152005556635906001529651720001129495810003352473896005222965510000107880220002857524112003190835630000556239106000864103078000869297410002910926384000589928706000130459528007528011014001033628444002680834310000208947736000724503814006571624068004796827910000798517120006803507972003067548562000075624706000045993604003692772614000894210964001129320706001389517332001028967172001761178030002060444076002043258134005982948610005278516868000869122306000321486728005556811010000468790028007527835910000534374954005223140614000084582690000724328710000930049830000556414210000696015762000795293208001320346130000590103810015416576296003692597510000167731732000353024772002112409888001132905992006353715712004797003014001097421086005982773506000208952856005657344772002867558670005556635906000130101140001129495810000967323152005222965510008774727076002857524112002068326682000556239106001389522452000869297410000644403496000589928706004023767568007528011014005278532228002680834310000129024678000724503814006571624068004796827910001086312338006803507972002059366820000075624706000737946136003692772614002106675490001129320706003061454720001028967172000951552282000966250140000898509330005982948610005278516868000869122306006353720832005556811010000769485088007527835910005001830912005223140614000730061086000724328710000045886084000556414210000821455628005269200384006126490268000590103810003144660740003692597510002560062084000353024772001930342682000444061208004733747730004797003014000485632278005982773506002032486932005657344772006571639428005556635906001526543888001129495810000967323152005222965510003870005138002857524112007275878670000556239106002747853452000869297410001928192266000589928706000807477120007528011014001349378952002680834310000750848520000724503814006571624068004796827910005001836032006803507972000675228544000075624706003358925312⟩,
    ⟨388958,32,8,3692772614003406651312001129320706000892776338001028967172001736089870002060444076000633651736005982948610001458329866000869122306004733752850001937152944000141943344007527835910003971430920005223140614002926336296000724328710000320411404000556414210001931420454002385191444001874790912000590103810001244365086003692597510000555880328000353024772001204226844001123229362001523578142⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line121ok : line121.verify = true := by decide +kernel


def line122 : Line :=
  ⟨(1,2,2),15934914,[⟨(1,2,2),0,[],⟨54,295091,[⟨[1,2,24],3456,1,[127,132,144]⟩,⟨[3329,3070],2356225,216,[-18439,18420]⟩],[700,80,32,712,-194,-338,-88,-100,34,26,-122,134,50,4,-268,14,-38,106,-412,-482,58,266,52,320,-170,82]⟩⟩],[
    ⟨32,1684604,1,1263360902000000000260005392130306011092122112⟩,
    ⟨1684604,12123974,40,22387113750000801024280010334107926024112087600006693136150003286530964015739855126010086810122000283144462012979456404006932533682011372032528000498535182009008745220006234371594011777741320008766283026005737985584021956303126016456654622049476419346003795097884003441359126005768448538016744456462009249588784004242741522003840261642018683034382009114475790007774058024013988710922008766121746048612301204000796367122008908749328006693297430016311501068010324789526007840736542008766283026008964662044000631861526000349082112049476419346011764838684012703513366002203443886022387113750032895385880012918911766008259328544002867917582009114475790004204392722016100763554006745096462002477977886000697448722045404979728006693297430030096998668011743336722010180352520008766283026000374228750006026139926016456654622009762816782011062016428021319426326002389094952018898440462022437632298011097164562001755802144006693136150009114475790007774058024026481818122008766121746001517468452008601602326003385806616006693297430001582336292000641179926000007532032008766283026007633561860002540701200000222925312007482317582025737065382066062082322000339046952017606050062001972634022016149864726005889946144006693136150008078338846063046504722016100763554008766121746020903324452000210383126003385806616006693297430007979417892012703490326000564485632008766283026000374228750012918888726016456654622027423335182019116339618002933901824008141414938022387113750000850483480001442562322011274906144006693136150011256271764006358376722001248312848008766121746029811353886002139650326003385806616002652519182010979586820006234371594013577631232000931490062000209664260011097141522012719258112049476419346006002125084018028239122002106675738022387113750011835801880007749327126017194962442008774707982009114475790003225960726023010714122008766121746007165491604010920091922006323968528014499431182000449075468006234371594028344781320⟩,
    ⟨12123974,1684604,2,19113838862002464000260002540701200000656947712003820544782013953946028011743359762043671398952⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line122ok : line122.verify = true := by decide +kernel


def line123 : Line :=
  ⟨(1,2,3),983070,[⟨(1,2,3),0,[],⟨2970,331,[⟨[1,2,8,16],32,1,[1,2]⟩,⟨[31,28,20],25,11,[-18,20]⟩,⟨[53,-6],9,50,[-307,-30]⟩],[1024,-32,-8282,34,958,8548,-956]⟩⟩,⟨(4,3,2),3,[-16,8,6,2],⟨2970,331,[⟨[16,8,2,1],1,1,[-1,1]⟩,⟨[17,-7,-5],25,11,[-3,-5]⟩,⟨[41,24],576,25,[37,-120]⟩],[-32,1024,-2342,958,34,-362,7954]⟩⟩],[
    ⟨32,32,6,49106445000000039427000000039424000016850444000049101325000000003587000000003584000016845324000016133641000003584394000050893195000049106438000016128521000024729992000001433991000049101318000000005635000033689988000001433989000000005632000000000515000000000386000000000385000000000512⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line123ok : line123.verify = true := by decide +kernel


def line124 : Line :=
  ⟨(1,2,4),17470530,[⟨(3,1,2),3,[-8,14,2],⟨6930,2521,[⟨[8,-6,-8,-7],49,1,[1,-7]⟩,⟨[41,111,15],75,49,[219,-35]⟩,⟨[-171,-476],226576,275,[-50271,-7140]⟩],[-17522,1024,32,6304,-628,-13232,-6898,-6172,27092]⟩⟩],[
    ⟨32,32,6,296038672000260917006000208955776000165942790000068096268000468806920000190129536000343349632000012185994000178144516000190129536000013622790000341555460000211117320000190129536000049857030000213606664000389581318000124731776000049821190000000000260000000000514000190129536000000002432⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line124ok : line124.verify = true := by decide +kernel


def line130 : Line :=
  ⟨(1,3,0),16001046,[⟨(1,3,0),4,[15,2,-8,8],⟨306,52291,[⟨[-15,-17,-9,-17],289,1,[-8,-17]⟩,⟨[169,-102,-72],864,289,[-181,204]⟩,⟨[61,-234],1521,4,[785,468]⟩],[106,-478,32,26,4,-100,1636,-172,-302,314,-310,2,-274,-280,-128,200,8,302,-644,-94,-412,-638,-400,100,-1052]⟩⟩],[
    ⟨32,8439206,40,5008282386009987591962005035545376004796467728001750784794000042649880005207935770000544768524007804877600001707778854006644761362001964749460013792323360008202701080005207554306002957875724000001434386009089741078006421813514003369696516009290087174001031833880005620454150006185267870008768973586003279360278003118463776001255117460001483059994000448363786003349990150004600422912000702106400001022515478007475890962000353741460004766720774001454029080000503554318001208166924005950516000010183577878002703413514009367143074004867072794014956032280010570651906000673434270003655688458001445074178008870760714001214618128007452944160000580608260000740815106004757403430000416103200005987789078001851855114014377216660004762786050002435686660005267765506001073766924011709287186007037906190009377933836004788224674007170875662007400243480000767373840010872064524000959086858008387998990005162037514005630106120008602675974001712077060003501234970000451227430012189909258006579870978004615500576001135411720004690389262007573709220006910671106002937446912007623900934002560773378003219151114002831002260007842509574004620851620007771212550004489677324002951432458006225766678006851916576006455501474002536397594000602470680007288783118000710707724003177035022006521810178004899711762001765139736000499251974006249421060007561167118000678810112000302848800000543339778006018650782003610522128004517632794004902556572011010804240000859085470003518948622000139417878000992076562001745768348010219059994007550413080003856027918000907110912000426673410002102374678003655682314001012480520007316386050000086791954004936999572004239872512001422848786002363289878000862349836001627853460000172749574003295488260004762779906011178138124005778483986007484526342003745677824000083507728007015330050000397829386007170869518003682560524009487573258001655508742000959080714005450906120006512845574000000000260001467291906006312141312⟩,
    ⟨8439206,12170570,40,5035520800002760038678007804902176004797901320005207911194009476813080013140403114001105664524006644736786001540045078002951426314005087846920004086485250008632781080003715176880003149261324002678682386007216025878008768998162002622771860005620429574011224013220001483084570003615181324003118439200006509982978000702130976003833447060003349965574015261747480002003099906011359130280007475866386004059955478005950540576004730880674003234568624003176141080004867097370011073843712008577587986002392322860005229058478003162163874003909794062001004953860007316379906001782682112010476757422002136069378000416127776005662720528001753651974003489024260001391311118012637542924008392295200007303475478011709311762007276954120007016763650003875021060007015323906011188531712004045627658003003036454009487567114009472890116008110951338007443968420000218267918001723187724006580043010000207158054005251279114007082003736003501210394007335378350001185947918007732838924004615476000001731794178003060021678000820378128010042010374003882550172004226613518007918848512001362996000004002614060004283277982002846771720007771187974000394245386004086479106003095859724006851892000009280051478000736551592003159654928006644378374008141056280000499276550014464307712004899687186009023439654000302873376000841523874007906678546007068367772002059368706001013197324000908544800006246195478000358402314002146816674006983783338002282649860010219084570000494592512000992051986004698626854000716085514004239514274000442624774000137625860003909787918011271681836001265869600000364134678001422873362002923111074000740821250004661709060000172774150001350451724001851861258003358267162005778508562004229478920004568883994002651443460007016757506003525939712000334387986005170637078004045621514001032192520002177997594009721600280000093186306015867085324005162043658004798259478005878502176003647795728012349389738004720486820002403469840010177127080⟩,
    ⟨12170570,32,2,5878477600012177359654012189903114008329933460000078132138004476416280004690383118001549005470⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line130ok : line130.verify = true := by decide +kernel


def line131 : Line :=
  ⟨(1,3,1),3778434,[⟨(2,1,2),0,[],⟨594,6361,[⟨[1,8,18],2916,1,[113,90,162]⟩,⟨[2803,1922],1847042,8019,[-17539,17298]⟩],[1882,-164,-1090,890,-296,34,232,1354,1750,494,-1550,-1484,230,-758,-824,628]⟩⟩],[
    ⟨32,3117146,40,428648840000086733696000075265946000408217996000603549196001165879816000013978122000212532736000505704840000918229252000599608834001456897668000017205510000200346372000170240538000131891600000491011600000394599186000341198730000046593668000277762454000608567816000367012352000499969536001207810310000759095830000527207064000139419268000741532054001146880772000347290122000925748736000109672854000872346496000099994128000393886994000951554440000324356742000844401152000338331282000027599110000704973696000867688330000074905986000171317510000521476630000772712336001902446464000012188054001062302230001902387864000866611596001057282440000084945430000459474448000878081536001254043910000306432896000102145940000244075794000808552854000778807816000801382914000812494336001584131600000126157586000255539726000441195904000880591254000734366230000943667724000472014482000017205654001142229252000226985618000910337668000198556040000220782976000368437134001450804882000115430280001003883030001456906884000347664896000015772054000069175816000146238098000180635282000530076054000136913430000374892044000274534786001068392710000346215172000499978752000041217536000884892040000139059986000139428484000274176404000795650440000086020742001088819722000354100736001539688854000327223942000489574928000872351104000051993350000415390230000041938446000324384390000565199254000115409542000546561930001970841986000441932680000045521416000824678932000391748228000141570310000212173586001613536654000651588096001890562310001161224576000878090752000095709828000505727880000797444742000544051728000306437504000867688840000896359172001245445646000067380736000969475600000131182852000034048526000700330496000592796040001270174342000603546124000768406024000707842440001159070216000910346884000546576896000601755910001080935172000476314122000220833664000213967240000865228422000347766272000597126790000226511110001030400772000820736514000367003136⟩,
    ⟨3117146,996368,40,12188054001062302230000662683532000741532560001057282440000084945430001443994138000878081536001254043910000306432896000705691530000607488410000808552854000778807816000355533332000812494336000138704398000126157586000878080540000441195904000880591254000734366230000471665152000411801880000017205654001142229252000278835728000910337668000198556040000220782976000636877338001450804882000115430280001003883030000387794444000347664896000015772054000069175816000205722124000180635282000530076054000136913430000051969946000501043604001068392710000346215172000308229648000447283480000884892040000139059986000617170458000074189194000795650440000086020742000500326914000354100736001539688854000327223942001584128526000929331610000051993350000415390230000050540060000324384390000565199254000115409542000558387864000826112404000441932680000045521416000144077322000101788554000141570310000212173586000866613132001171251594001890562310000875575830000878090752000672361370000505727880000131891986001204582926000306437504000867688840000896359172000074547724000067380736000255542798000131182852000266650140000774861196000592796040001323575830000472023698000681318680000707842440001159070216000116480528000546576896000601755910001080935172001080218114000212175770000213967240000494596616000865178126001065881986000226511110001030400772000856576532000367003136001030043910000808551186000274536322000988826004000171340550001351893376000269517322000291379480000115407240000393882386000589568528001280207760001088822794001095991816000446208514000022938000001255835910000104657416000163072526001242573186000808575894001902395776000772710924000826112398000093903110000142289430000626842264000662681996000148738310001056209430000082796048000953719428001073052054000244071186000268443540000705689994000051970310000289233430000089958938000971623936000544054800000441191296000138701326000016486810000441909640000108954372001318554124000471655936⟩,
    ⟨996368,1136354,40,884892040000139059986000598533644000817152386000795650440000086020742000601037332000354100736001539688854000327223942000527923740000853350796000051993350000415390230000505708048000324384390000565199254000115409542000949761940000872345994000441932680000045521416000946176514000894210946000141570310000212173586000704974750000083865986001890562310000875575830000878090752001064092556000505727880000131891986000323635740000306437504000867688840000896359172000324352542000988467480000878083612000131182852000803891728000085658014000592796040001323575830000076698138000690280082000707842440001159070216000419328526000546576896000601755910001080935172001266944532001068034956000213967240000494596616000306432540001098496404000226511110001030400772000882739722000367003136001030043910000808551186000501045140000868761994000171340550001351893376000062720514000600320400000115407240000393882386000040858126000614300558000500329986001095991816000059494932000601395598001255835910000104657416000106445340000711782804000808575894001902395776000736154142000344064412000093903110000142289430000177408528000115437190000148738310001056209430000044447246000953719428001073052054000244071186001171253130000283136386000051970310000289233430000856576524000971623936001204585998000441191296000533299740001695590796000441909640000108954372000588856848000471655936000428648840000086733696000294963728000226884242001068415750001165879816000009677314000209306000000505704840000918229252000721823252001456897668000017205510000200346372000730778124001388441998000865181198000394599186001065883522000400691596000277762454000608567816000367012352000499969536001207810310000759095830000536525328000139419268000741532054001146880772000697088514000393165200000109672854000872346496001230387726000344064410000951554440000324356742000022939536000338331282000027599110000704973696000210023064000949760404000171317510000521476630000826113934001902446464⟩,
    ⟨1136354,32,36,1030043910000808551186000494235530000201779586000171340550001351893376000294605332000554445198000115407240000393882386000867328540000438326172000601040404001095991816000778803722000105011612001255835910000104657416000861594128000867686794000808575894001902395776001554022938000772710800000093903110000142289430000393165326000609280410000148738310001056209430001344722460000953719428001073052054000244071186001025383064000102144404000051970310000289233430000635085342000508928280000323638812000441191296001584128528000033331614000441909640000108954372001651507738000471655936000428648840000086733696000096410126000171315610000076701210001165879816000196045332000368435598000505704840000918229252000607130264001456897668000017205510000200346372000859443742000201062812000306435612000394599186001098497940000386355614000277762454000608567816000367012352000499969536001207810310000759095830000918938126000139419268000741532054001146880772000264141332000298189198000109672854000872346496000697805340000483123596000951554440000324356742000601397134001240422680000027599110000704973696000711784340000546560394000171317510000521476630000344065948001902446464000012188054001062302230000160206750000182067610001057282440000084945430000236902924000878081536001254043910000306432896000913203864000069171596000808552854000778807816000692787722000812494336000533302812000126157586000969472528000441195904000880591254000734366230000064870938000472014482000017205654001142229252001057997326000910337668000198556040000220782976000536166924001450804882000115430280001003883030000223288862000347664896000015772054000069175816000556237342000180635282000530076054000136913430000400693132000494233994001068392710000346215172000287442446000041217536⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line131ok : line131.verify = true := by decide +kernel


def line132 : Line :=
  ⟨(1,3,2),116496990,[⟨(3,4,1),3,[16,-2,-6,8],⟨3690,31571,[⟨[-16,-14,-8,-15],225,1,[-7,-15]⟩,⟨[113,-113,-41],1681,225,[-1367,615]⟩,⟨[567,-1100],1210000,1681,[147547,45100]⟩],[-8578,32768,1024,15958,-34646,-4888,30956]⟩⟩],[
    ⟨32,32,4,1700971910000555879052000448366858004076444038000686341376000604621316003454976770000307509514001899883776000240845320002637466370002089832838001860155138000000000516000000000770001079861504⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line132ok : line132.verify = true := by decide +kernel


def line133 : Line :=
  ⟨(1,3,3),15649794,[⟨(2,1,1),0,[],⟨54,289811,[⟨[1,24,2],4,1,[265,-22,2]⟩,⟨[-261,-6334],20059778,1,[-75747,-6334]⟩],[-32,-164,422,134,-520,400,-128,190,-154,-136,-146,-76,82,50,178,-232]⟩⟩],[
    ⟨32,2254844,1,6339023110006255514372013813453314000000000384⟩,
    ⟨2254844,2254844,18,851560710008507341572001769068186023327539584011804623110013836391184004496129932001813894790001304936856039078507154001303143070002919200390001769066138006197457554020038145922001191322004003671811612001813867142019685842442001322170002006885583110002919172742002021018122025917370002003720911122007239322372014403379714001946112384004323740046001322142354001200640666009749945990016347701510025917342354003108403732039078534802000851560710017590272784004291128844006197485202011804623110023620711172003854239382000121500424001304936856039078507154012302797462002733875464004291126796006197457554015081472514001779458946003854237334001813867142000121499400025034598786006885583110002919172742015941990932025917370002003720911122010703616784001779457922007239380740004323740046001813913222001261926924009749945990016347701510002919218822003260006922012469094664⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line133ok : line133.verify = true := by decide +kernel


def line134 : Line :=
  ⟨(1,3,4),983070,[⟨(2,1,3),4,[-7,6,-14,16],⟨594,331,[⟨[7,1,15,-1],1,1,[-16,-1]⟩,⟨[113,24,242],29282,1,[1827,-121]⟩,⟨[-1477,-893],797449,1771561,[336002,-216106]⟩],[-32,-164,-230,3136]⟩⟩,⟨(1,3,4),0,[16],⟨2970,331,[⟨[-15,-14,-16,-8],8,1,[1,-1]⟩,⟨[23,7,10],25,1,[-26,-20]⟩,⟨[223,292],42632,3025,[-93,1460]⟩],[-32,-2342,958,-362,4918,4588]⟩⟩],[
    ⟨32,32,6,3584000036557195000003942918000049459586000049462786000003584393000000001920000003942790000003945990000050893191000002867716000002870148000002906628000001433989000000005632000002867588000002870788000001433987000000000512000000002944000000039424000000000385000049459714000000000384⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line134ok : line134.verify = true := by decide +kernel


def line140 : Line :=
  ⟨(1,4,0),196614,[⟨(1,4,0),0,[8],⟨594,331,[⟨[9,-6,-8,-8],-8,1,[0,1]⟩,⟨[-8,-17,-2],1,11,[-30,4]⟩,⟨[-21,-44],968,-1,[353,44]⟩],[1024,-1154,-362]⟩⟩,⟨(4,1,0),3,[8,0,-2,2],⟨594,331,[⟨[-8,-8,-6,9],27,1,[5,3]⟩,⟨[67,91,81],729,11,[-145,81]⟩,⟨[353,176],30976,19683,[-12577,14256]⟩],[-32,-164,-230]⟩⟩],[
    ⟨32,32,6,19841000000000384000049459587000036558722000000001921000044086148000000003584000044083716000002867717000044083588000002870149000000001920000000005633000036559746000002867589000036557314000000000513000036557186000000002945000000005632000049459715000000002944000000000385000000000512⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line140ok : line140.verify = true := by decide +kernel


def line141 : Line :=
  ⟨(1,4,1),4050594,[⟨(1,4,1),0,[8],⟨54,75011,[⟨[-7,10,-8,-8],-8,1,[0,1]⟩,⟨[-8,-1,-18],81,1,[34,36]⟩,⟨[-295,1132],640712,-81,[-3221,-10188]⟩],[-110,134,-86,-34,80,68,-14,-38,-124,-8,-104,-52,-112,274,-64,136,22,-80,-68,-238,-4]⟩⟩],[
    ⟨32,992732,40,3252126344002242509072000999579906007769037450010221225730004094361996008961077512006697063046002971853714001341849862001646491906001618893316006186347144004902195588003170087428001166952202014475780744004329113984005681000712009547776538009189750530002311680280006341173506006352999056002016732936008123136398005726159106000248013450001051191938003770009866000826831106014331360528002586577538004710815122012947202306002345389452001788073736018215380882004481794312010102226458009185091336003480422678005511835906002623846938000351248130006113229204006107138312002955372044011496054536012827511314014420943106004249549324005821137544008387993866007051163906008007733016010271031938013302379922006407835912007753989782010299345538008451433238007806694146011553388058010701466514010359557522007578370312010121216664012132919938002401638680004983554312001615309456002306320130006913894672007095605512017357672320014223825538020597967622014381877512003291192836005348049544001246873862000525775106016374938116001302071938009907969554000578841346020551015062017825383314006837913878010709711112017560883732012080604930000947252754005165621506001666919056006245483144000335106956002334642946001519980166013983339138007415298822007566901512011378488836005368848130006443676548004954166796008167578116007578545416013018195592002152575746005759131532007882654338010984243584007186280712000167736846000561259144007751119758004599730952005271352844014354999944003031021192019623119106008146079366007929246344002358989066004155650306001077356036000784553730015786447748020564277506002982963716012956881538001903462788001651509506014563226112018612433544015545958784005069570312005328692998013658270338007461561992004933019912002579046926002046827138005772422786009911912706007555430924015827307138004628019466008692994312000175258246017655147138006749389062006303183106003824845316000841886338001589894786013415631106004784282112⟩,
    ⟨992732,1801832,40,4905783944003759263122017107152420011347666432008050027038002693376416013756111112017228646912013399863842010935502492004221954312005342310932018500250396014049638804010072834466012583782926016316519314000394600092009018779906009158913814001204941596007713127954007191298466004063903236005975607838000839017348003737757196000656589344002256491038000037290652004959183112017078478732001989120914009508353692010271052546002253620998003222375196015042048410013452547584003892941456007229287314003783302686013018165512006808526720009296542238002768640396009394383106008669706770002608798338002912363922007637864712013965416334006677724936008227435804003030991112000391374602000788480914001779099292001146523912008727398938003539204738011332609554010824040706010238413326009833783938003154995598002000949512001251891850001271966344000458035466010213685662011119003546000331166338006774478492007461531912003465016832008382263944008798737052005772392706009656376852010039860114000667699584022770230788012060160532014540292744003272193554003136002312018003507856004773892738004271053072001589864706002191980166010414387996001242214796001920667906004109056646003223092114006347624092001992706306007928885008004298307336001361561988007929266952002724200202021059230338009596160384001029327106006834330132004542003996003843482004012956902146005567744526000745835144000416104092002882613506012947917324006951184136009962446354000236187906005972737940000191390344004326248092002046847746003035648516005594266396001297769344008696221318006981274262009128090514008476877184015786805512001618893338002954295944004536627604004156725512001800243726006021837714002731008272020558184712005770957450008610217736007143270666007742898952000599962246005151646338005259520262008121346312000000019852000837227138015008358788000846901512000263066112018215322514011697462040008541391106000074906132003352478344008497664410000919657984000717880970⟩,
    ⟨1801832,1615064,40,5257370514018285209878006902069506002551096976014420956930008423119632016898203912005075662724003176500114001543272092002334619906006911744548002433182238006123981196002716316066011801397140001030046338003652814492011089615112015587533316006266624796013557555588002152552706008210949652000507857438009248153878001673730306003428096532006878059138012702054804004599707912003516621456018227508114006646169998004331624712002546432548010602547996007547187596001797378462006240461446008527770514009050317062020661403912000156981008009523405596004693248388001271986952007477299712015773543314005198592384006408194306013305247246010130897442006123986204011224373512011774875524003853879838010528358672008368642306002822400548002520631842000462694796018965813512003199795846002839249544002523853062001575528706013272991382001809203996019337830788003500136866011264513956008282266514008663961878002694453512001550438932021929067042001594553890008898357666005348403856000919300642005171353872002072271106004549531414002785847938001689497866001479477512001910277664001497758242002035712262000046594306017107150608002414545544000107161988010203650306001961165312004326254876010554163478004425885216005419368198004438430344000000000280008751413662004749518752002034637714004159593226008462901506002800181014002304875138001137920420004816539912007704168216001631083144017707827462006674128420000488877322012892727838005295360388006075277856000033333132011857310238000917145878005151666946012416768538010289310242006393139480010707560706022456991268008135684642004695757072007661160866006136172166003468241442005661645196005517570306015356012036004883204642011973427462011215055106008353947534011231539996009710492544002138575112003128475556004517278242000824320278003700482466011186391708002796958344003693312280000541903106005092506126009482563336000651929998017696719112003994010124010836945438004390758796003679336862004121959046⟩,
    ⟨1615064,427028,40,6576286238016415437072007882651906002369029766008448922396001062657554000561256712005966044828006635422238005047350054014354997512010352748032013283021596010055661090007929243912015855980052009551723038004910438678006372355616009024870932001098138396012614605204012956879106001101722256002618833538001038290322018612431112000913203850003411972642000530074020013658267906003237427846015361383314009905462176002046824706000164864516008495514396003498342694015827304706002363648662002805556114007790182678017655144706001740396176001226091138014361446804000841883906000951552526016382468642001151899292008589416712003946701324008468996638008109517066007742875912015282893446011580263314003352834854000970549662004195430916000935787042010842319638003356418312002943541156003924496290013300942492000899944706001397043732009397965596014525235610002414566152005413274126002019230242012822120092006272360862008489779724011186381596008399462796004288975112006466258598010123725714018456883462010359554462001645056544002377267996004622285188014686517662008917352356010203652642004249549184011156635906012069837338003749223196003551386004001314972066002684059524002081591842006101046156001693442466003381862924001450807838000272031004004201525662008767539846000569860738004558848262004343810312011679181316010595383842006152653188010516175262002922035862008229273122009270738322001525711112016534067738000999593730007094170010000693866134008203423268002284446242004390041872000168091912001479834250009413739042003124889866003240655262006309274246008710199938000634370948000501403912002612736516005681014536009886464388007806671106011136565156008669696914003010201878003058229506006164481798001835729544004326246810011963395734000208949152011388877714002811648272002684418312003077222948007409566338003621990796015539509506007252941446007379102338011501416092003852085512006732544516018620318242001804902788000578818306005984922112⟩,
    ⟨427028,1039514,40,4409758238008620233250000745832712001409951382007738935838012082022788003333862152004366747556001991633438004652390678000191387912011582413332014057886238000581683610012147613184013400218256007694135944003597262492002998376712009769984548008803383842011117568420002954293512009499752216003673963038001815657348016382489506003208039078006178103842017933261094001988070152021967413002008695860114000007526678005151643906001340058132007060484638001233254804000837224706004612608526003380075042013049344272010174619906000956211748011262003996002804838666003352475912020447437446002875089442001270889254003252123912014971443716005332638242008614502694002412774302003944550912008752487314000729344278004254927262002978662938000416107038001016781080006186344712004707585924007340036744011798886672014475778312002587290148003055364738001699533196016726553352001562266246000884177538003947419292010988927752016322253344005860561544010487859588001051189506009898651402001573739042001230029078002586575106010717236998005787443996002009907610008067586466006065205030003737396114002465076892001072336410002935301766004671748642009339904266011254120866006074163846000472017438006240102662010877800862019622400516013890513438004595764754005821135112009521614602000855505538013139661184010271029506008997990938008866820642001694879004010299343106003793665952014024196638012893081872014167912706009223788166014547819042016635153052012132917506019905536646005926507038005965928092006073807262012410317316005976320796013399891490014223823106003200154112007266206242004201165078005348047112008102707732002985476642001551516558001302069506000242995856006602091038008981862798006666959262004263168548003090892424014971086354013981903262002330680864001719249442007883008262006245480712008163277344004599351838000402141852013983336706005755187712002882257438000625051292025123484066004617626138009933056796001771213080011051624866012008552324⟩,
    ⟨1039514,128444,40,23357291042001686630678001631080712008733967890000469867042019993703954012892725662010290022926000938650514008517376272014132431106007806310948000970563486004674611466008734927106000371661446010229812114002790505254004488603906007485901344002291251996015118387588009378255106002250035712002705920914014525596570010142722312013682995738011769860638003215567758009591884546001507789326006958340642008588700556001427151106002696960524013134289442003812659620002796955912000188520216000926823314007781583776007839286796014311270916002066893596007754701094010633730312005803573156013159019042002511311764004905781512015711544846000240491138002083021080008050024862001967616526011010769438007883366798000609999106001646131850006132224796021407949220002985115912001543271046022287463314004308329254005435138462001088461478007490560796009591502354013160092062016943365658003076506514021738035584003495477506001566208664010883895838012435763480006711759106005820417830005487821714001493814026019887976706000900301348000223287938005686017554005759131912004054581140004761348744000337254662001660469506012609946278019581188638009237046144007457947912016386048512005776337442014546742170002608795906002903398932001812075042004483584410002603778466005387110926004294708114003897961380000309659912014678630924000278123038002377267466003539202306003208040346000278839838011147316892009833781506006058037008008619883042004782490016001271963912000075981312011890999838006158745984000331163906002048256532012326451996009802242958008382261512001090613124001931063842014936678798012097077512000092826148005445534242001843626652014540290312002533173146000288158242008839222054004773890306003659269782013865425544004236646694001399554462010441626262013022464914006878086786009334171906009197978132004331638536000407501210009344565662018026088352002775808914008021709198021059227906004983552524001524992796003749939620004522293506005425819416⟩,
    ⟨128444,969620,40,8601246238001851496092011293904410011508224524000196766238002955366796000509670146000853356036012827495314003446734492004473909506002166886944006187063838003161446694002953576712004422299402003184747144007753984278008710197506005956608664020457835042011553382810008904093184003337781030008329216914003055392386013283023266004912348690005277444638010129817866001835727112004944845446011800679314003617332892008494799112000032256516008185143944016002201894007409563906004026267402008067600290007056182040007379099906014608742938002668651038013412403604018620316066008473653124010633374338004671776290004681424410006739712524003090846344003550685852004057091728018134683416003706932114001519974662007086646796001317478944002718468642011378483588006739714306008086579862013980475676006299241240001030043906012031488532004771742242008372225554007482342152001667277326016528692114014248192272000562690312005519718924001269099038005271347596006878056706013833170436001256913442008146073862008771485220010299699744018504192796008216320294004867432706001002445312005287479838023571968278009413737988006998119064002403076642008339968404003872157184001612801952003180087838006266984092009430939906003203021324015416939038009868202652008933122312004363880216011411819038007560449692003853877662003189760544005846938396010741965094009158555912004695040662011051638690006237952278002839247112016379955864014720209442008733851154002880821512006254438926000584913538004962048398000594946466003243520548003373619996006635449886009227727112017740442246005921847944000561613062000919298466002510592516009023437596016025857554002785845506016007221002012760478344004059955478013932802312008718449308003692599838002664704404002414543112002844979856014497643042001184513692001778742804000344064650007079121538001246518022004438427912006308915846000251959944009805108892012519272712013453261344012728939042015259597188002304872706000800666112⟩,
    ⟨969620,3204968,40,938654242007294873862004801128706003478989316009354240796003476838694002045749512001378053652003617339676021633741078001430735112018371584538003770372642001545421204010965967112005354496656001294541714004024473998007266204066009238835850019341060738004064973196017601026306009713000340012422148638006389915292007283765512004945920678007446123042007031449988010997507718003734171556008022071838005081037078001719247266018363342598008798720796009656371604017327208712001371955726002871505438015326260892014074370306002156135050006128644744020745984396009507280528004790734616004739844738002191974662011993499906005020478108003637406344001945398038016900354312000927903384013683358238005303245078006635420062002084096538000504990338003120589080000958005506004377856526017299252114000935065998010954498306015435571748008718439196000278867486014302312862001457973140004347755042001159785348002618831106007010305934004016235038009933414694003333839112003370394262008336026514014542080278006134735106010196480532017535083038012604928410004122677662008362547856000732574344003272197522004244893204002763981348000786334242012466227620001226088706002889798928012987703838003972148892016382466466005245184544016129438238009801523494001988047112003748147862003817323038009264641692002005250312001752237350009792922396008034253080000935784866009901875726008080849438003124889998015548470804008245709348007662955042000717875466002911666946002481563546002776887842010405427462008133531912010837299716006165559838004326251804002412751262000402125312003805495842001329305984013321730462005730099738015941636642001952921880007826025984003170049924006022558238008803411490001986255112000152320524008538880796004912231954016726530312000544768646003227751314008007016092010988904712006415361808001748279842016708249894006010728712007113883402007962935944016003279764000569858306000244787738016603243038010102221210010595381666004815822630⟩,
    ⟨3204968,3204392,40,2867921438000458036892000278837662008123141646002306308738011710720280001474101506000822170126009394381714013305241998011890997662003644580508000269163038000608205066006712834306006503886616009552077714003609805062008079413506017419679232003795456796000532582816011873077512014321665932014112004642013272985878000288156066007145779864016615070242004155289896013865423112011521845030003752807314012676608398006872682152011383859850009124868638001337190666001363357198002265805446006720359314002762191654008496591112004411187716003223812638001910272416001851138312011133338112010854507144002846771478009035266312003835239080009344563996004201523480007738933662001141146256003062174242001338982798005454133506006305690124003124531996003391181196013367247106007106357032019623117714009483264262007694133512005907507716000872708638002632091154004989647112012534325002005631181714000890984092002577256706021912218280021183953438009293312280002340354306006460160656003451755138000641177872000975925666002787994124000919312290022456986020012204239112002886554246011125457544006136166662003021314306000312166944011941175838001217843494013018165662011040871062009182212738008476879770001765122306011152333338015759927842001027891604009591861506017020063268002141803138007590913692011426511262015638067748005042330396003793664266000416104862001903468036000954782338008706972454007340034312012298854916004912238994002571878694003055362306000986675712012998814238011347661184000884175106008767181332004450611996020922675480005860559112000117555726016483892114008364340892010824757506003206247050010271748638011125807752010730498312004967802128011062016914014964992262000758376706003228128652017678443038005726515494008339970312000181714452003346023314004356353692020887195906009009459864000037274396006077389210005657346306004315505170008576875042006873038492000855503106001061581348010287159838003555328266008866818466006375937946⟩,
    ⟨3204392,328802,40,8709483138001740390672012080614146019710566924003346385438001477683620011902466306010147739416008370791314001062661522000584911106009773210144002106679944009208371494003575400712012079514112004069632914020176130970005921845512000455885338000160209442002078720280002776885512005273139856000334754076003332764426012760475912007445054108001481988638004169984396002911643906000852275846004298295944000228662054014497640866015637709344001202436642006466253094007079119106000437608202006885227138002388736278000251957512012975872664000963742238011699609896007578728712008902661668006951172744013723137692023357288866002232115748005402880796007208499620013637839112001433242246000802824476004674254492005237301506000829696516015214084638006926080294004362842628003606221312000935798690005915033878001000298016011857306132008446775842000660889880010080002312006238312352008610206344004929436426015488616706010730497814007557223196008203418020000509647106005338728216004315495314009179702176010760603912019148954116018373018396001977651588013134287266007925299712005406468744001473741078005317941506000235827732005198238238007270502680007473000706001653659524000403559314020535247626013159016866005744794250004996100642001022157066000240488706001631438632000261636638009128106514011010767262010094337808011273835042005370265894001395253666007641806732009189739138007874053522021116571906011126886938002016721544002510233880009304066312010984960526005401088914002551091472004565660066005259525766001496320796000437965066000821096712003994369832007390208914000461979292007610267912001471949478000246942238001576962838000223285506001477325312000351236738000840092440004761346312001930701480005020467996005344819480007482319112004094367244007510989714008362547598000803176712006090651414012907418396009741670820001812072866004087553940000422558242008185171592013366530312003346024208018066948738010359553554019963957512003083317132⟩,
    ⟨328802,2228378,40,2437124642010393958662014864642306012214989344009035280136012705639954001407080706008295168662021818676114007662953256002103093506001926042138002839966238003147110696003898319106006747238926020564279938007858280092003805493666002127104650004777114396014658918796015941634466008640666246017351940638003943833862010404712712002720256544004933022344001497753894005504309506005702871570009911915138003318425878018373019906000401408532006277380642003317350680001748277666019535310630006303185538013756828580007962933512000115405348014385822242003294054666005613621506015896117016004935889538002935296262008601244062003342080516001684122396010530867588001490946306002078720512013163674514022757325184000003944706008882227864012330394396020133120410005172072706004406887056005454132114003873945872003184744712016802867850007340048136008900147466007276955912006418945832008496951842009223782662007371932066002364006944016635136796002447513894001319631112010371379712001265511314011265587478003796175262007908096532004178231838001130394010008185141512005830093456006215019144004679988892008375811610017707832966005581363996004436633996003262517512007477301016005385681442007373006492010633371906006243328544003644570396002330675616003090843912012992001932005643008914018237184278005881346306010723686932000402125596005929728296011461992706003203381124001164446242000967321998011084240552006155879050006511774242021853798820000773429512018213531416001588071314002369024262003119874306013929216516003135287842000534017554015187560712008933480202006729681442000765184278012787355906001976218280000274180638015855974804007694491912000707840526006226487944009830912272002066536706003619123850007046148638001835008266002403074466011265589032006495646238008227432092004627663106008447498908005316151842000726118788015416936862001191322112011733658514013046118678010937295106002672967044004807936796003609805096007754344712006223616656⟩,
    ⟨2228378,410702,40,5081041438001735373078000954779906002879744680000236190338002856806696007063350784005686733326004934097442015711539598012998812062009363560320005237315330007005645066000222927266012837888646015786807944015058537254008890831112001708493344004156727944012422502788010271746462000316467712009422699038001594881692009964955906008496230938015488630530016943360410013469391106013801626126001832145438004192921872001191324066002714522148000846903944004091854354014613762312018068019846001959377438016386049692011174197506000545843878005317955330009270734354006174159106012892365462014366827038001022158492018245429506004305101464008961079944004588953880018076981506008399468044001355831838012714240272006536861210002939957014013093077394013880832396021660264712008054325032010955930514011273862690009786472712004476774944006341175938003749239452019341058306003551391252017557303838002404866840012422146462001156557332008447488796013580851610009693647106006833256230019210240914002564713226002073346306002300211850006028651038007376589220009962805662012607438740001172327314003131342492003793307912002807706144001843610396000218626838006128642312010892493312007914189714003659264278004739842306012595610138001742541596003392617232003637403912000097845152002380497442001869057692001873717506008220621348013366544136022924339620000504987906001078785832001310669714000810342662008622389512000268442278007445043996000466995588011980239262004326252058007095607944001409945878004347752866002170470938009613363996003542784296004016232862011371317152000525777538000060569998000755151112011718963724010149175842011256269196017207144706003741338246023111428642008663963292000732571912008108442116012325380642005600358788005340879112004009064202009483268642003468237078004517275906011632589338005638353438016043417896016129436062000240487056007748300318003623426956003817320862008663603724007176602396003131341220001104232862003016296346⟩,
    ⟨410702,1768010,40,1594888476004868148892009189736706005781350924008601257886005492480420002016719112012154421016000272034076007278748454008266856712003781120544003550669596020026317188000205723906004215502756007661163042004435201692001788059912001673370138010764907042004195072280009185077512001611726630006169143838004511540892000351234306004384666124003914091042016186419596011496040712000236545816003700484642011273830662002394831106006932890116000541905538013833165188011894581512003553894912004833745442001694875292009142427912001263718932010789632796005111859480018066946306001859738256003262531336011434038026011450165506003447808524000817515038010765978020002306306306002789070632004563511842011531161862011680975106001008896678009868186396021462067616000269160862011617536512009018782338009317325078009293314306005522944538007191300642003890791954009098703106013166183056005157026076004684646672012080591106003474330250004959185544005350912396000612507906015411560216002514180642008652495776018870120706013139666432001845764642013880832294005368834306002902325002009640244114014563586840010125162016003322010138004592538396003467878696003223810462008184423056005451985442002103810956010854504712008110593814008747827996006266987804014381900552001349377946000134759314003033856262001202434306004201170582004890731038001430374788000784539906019425280662002000951944000975208092001060507912003433114132005464167196015409049880009893634312015830528526005702861714006050870026016235880712006450842124005959117596012576973196006644738312003750298246005005419042022735823748003451752706014925568544003791872796009453517094014102348702014582579862000750852642004944845184011125455112000896358932001920670338001795225896011941173662003038893334001992708738004480361226009182210306014565028508001650436642006795264266004277506312001891994246013305600914001202464290002141800706002386944544004565658396003771085188005036240518005539430912⟩,
    ⟨1768010,2794136,40,5245547042007637864092001164444066010424083876005580654994004414771588018426779912011053056662004194356114011138716456003454978312002288743064004747367196000927897880003135285666010245941030000501406344000251241226006729679266013006694948003783275038000276326820007357954306009561038632000734366238013393768092006226485512007159757316012422160286005667021216017563752706000997786262014004480914004822989078006677711112003365018264002349675038005544806680004329115912001456179856011530091042002308457226020250319266006528256524004934093596000855145222004467101198008069376646012257639314003076522514008709480706000392090116010874577442001864399638003346383262000288872202009702609438007663667584004314421506007343258138002716318242006141184296002106677512015885363856004930509714003147830026003414837662003607296524007975834396017152307596000160207266002600193816000218270242002915942662007637887752018623898144014565018396002055782694002012059906015163904512004236651038008944947478004298293512010910054932001797380638003273984410004310479112007898062752001618176914001671936272006885224706009910477324001038293394002733158666000963740062002117429032005094660638001310670492006951170312013000960544008194462242016012595494004100815262000072757002000211102242004371048092001125379750001183437332000282782238012613171604003876098312014575421970004445598238003032064398001589887746000693505920003500139042006086349066006898127112002365083416002694455944009676441862008610203912005492838916002220647196000853350788000235471106007628904332012154065438001921026840003571458306013293773332001479479944008661453080017531856534006545819524000046596738011636531598005406466312004539494948004728734242017351968286005198236062000068456216005504323330006909595292010221211906015878195744008751415838010035200388013270837512003353907712009227371038003449241878000261634462001864397338003553182238006010368280000968399106019841741326⟩,
    ⟨2794136,32,16,914000000001692004935887106000000000680000430443038001987686680009375387912012216424324004635188114004715110672003711952410015921920524004637696796007590917404001193474312013523867432001473745438015191503654012645429662001578752678015833754396006342246816010203673346000282061462006272363038003958886784001287375112008354662938009259985438012632166696011579189506005555918752010359556638013855385998011617538462003237427748014686519838007278745996009482549512017159118632017772343842011293902492006215016712001497037344002051840796002928845188001298843912011248742912001693444642000225433984005287119106004903629480004201527838000316470032001138639262003595111056005860203038006168781198003413045512007067290148010516177438003118080266014456066306003635251846⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line141ok : line141.verify = true := by decide +kernel


def line142 : Line :=
  ⟨(1,4,2),4129146,[⟨(1,4,2),4,[-1,-14,16,-8,8],⟨126,32771,[⟨[1,15,-1,7],49,1,[8,7]⟩,⟨[41,-78,-48],384,49,[99,-56]⟩,⟨[-75,322],25921,16,[-7179,-3864]⟩],[-394,-370,-32,8,-236,-110,128,-16,-220,-62,130,-4,-8]⟩⟩],[
    ⟨32,3159986,40,1525709574005974528268000889574146003985768204000799949574002245377554000860521992002104167040004702925570000894925068003096578310002693736204001789133570005317939472003870363910001058714120000061653254001706345348002364390146005411128840003621092614003266457872003084751110003774312208003725568770000078492548006026139910004308690442001408520450000877726978005328693506005855898122003221658370004100459778001189173506000255182604005089280774005137669382001168027906002396262922000354832130008652498178002683343106000259845642006323251970000914637188001798453510004682138122001853294850004526292738000869839110000498177804000479539970001549368578006754768394004914739722003352482050003029197068005665626634000546561804007789824770001739320578003231695106005534771722003069338374000459113348001941096710000970911240004146688774000700316428001149749510001077351054001745774854000311452548001800603910001836447240000951926530001299205378000669493510000316826122007318536454003423437068003700123910003712671242000044800774002442859782004905424512002232832520002092698374003728494338000591003906007426412160005744794374004509806338004331984392003290829322001739492610000295685378003255707910003256069640001903821574003282585988003210549510001611725440000248387334006477007748000522191110000517535242003934874374004174285188003563933194001350811524003104103170005822625538006026498310002699832840000328653574000969830788000244789506001564774920000756224774003616619782000044825350002280863240003099802370002808069382003542070792002016717322001671586054002094134148000574875910000221855242000964455170003522360578002643202310001228595720002881178374007871956738002133915910000289592840004363528450005635840388004784285194000841523722008089813254004060731142005960194306000974136840000281710854000825454338004120168710000967322120006371651334004300802948001083445510000149114244005445171970000000000388001766914306007228211840⟩,
    ⟨3159986,1396742,40,506061570002123883782000385999106002925266442001152256774002991565072000515381510000164147854001189888770007251870978002288386310004172853004001758669574001662259588008424552710003233485322000788839170009216969234005507176710000922168842004126618374000369869072000574517510007867597440001217843970000528286982000162036232001642194442005232282370001314974982003260008710000560179720001086326534001461199748001818882310007789471240005962343170005735475588002809858306000242995722002555400450000583478032001152281350002211333640002746782226005409691154003096578306003085109008002569011974001369090832006848667910003456773640001306018054001045453188006890959106004063898120000421479170004921907468004126642950001638968840005438007826003756749072000485992706002980096522004005841426000872706948003979317510004526239374001392750854002607360388007495938306002931354240003636327174001101006354001707419906002456837774001346524930003680409872001917442306000126515722007081988626007734273554006092802306001908840204000681323026002505216388002021736710002905549320003347815174003255705868002158645510005209708040003265387026000833997072002607363592001296333322005501799174001354752268007298459910005649102604003021671170000072039954003048911110000127590920004741995026002069760268000388903432004218015242002653594374000649780754001022877194006197929490000797806850000911412754003613069834003856045328002212762370005184974354006303541506001807053322003072205574000814648578002654312710005786369804000889549570004126977554007021775110004434842122003534903826002146460432006102874752004019461642002382643970005742285072003203023106003324877322002033562370000294605068003021695746001667995404002364365570001331456388000703901192000881306254000284574226003620920582004241666306001423925004003388672770001472670978007848962310000354459524000305715974000401408268002212786946002709864204004929434374000885997074006918915592000208947722⟩,
    ⟨1396742,32,32,2237850374004984988548002078722306001931781642001242215174003968207628005267407106005834752520005534771974000327936268002066895106005893888532000801741720003368302338002244303110004787866254001465502226002150405378000272746004000480973462004034875654000536526354001109608706001870848522002119936774003099443468007316738310001621765640001170535174001517108754001222504706000169165322002724557570004320512268001295261204003901901332001312103170000190313228000282779906003644928640001557607170000745113868001365864710002790861462000224359170003954944272000612150792009385779720009570729730008214587142001865115906007128936204000611431174003353549072000636880394002281216522000267740934001302784268001940738310001404929804000163431174001641835782000207515906002286592522001517157906003410177554001303861506005809306132005118677250001116432914006537218306005217229320002247542534001893069068007938922004000292454932002829568774002754663954003288323712005320448520004734823170005283535748007734632710000645484040004228045570000474521872000283139592002393395720000595307026000692071954000611455750000478465804000734003970003447808272000966607106000655872520002896589570003939175954001175912706000287438604003389031174005104333188000263067910004940902922001308877570007999489554007855413506000639749640008018850050003754241554003051778310000028314120002754713106005187484548001431451906003772882442006299254534000442983954001309237510008119910920006442957574007270503954004753103106010535885332003540634374004083611154007708829326004239155722⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line142ok : line142.verify = true := by decide +kernel


def line143 : Line :=
  ⟨(1,4,3),2339874,[⟨(4,1,2),4,[-7,-8,16,-2,2],⟨54,43331,[⟨[7,15,-1,1],1,1,[2,1]⟩,⟨[-13,-36,-12],12,1,[4,-1]⟩,⟨[136,311],96721,1,[-9564,-3732]⟩],[-80,82,-164,346,-122,4,-14,-50,26,34,-20,70,-28,-4,38,-22,-146,-178,76,68,-2,14]⟩⟩],[
    ⟨32,877712,40,2546074120010587855128000557314956007536081552004698984218002685135128004073933192005589252610002537832342002024245528004849871750010142019352002053274116000291739920001675193856002917380752001266945938009569282328006778419588005058820608002390892040001177346320005953382794001899166208007454362120005419368720005361666956001858667010001967259530003727720720008108800392002299857410000452661142004218012032001611727750005853439490006258382732003298357632004037737348001286660608006937549326001552232834007431065988003507307010001203507734000464488720003493715456000748343952004515123720003177577998003394767752000551940608000182067732004063220232006394573196000698884610009366426118000737231234000641536402002230686210000458035716000438325520004075366790010269956608006408193938006513563920001626777988002363294210001149390726002924211072004008704394002838544258011751219724006698857994006540802952001824619010001714587530001909222274003697613196000895287810001485568518002834587920010701826950006817500944004431616516000448360834002179791748005266334208004517274126000130101632000129382788000578832258000526849926010647707920010650931594000899588610004866714120000956930434010350982656000589942544009989326734006742260236002341785992007308855808005196805636001520358272001743618950002086609408002067968516006450843920000051283456001387741056004243456526014343887234001928582658000689566210001887698440004804712832002920239618005561297410008090522124000639030794002037177858003641348608004380728838002038604672001076988416003900644736006257664518004906498432005262748550005097886210001466214916005754472834011293216256004704374656006020423046003379356032002843904388002536043008001469445640003411635072001876256258001854412288008129589124002273692032000671673858000267729410000503199238006752975232007762976258001401348608001687706118008337820032001473773058002689438208003078656516005194652034002811321856000144081408⟩,
    ⟨877712,936752,40,3409837448002169397520000505376400007576580610002071194116011435471128000516092418003819115008002250399388001918159128004886428442006846878210000986317334001848629528000892057882001305667352001886259724001224296720004655977352000742251010003933440532004952373528004141312396009862814352006278094742000131535234000751206802003585796608007721013132003729871120002493389190014323102210000803174926008205570320006989158788000742967810000999578134000073474320000844390794001446507160008772198924005826869520001356905352001433246352002498766618005353423234004707584396006858705552002061875718006326120728005848371602003036369410001152974728001542557202004161385348003896887808009859226122007231797528000336569856003661419010000503553926008302338434000341913998002697323008006617498120000167016720004221952284001322859008001197773332001263362320001558681992005980983810003552102918003034217996005487104404001129681408008459315716002651803920003945299458006130795008010592154122008561103120002056860558003521284610001150824326001530370434002146099594002859678208002928128520002257205520004772454684007123204760001932494730004243458434000529747458001752222210000085659420001045096728000631501202002887991810000229018116008784027920005011149190000692791960005549107722008062210432002191257988005251998208003894016668003467880832010090752394003245675152010630861320007018549520001259059606003882193410008382976532000370946432008243558796002178359808000662682118001314255128005743750658002943543960000056986116000935784728002005609348001174481410000500685466005869160728003675036442001738244608001650074268001880168832000344422798001448657560004023758724009799733520005972738956001821393408006525389332006521807120006030797192000576670360006175610248001691650328005767731604001332535960006676993928002661839128011194985348009375748608011751219726000015413634002077645188000163435008005317228040003678619920001384889858003509099008⟩,
    ⟨936752,259016,40,1306010122001445787928003388674958002128183808005632615068001665845520006473421198004343095808003982546450003183669528002359021058003167902210001823898132008949608720002805199762000051972608004914381318003415912720004741990802001075204608002356481932005208629520006596352390000701035008002604494738005229775232000905321354004750608144005269914134000852277520001087027482000262711808004791091720000162715928002299853206010533022360000468430734004142031234006446541196000480260760001383067420005131573520004027699604004328043008001126471060002836379920000732601856000084228610002022451866001304936720006480230788008673654552005459867526001426076032001195981194000134404610000443341324002249679232001533238156002837457408003193344532001136130328002373327762003524510210003988992518003071131928000995994004003166827008002335698442003345667604002645711748002018513410000672360338001188815128000961948558004126980760001790925468004180379920003465728394002180868610001397765652000131536398005058460552009706193410009009459730002326018320004579993996000125803008001828198918001514600728002191618950001195268608004246325128003948853528009242419590003132779010003678976522000332955920002070835588001864043010000712858134001087746320008730624282002727787008002754304520009273602320001397762952002050769408002963251732000769487128009377177992001233987352003257499542006994536834006477005202001762257408002957877128006941135120010449513348000113617408005155226126006847592728000125081988003318071808009673574934005311131928000107161882001916727808005277082124003801574168005963776406001380561410000064159238011155202320002501632396012017515160007021434248005878837634005542656402002293406208000236908046004297935128003315232256001114270208001106739722004693608720011863757188003786500752005027635868001005672720002579046682001931422352001943962120005321167232000883846656005026564608008293018132007295951120002897305996004522295808⟩,
    ⟨259016,1645646,40,7610266120001731791232000879872284008536734210002818458132009989327120004979254162007012459008007272295070002560411928001141865350003806929410001055848332000566275602000526131590006775915010009053901326012065538320003896527642003729873408012517480222000638671128000863027598001728567810000450867720001049397632008197327752004638775808007161549330002233551120007356909056008548919952004114792342009564264832005205402002001485572608007104206732005784219920000825395590000581687810001693440526000081717528008458598788000660177408004080742944001593090434002303437082001867268610000284570120009363202328003615571600003069342210007437158932000780239234006250528256000683831810003652814620001400271120001655452550007190225410000707123716000944744834001738236568004621214208001680181140000492802328004707945358001638251152004005484044006191362320000835072282002719543960003480064524006250498320005370265884000137271808003224166930004764571920004786076564000161284608004457421470009881807120008843522846004108702208005517568516005128349204006992025990009885393408001290240526002394472720001235407642007149367810001198131734007886594434005186438656003256785560007243624324006529333528004653826952004629457408004046696334005321167120005534771596000330807810007661160220005009717528003028480404005476356608000293176842000501045528005028710686002100956952001095989140001795944720001439334788009405137408000598887068002289819928004626227482004252420752003585434124004895052560003118080406006406046208000676301332006531842328002179430792005073515160013640346270000084584728002743225856004530539008000600339858001445429528003376130948001006391808002584781326000019715590002037862788005467755152000103219868001398120720000120813200012762987010011723981324003507304728004218368406000608926210001014989332006751183120003514470796000772368152000873799048010978152728004277504402000516817410005338011532002114562320006296015748010416542208⟩,
    ⟨1645646,496706,40,10545562148004676764032000268800402002103095810003507308046001838952720004590745990000603191808000194611726002167270160001690573188008261841408003232410144000848335120002886912398004139524610006214656520000521474328010235187490005735479810003347816330010982811928001271961992002236073858002180865952001789851928000065587604005839415808000474168986000640463128000372019590002089118352002602342926001751503232001695951642001469803160002132122134004758479128002340710798000346588944000218988052005043765528003179040256001757239810002172621330000997429632006829670792001203153410002079797026008730626328000326144402009761745410008557880842001728565528000733645190000801745408007884442122008233525528001918157188001073054208000178842274003280795920002237133198002671518360000534016524009856002328002121728290000006814208004018381330006173800832008194818962005841924752001516390948005902850328001252966802008498027010001518904842002307023128001778381220001320350210001735373326000637595928008443187588009925534352004772096674010446645520004091494798008664324608008586189320007231439232001599898016003196932752000966605332000472015120011319347592006989879952006549043718000910696832005697126802000897079810002305589128000864104832001999155486009454596610006413210126000298549528001473385354004457425410007907738144002247170432000044083598005073156610001308877324000148381194000586703756009044587010001332890130003553896728004123066000008571857410002619904548004569244032000840090004007254737552008527775242003586869634000346573190003062174210002491597326007855055128003893299588004220164608005047367044010893928720006782720282004801489560002658970124005573480720001747200290011242654210003067189018000954780032003105538964003137796608007571560220001082393368001028608402001496683008007185562116003630235920001180928390001853649408003254630922000097845528005454850842003354998658000622541474002823477528002322073882000052331010⟩,
    ⟨496706,2326676,40,10474598926000925749520002171548558007887671808002031053344006186703234000737229194000660177560002046822920001966543120002279782684000770206210004106190734007315304720001621404564002184452608000901018148000309660034005059535780003037803152006156597132002899458320002145773208002542852760001514240522002010268032003087257988007981572610003069338274005971304720000232604566000475254656008201267724007356185360001531087756002697323010010449870730003924123920003439206796000125803010011695309470000947970328006629686046001155497744002991566728004332341528000904243486003442078210006190643722005033409028009872130958001481988610003307674134004060315920007456512398004649886208002080154124000033333528010286797090007780914832001100646932007398095120003798323596007345054208001630362270003808003596000484915602008549278210004466022916001594882434002552915458003556407808003017371540001079504542005187126042000256977408006135450134005744437520009933056282012885201410006685952524000158415120000517171484001915664144004660635530002419560720003686502792006724663810001012123552012580917520001722502658001476971008001197061646003564290434012089907590005945860608014343885322003316994328001006383618001255121408002913792544009454594320000306793250002558992152001760824852006742223120010823321884000822544144002343578130004277506320003362182656003316638210003259290118002193074968002273690004005521873410001161221786002698037632001240781086006066999810000002509322003821263128000102863642001080939010003764275734001780891920000747264394009085444608002457190924009637378434002101657890001704913408002956442130004877110946001591654796002706283008005531189026008038914328003280077202012978027152002406298116001643266320000716800286006260905858007678362122001009615120001526425988006363396608003492608674000118991120004879974798000205367810003609805320003388315928008449997084001453675008000302490130002185883920000318617996001045815810⟩,
    ⟨2326676,429242,40,1793439252001246517634000734393856004661713552008277249930004587163928003813376396000085662210003507661348007528194434008045001368003841335810013285893642004069634320005814713858001815659008001264435726003928783234002353645056004903991808005871667874007443611920002004173194006450857858001385933324002161154432005281741090000184580610004323379732002807349528001524992396000096414208008006656548004987138320004884992404001255838208001681973132007359389204002773299620000762679810004179662740010560975120001329305988000028318210002547866134008714140034003865702682001447223810007459021320002476188034009208013084001834654208000376678932003277212032008442829192000546206352000424346270004299010320000441907602001369451160001744334732003844200834001316762020002363305744002126746122002589085190004657049988011493175808012195277344003033858434001155481882002486583810004786432678007592706328004024115490007575863808001188097930005970946320000185293196001426795008005331200518001329666328004596870656002608809752010345574916010233039128006861926820003148190352000585626266000168091928001611725188002837457552011487437344008960002328003596902682009297617560002719539724002984040728000522905884005544811008008722022932001138997634011178496396000460907010000774862742000038709528000771635602000909265408000632577928000812853528001132576408000740459010004153498266000620034320003132418958002015646352007385549474000289231128008022425998001718185744005834394120002501634434001569792284003497271810003924481818001413890320006875187592001737897752011381350918004402947592002910925202004487531010012028264332000536527234006575923620005007927808007003853322002900533528001691650954001594167810011779891744009523048720008600527644005088926360003433477650005047349520001032550684000068459152004140954130010958440834005744435596013821700760006246912548006541877528007230720404001498116608005996749316004520859928004032000390000788126360⟩,
    ⟨429242,792842,40,7098829318001269813634004466022802002076932610002819891716004981045528008646761384004648822552000513229326001530012034000829696424005897476608003006618144005057026328007551488394012040452610003245670920009829839128003661414690004548817410001094554130000731496832001341135764004509035010000553370118012274127128005354138004009734865560007508480552011119720720000440832420009299767810005473126926001063016728001497395588003639602688001992346134005899266434001697741198008665758208004693248520009292239128003811584406000357687808003767502618007831400834002247885094001579831960006446899718001549365632000584911750005174942208001724979752001049039120002619545990002705207810002547507722007664744728002265449358000158775808000882381468006130434328008481894682005853404952001713874450005048424720007454362006012089911810004766720530005497141520002620621094000102507010004465665826000711067920004323379602009928043008003412326916000876290328001714944420000303927960004979251726002058652032001967257988001528939152002058650134006043366168005543014682000408222210000415027720003991861520005937971616007617079952005095731730005645519232000047667494000037636752005209704226004626946328002512384404007565840152008202706446005493199120000773785990001456183810003814093322000618960420001790927758004598635010001661901468004330907928001905254682004314782352001528934924009291163928003151769890000192465410000193896330002596968728000801382694007525329410004262094742000918939928002859674002001821393552002967553830000580610328004353129348003621995010000797440526000044802320003861075456006728247808009056051734005148418320002031769882000671646208001805978124003077583234006917839756001283088256007168001934000714293528000345139596001157636752003164672518000353027592002870067604000318622352002596250116001315688720002806272286001917444608001799168526001727131928005912166788003947433856005588174756002772943120000240128398001852574210⟩,
    ⟨792842,718556,40,7592704522007572635928004507597224008383339010008638874134007118901528001283074976001433974544013551104520003578626432003061811484002085534210007179832868001407797528006382748562006461598210007709902752003488309634003963546002012052279960006624309030001762255120006649753886000070609408007042560526000690639232000540826024004964203010008202701468001650434328005880271766002698039810003197286924001299561994005995673884003207326210013283738132004197224720001379840294002850359810002668648226002361858320007768320404007340765056006437941030003833090432003063247784000201067152003632026122003227036032006727885224003314487808011751578134009314101520003026329998006802078208001293467524000047311120006549762952001084881552002474752530009010536728001065523592000230455810008725248518000196047232004437709202001595959808001040078728003363227928013341081886003210551952002296986122001865474328003183667624002117790210002794445344001019292034001418550050006794910208007403110920008960002320006363392284003386526210001057638932006604597528001910630694007756855810012400998948000044085520006332211602000243716760000870195716004970293520001999514020011939383952006923571722004994306320007231081242005279595008008776141334004904347920007360819482003084395008006549765652004537346320001758310806002922756752000976283530000956213528003458201992007109943808004451686918005481014950001594880404002623851010005006848552001355471128001905971590009951339010004323021322000342632832003911577988000295684610003470029344002720258328002248601998006815339008000078849960002688719128008082639756000777015808002025677332006364827928002368665996000928260610003851368226009847760550001519974802001792363008003919821316003758543128006190643590000679172752005307189140000358760720002064025988000264145408003927347868000526850320000522905994001833937408004295066124002980456834000394601254001965828760006992027530008343554434000628636562002672235160⟩,
    ⟨718556,1248962,40,2199142924003011279128000227584284001231467152002047539730000814287128001445069192001618180610000755149348003152488720008314163602001501342208000507141646005311490328009502618020000451958544002824550922007880861220000862310824003952809752009139200544001064091920000425062682005969526656001335045652003822696728001163725090001520695952002124955418002267240720007576934694000856580610005592115870006151579920000998144402004725508760000372019716001166235928001681254686010850923010004002970126000406786320000946534788001691652608002097715744001850063128011863759644001858308608004344883878004999682434001347584284004991094552000451948068003701557520005924742658010490014208002260070918000180277634004274278802005659857560001358336516008642459920004564224390005017963008004665651722010029109634000758733188000952643344007389133344003916597520011579187482011213623810004944486920000525058320006942566684000481694208001327155732002814875920001602765196005217950360011579207052004103324032006490266004007162628608004786433928004419432720000701389086006411422352006008577938002737821190011292825988003738116610004096870934005764149528010319769994004883563008002232832524000541544728000969833356002441795344004143104530006357301632002792653094005050577552003087258118007791618434006156595604007500958360000666267532004047772032007366553886000182788610004370330126002759683742000283855754006413584258003015578274002941032720005616128398007707396610002943539720011585999232001007462690001244727808005009715730000519682328007336809364005489259010006362317318000491727128001567642002003192990210003160730152009110553368000464489348006005713410004482151066001381276034002123522842006279172610004872448534001613519128001716019594001826411010001981952524005009717520001018934152005848734208000959078932001905615120000891699494000239103488006356584226000208949528003236354980001863326210000026163716004214786320002008473886001196702208⟩,
    ⟨1248962,1369022,40,4746291718000375247120001621402002003791876608000438683430007356162434001055846686008622750208009326285326001755446820002363648424007292369560007016755744003660341528000103219482004411908610005983847078005169922328002912717206003115575808006439731732003851370006007661190656001445073560000650138118003099445528000844032404005160964610002101659430002296271128012690227590006250859160001970842126002126031120006382745988003414481408000434022944003175067920005899622794003398353408003851009924000103221528000140134684000779883010012978022932006663016728000484198694006057323152002761832342000584194434002065459602005211499010007011384842002231759120001769062686000939371010001869773326000488501528007933186954007610270208000457318944001545064720004588239644003642423810003240654724004309762320002423501084001093483008001327514130004357072540005829376294001564062210000621107718001492738328000583117204002742839810000968397352003599771928001449728390008827038352006356582922004771381528005212570024006682731152003400499734001883035928006076313994007589170688000288876050005212571920001761536290002478340608002909138590008532789634001248307494000931486210007604174620007488770328000154114950003968567810003652456230003261442434000804610984004661355010005528320666005142683920006279529358001166596610001874790944002317416720008622419608001828203010001437901324012015003920002692301084000386718210004809011732008770050328001713513364004625515008006779136548006451202328004071068580003808721410000226150916000170959120004666368390000425783808008348213138000491010432001436858000001851857408004254566934001051189528001342569244002889425408007029301160010764187920003213773090001026462208011970202130002009551120003232768294002564356608000941517318000192104728001341135750002103454208003296923430004165685528007881933220012052279808009752781322006919989528003325235588001146884608004201883422004202242328001216770844008557879960⟩,
    ⟨1369022,504878,40,9699739538002877238942007250076442003991505410002476186268006712117520004292557082000847979152000248730124004910440728001263360284001835058832002199501330007650767232000415744392000272030360004250982918000155189528007469058980007241476608000554803716001914933520005446605086009023441408004733389322000334031120000157337988001901686544001879808544004905064832001993421082005994961560002386227720004082895128003726643490001587358208001046529818001324648728002272614792001011767810005223322148004031644034002727424404005862711808000675584516006140111232005749453220002482999808005917542926001591298328000764109224004944132610004437709344000026882320009320192398007163703808003540993924005994600728004793958684002361143810007685889930001416040832003433830796009298692608002974721826003385090328005095373204002137143808009036339716002482997520001892352390001724267008004801485326004479285520011103232424005601438210002650368674001869775128008966093082004124471810002588008324005465961998000026524454005799633410001351168532002407733520007223552396001925329410004805069470000201804560002324226950001705988610006121491858012528949520004846643620006778065560002447160988002994434320005257011624000532945408002240000668001446147588005993881994003926276610002264730124007448271128001664051484000909623808007772621332007831400728005733683494000937220610006388485636002610946320003133850004001176273552001132191242006431131928004116582686011103595010004940544526001608861220000416819624001298487810002270107422001817090434009131315598005878839808002095206924000748699920004954163490003067191810001035776532001328232720004501862694001709260290005264539542003345307920005592115602006073462552004705077132002429237528001654735748000069892610001012480666000320053528005509683588004681783960004751667868001506357520003651023766000875575808000737587720003470389634001299200290001549726210003401934734004241308034006036173192010204011008⟩,
    ⟨504878,2254928,40,850125324000113973634007949702656002001668608002737819418005851240728010511513894002133559808014269696518005965212034008730982802002874731152002906982916007275880834011927552286003011639810004842701326007866165528006778422154000212894208000093184534003052136720006516429194001480196752004501504524007604533634003461788458008296247810004119808530006309275928005469184298007872977560001040435718002514178432003553178002005851243008013718835716000520040834009153177990001095633410001955790738001475535232000533657988004880337408003259648534001487003928001271994008012600643344003594752682004484661634001453670684004208337408008956059534005147343128012042598796009958507008003387955748008600527128002743552404007184132610000437965316002636392728006667315486005146316432001869415066001633949220001769062788005864145560000260915734004804712720000416819594001526430360006874112524000143362320003304806690003563621890001441126932003730946320002684774796000482781058004376422948000665192834002561485202000110750208003394770446002532098320000587059620000739742210001605991066002316341520000907469188002605572610004953088674000012904728005046989082001642551960009734503078000944386432002406656284000657310210004813312532000735797634007529267596000153758210000854784518005588893192006437939602001753297410004594688516001367656720007180902820013640350210007850752666005829020034003132057988004971729410007112091422004764213634011173837082009588638210006700293650001153333520004785747458006330782210003248538130003006261528003312006800010240209408001516392342003057154328003696179604007139691160003633823242002188034320003192988584005025489408009273600526003791157632001718170024009625553560001063373344001590581520006151577994002526007808002496256524003510171920002354329890000617169408006191718930006963355928000273101196005636561560001933210148000678453528000975923604002587652608007686246916008584400402006882355620002414903810⟩,
    ⟨2254928,2288912,40,2523496226000515381632004711917058006873758210000180277030000448719234005108634020012658692610008706970122006954754434001006029188000639031810001827482268000416104720001911705998002233553410000652288524004177154328000034406806000570935952007140403730002677610016003480422694002439991808004743424548002967554328005465958804000093905408000132609834001013199128004717261086003104107160001920307726010021941528005151283624009366430208006473063068002403432728001654735650004111569408009009459720003812661528001462272284002794449408004994664218006490626328006581657898001457270544000269158948002790504728001018931604005470622210008678656516003822338434001662976390004916177408000241562122001814939928009905820554006054814208008715930144007676571928000861952394004655632256007184486924001909916032002099507490001124663810004701491730000629711234004661353362003813022208000731136548001432527234002818848256000475254656007546830630004295067920001370166148006725739008001498829326001393461528001459405188006202833408006523955734003886492032002881180450000208951808002732083724001165877634002917376284009352811008009416602132001013938960008679017364002894443010000894925348001895579920001231462802000990622210003023104516000264861204006542265858002626001410003317710738004928002434005803571624009296900608003982541334010238415128004257075482000202500610003458560524005307189528008423117090001698103952002618830734004625871128004527699456007733201552002965403552000728629634011243725204006436151808004712243752002157212032004457421220001217847810004735899538007356162432002076211588005383172610003793306274006097484672008629555598000316113410007262618120002670799120007307417884004074307344000747981332005061685528005060608294003123460760002333185820002563996034004462441350002220292610001439693316009749558804001584128390001778743810008976486922005069570328002003814824009749918210008708403734006056962328008532787482003472183808⟩,
    ⟨2288912,1531256,40,392090122001931061520012762624424007715281410003497267744006345116034006041190682000755153408002608799252000821813528003976090016002448951810001023590932004073935128001704550694003958174208003885056548001142581634003643136404000733649560002968269352003738472728001125376390003424516610000168448666005841563920001333967754007180907010000250881926004682856720002541775644000262353410009749555720005560936728003611599654002002027008000720742932001890920728002875117208004495774208002427802148004280732032006011087780002265451008008038912552007555074320002866844548003051063810005697485326003241371920005984566042010496107010009759232544006101045520004837686166002817387008001378406920000021506320000618598690004856324760002391603732001482703128003588659494002280862352005331200548006914255128000501404550000234398208000728269352005731535234005731891486002185886210002763981466002195560728002939597224001746141058001660826144002546457474007505974044002257207960000261274120005025487120003388313884003048196752005798197134006550479120001045094698004879990658002588006948000608923928002242870180002512030360000124365352001484495234003004857858011615390210000329728526000481333632002918454158006446187008009125941022002641768728003615539598002918097552000918222724001726056728000128665884003008414210001066598930002375835928002507008298000617527810000116122148005026562320001355501056006356228610007985510952003298357528008218473384004417284752008600525322001189890320001271961988005205764608004474266274006082050320000172749198000324715010000893851560006473423128001672294816007590916610000080283534002591592728007941785894007850409752000010394118001849346328009770701202003179371010001055488516006437941520003613389190004603652608004486093326004074293528004649882024003613035010002805555734001310671128000882383766002895159810002255053320007571560720003534899490012171268608000507136532008016693528000813929362003344951810⟩,
    ⟨1531256,32,18,3853517326000447285520004496845224003621636760002081587734000399260034001949337994000720030210000074552850005627599234014137446690006646902552001752219418005340520720000313241894001251537408004883201820007670120720002896947602005951236608008435302952002156495128003532749220004139524760000307866122004220879120009829839758005788164610001665126934001468008728006046208282004139883008001439334924005211496728005964495752001055492608001236481930003236714016002159360298006624670208012580915870004144898432000435456402005236587008000606771752003044968728001361920286001949700610001299560338005662363920001440409988005006135808004822272674007756853520009523049250007565840152008022426120004371407234003712307484001710289408002287669134007579446816004252057996000985246208000730061348004576411920000990259602011549803008004759552516002050408720002432461190001713168152⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line143ok : line143.verify = true := by decide +kernel


def line144 : Line :=
  ⟨(1,4,4),15947874,[⟨(1,4,4),0,[24],⟨54,295331,[⟨[-23,-22,-24,-24],-24,1,[0,1]⟩,⟨[-24,-1,-2],1,1,[6,12]⟩,⟨[121,272],36992,-3,[-15,-272]⟩],[164,-622,-32,80,-34,34,728,532,-526,200,202,-58,110,160,-184]⟩⟩],[
    ⟨32,1658684,1,7470898818000000000388013614184706005518643840⟩,
    ⟨1658684,1658684,6,22500761218021983539484022500712706008571853338007792383622021368166680007792335110006960850578005802500748006976614678022500735746007572280852004704004742004361011474007792358150012982323856022500715138008346062350005802498316006362675722007792337542003242086664004704002310003597624960⟩]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
lemma line144ok : line144.verify = true := by decide +kernel


def family : List Certified := [
  ⟨line001, line001ok⟩,
  ⟨line010, line010ok⟩,
  ⟨line012, line012ok⟩,
  ⟨line013, line013ok⟩,
  ⟨line014, line014ok⟩,
  ⟨line100, line100ok⟩,
  ⟨line101, line101ok⟩,
  ⟨line102, line102ok⟩,
  ⟨line103, line103ok⟩,
  ⟨line104, line104ok⟩,
  ⟨line110, line110ok⟩,
  ⟨line111, line111ok⟩,
  ⟨line112, line112ok⟩,
  ⟨line113, line113ok⟩,
  ⟨line114, line114ok⟩,
  ⟨line120, line120ok⟩,
  ⟨line121, line121ok⟩,
  ⟨line122, line122ok⟩,
  ⟨line123, line123ok⟩,
  ⟨line124, line124ok⟩,
  ⟨line130, line130ok⟩,
  ⟨line131, line131ok⟩,
  ⟨line132, line132ok⟩,
  ⟨line133, line133ok⟩,
  ⟨line134, line134ok⟩,
  ⟨line140, line140ok⟩,
  ⟨line141, line141ok⟩,
  ⟨line142, line142ok⟩,
  ⟨line143, line143ok⟩,
  ⟨line144, line144ok⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma complete : exhausts family = true := by decide +kernel

end BinCubes

theorem OMA.solution : OMA.R_oeis_a272342_R2.H2 := by
  intro y b c d _ hb hbc hcd _ _ h
  have hc := BinCubes.oddCase BinCubes.family BinCubes.complete
    hb (hb.trans hbc) ((hb.trans hbc).trans hcd) (u := y) h
  exact Nat.pow_left_injective (by decide : 3 ≠ 0) (show y ^ 3 = 3 ^ 3 from hc)
