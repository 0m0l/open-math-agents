import OMAStatements.S_mo_389220
/- References:
Gerald Edgar, Metric completion of an algebraically closed field is algebraically closed?, MathOverflow, 2021, https://mathoverflow.net/questions/389220
J. E. Marcos, Locally unbounded topological fields with topological nilpotents, Fundamenta Mathematicae 173, 2002, https://www.impan.pl/shop/en/publication/transaction/download/product/88437
Adam Topaz (posted), ValuationExtension.lean, 2026, https://gist.github.com/adamtopaz/97a5405f42ff0b697e94696b86915caf
The Stacks Project, Existence of a dominating valuation ring, Tag 00IA, https://stacks.math.columbia.edu/tag/00IA
-/

-- Problem: mo-389220 (statement written in this run, statements/mo-389220.lean)
-- Credit: @julianibarz

open Filter Topology Set UniformSpace Polynomial

namespace Mo389220

-- The algebraic closure is countable, so finite extensions can exhaust it.
theorem polynomial_countable {K : Type*} [Semiring K] [Countable K] : Countable K[X] := by
  let f (p : K[X]) : ℕ →₀ K := ⟨p.support, p.coeff, fun _ => mem_support_iff⟩
  apply Function.Injective.countable (f := f)
  intro p q h
  ext n
  exact congrArg (fun g : ℕ →₀ K => g n) h

theorem ratFunc_countable : Countable (RatFunc (ZMod 2)) := by
  let := polynomial_countable (K := ZMod 2)
  have hf : Function.Injective (fun x : RatFunc (ZMod 2) => (x.num, x.denom)) := by
    intro x y h
    rw [← x.num_div_denom, ← y.num_div_denom]
    exact congrArg (fun p : (ZMod 2)[X] × (ZMod 2)[X] =>
      algebraMap _ (RatFunc (ZMod 2)) p.1 / algebraMap _ (RatFunc (ZMod 2)) p.2) h
  exact hf.countable

theorem algebraic_countable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Countable K] [Algebra.IsAlgebraic K L] : Countable L := by
  classical
  let := polynomial_countable (K := K)
  let Z := fun p : {p : K[X] // p ≠ 0} => (↑((p.1.map (algebraMap K L)).roots.toFinset) : Set L)
  have hZ : (⋃ p, Z p) = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    refine ⟨⟨p, hp⟩, ?_⟩
    change x ∈ ((p.map (algebraMap K L)).roots.toFinset : Set L)
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (f := algebraMap K L) hp)]
    simpa only [IsRoot, aeval_def, eval₂_eq_eval_map] using hx
  have h : (univ : Set L).Countable := hZ ▸ countable_iUnion fun p => (Finset.finite_toSet _).countable
  exact countable_univ_iff.mp h

def tower {K L : Type*} [Field K] [Field L] [Algebra K L] (f : ℕ → L) (n : ℕ) :
    IntermediateField K L :=
  IntermediateField.adjoin K (f '' (↑(Finset.range n) : Set ℕ))

theorem tower_mono {K L : Type*} [Field K] [Field L] [Algebra K L] (f : ℕ → L) :
    Monotone (tower (K := K) f) := by
  intro m n h
  apply IntermediateField.adjoin.mono
  exact Set.image_mono (by simpa only [Finset.coe_subset] using Finset.range_mono h)

theorem tower_finite {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (f : ℕ → L) (n : ℕ) : FiniteDimensional K (tower (K := K) f n) := by
  let : Finite ↑(f '' (↑(Finset.range n) : Set ℕ)) :=
    ((Finset.finite_toSet (Finset.range n)).image f).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral

-- Extend a valuation by taking a dominating valuation subring in the larger field.
lemma valuation_extension {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) :
    ∃ A : ValuationSubring L, v.HasExtension A.valuation := by
  let f := (algebraMap K L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hf⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, Valuation.HasExtension.ofComapInteger ?_⟩
  ext x
  change algebraMap K L x ∈ A.valuation.integer ↔ x ∈ v.valuationSubring
  rw [show A.valuation.integer = A.toSubring by
    exact congrArg ValuationSubring.toSubring A.valuationSubring_valuation]
  refine ⟨?_, fun hx => hA ⟨x, hx⟩⟩
  intro hx
  by_contra hn
  have hx0 : x ≠ 0 := fun h => hn (h ▸ v.valuationSubring.zero_mem)
  have hinv : x⁻¹ ∈ v.valuationSubring :=
    (v.valuationSubring.mem_or_inv_mem x).resolve_left hn
  let y : v.valuationSubring := ⟨x⁻¹, hinv⟩
  have hunit : IsUnit (f.codRestrict A.toSubring hA y) :=
    ⟨⟨f.codRestrict A.toSubring hA y, ⟨algebraMap K L x, hx⟩,
      Subtype.ext (by change algebraMap K L x⁻¹ * algebraMap K L x = 1
                      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]),
      Subtype.ext (by change algebraMap K L x * algebraMap K L x⁻¹ = 1
                      rw [← map_mul, mul_inv_cancel₀ hx0, map_one])⟩, rfl⟩
  have hy : IsUnit y := isUnit_of_map_unit (f.codRestrict A.toSubring hA) y hunit
  obtain ⟨u, hu⟩ := hy
  have hv := (u⁻¹ : (v.valuationSubring)ˣ).val.property
  apply hn
  convert hv using 1
  have he : (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : K) * x⁻¹ = 1 := by
    have he := congrArg (fun z : v.valuationSubring => (z : K)) (Units.inv_mul u)
    simpa [hu, y] using he
  calc
    x = 1 * x := (one_mul x).symm
    _ = _ := by rw [← he, mul_assoc, inv_mul_cancel₀ hx0, mul_one]


abbrev Base := RatFunc (ZMod 2)
abbrev Exponents := WithZero (Multiplicative ℤ)

noncomputable def baseVal : Valuation Base Exponents := by
  classical
  exact RatFunc.inftyValuation (ZMod 2)

noncomputable def parameter : Base := (RatFunc.X : Base)⁻¹

lemma baseVal_eq_exp {x : Base} (hx : x ≠ 0) :
    baseVal x = WithZero.exp x.intDegree := by
  simp [baseVal, RatFunc.inftyValuation_apply, RatFunc.inftyValuationDef, hx]

lemma baseVal_parameter : baseVal parameter = WithZero.exp (-1 : ℤ) := by
  rw [parameter, baseVal_eq_exp (inv_ne_zero RatFunc.X_ne_zero),
    RatFunc.intDegree_inv, RatFunc.intDegree_X]

lemma baseVal_parameter_lt : baseVal parameter < 1 := by
  rw [baseVal_parameter, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by norm_num)

lemma baseVal_parameter_powers (n : ℕ) :
    baseVal parameter ^ n = WithZero.exp (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, baseVal_parameter, ← WithZero.exp_add]
    congr 1
    omega

lemma baseVal_cofinal (x : Base) (hx : x ≠ 0) :
    ∃ n : ℕ, baseVal parameter ^ n < baseVal x := by
  refine ⟨(-x.intDegree).toNat + 1, ?_⟩
  rw [baseVal_parameter_powers, baseVal_eq_exp hx, WithZero.exp_lt_exp]
  omega

lemma baseVal_polynomial {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    baseVal (algebraMap _ Base p) = WithZero.exp (p.natDegree : ℤ) := by
  classical
  exact RatFunc.inftyValuation.polynomial (ZMod 2) hp

lemma baseVal_digit (x : Base) (hx : baseVal x ≤ 1) :
    ∃ a : ZMod 2, baseVal (x - RatFunc.C a) < 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact ⟨0, by simpa using h⟩
  refine ⟨1, ?_⟩
  rw [map_one]
  have hx0 : x ≠ 0 := by intro h0; simp [h0] at h
  let p := x.num
  let q := x.denom
  have hp : p ≠ 0 := by
    intro hp
    apply hx0
    rw [← x.num_div_denom]
    change algebraMap _ Base p / algebraMap _ Base q = 0
    simp [hp]
  have hq : q ≠ 0 := x.denom_ne_zero
  have hq0 : algebraMap _ Base q ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (ZMod 2)[X] Base).ne hq
  have hdiv : algebraMap _ Base p / algebraMap _ Base q = x := x.num_div_denom
  have heq : baseVal (algebraMap _ Base p) = baseVal (algebraMap _ Base q) := by
    rw [← hdiv, map_div₀] at h
    simpa only [one_mul] using (div_eq_iff ((_root_.map_ne_zero baseVal).2 hq0)).mp h
  have hdeg : p.natDegree = q.natDegree := by
    rw [baseVal_polynomial hp, baseVal_polynomial hq] at heq
    exact_mod_cast (WithZero.exp_injective heq)
  have hleading (f : (ZMod 2)[X]) (hf : f ≠ 0) : f.leadingCoeff = 1 := by
    have h0 := mt leadingCoeff_eq_zero.mp hf
    have h01 : f.leadingCoeff = 0 ∨ f.leadingCoeff = 1 := by
      generalize f.leadingCoeff = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact h01.resolve_left h0
  have hsub : x - 1 = algebraMap _ Base (p - q) / algebraMap _ Base q := by
    rw [← hdiv, map_sub]
    field_simp
  rw [hsub, map_div₀, div_lt_iff₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero baseVal).2 hq0)), one_mul]
  by_cases hpq : p - q = 0
  · simpa [hpq] using pos_iff_ne_zero.mpr ((_root_.map_ne_zero baseVal).2 hq0)
  · rw [baseVal_polynomial hpq, baseVal_polynomial hq, WithZero.exp_lt_exp]
    exact_mod_cast (natDegree_lt_iff_degree_lt hpq).mpr
      ((degree_sub_lt_left (by rw [degree_eq_natDegree hp, degree_eq_natDegree hq, hdeg])
        hp ((hleading p hp).trans (hleading q hq).symm)).trans_le
        (by rw [← hdeg]; exact degree_le_natDegree))

lemma algebraic_value_floor {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {x : L}
    (hx : x ≠ 0) (hi : IsIntegral K x) :
    ∃ a : K, a ≠ 0 ∧ v (algebraMap K L a) ≤ v x := by
  classical
  by_contra! h
  have h1 : v x < 1 := by simpa using h 1 one_ne_zero
  let p := minpoly K x
  have hc : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi hx
  have hc0 : v (algebraMap K L (p.coeff 0)) ≠ 0 :=
    (_root_.map_ne_zero v).2 ((_root_.map_ne_zero (algebraMap K L)).2 hc)
  have he : (∑ i ∈ Finset.range p.natDegree,
      algebraMap K L (p.coeff (i + 1)) * x ^ (i + 1)) + algebraMap K L (p.coeff 0) = 0 := by
    have hzero : (aeval x) p = 0 := minpoly.aeval K x
    simpa only [aeval_def, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one] using hzero
  have hterms : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap K L (p.coeff (i + 1)) * x ^ (i + 1)) <
      v (algebraMap K L (p.coeff 0)) := by
    apply v.map_sum_lt hc0
    intro i _
    by_cases hi0 : p.coeff (i + 1) = 0
    · simpa [hi0] using pos_iff_ne_zero.mpr hc0
    · have hlt := h (p.coeff 0 / p.coeff (i + 1)) (div_ne_zero hc hi0)
      rw [map_div₀, map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr
        ((_root_.map_ne_zero v).2 ((_root_.map_ne_zero (algebraMap K L)).2 hi0)))] at hlt
      rw [map_mul, map_pow, mul_comm]
      have hp : v x ^ (i + 1) ≤ v x := by
        rw [pow_succ]
        simpa only [one_mul] using mul_le_mul' (pow_le_one₀ zero_le h1.le : v x ^ i ≤ 1) (le_refl (v x))
      exact (mul_le_mul' hp le_rfl).trans_lt hlt
  rw [eq_neg_of_add_eq_zero_left he, v.map_neg] at hterms
  exact (lt_irrefl _) hterms

lemma extended_cofinal {L Γ : Type*} [Field L] [Algebra Base L]
    [Algebra.IsAlgebraic Base L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) [baseVal.HasExtension w] (x : L) (hx : x ≠ 0) :
    ∃ n : ℕ, w (algebraMap Base L parameter) ^ n < w x := by
  obtain ⟨a, ha, hax⟩ := algebraic_value_floor w hx
    ((Algebra.IsAlgebraic.isAlgebraic (R := Base) x).isIntegral)
  obtain ⟨n, hn⟩ := baseVal_cofinal a ha
  rw [← map_pow] at hn
  refine ⟨n, ?_⟩
  have h := (Valuation.HasExtension.val_map_lt_iff baseVal w (parameter ^ n) a).mpr hn
  simpa only [map_pow] using h.trans_le hax


section Separation

open Polynomial
open scoped BigOperators

lemma finite_small_polynomials (n : ℕ) :
    Finite {p : (ZMod 2)[X] // p ≠ 0 ∧ p.natDegree ≤ n} := by
  refine Finite.of_injective (fun (p : {p : (ZMod 2)[X] // p ≠ 0 ∧ p.natDegree ≤ n})
    (i : Fin (n+1)) => p.1.coeff i) ?_
  intro p q h
  apply Subtype.ext
  ext i
  by_cases hi : i < n+1
  · exact congrFun h ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by have := p.2.2; omega),
      coeff_eq_zero_of_natDegree_lt (by have := q.2.2; omega)]

lemma exists_high_degree (n : ℕ) :
    ∃ c : AlgebraicClosure (ZMod 2), c ≠ 0 ∧
      ∀ p : (ZMod 2)[X], p ≠ 0 → p.natDegree ≤ n → (aeval c) p ≠ 0 := by
  classical
  let C := AlgebraicClosure (ZMod 2)
  let Q := {p : (ZMod 2)[X] // p ≠ 0 ∧ p.natDegree ≤ n}
  let : Finite Q := finite_small_polynomials n
  let bad : Q → Set C := fun p => ↑((p.1.map (algebraMap (ZMod 2) C)).roots.toFinset)
  have hfinite : ({0} ∪ ⋃ p : Q, bad p : Set C).Finite :=
    (finite_singleton _).union (finite_iUnion fun p => Finset.finite_toSet _)
  obtain ⟨c, hc⟩ := hfinite.exists_notMem
  refine ⟨c, fun h => hc (Or.inl h), ?_⟩
  intro p hp hn he
  apply hc
  right
  apply mem_iUnion.mpr
  refine ⟨⟨p, hp, hn⟩, ?_⟩
  change c ∈ ((p.map (algebraMap (ZMod 2) C)).roots.toFinset : Set C)
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hp)]
  simpa only [IsRoot, aeval_def, eval₂_eq_eval_map] using he

lemma constant_valuation {C Γ : Type*} [Field C] [Algebra (ZMod 2) C]
    [Algebra.IsAlgebraic (ZMod 2) C] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation C Γ) (c : C) (hc : c ≠ 0) : v c = 1 := by
  have hlo (z : C) (hz : z ≠ 0) : 1 ≤ v z := by
    obtain ⟨a, ha, haz⟩ := algebraic_value_floor v hz
      ((Algebra.IsAlgebraic.isAlgebraic (R := ZMod 2) z).isIntegral)
    have ha1 : a = 1 := by
      fin_cases a
      · exact False.elim (ha rfl)
      · rfl
    simpa [ha1] using haz
  refine le_antisymm ?_ (hlo c hc)
  have hi := hlo c⁻¹ (inv_ne_zero hc)
  rw [v.map_inv] at hi
  exact (one_le_inv₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).2 hc))).mp hi

lemma valuation_pow_sub_lt_one {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) {a b : L}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a-b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show a ^ n * a - b ^ n * b =
      (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ha).trans_lt ih
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hb)).trans_lt h

-- If a constant could be approximated by the finite extension, the normalized
-- minimal polynomial of its approximant would reduce to a small-degree equation.
lemma separated_constant {L Γ : Type*} [Field L] [IsAlgClosed L] [Algebra Base L]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    [baseVal.HasExtension w] (B : IntermediateField Base L) [FiniteDimensional Base B] :
    ∃ a : L, w a = 1 ∧ ∀ y ∈ B, ¬ w (a-y) < 1 := by
  classical
  let Const := AlgebraicClosure (ZMod 2)
  let I : ZMod 2 →+* L := (algebraMap Base L).comp RatFunc.C
  let : Algebra (ZMod 2) L := I.toAlgebra
  let f : Const →ₐ[ZMod 2] L := IsAlgClosed.lift
  let d := Module.finrank Base B
  obtain ⟨c, hc0, hc⟩ := exists_high_degree d
  have hv (z : Const) (hz : z ≠ 0) : w (f z) = 1 :=
    constant_valuation (w.comap f.toRingHom) z hz
  have ha : w (f c) = 1 := hv c hc0
  refine ⟨f c, ha, ?_⟩
  intro y hy h
  let b : B := ⟨y, hy⟩
  let p := minpoly Base b
  have hyv : w y = 1 := by
    rw [← ha]
    apply w.map_eq_of_sub_lt
    rw [show y - f c = -(f c-y) by ring, w.map_neg, ha]
    exact h
  have hd : p.natDegree ≤ d := minpoly.natDegree_le b
  have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral b)
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (d+1))
    (fun i => baseVal (p.coeff i)) ⟨0, by simp⟩
  have hk0 : p.coeff k ≠ 0 := by
    intro hk0
    have hlt := hmax p.natDegree (Finset.mem_range.mpr (by omega))
    rw [hk0, map_zero, le_zero_iff] at hlt
    have hz : p.coeff p.natDegree = 0 := by
      by_contra hn
      exact ((_root_.map_ne_zero baseVal).2 hn) hlt
    exact hp (leadingCoeff_eq_zero.mp (coeff_natDegree (p := p) ▸ hz))
  let q : Base[X] := C ((p.coeff k)⁻¹) * p
  have hqk : q.coeff k = 1 := by
    rw [show q = Polynomial.C ((p.coeff k)⁻¹) * p by rfl, coeff_C_mul, inv_mul_cancel₀ hk0]
  have hqd : q.natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans hd
  have hq (i : ℕ) (hi : i ∈ Finset.range (d+1)) : baseVal (q.coeff i) ≤ 1 := by
    rw [show q = Polynomial.C ((p.coeff k)⁻¹) * p by rfl, coeff_C_mul, map_mul, baseVal.map_inv,
      ← div_eq_inv_mul, div_le_iff₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero baseVal).2 hk0)), one_mul]
    exact hmax i hi
  have hde (i : ℕ) : ∃ a : ZMod 2,
      i ∈ Finset.range (d+1) → baseVal (q.coeff i - RatFunc.C a) < 1 := by
    by_cases hi : i ∈ Finset.range (d+1)
    · obtain ⟨a, ha⟩ := baseVal_digit _ (hq i hi)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun he => False.elim (hi he)⟩
  choose digit hdigit using hde
  let Q : (ZMod 2)[X] := ∑ i ∈ Finset.range (d+1), monomial i (digit i)
  have hdk : digit k = 1 := by
    have he := hdigit k hk
    rw [hqk] at he
    generalize hdk : digit k = z at he
    fin_cases z
    · change baseVal (1 - RatFunc.C (0 : ZMod 2)) < 1 at he
      have hf : baseVal (1 : Base) < 1 := by simpa only [map_zero, sub_zero] using he
      rw [map_one] at hf
      exact (lt_irrefl _ hf).elim
    · rfl
  have hQcoeff (i : ℕ) : Q.coeff i = if i ∈ Finset.range (d+1) then digit i else 0 := by
    classical
    simp [Q, coeff_monomial, eq_comm]
  have hQ0 : Q ≠ 0 := by
    intro he
    have hh := hQcoeff k
    rw [he, coeff_zero, if_pos hk, hdk] at hh
    exact zero_ne_one hh
  have hQd : Q.natDegree ≤ d := by
    by_contra! hx
    have hh := hQcoeff Q.natDegree
    rw [if_neg (by simp only [Finset.mem_range]; omega), coeff_natDegree] at hh
    exact hQ0 (leadingCoeff_eq_zero.mp hh)
  have hqy : (Polynomial.aeval y) q = 0 := by
    have hp' : (Polynomial.aeval y) p = 0 := by
      rw [show y = B.val b by rfl, aeval_algHom_apply, show p = minpoly Base b by rfl,
        minpoly.aeval, map_zero]
    simp [q, hp']
  have hsumq : (∑ i ∈ Finset.range (d+1), algebraMap Base L (q.coeff i) * y ^ i) = 0 := by
    rw [aeval_def, eval₂_eq_sum_range] at hqy
    rw [← hqy]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hi; omega),
      map_zero, zero_mul]
  have hsum : w (∑ i ∈ Finset.range (d+1), I (digit i) * f c ^ i) < 1 := by
    rw [← sub_zero (∑ i ∈ Finset.range (d+1), I (digit i) * f c ^ i), ← hsumq,
      ← Finset.sum_sub_distrib]
    apply w.map_sum_lt one_ne_zero
    intro i hi
    have hcoeff : w (algebraMap Base L (q.coeff i) - I (digit i)) < 1 := by
      change w (algebraMap Base L (q.coeff i) - algebraMap Base L (RatFunc.C (digit i))) < 1
      rw [← map_sub]
      have he := (Valuation.HasExtension.val_map_lt_iff baseVal w
        (q.coeff i - RatFunc.C (digit i)) 1).2 (by simpa only [map_one] using hdigit i hi)
      simpa only [map_one] using he
    have hqcoeff : w (algebraMap Base L (q.coeff i)) ≤ 1 := by
      have he := (Valuation.HasExtension.val_map_le_iff baseVal w (q.coeff i) 1).2
        (by simpa only [map_one] using hq i hi)
      simpa only [map_one] using he
    rw [show I (digit i) * f c ^ i - algebraMap Base L (q.coeff i) * y ^ i =
        -(algebraMap Base L (q.coeff i) - I (digit i)) * f c ^ i +
        algebraMap Base L (q.coeff i) * (f c ^ i - y ^ i) by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, w.map_neg, map_pow, ha, one_pow, mul_one]
      exact hcoeff
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hqcoeff).trans_lt
        (valuation_pow_sub_lt_one w ha.le hyv.le h i)
  have he : f ((Polynomial.aeval c) Q) =
      ∑ i ∈ Finset.range (d+1), I (digit i) * f c ^ i := by
    rw [show Q = ∑ i ∈ Finset.range (d+1), monomial i (digit i) by rfl, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [aeval_monomial, map_mul, map_pow, AlgHom.commutes]
    rfl
  rw [← he, hv _ (hc Q hQ0 hQd)] at hsum
  exact (lt_irrefl _) hsum

end Separation


variable {A : Type*} [AddCommGroup A] (U : ℕ → AddSubgroup A)

-- The first subgroup missing an element determines its distance from zero.
noncomputable def gap (x : A) : ℝ := by
  classical
  exact if h : ∃ n, x ∉ U n then (1 / 2 : ℝ) ^ Nat.find h else 0

lemma gap_lt (hU : Antitone U) (x : A) (n : ℕ) :
    gap U x < (1 / 2 : ℝ) ^ n ↔ x ∈ U n := by
  classical
  unfold gap
  split
  · rename_i h
    rw [pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)]
    constructor
    · exact fun hn => Decidable.not_not.mp (Nat.find_min h hn)
    · intro hx
      by_contra! hn
      exact Nat.find_spec h (hU hn hx)
  · rename_i h
    simp only [not_exists, not_not] at h
    exact iff_of_true (by positivity) (h n)

lemma gap_nonneg (x : A) : 0 ≤ gap U x := by
  unfold gap
  split <;> positivity

lemma gap_eq_zero (hU : ∀ x, (∀ n, x ∈ U n) → x = 0) (x : A) :
    gap U x = 0 ↔ x = 0 := by
  classical
  unfold gap
  split
  · rename_i h
    have hp : 0 < (1 / 2 : ℝ) ^ Nat.find h := by positivity
    obtain ⟨n, hn⟩ := h
    exact iff_of_false hp.ne' (fun hx => hn (hx ▸ (U n).zero_mem))
  · rename_i h
    simpa using hU x (by simpa using h)

lemma gap_neg (x : A) : gap U (-x) = gap U x := by
  classical
  unfold gap
  have h : (∃ n, -x ∉ U n) ↔ ∃ n, x ∉ U n := by simp
  split <;> split
  · rename_i hp hn
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hp (by simpa using Nat.find_spec hn)
    · exact Nat.find_min' hn (by simpa using Nat.find_spec hp)
  · exact False.elim (‹¬ ∃ n, x ∉ U n› (h.mp ‹∃ n, -x ∉ U n›))
  · exact False.elim (‹¬ ∃ n, -x ∉ U n› (h.mpr ‹∃ n, x ∉ U n›))
  · rfl

lemma gap_add (hU : Antitone U) (x y : A) : gap U (x + y) ≤ max (gap U x) (gap U y) := by
  classical
  by_contra! h
  have he : ∃ n, x + y ∉ U n := by
    by_contra hn
    have hz : gap U (x + y) = 0 := dif_neg hn
    exact (not_lt_of_ge (le_max_of_le_left (gap_nonneg U x))) (hz ▸ h)
  have hd : gap U (x + y) = (1 / 2 : ℝ) ^ Nat.find he := dif_pos he
  rw [hd, max_lt_iff] at h
  exact Nat.find_spec he ((U _).add_mem ((gap_lt U hU x _).mp h.1) ((gap_lt U hU y _).mp h.2))

noncomputable def metric (hU : Antitone U) (hs : ∀ x, (∀ n, x ∈ U n) → x = 0) :
    MetricSpace A where
  dist x y := gap U (x - y)
  dist_self x := by simp [gap_eq_zero U hs]
  dist_comm x y := by rw [← neg_sub, gap_neg]
  dist_triangle x y z := by
    rw [← sub_add_sub_cancel x y z]
    exact (gap_add U hU _ _).trans (max_le
      (le_add_of_nonneg_right (gap_nonneg U _)) (le_add_of_nonneg_left (gap_nonneg U _)))
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((gap_eq_zero U hs _).mp h)

lemma geometric_small {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε := by
  exact exists_pow_lt_of_lt_one hε (by norm_num)


section Adic

variable {E : Type*} [Field E] (R : Subring E) (S : Subfield E) (t : E)

def scaled (n : ℕ) : AddSubgroup S where
  carrier := {x | (t ^ n)⁻¹ * (x : E) ∈ R}
  zero_mem' := by simpa using R.zero_mem
  add_mem' := by
    intro x y hx hy
    change (t ^ _)⁻¹ * ((x : E) + (y : E)) ∈ R
    rw [mul_add]
    exact R.add_mem hx hy
  neg_mem' := by
    intro x hx
    change (t ^ _)⁻¹ * -(x : E) ∈ R
    rw [mul_neg]
    exact R.neg_mem hx

variable (ht0 : t ≠ 0) (htR : t ∈ R)

include ht0 in
lemma scale_cancel (n : ℕ) (x : E) :
    t ^ n * ((t ^ n)⁻¹ * x) = x := by
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]

include ht0 htR in
lemma scaled_antitone : Antitone (scaled R S t) := by
  intro m n h x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  change (t ^ m)⁻¹ * (x : E) ∈ R
  have he : (t ^ m)⁻¹ * (x : E) = t ^ k * ((t ^ (m + k))⁻¹ * (x : E)) := by
    rw [pow_add, mul_inv_rev, ← mul_assoc (t ^ k), ← mul_assoc (t ^ k),
      mul_inv_cancel₀ (pow_ne_zero _ ht0), one_mul]
  rw [he]
  exact R.mul_mem (R.pow_mem htR _) hx

include ht0 in
lemma scaled_eq_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ)
    (hR : ∀ x ∈ R, v x ≤ 1)
    (hc : ∀ x : E, x ≠ 0 → ∃ n : ℕ, v t ^ n < v x)
    (x : S) (hx : ∀ n, x ∈ scaled R S t n) : x = 0 := by
  apply Subtype.ext
  by_contra h
  obtain ⟨n, hn⟩ := hc (x : E) h
  have he := hR _ (hx n)
  rw [v.map_mul, v.map_inv, v.map_pow] at he
  have hle : v (x : E) ≤ v t ^ n := by
    have hp : 0 < v t ^ n := pos_iff_ne_zero.mpr (pow_ne_zero _ ((map_ne_zero v).2 ht0))
    have h := mul_le_mul' (le_refl (v t ^ n)) he
    rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_one] at h
  exact (not_lt_of_ge hle) hn

include ht0 in
lemma scaled_mul_left (n k : ℕ) {a : E} {x : S}
    (ha : t ^ k * a ∈ R) (hx : x ∈ scaled R S t (n+k)) :
    (t ^ n)⁻¹ * (a * (x : E)) ∈ R := by
  have he : (t ^ n)⁻¹ * (a * (x : E)) =
      (t ^ k * a) * ((t ^ (n + k))⁻¹ * (x : E)) := by
    rw [pow_add]
    field_simp
  rw [he]
  exact R.mul_mem ha hx

lemma scaled_mul_mem (n : ℕ) {x y : S} (hx : x ∈ scaled R S t n)
    (hy : (y : E) ∈ R) :
    x * y ∈ scaled R S t n := by
  change (t ^ n)⁻¹ * ((x : E) * (y : E)) ∈ R
  rw [← mul_assoc]
  exact R.mul_mem hx hy

include ht0 htR in
lemma scaled_inv_shift (n k : ℕ) {x y : S}
    (hx : (x : E) ≠ 0) (hxk : t ^ k * (x : E)⁻¹ ∈ R)
    (hxy : y - x ∈ scaled R S t (n+2*k+1))
    (hinv : ∀ u : E, u ∈ R → 1 + t * u ≠ 0 ∧ (1 + t * u)⁻¹ ∈ R) :
    y⁻¹ - x⁻¹ ∈ scaled R S t n := by
  have hu : (t : E)⁻¹ * ((x : E)⁻¹ * ((y : E) - (x : E))) ∈ R := by
    have he : t⁻¹ * ((x : E)⁻¹ * ((y : E) - (x : E))) =
        t ^ (n+k) * ((t ^ k * (x : E)⁻¹) *
          ((t ^ (n+2*k+1))⁻¹ * ((y : E) - (x : E)))) := by
      rw [show n+2*k+1 = (n+k)+k+1 by omega, pow_succ, pow_add]
      rw [pow_add, pow_add]
      field_simp <;> ring
    rw [he]
    exact R.mul_mem (R.pow_mem htR _) (R.mul_mem hxk hxy)
  have hunit : 1 + (x : E)⁻¹ * ((y : E) - (x : E)) ≠ 0 ∧
      (1 + (x : E)⁻¹ * ((y : E) - (x : E)))⁻¹ ∈ R := by
    have h := hinv _ hu
    rwa [← mul_assoc, mul_inv_cancel₀ ht0, one_mul] at h
  have hy : (y : E) ≠ 0 := by
    intro hy
    apply hunit.1
    simp [hy, inv_mul_cancel₀ hx]
  change (t ^ n)⁻¹ * ((y : E)⁻¹ - (x : E)⁻¹) ∈ R
  have he : (t ^ n)⁻¹ * ((y : E)⁻¹ - (x : E)⁻¹) =
      -(((t ^ (n+2*k+1))⁻¹ * ((y : E) - (x : E))) *
        (t ^ k * (x : E)⁻¹) * (t ^ k * (x : E)⁻¹) * t *
        (1 + (x : E)⁻¹ * ((y : E) - (x : E)))⁻¹) := by
    rw [show 1 + (x : E)⁻¹ * ((y : E) - (x : E)) = (x : E)⁻¹ * (y : E) by
      rw [mul_sub, inv_mul_cancel₀ hx]; ring, show n+2*k+1 = (n+k)+k+1 by omega,
      pow_succ, pow_add, pow_add]
    field_simp
    <;> ring
  rw [he]
  exact R.neg_mem (R.mul_mem (R.mul_mem (R.mul_mem (R.mul_mem hxy hxk) hxk) htR) hunit.2)

end Adic

section AdicTopology

variable {E : Type*} [Field E] (R : Subring E) (S : Subfield E) (t : E)
variable [MetricSpace S]
variable (hball : ∀ (x y : S) (n : ℕ),
  dist x y < (1 / 2 : ℝ) ^ n ↔ x - y ∈ scaled R S t n)

include hball in
lemma adic_topological (ht0 : t ≠ 0) (htR : t ∈ R)
    (hS : ∀ x : S, ∃ k : ℕ, t ^ k * (x : E) ∈ R)
    (hinv : ∀ u : E, u ∈ R → 1 + t * u ≠ 0 ∧ (1 + t * u)⁻¹ ∈ R) :
    IsTopologicalDivisionRing S := by
  have ha := scaled_antitone R S t ht0 htR
  have h_add : Continuous (fun p : S × S => p.1 + p.2) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, y⟩
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := geometric_small hε
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, ?_⟩
    rintro ⟨x', y'⟩ hp
    rw [Prod.dist_eq, max_lt_iff] at hp
    apply lt_trans _ hn
    apply (hball _ _ _).mpr
    rw [add_sub_add_comm]
    exact (scaled R S t n).add_mem ((hball _ _ _).mp hp.1) ((hball _ _ _).mp hp.2)
  have h_neg : Continuous (fun x : S => -x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := geometric_small hε
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy => ?_⟩
    apply lt_trans _ hn
    apply (hball _ _ _).mpr
    rw [show -y - -x = -(y-x) by ring]
    exact (scaled R S t n).neg_mem ((hball _ _ _).mp hy)
  have h_mul : Continuous (fun p : S × S => p.1 * p.2) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, y⟩
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := geometric_small hε
    obtain ⟨k, hk⟩ := hS x
    obtain ⟨l, hl⟩ := hS y
    refine ⟨(1 / 2 : ℝ) ^ (n + k + l), by positivity, ?_⟩
    rintro ⟨x', y'⟩ hp
    rw [Prod.dist_eq, max_lt_iff] at hp
    have hx' := (hball _ _ _).mp hp.1
    have hy' := (hball _ _ _).mp hp.2
    apply lt_trans _ hn
    apply (hball _ _ _).mpr
    rw [show x' * y' - x * y = y * (x' - x) + x * (y' - y) + (x' - x) * (y' - y) by ring]
    apply (scaled R S t n).add_mem
    · apply (scaled R S t n).add_mem
      · exact scaled_mul_left R S t ht0 n l hl (ha (by omega) hx')
      · exact scaled_mul_left R S t ht0 n k hk (ha (by omega) hy')
    · apply scaled_mul_mem R S t n (ha (by omega) hx')
      have he := ha (show 0 ≤ n+k+l by omega) hy'
      change (t ^ (0 : ℕ))⁻¹ * ((y' : E) - (y : E)) ∈ R at he
      change (y' : E) - (y : E) ∈ R
      simpa only [pow_zero, inv_one, one_mul] using he
  have h_inv : ∀ x : S, x ≠ 0 → ContinuousAt Inv.inv x := by
    intro x hx
    have hx0 : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨k, hk⟩ := hS x⁻¹
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := geometric_small hε
    refine ⟨(1 / 2 : ℝ) ^ (n+2*k+1), by positivity, fun y hy => ?_⟩
    exact ((hball _ _ _).mpr
      (scaled_inv_shift R S t ht0 htR n k hx0 hk ((hball _ _ _).mp hy) hinv)).trans hn
  exact
    { continuous_add := h_add
      continuous_neg := h_neg
      continuous_mul := h_mul
      continuousAt_inv₀ := h_inv }

end AdicTopology

section ValuedTopology

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]
variable (t : E)

lemma closed_cosets (A : Set E) (r : E) (hr : r ≠ 0) :
    IsClosed {x : E | ∃ a ∈ A, Valued.v (x-a) ≤ Valued.v r} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let v : Valuation E Γ := Valued.v
  have hr0 : v.restrict r ≠ 0 := (map_ne_zero v.restrict).2 hr
  apply Valued.mem_nhds.mpr
  refine ⟨Units.mk0 (Valued.v.restrict r) hr0, ?_⟩
  intro y hy hy'
  obtain ⟨a, ha, hya⟩ := hy'
  apply hx
  refine ⟨a, ha, ?_⟩
  have hyx : Valued.v (y-x) < Valued.v r := (Valued.v.restrict_lt_iff).mp hy
  rw [show x-a = (y-a) - (y-x) by ring]
  exact (Valued.v.map_sub _ _).trans (max_le hya hyx.le)

lemma closed_bound (r : E) (hr : r ≠ 0) : IsClosed {x : E | Valued.v x ≤ Valued.v r} := by
  simpa only [mem_singleton_iff, exists_eq_left, sub_zero] using
    (closed_cosets ({0} : Set E) r hr)

variable (hc : ∀ x : E, x ≠ 0 → ∃ n : ℕ, Valued.v t ^ n < Valued.v x)

include hc in
-- Powers of the parameter form a cofinal sequence of valuation radii.
lemma coarse_cauchy {f : ℕ → E}
    (hf : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, Valued.v (f m - f k) ≤ Valued.v t ^ n) :
    CauchySeq f := by
  apply (Valued.hasBasis_uniformity E Γ).cauchySeq_iff.mpr
  intro γ _
  obtain ⟨x, hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (MonoidWithZeroHom.ofClass (Valued.v : Valuation E Γ)) (γ : _)
  change Valued.v.restrict x = γ at hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact Units.ne_zero γ hx.symm
  obtain ⟨n, hn⟩ := hc x hx0
  obtain ⟨N, hN⟩ := hf n
  refine ⟨N, fun m hm k hk => ?_⟩
  change Valued.v.restrict (f k - f m) < γ
  rw [← hx, Valued.v.restrict_lt_iff]
  exact (hN k hk m hm).trans_lt hn

include hc in
lemma coarse_tendsto {f : ℕ → E} {x : E}
    (hf : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, Valued.v (f m - x) ≤ Valued.v t ^ n) :
    Tendsto f atTop (𝓝 x) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  obtain ⟨z, hz⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (MonoidWithZeroHom.ofClass (Valued.v : Valuation E Γ)) (γ : _)
  change Valued.v.restrict z = γ at hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact Units.ne_zero γ hz.symm
  obtain ⟨n, hn⟩ := hc z hz0
  obtain ⟨N, hN⟩ := hf n
  filter_upwards [eventually_ge_atTop N] with m hm
  apply hγ
  change Valued.v.restrict (f m - x) < γ
  rw [← hz, Valued.v.restrict_lt_iff]
  exact (hN m hm).trans_lt hn

variable (R : Subring E) (S : Subfield E) [metricS : MetricSpace S]
variable (hball : ∀ (x y : S) (n : ℕ),
  dist x y < (1 / 2 : ℝ) ^ n ↔ x - y ∈ scaled R S t n)
variable (ht0 : t ≠ 0)
variable (hR : ∀ x ∈ R, Valued.v x ≤ 1)

include ht0 hR in
lemma scaled_bound (x : S) (n : ℕ) (hx : x ∈ scaled R S t n) :
    Valued.v (x : E) ≤ Valued.v t ^ n := by
  have h := hR _ hx
  rw [Valued.v.map_mul, Valued.v.map_inv, Valued.v.map_pow] at h
  have he := mul_le_mul' (le_refl (Valued.v t ^ n)) h
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ((map_ne_zero (Valued.v : Valuation E Γ)).2 ht0)), one_mul,
    mul_one] at he

include ht0 hR hc hball in
lemma adic_coarse_tendsto {f : ℕ → S} {x : S}
    (hf : Tendsto f atTop (@nhds S metricS.toUniformSpace.toTopologicalSpace x)) :
    Tendsto (fun n => (f n : E)) atTop (𝓝 (x : E)) := by
  apply coarse_tendsto t hc
  intro n
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf ((1 / 2 : ℝ) ^ n) (by positivity)
  exact ⟨N, fun m hm => scaled_bound t R S ht0 hR _ _ ((hball _ _ _).mp (hN m hm))⟩

include ht0 hR hc hball in
-- Limits in the ordinary valued field preserve all the refined Cauchy bounds.
lemma adic_complete [CompleteSpace E] (hClosed : IsClosed (R : Set E))
    (hRS : ∀ x ∈ R, x ∈ S) :
    @CompleteSpace S metricS.toUniformSpace := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hFine : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, f m - f k ∈ scaled R S t n := by
    intro n
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ((1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨N, fun m hm k hk => (hball _ _ _).mp (hN m hm k hk)⟩
  have hC : CauchySeq (fun k => (f k : E)) := by
    apply coarse_cauchy t hc
    intro n
    obtain ⟨N, hN⟩ := hFine n
    exact ⟨N, fun m hm k hk => scaled_bound t R S ht0 hR _ _ (hN m hm k hk)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hlimit (n : ℕ) : ∃ N : ℕ, ∀ m ≥ N, (t ^ n)⁻¹ * ((f m : E) - x) ∈ R := by
    obtain ⟨N, hN⟩ := hFine n
    refine ⟨N, fun m hm => ?_⟩
    apply hClosed.mem_of_tendsto (f := fun k => (t ^ n)⁻¹ * ((f m : E) - (f k : E)))
      (by exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hx))
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hN m hm k hk
  obtain ⟨N, hN⟩ := hlimit 0
  have hNx : (f N : E) - x ∈ R := by simpa only [pow_zero, inv_one, one_mul] using hN N le_rfl
  have hXS : x ∈ S := by
    simpa only [sub_sub_cancel] using S.sub_mem (f N).2 (hRS _ hNx)
  refine ⟨⟨x, hXS⟩, Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  obtain ⟨n, hn⟩ := geometric_small hε
  obtain ⟨M, hM⟩ := hlimit n
  exact ⟨M, fun m hm => ((hball _ _ _).mpr (hM m hm)).trans hn⟩

end ValuedTopology


section Refined

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation E Γ) (t : E) (A : ℕ → Subfield E)

-- The approximation error at stage j has valuation at most that of t^(3*j).
def restricted (ht : v t ≤ 1) : Subring E where
  carrier := {x | v x ≤ 1 ∧ ∀ j, ∃ a ∈ A j, v (x - a) ≤ v t ^ (3 * j)}
  zero_mem' := ⟨by simp, fun j => ⟨0, (A j).zero_mem, by simp⟩⟩
  one_mem' := ⟨by simp, fun j => ⟨1, (A j).one_mem, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨(v.map_add x y).trans (max_le hx hy), fun j => ?_⟩
    obtain ⟨a, ha, hxa⟩ := hx' j
    obtain ⟨b, hb, hyb⟩ := hy' j
    refine ⟨a + b, (A j).add_mem ha hb, ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hxa hyb)
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨by simpa using hx, fun j => ?_⟩
    obtain ⟨a, ha, hxa⟩ := hx' j
    exact ⟨-a, (A j).neg_mem ha, by rw [show -x - -a = -(x-a) by ring, v.map_neg]; exact hxa⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨by simpa only [map_mul, mul_one] using mul_le_mul' hx hy, fun j => ?_⟩
    obtain ⟨a, ha, hxa⟩ := hx' j
    obtain ⟨b, hb, hyb⟩ := hy' j
    refine ⟨a * b, (A j).mul_mem ha hb, ?_⟩
    have hap : v a ≤ 1 := by
      rw [show a = x - (x - a) by ring]
      exact (v.map_sub _ _).trans (max_le hx (hxa.trans (pow_le_one₀ zero_le ht)))
    rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · simpa only [map_mul, mul_one] using mul_le_mul' hxa hy
    · simpa only [map_mul, one_mul] using mul_le_mul' hap hyb


variable (ht : v t < 1) (ht0 : v t ≠ 0)
    (htA : ∀ j, t ∈ A j)
    (hc : ∀ x : E, x ≠ 0 → ∃ n : ℕ, v t ^ n < v x)

include htA in
lemma t_mem_restricted : t ∈ restricted v t A ht.le :=
  ⟨ht.le, fun j => ⟨t, htA j, by simp⟩⟩

include ht0 htA hc in
lemma restricted_inverse_mul (x : E) (hx : x ≠ 0)
    (hxR : x ∈ restricted v t A ht.le) :
    ∃ n : ℕ, t ^ n * x⁻¹ ∈ restricted v t A ht.le := by
  obtain ⟨m, hm⟩ := hc x hx
  have hm0 : v t ^ m ≠ 0 := pow_ne_zero _ ht0
  have hxi : (v x)⁻¹ ≤ (v t ^ m)⁻¹ :=
    inv_anti₀ (pos_iff_ne_zero.mpr hm0) hm.le
  have hmul : v t ^ (2 * m) * (v x)⁻¹ ≤ v t ^ m := by
    calc
      _ ≤ v t ^ (2 * m) * (v t ^ m)⁻¹ := mul_le_mul' le_rfl hxi
      _ = _ := by rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ hm0, mul_one]
  refine ⟨2 * m, ⟨?_, fun j => ?_⟩⟩
  · simpa only [map_mul, map_pow, v.map_inv] using hmul.trans (pow_le_one₀ zero_le ht.le)
  by_cases hj : 3 * j < m
  · refine ⟨0, (A j).zero_mem, ?_⟩
    rw [sub_zero, map_mul, map_pow, v.map_inv]
    exact hmul.trans ((pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr ht0) ht).2 hj.le)
  · obtain ⟨a, ha, hxa⟩ := hxR.2 j
    have hxa' : v (x - a) < v x := hxa.trans_lt
      (((pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr ht0) ht).2 (by omega)).trans_lt hm)
    have hva : v a = v x := v.map_eq_of_sub_lt
      (by rw [show a - x = -(x - a) by ring, v.map_neg]; exact hxa')
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at hva
      exact (ne_of_gt (lt_of_le_of_lt zero_le hm)) hva.symm
    refine ⟨t ^ (2 * m) * a⁻¹, (A j).mul_mem ((A j).pow_mem (htA j) _) ((A j).inv_mem ha), ?_⟩
    have he : t ^ (2 * m) * x⁻¹ - t ^ (2 * m) * a⁻¹ =
        (t ^ (2 * m) * x⁻¹) * a⁻¹ * (a - x) := by field_simp
    rw [he, map_mul, map_mul, map_mul, map_pow, v.map_inv, v.map_inv, hva,
      show a - x = -(x - a) by ring, v.map_neg]
    have hb : v t ^ (2 * m) * (v x)⁻¹ * (v x)⁻¹ ≤ 1 := by
      calc
        _ ≤ v t ^ m * (v x)⁻¹ := mul_le_mul' hmul le_rfl
        _ ≤ v t ^ m * (v t ^ m)⁻¹ := mul_le_mul' le_rfl hxi
        _ = 1 := mul_inv_cancel₀ hm0
    simpa only [one_mul] using mul_le_mul' hb hxa

include ht0 htA hc in
-- Inverting the parameter yields a subfield of the ordinary valued completion.
def refinedField : Subfield E where
  carrier := {x | ∃ n : ℕ, t ^ n * x ∈ restricted v t A ht.le}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_add, show t ^ m * t ^ n * x = t ^ n * (t ^ m * x) by ring, mul_assoc]
    exact (restricted v t A ht.le).add_mem
      ((restricted v t A ht.le).mul_mem ((restricted v t A ht.le).pow_mem
        (t_mem_restricted v t A ht htA) _) hm)
      ((restricted v t A ht.le).mul_mem ((restricted v t A ht.le).pow_mem
        (t_mem_restricted v t A ht htA) _) hn)
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by simpa only [mul_neg] using (restricted v t A ht.le).neg_mem hn⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, show t ^ m * t ^ n * (x * y) = (t ^ m * x) * (t ^ n * y) by ring]
    exact (restricted v t A ht.le).mul_mem hm hn
  inv_mem' := by
    rintro x ⟨m, hm⟩
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have ht' : t ≠ 0 := fun he => ht0 (he ▸ map_zero v)
    obtain ⟨k, hk⟩ := restricted_inverse_mul v t A ht ht0 htA hc _ (mul_ne_zero (pow_ne_zero _ ht') hx) hm
    refine ⟨k, ?_⟩
    have he : t ^ m * (t ^ k * (t ^ m * x)⁻¹) = t ^ k * x⁻¹ := by field_simp
    rw [← he]
    exact (restricted v t A ht.le).mul_mem ((restricted v t A ht.le).pow_mem
      (t_mem_restricted v t A ht htA) _) hk

lemma mem_refinedField_of_stage (x : E) (j : ℕ) (hx : x ∈ A j)
    (hA : Monotone A) : x ∈ refinedField v t A ht ht0 htA hc := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact (refinedField v t A ht ht0 htA hc).zero_mem
  obtain ⟨m, hm⟩ := hc x⁻¹ (inv_ne_zero hx0)
  rw [v.map_inv] at hm
  have hbound : v t ^ m * v x ≤ 1 := by
    calc
      _ ≤ (v x)⁻¹ * v x := mul_le_mul' hm.le le_rfl
      _ = 1 := inv_mul_cancel₀ ((map_ne_zero v).2 hx0)
  refine ⟨m + 3 * j, ⟨?_, fun i => ?_⟩⟩
  · rw [map_mul, map_pow, pow_add, mul_comm (v t ^ m), mul_assoc]
    exact (mul_le_of_le_one_right' hbound).trans (pow_le_one₀ zero_le ht.le)
  by_cases hij : j ≤ i
  · refine ⟨t ^ (m + 3 * j) * x, (A i).mul_mem ((A i).pow_mem (htA i) _) (hA hij hx), ?_⟩
    rw [sub_self, map_zero]
    exact zero_le
  · refine ⟨0, (A i).zero_mem, ?_⟩
    rw [sub_zero, map_mul, map_pow, pow_add, mul_comm (v t ^ m), mul_assoc]
    exact ((mul_le_of_le_one_right' hbound) : v t ^ (3 * j) * (v t ^ m * v x) ≤
      v t ^ (3 * j)).trans
        ((pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr ht0) ht).2 (by omega))

end Refined


section Witness

open scoped BigOperators

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]
    (t : E) (A : ℕ → Subfield E)

lemma restricted_closed (ht : Valued.v t < 1) (ht0 : t ≠ 0) :
    IsClosed (restricted Valued.v t A ht.le : Set E) := by
  have h : (restricted Valued.v t A ht.le : Set E) =
      {x : E | Valued.v x ≤ Valued.v (1 : E)} ∩
        ⋂ j : ℕ, {x : E | ∃ a ∈ A j, Valued.v (x-a) ≤ Valued.v (t ^ (3*j))} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, map_one, map_pow]
    rfl
  rw [h]
  exact (closed_bound 1 one_ne_zero).inter
    (isClosed_iInter fun j => closed_cosets (A j : Set E) _ (pow_ne_zero _ ht0))

lemma restricted_unit (ht : Valued.v t < 1) (htA : ∀ j, t ∈ A j)
    (u : E) (hu : u ∈ restricted Valued.v t A ht.le) :
    1 + t * u ≠ 0 ∧ (1+t*u)⁻¹ ∈ restricted Valued.v t A ht.le := by
  let v : Valuation E Γ := Valued.v
  have htu : v (t*u) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hu.1).trans_lt ht
  have hU : v (1+t*u) = 1 := by
    have he : v (t*u) < v 1 := by simpa only [map_one] using htu
    simpa only [map_one] using v.map_add_eq_of_lt_left he
  have hU0 : 1+t*u ≠ 0 := by intro h; rw [h, map_zero] at hU; exact zero_ne_one hU
  refine ⟨hU0, ⟨by rw [v.map_inv, hU, inv_one], fun j => ?_⟩⟩
  obtain ⟨a, ha, hxa⟩ := hu.2 j
  have hav : v a ≤ 1 := by
    rw [show a = u - (u-a) by ring]
    exact (v.map_sub _ _).trans (max_le hu.1 (hxa.trans (pow_le_one₀ zero_le ht.le)))
  have hA : v (1+t*a) = 1 := by
    have he : v (t*a) < v 1 := by
      rw [map_one, map_mul]
      exact (mul_le_of_le_one_right' hav).trans_lt ht
    simpa only [map_one] using v.map_add_eq_of_lt_left he
  have hA0 : 1+t*a ≠ 0 := by intro h; rw [h, map_zero] at hA; exact zero_ne_one hA
  refine ⟨(1+t*a)⁻¹, (A j).inv_mem ((A j).add_mem (A j).one_mem ((A j).mul_mem (htA j) ha)), ?_⟩
  change v ((1+t*u)⁻¹ - (1+t*a)⁻¹) ≤ v t ^ (3*j)
  have he : (1+t*u)⁻¹ - (1+t*a)⁻¹ =
      (1+t*u)⁻¹ * (1+t*a)⁻¹ * (-(t*(u-a))) := by field_simp <;> ring
  rw [he, map_mul, map_mul, v.map_inv, v.map_inv, hU, hA, inv_one, one_mul, one_mul,
    v.map_neg, map_mul]
  exact (mul_le_of_le_one_left' ht.le).trans hxa

lemma partial_from {G : Type*} [AddCommGroup G] (B : AddSubgroup G) (f : ℕ → G)
    {N : ℕ} (hf : ∀ i ≥ N, f i ∈ B) :
    ∀ m ≥ N, (∑ i ∈ Finset.range m, f i) - (∑ i ∈ Finset.range N, f i) ∈ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa only [sub_self] using B.zero_mem
  | succ m hm ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    exact B.add_mem ih (hf m hm)

lemma partial_diff {G : Type*} [AddCommGroup G] (B : AddSubgroup G) (f : ℕ → G)
    {N : ℕ} (hf : ∀ i ≥ N, f i ∈ B) (m k : ℕ) (hm : N ≤ m) (hk : N ≤ k) :
    (∑ i ∈ Finset.range m, f i) - (∑ i ∈ Finset.range k, f i) ∈ B := by
  have h := B.sub_mem (partial_from B f hf m hm) (partial_from B f hf k hk)
  rwa [sub_sub_sub_cancel_right] at h

def valuationBound (v : Valuation E Γ) (g : Γ) : AddSubgroup E where
  carrier := {x | v x ≤ g}
  zero_mem' := by change v 0 ≤ g; rw [map_zero]; exact zero_le
  add_mem' := fun {x y} hx hy => (v.map_add x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by change v (-x) ≤ g; rwa [v.map_neg]

lemma counterexample_series [CompleteSpace E] [ExpChar E 2]
    (ht : Valued.v t < 1) (ht0 : t ≠ 0) (htA : ∀ j, t ∈ A j)
    (hc : ∀ x : E, x ≠ 0 → ∃ n : ℕ, Valued.v t ^ n < Valued.v x)
    (hA : Monotone A) (α : ℕ → E)
    (hα : ∀ j, α j ∈ A (j+1) ∧ Valued.v (α j) = 1 ∧ ∀ a ∈ A j, ¬ Valued.v (α j-a) < 1) :
    let v : Valuation E Γ := Valued.v
    let S := refinedField v t A ht ((map_ne_zero v).2 ht0) htA hc
    ∃ r : E, r ∉ S ∧ ∃ hsq : r ^ 2 ∈ S,
      ∃ f : ℕ → S, (∀ n, ∃ j, (f n : E) ∈ A j) ∧
        Tendsto f atTop (@nhds S
          (metric (scaled (restricted v t A ht.le) S t)
            (scaled_antitone _ _ t ht0 (t_mem_restricted v t A ht htA))
            (scaled_eq_zero _ _ t ht0 v (fun _ hx => hx.1) hc)).toUniformSpace.toTopologicalSpace
          (⟨r ^ 2, hsq⟩ : S)) := by
  classical
  let v : Valuation E Γ := Valued.v
  let c := v t
  have hc0 : c ≠ 0 := (map_ne_zero v).2 ht0
  let R := restricted v t A ht.le
  let S := refinedField v t A ht hc0 htA hc
  have htR : t ∈ R := t_mem_restricted v t A ht htA
  have hRS (x : E) (hx : x ∈ R) : x ∈ S := ⟨0, by simpa only [pow_zero, one_mul] using hx⟩
  let U := scaled R S t
  let m := metric U (scaled_antitone R S t ht0 htR)
    (scaled_eq_zero R S t ht0 v (fun _ hx => hx.1) hc)
  letI : MetricSpace S := m
  letI : UniformSpace S := m.toUniformSpace
  letI : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
  have hball (x y : S) (n : ℕ) : dist x y < (1 / 2 : ℝ) ^ n ↔ x-y ∈ U n :=
    gap_lt U (scaled_antitone R S t ht0 htR) _ _
  letI : CompleteSpace S :=
    adic_complete t hc R S hball ht0 (fun _ hx => hx.1) (restricted_closed t A ht ht0) hRS
  -- The unsquared series converges in the ordinary valued topology.
  let a : ℕ → E := fun j => t ^ (2*j) * α j
  have hAterm (j i : ℕ) (hi : i < j) : a i ∈ A j :=
    (A j).mul_mem ((A j).pow_mem (htA j) _) (hA (by omega) (hα i).1)
  have hva (i : ℕ) : v (a i) = c ^ (2*i) := by
    have hi : v (α i) = 1 := (hα i).2.1
    simp only [a, c, map_mul, map_pow, hi, mul_one]
  let p : ℕ → E := fun n => ∑ i ∈ Finset.range n, a i
  have hPA (j : ℕ) : p j ∈ A j :=
    (A j).sum_mem fun i hi => hAterm j i (Finset.mem_range.mp hi)
  have hPC : CauchySeq p := by
    apply coarse_cauchy t hc
    intro n
    refine ⟨n, fun m hm k hk => ?_⟩
    exact partial_diff (valuationBound v (c^n)) a
      (fun i hi => (hva i).le.trans
        ((pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hc0) ht).2 (by omega)))
      m k hm hk
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hPC
  have hTail (j : ℕ) : v (r-p (j+1)) ≤ c ^ (2*(j+1)) := by
    have hClosed := closed_bound (t ^ (2*(j+1))) (pow_ne_zero _ ht0)
    have hlim : r - p (j+1) ∈ {x : E | v x ≤ v (t ^ (2*(j+1)))} := by
      apply hClosed.mem_of_tendsto (hr.sub (tendsto_const_nhds (x := p (j+1))))
      filter_upwards [eventually_ge_atTop (j+1)] with n hn
      change v (p n - p (j+1)) ≤ v (t ^ (2*(j+1)))
      rw [map_pow]
      exact partial_from (valuationBound v (c^(2*(j+1)))) a
        (fun i hi => (hva i).le.trans
          ((pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hc0) ht).2 (by omega)))
        n hn
    exact (by simpa only [mem_ofPred_eq, map_pow] using hlim)
  -- A refined approximation of the limit would recover a forbidden approximation of α j.
  have hrNot : r ∉ S := by
    rintro ⟨k, hk⟩
    let j := k+1
    obtain ⟨b, hb, hbr⟩ := hk.2 j
    let x := (t ^ (k + 2*j))⁻¹ * (b-t^k*p j)
    have hx : x ∈ A j :=
      (A j).mul_mem ((A j).inv_mem ((A j).pow_mem (htA j) _))
        ((A j).sub_mem hb ((A j).mul_mem ((A j).pow_mem (htA j) _) (hPA j)))
    apply (hα j).2.2 x hx
    have hstep : p (j+1) = p j + t ^ (2*j) * α j := Finset.sum_range_succ _ _
    have he : t ^ (k+2*j) * (α j-x) = (t^k*r-b) - t^k*(r-p (j+1)) := by
      rw [mul_sub, show t ^ (k+2*j) * x = b-t^k*p j from
        scale_cancel t ht0 (k+2*j) _, hstep, pow_add]
      ring
    have hv : v (t ^ (k+2*j) * (α j-x)) < c ^ (k+2*j) := by
      rw [he]
      apply (v.map_sub _ _).trans_lt
      apply max_lt
      · exact hbr.trans_lt (pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr hc0) ht (by
          dsimp [j]; omega))
      · rw [map_mul, map_pow]
        apply (mul_le_mul' le_rfl (hTail j)).trans_lt
        change c ^ k * c ^ (2 * (j+1)) < c ^ (k+2*j)
        rw [← pow_add]
        exact pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr hc0) ht (by omega)
    rw [map_mul, map_pow] at hv
    have hp0 : 0 < c ^ (k+2*j) := pos_iff_ne_zero.mpr (pow_ne_zero _ hc0)
    have hh : c ^ (k+2*j) * v (α j-x) < c ^ (k+2*j) * 1 := by rwa [mul_one]
    exact (mul_lt_mul_iff_right₀ hp0).mp hh
  let aS : ℕ → S := fun i =>
    ⟨a i, mem_refinedField_of_stage v t A ht hc0 htA hc (a i) (i+1)
      (hAterm _ _ (Nat.lt_succ_self _)) hA⟩
  -- Squaring doubles the valuation exponent and makes the partial sums Cauchy
  -- in the refined metric. Their ordinary limit identifies the square.
  let f : ℕ → S := fun n => ∑ i ∈ Finset.range n, aS i ^ 2
  have hfA (n : ℕ) : (f n : E) ∈ A n := by
    change (S.subtype (f n)) ∈ A n
    rw [show S.subtype (f n) = ∑ i ∈ Finset.range n, a i ^ 2 by simp [f, aS]]
    exact (A n).sum_mem fun i hi => (A n).pow_mem (hAterm _ _ (Finset.mem_range.mp hi)) _
  have hterm (n i : ℕ) (hi : n ≤ i) : aS i ^ 2 ∈ U n := by
    change (t ^ n)⁻¹ * a i ^ 2 ∈ R
    have hv : v ((t ^ n)⁻¹ * a i ^ 2) = c ^ (4*i-n) := by
      rw [map_mul, v.map_inv, map_pow, map_pow, hva, ← pow_mul, show 2*i*2 = 4*i by omega]
      have hsplit : c ^ (4*i) = c ^ n * c ^ (4*i-n) := by
        rw [← pow_add, show n + (4*i-n) = 4*i by omega]
      change (c ^ n)⁻¹ * c ^ (4*i) = c ^ (4*i-n)
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc0), one_mul]
    refine ⟨hv.le.trans (pow_le_one₀ zero_le ht.le), fun j => ?_⟩
    by_cases hj : i < j
    · refine ⟨(t ^ n)⁻¹ * a i ^ 2, (A j).mul_mem ((A j).inv_mem ((A j).pow_mem (htA j) n))
          ((A j).pow_mem (hAterm j i hj) 2), ?_⟩
      rw [sub_self, map_zero]
      exact zero_le
    · refine ⟨0, (A j).zero_mem, ?_⟩
      rw [sub_zero, hv]
      exact (pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hc0) ht).2 (by omega)
  have hfC : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := geometric_small hε
    exact ⟨n, fun m hm k hk =>
      ((hball _ _ _).mpr (partial_diff (U n) _ (hterm n) m k hm hk)).trans hn⟩
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hfC
  have hcoarse := adic_coarse_tendsto t hc R S hball ht0 (fun _ hx => hx.1) hs
  have hsEq : (s : E) = r ^ 2 := by
    apply tendsto_nhds_unique hcoarse
    have hp2 := hr.pow 2
    have hpow (n : ℕ) : (f n : E) = p n ^ 2 := by
      change S.subtype (f n) = p n ^ 2
      simp only [f, map_sum, map_pow]
      change (∑ i ∈ Finset.range n, a i ^ 2) = (∑ i ∈ Finset.range n, a i) ^ 2
      simpa only [frobenius_def] using (map_sum (frobenius E 2) a (Finset.range n)).symm
    simpa only [hpow] using hp2
  have hrs : r ^ 2 ∈ S := hsEq ▸ s.2
  have he : (⟨r ^ 2, hrs⟩ : S) = s := Subtype.ext hsEq.symm
  exact ⟨r, hrNot, hrs, f, fun n => ⟨n, hfA n⟩, by simpa only [he] using hs⟩

end Witness


end Mo389220

namespace Mo389220

universe u

def Counterexample : Prop :=
  ∃ (F : Type u) (field : Field F) (m : MetricSpace F),
    letI := field
    letI := m
    CompleteSpace F ∧ IsTopologicalDivisionRing F ∧
      (∀ x y z : F, dist (x+z) (y+z) = dist x y) ∧
      ∃ F₁ : Subfield F, IsAlgClosed F₁ ∧ Dense (F₁ : Set F) ∧ ¬ IsAlgClosed F

lemma subfield_topological {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] (S : Subfield F) : IsTopologicalDivisionRing S := by
  have hc : Continuous (fun x : S => (x : F)) := continuous_subtype_val
  exact
    { continuous_add := (hc.fst'.add hc.snd').subtype_mk _
      continuous_mul := (hc.fst'.mul hc.snd').subtype_mk _
      continuous_neg := hc.neg.subtype_mk _
      continuousAt_inv₀ := by
        intro x hx
        have hval : IsInducing (fun z : S => (z : F)) := ⟨rfl⟩
        apply hval.continuousAt_iff.mpr
        exact hc.continuousAt.inv₀ (fun h => hx (Subtype.ext h)) }

lemma build_counterexample {L E : Type u} {Γ : Type*} [Field L] [IsAlgClosed L]
    [Field E] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ] [CompleteSpace E] [ExpChar E 2]
    (ι : L →+* E) (t : E) (A : ℕ → Subfield E)
    (ht : Valued.v t < 1) (ht0 : t ≠ 0) (htA : ∀ j, t ∈ A j)
    (hc : ∀ x : E, x ≠ 0 → ∃ n : ℕ, Valued.v t ^ n < Valued.v x)
    (hA : Monotone A) (α : ℕ → E)
    (hα : ∀ j, α j ∈ A (j+1) ∧ Valued.v (α j) = 1 ∧ ∀ a ∈ A j, ¬ Valued.v (α j-a) < 1)
    (hAL : ∀ j, A j ≤ ι.fieldRange) (hLA : ∀ x : L, ∃ n, ι x ∈ A n) :
    Counterexample.{u} := by
  classical
  let v : Valuation E Γ := Valued.v
  let R := restricted v t A ht.le
  let S := refinedField v t A ht ((map_ne_zero v).2 ht0) htA hc
  have htR : t ∈ R := t_mem_restricted v t A ht htA
  have hRS (x : E) (hx : x ∈ R) : x ∈ S := ⟨0, by simpa only [pow_zero, one_mul] using hx⟩
  let U := scaled R S t
  let m := metric U (scaled_antitone R S t ht0 htR)
    (scaled_eq_zero R S t ht0 v (fun _ hx => hx.1) hc)
  letI : MetricSpace S := m
  letI : UniformSpace S := m.toUniformSpace
  letI : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
  have hball (x y : S) (n : ℕ) : dist x y < (1 / 2 : ℝ) ^ n ↔ x-y ∈ U n :=
    gap_lt U (scaled_antitone R S t ht0 htR) _ _
  letI : IsTopologicalDivisionRing S := adic_topological R S t hball ht0 htR
    (fun x => x.2) (restricted_unit t A ht htA)
  letI : CompleteSpace S := adic_complete t hc R S hball ht0 (fun _ hx => hx.1)
    (restricted_closed t A ht ht0) hRS
  have hS (x : L) : ι x ∈ S := by
    obtain ⟨n, hn⟩ := hLA x
    exact mem_refinedField_of_stage v t A ht ((map_ne_zero v).2 ht0) htA hc _ n hn hA
  let j : L →+* S := ι.codRestrict S.toSubring hS
  let D := j.fieldRange
  -- The closed subfield generated by the limit process contains the dense copy of L.
  let F := D.topologicalClosure
  letI : IsClosed (F : Set S) := D.isClosed_topologicalClosure
  letI : CompleteSpace F := IsClosed.completeSpace_coe
  letI : IsTopologicalDivisionRing F := subfield_topological F
  let j' : L →+* F := j.codRestrict F.toSubring (fun x =>
    D.le_topologicalClosure (RingHom.mem_fieldRange.mpr ⟨x, rfl⟩))
  let F₁ := j'.fieldRange
  let j₁ : L →+* F₁ := j'.codRestrict F₁.toSubring (fun x =>
    RingHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  have hj₁ : Function.Surjective j₁ := fun x => by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp x.2
    exact ⟨y, Subtype.ext hy⟩
  have halg : IsAlgClosed F₁ := IsAlgClosed.of_ringEquiv L F₁ (RingEquiv.ofBijective _ ⟨j₁.injective, hj₁⟩)
  have hdense : Dense (F₁ : Set F) := by
    intro x
    apply closure_subtype.mpr
    have heq : (Subtype.val '' (F₁ : Set F) : Set S) = D := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.mp hz
        exact RingHom.mem_fieldRange.mpr ⟨l, congrArg Subtype.val hl⟩
      · intro hy
        obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.mp hy
        exact ⟨j' l, RingHom.mem_fieldRange.mpr ⟨l, rfl⟩, hl⟩
    rw [heq]
    exact x.2
  have hdist (x y z : F) : dist (x+z) (y+z) = dist x y := by
    change gap U (((x : S) + (z : S)) - ((y : S) + (z : S))) = gap U ((x : S) - (y : S))
    rw [add_sub_add_right_eq_sub]
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hdist, F₁, halg, hdense, ?_⟩
  intro hClosed
  obtain ⟨r, hr, hrs, f, hf, hlim⟩ := counterexample_series t A ht ht0 htA hc hA α hα
  have hlim' : Tendsto f atTop (𝓝 (⟨r ^ 2, hrs⟩ : S)) := hlim
  have hrootVal : (⟨r ^ 2, hrs⟩ : S) ∈ F := by
    apply D.isClosed_topologicalClosure.mem_of_tendsto hlim'
    apply Eventually.of_forall
    intro n
    obtain ⟨jN, hjN⟩ := hf n
    obtain ⟨l, he⟩ := RingHom.mem_fieldRange.mp (hAL jN hjN)
    apply D.le_topologicalClosure
    exact RingHom.mem_fieldRange.mpr ⟨l, Subtype.ext he⟩
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (⟨⟨r ^ 2, hrs⟩, hrootVal⟩ : F)
    (show 0 < 2 by decide)
  have hq' : (((q : S) : E) ^ (2 : ℕ)) = r ^ 2 := by
    have hh := congrArg (fun x : F => ((x : S) : E)) hq
    exact hh
  have heq : ((q : S) : E) = r := (frobenius E 2).injective hq'
  exact hr (heq ▸ (q : S).2)

abbrev Ground := AlgebraicClosure Base

lemma exhausting_stages {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ground Γ) [baseVal.HasExtension w] :
    ∃ B : ℕ → IntermediateField Base Ground, Monotone B ∧
      (∀ x : Ground, ∃ n, x ∈ B n) ∧
      ∃ a : ℕ → Ground, ∀ n,
        a n ∈ B (n+1) ∧ w (a n) = 1 ∧ ∀ b ∈ B n, ¬ w (a n-b) < 1 := by
  classical
  let L := Ground
  let : Countable Base := ratFunc_countable
  let : Countable L := algebraic_countable (K := Base)
  obtain ⟨e, he⟩ := exists_surjective_nat L
  have hd (n : ℕ) : ∃ a : L, w a = 1 ∧ ∀ b ∈ tower (K := Base) e n, ¬ w (a-b) < 1 := by
    let := tower_finite (K := Base) e n
    exact separated_constant w (tower (K := Base) e n)
  choose a ha using hd
  choose i hi using fun k => he (a k)
  let k : ℕ → ℕ := Nat.rec 0 (fun _ j => max (j+1) (i j+1))
  have hkm (n : ℕ) : k n + 1 ≤ k (n+1) := le_max_left _ _
  have hk : Monotone k := monotone_nat_of_le_succ (fun n => (Nat.le_succ _).trans (hkm n))
  have hkn (n : ℕ) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hh => exact (Nat.succ_le_succ hh).trans (hkm n)
  let B : ℕ → IntermediateField Base L := fun n => tower (K := Base) e (k n)
  have hB : Monotone B := (tower_mono (K := Base) e).comp hk
  have hmember (j n : ℕ) (hj : j < k n) : e j ∈ B n := by
    apply IntermediateField.subset_adjoin
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hnext (n : ℕ) : a (k n) ∈ B (n+1) := by
    have hindex : i (k n) < k (n+1) := by
      change i (k n) < max (k n + 1) (i (k n) + 1)
      exact (Nat.lt_succ_self (i (k n))).trans_le (le_max_right _ _)
    have hm : e (i (k n)) ∈ B (n+1) := hmember (i (k n)) (n+1) hindex
    exact (hi (k n)) ▸ hm
  refine ⟨B, hB, ?_, fun n => a (k n), fun n => ⟨hnext n, (ha (k n)).1, (ha (k n)).2⟩⟩
  intro x
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n+1, hmember n (n+1) (lt_of_lt_of_le (Nat.lt_succ_self n) (hkn _))⟩

lemma valued_ground_counterexample {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ground Γ) [baseVal.HasExtension w] (hw : Function.Surjective w) :
    Counterexample.{0} := by
  classical
  let L := Ground
  letI : Valued L Γ := Valued.mk' w
  let E := Completion L
  letI : Valued E Γ := Valued.valuedCompletion
  let v : Valuation E Γ := Valued.v
  let ι : L →+* E := Completion.coeRingHom
  have hv (x : L) : v (ι x) = w x := Valued.extensionValuation_apply_coe x
  let t : E := ι (algebraMap Base L parameter)
  have ht : v t < 1 := by
    change v (ι (algebraMap Base L parameter)) < 1
    rw [hv]
    have he := (Valuation.HasExtension.val_map_lt_iff baseVal w parameter 1).2
      (by simpa only [map_one] using baseVal_parameter_lt)
    simpa only [map_one] using he
  have ht0 : t ≠ 0 := by
    exact ((map_ne_zero ι).2 ((map_ne_zero (algebraMap Base L)).2 (inv_ne_zero RatFunc.X_ne_zero)))
  have hc (x : E) (hx : x ≠ 0) : ∃ n : ℕ, v t ^ n < v x := by
    obtain ⟨y, hy⟩ := hw (v x)
    have hy0 : y ≠ 0 := by
      intro h
      have hh : w y = 0 := by rw [h, map_zero]
      exact ((map_ne_zero v).2 hx) (hy.symm.trans hh)
    obtain ⟨n, hn⟩ := extended_cofinal w y hy0
    exact ⟨n, by rw [← hy]; simpa only [t, hv] using hn⟩
  obtain ⟨B, hB, hcover, a, ha⟩ := exhausting_stages w
  let A : ℕ → Subfield E := fun n => (B n).toSubfield.map ι
  have hA : Monotone A := by
    intro m n hmn x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hB hmn hy, rfl⟩
  have htA (n : ℕ) : t ∈ A n := ⟨_, (B n).algebraMap_mem parameter, rfl⟩
  let α : ℕ → E := fun n => ι (a n)
  have hα (n : ℕ) : α n ∈ A (n+1) ∧ v (α n) = 1 ∧ ∀ b ∈ A n, ¬ v (α n-b) < 1 := by
    refine ⟨⟨a n, (ha n).1, rfl⟩, (hv _).trans (ha n).2.1, ?_⟩
    rintro b ⟨z, hz, rfl⟩
    have hh : v (ι (a n - z)) = w (a n - z) := hv _
    rw [map_sub] at hh
    change ¬ v (ι (a n) - ι z) < 1
    rw [hh]
    exact (ha n).2.2 z hz
  letI : CharP E 2 := CharP.of_ringHom_of_ne_zero
    (ι.comp ((algebraMap Base L).comp RatFunc.C)) 2 (by decide)
  apply build_counterexample ι t A ht ht0 htA hc hA α hα
  · intro n x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact RingHom.mem_fieldRange.mpr ⟨y, rfl⟩
  · intro x
    obtain ⟨n, hn⟩ := hcover x
    exact ⟨n, x, hn, rfl⟩

lemma ground_counterexample : Counterexample.{0} := by
  classical
  obtain ⟨V, hV⟩ := valuation_extension (L := Ground) baseVal
  letI : baseVal.HasExtension V.valuation := hV
  exact valued_ground_counterexample V.valuation V.valuation_surjective

end Mo389220

namespace Mo389220

universe u v

lemma algClosed_transfer {K : Type u} {L : Type v} [Field K] [Field L]
    [IsAlgClosed K] (e : K ≃+* L) : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root L
  intro p _ hp
  let q := p.map e.symm.toRingHom
  have hpdeg : p.degree ≠ 0 := (Polynomial.degree_pos_of_irreducible hp).ne'
  have hq : q.degree ≠ 0 := by
    simpa only [q, degree_map_eq_of_injective (f := e.symm.toRingHom) e.symm.injective] using hpdeg
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hq
  refine ⟨e x, ?_⟩
  have hh : (q.map e.toRingHom) = p := by
    simp only [q, Polynomial.map_map]
    have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id L := by ext z; simp
    rw [he, Polynomial.map_id]
  rw [← hh, eval_map]
  change eval₂ e.toRingHom (e.toRingHom x) q = 0
  rw [eval₂_at_apply, show eval x q = 0 from hx, map_zero]

lemma lift_isTopologicalDivisionRing {F : Type} [Field F] [MetricSpace F]
    [IsTopologicalDivisionRing F] : IsTopologicalDivisionRing (ULift.{u} F) := by
  let e : ULift.{u} F ≃ₜ F := Homeomorph.ulift
  have hd := e.continuous
  have hu := e.symm.continuous
  have hadd : Continuous fun x : ULift.{u} F × ULift.{u} F => x.1+x.2 :=
    hu.comp ((hd.comp continuous_fst).add (hd.comp continuous_snd))
  have hmul : Continuous fun x : ULift.{u} F × ULift.{u} F => x.1*x.2 :=
    hu.comp ((hd.comp continuous_fst).mul (hd.comp continuous_snd))
  have hneg : Continuous fun x : ULift.{u} F => -x := hu.comp hd.neg
  have hinv (x : ULift.{u} F) (hx : x ≠ 0) : ContinuousAt Inv.inv x := by
    have hx' : e x ≠ 0 := fun h => hx (e.injective h)
    exact hu.continuousAt.comp (hd.continuousAt.inv₀ hx')
  exact
    { continuous_add := hadd
      continuous_mul := hmul
      continuous_neg := hneg
      continuousAt_inv₀ := hinv }

-- The statement quantifies over a field in any fixed universe.
lemma lift_counterexample (H : Counterexample.{0}) : Counterexample.{u} := by
  rcases H with ⟨F, fieldF, metricF, hComplete, hField, hDist, F₁, hAlg, hDense, hNot⟩
  letI : Field F := fieldF
  letI : MetricSpace F := metricF
  letI : CompleteSpace F := hComplete
  letI : IsTopologicalDivisionRing F := hField
  let e : ULift.{u} F ≃+* F := ULift.ringEquiv
  let G := F₁.comap e.toRingHom
  let e₁ : G ≃+* F₁ :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun x => ⟨e.symm x.1, by change e (e.symm x.1) ∈ F₁; simpa using x.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      map_mul' := fun x y => Subtype.ext (e.map_mul x.1 y.1)
      map_add' := fun x y => Subtype.ext (e.map_add x.1 y.1) }
  letI : IsAlgClosed F₁ := hAlg
  refine ⟨ULift.{u} F, inferInstance, inferInstance, inferInstance,
    lift_isTopologicalDivisionRing, ?_, G, algClosed_transfer e₁.symm, ?_, ?_⟩
  · intro x y z
    exact hDist x.down y.down z.down
  · exact hDense.preimage ((Homeomorph.ulift : ULift.{u} F ≃ₜ F).isOpenMap)
  · intro h
    letI : IsAlgClosed (ULift.{u} F) := h
    exact hNot (algClosed_transfer e)

end Mo389220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389220.main) := by
  intro h
  obtain ⟨F, field, m, hComplete, hField, hDist, F₁, hAlg, hDense, hNot⟩ :=
    Mo389220.lift_counterexample Mo389220.ground_counterexample
  exact hNot (@h F field m hComplete hField hDist F₁ hAlg hDense)
