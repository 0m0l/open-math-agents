import OMAStatements.S_mo_194181

noncomputable section
namespace Trig194181
open OMA.S_mo_194181

def Rad (r : ℝ) : Prop :=
  0 < r ∧ ∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, r ^ n = q

def word (l : List (ℚ × ℤ)) : ℝ :=
  (l.map fun (q, m) => Real.sin ((q : ℝ) * Real.pi) ^ m).prod

def valid (l : List (ℚ × ℤ)) : Prop :=
  ∀ t ∈ l, t.2 < 0 → Real.sin ((t.1 : ℝ) * Real.pi) ≠ 0

theorem Rad.mul {r s : ℝ} (hr : Rad r) (hs : Rad s) : Rad (r * s) := by
  obtain ⟨hr, n, hn, a, ha⟩ := hr
  obtain ⟨hs, m, hm, b, hb⟩ := hs
  refine ⟨mul_pos hr hs, n * m, Nat.mul_pos hn hm, a ^ m * b ^ n, ?_⟩
  rw [mul_pow, pow_mul, ha, Nat.mul_comm, pow_mul, hb]
  push_cast
  rfl

theorem singleRad (a : ℕ) (ha : 0 < a) (q : ℚ) : Rad ((a : ℝ) ^ (q : ℝ)) := by
  have h : (0 : ℝ) < a := by exact_mod_cast ha
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨Real.rpow_pos_of_pos h _, q.den, q.den_pos, (a : ℚ) ^ q.num, ?_⟩
  rw [← Real.rpow_mul_natCast h.le, Rat.cast_def q, div_mul_cancel₀ _ hd,
    Real.rpow_intCast, Rat.cast_zpow, Rat.cast_natCast]

def radicalValue (l : List (ℕ × ℚ)) : ℝ :=
  (l.map fun (a, q) => Real.rpow (a : ℝ) (q : ℝ)).prod

theorem listRad (l : List (ℕ × ℚ)) (h : ∀ t ∈ l, 0 < t.1) : Rad (radicalValue l) := by
  induction l with
  | nil =>
    change Rad 1
    exact ⟨one_pos, 1, one_pos, 1, by simp⟩
  | cons t l ih =>
    rw [List.forall_mem_cons] at h
    exact (singleRad t.1 h.1 t.2).mul (ih h.2)

theorem Rad.toList {r : ℝ} (hr : Rad r) :
    ∃ l : List (ℕ × ℚ), (∀ t ∈ l, 0 < t.1) ∧ r = radicalValue l := by
  obtain ⟨hr, n, hn, q, hq⟩ := hr
  have hp : 0 < q := Rat.cast_pos (K := ℝ) |>.mp (hq ▸ pow_pos hr n)
  have hi := Rat.num_pos.mpr hp
  have ha : 0 < q.num.toNat := by omega
  refine ⟨[(q.num.toNat, (n : ℚ)⁻¹), (q.den, -(n : ℚ)⁻¹)], ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ha, q.den_pos⟩
  · have hd : (0 : ℝ) ≤ q.den := Nat.cast_nonneg _
    have he : (q.num.toNat : ℝ) = q.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hi.le]
    calc
      r = (r ^ n) ^ (n : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hr.le hn.ne').symm
      _ = radicalValue _ := by
        rw [hq, Rat.cast_def, ← he, Real.div_rpow (Nat.cast_nonneg _) hd]
        simp [radicalValue, Real.rpow_neg hd, div_eq_mul_inv]

theorem normalForm (x : ℝ) : HasSimpleTrigRepresentation x ↔
    ∃ (r : ℝ) (l : List (ℚ × ℤ)), Rad r ∧ valid l ∧ x = r * word l := by
  constructor
  · rintro ⟨a, l, ha, hl, e⟩
    exact ⟨_, l, listRad a ha, hl, e⟩
  · rintro ⟨r, l, hr, hl, e⟩
    obtain ⟨a, ha, rfl⟩ := hr.toList
    exact ⟨a, l, ha, hl, e⟩

theorem zeroRep : HasSimpleTrigRepresentation 0 := by
  refine (normalForm _).mpr ⟨1, [(0, 1)], ⟨one_pos, 1, one_pos, 1, by simp⟩, ?_, ?_⟩
  · simp [valid]
  · simp [word]

theorem negRep {x : ℝ} (h : HasSimpleTrigRepresentation x) :
    HasSimpleTrigRepresentation (-x) := by
  obtain ⟨r, l, hr, hl, rfl⟩ := (normalForm x).mp h
  refine (normalForm _).mpr ⟨r, (-(1 / 2), 1) :: l, hr, ?_, ?_⟩
  · simpa [valid] using hl
  · have hs : Real.sin (((-(1 / 2) : ℚ) : ℝ) * Real.pi) = -1 := by
      push_cast
      rw [neg_mul, Real.sin_neg, one_div, inv_mul_eq_div, Real.sin_pi_div_two]
    change -(r * word l) = r * (Real.sin (((-(1 / 2) : ℚ) : ℝ) * Real.pi) ^ (1 : ℤ) * word l)
    rw [hs, zpow_one, neg_one_mul, mul_neg]

def powerTest (x : ℝ) (d : ℕ) : Prop :=
  ∃ (l : List (ℚ × ℤ)) (q : ℚ), valid l ∧ 0 < q ∧
    (x ^ 2) ^ d = (q : ℝ) * (word l ^ 2) ^ d

theorem powerTest.sufficient {x : ℝ} {d : ℕ} (hd : 0 < d) (h : powerTest x d) :
    HasSimpleTrigRepresentation x := by
  obtain ⟨l, q, hl, hq, he⟩ := h
  let r := (q : ℝ) ^ ((↑(2 * d) : ℝ)⁻¹)
  have hpos : (0 : ℝ) < q := Rat.cast_pos.mpr hq
  have hn : 0 < 2 * d := by omega
  have hr : r ^ (2 * d) = (q : ℝ) := Real.rpow_inv_natCast_pow hpos.le hn.ne'
  have hrad : Rad r := ⟨Real.rpow_pos_of_pos hpos _, _, hn, q, hr⟩
  have hs : x ^ 2 = (r * word l) ^ 2 := by
    apply (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) hd.ne').mp
    rw [he, mul_pow, mul_pow, ← pow_mul r, hr]
  have hw := (normalForm _).mpr ⟨r, l, hrad, hl, rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
  · exact e.symm ▸ hw
  · rw [e]
    exact negRep hw

theorem powerTest.multiple {x : ℝ} {d e : ℕ} (h : powerTest x d) (he : d ∣ e) :
    powerTest x e := by
  obtain ⟨l, q, hl, hq, hx⟩ := h
  obtain ⟨m, rfl⟩ := he
  refine ⟨l, q ^ m, hl, pow_pos hq _, ?_⟩
  rw [pow_mul, hx, mul_pow, Rat.cast_pow, pow_mul]

theorem Rad.pow {x : ℝ} (h : Rad x) (d : ℕ) : Rad (x ^ d) := by
  obtain ⟨hp, n, hn, q, he⟩ := h
  refine ⟨pow_pos hp _, n, hn, q ^ d, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, he, Rat.cast_pow]

end Trig194181
end

noncomputable section
namespace Trig194181

abbrev A := ↥(algebraicClosure ℚ ℂ)
abbrev Aut := A ≃ₐ[ℚ] A

def inc : A →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

def NonnegConj (a : A) : Prop :=
  ∀ σ : Aut, ∃ y : ℝ, 0 ≤ y ∧ inc (σ a) = y

def Abel (a : A) : Prop :=
  ∀ σ τ : Aut, σ (τ a) = τ (σ a)

theorem rootAbel (z : A) {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : Abel z := by
  have hp : 0 < orderOf z := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz⟩)
  let : NeZero (orderOf z) := ⟨hp.ne'⟩
  have h (σ : Aut) : ∃ i < orderOf z, z ^ i = σ z :=
    (IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one (by
      rw [← map_pow, pow_orderOf_eq_one, map_one])
  intro σ τ
  obtain ⟨i, _, hi⟩ := h σ
  obtain ⟨j, _, hj⟩ := h τ
  rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, Nat.mul_comm]

def chord (z : A) : A := 1 / 2 - (z + z⁻¹) / 2 / 2

theorem chordAbel {z : A} (hz : Abel z) : Abel (chord z) := by
  intro σ τ
  simp only [chord, map_sub, map_div₀, map_one, map_ofNat, map_add, map_inv₀, hz σ τ]

theorem chordNonneg (z : A) {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    NonnegConj (chord z) := by
  intro σ
  let w := inc (σ z)
  have hw : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := n) (by
    unfold w
    rw [← map_pow, ← map_pow, hz, map_one, map_one]) hn.ne'
  refine ⟨1 / 2 - (2 * w.re) / 2 / 2, ?_, ?_⟩
  · linarith [Complex.re_le_norm w]
  · simp only [chord, map_sub, map_div₀, map_one, map_ofNat, map_add, map_inv₀]
    rw [Complex.inv_eq_conj hw, Complex.add_conj]
    push_cast
    rfl

def phase (q : ℚ) : ℂ := Complex.exp (2 * ((q : ℂ) * Real.pi) * Complex.I)

theorem phasePow (q : ℚ) : phase q ^ q.den = 1 := by
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  unfold phase
  rw [← Complex.exp_nat_mul, Rat.cast_def]
  convert Complex.exp_int_mul_two_pi_mul_I q.num using 2
  field_simp

theorem sineChord (q : ℚ) :
    ∃ z : A, z ^ q.den = 1 ∧ inc (chord z) = ↑(Real.sin ((q : ℝ) * Real.pi) ^ 2) := by
  have hi : IsIntegral ℚ (phase q) :=
    IsIntegral.of_pow q.den_pos (by rw [phasePow]; exact isIntegral_one)
  let z : A := ⟨phase q, mem_algebraicClosure_iff'.mpr hi⟩
  have he : inc z = phase q := rfl
  refine ⟨z, (show Function.Injective inc from inc.injective) ?_, ?_⟩
  · rw [map_pow, he, phasePow, map_one]
  · rw [Real.sin_sq_eq_half_sub]
    simp only [chord, map_sub, map_div₀, map_one, map_ofNat, map_add, map_inv₀, he,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.cos,
      neg_mul, Complex.exp_neg, phase]

theorem NonnegConj.mul {a b : A} (ha : NonnegConj a) (hb : NonnegConj b) :
    NonnegConj (a * b) := by
  intro σ
  obtain ⟨x, hx, ex⟩ := ha σ
  obtain ⟨y, hy, ey⟩ := hb σ
  exact ⟨x * y, mul_nonneg hx hy, by rw [map_mul, map_mul, ex, ey, Complex.ofReal_mul]⟩

theorem NonnegConj.zpow {a : A} (ha : NonnegConj a) (m : ℤ) : NonnegConj (a ^ m) := by
  intro σ
  obtain ⟨x, hx, ex⟩ := ha σ
  exact ⟨x ^ m, zpow_nonneg hx _, by rw [map_zpow₀, map_zpow₀, ex, Complex.ofReal_zpow]⟩

theorem wordLift (l : List (ℚ × ℤ)) :
    ∃ c : A, inc c = ↑(word l ^ 2) ∧ NonnegConj c ∧ Abel c := by
  induction l with
  | nil =>
    refine ⟨1, by simp [word], ?_, ?_⟩
    · exact fun σ => ⟨1, zero_le_one, by simp⟩
    · intro σ τ
      simp
  | cons t l ih =>
    obtain ⟨c, hc, hn, ha⟩ := ih
    obtain ⟨z, hz, he⟩ := sineChord t.1
    refine ⟨chord z ^ t.2 * c, ?_, ((chordNonneg z t.1.den_pos hz).zpow _).mul hn, ?_⟩
    · change inc _ = ↑((Real.sin ((t.1 : ℝ) * Real.pi) ^ t.2 * word l) ^ 2)
      rw [map_mul, map_zpow₀, he, hc, mul_pow, Complex.ofReal_mul, ← Complex.ofReal_zpow,
        sq, mul_zpow, sq, sq]
    · intro σ τ
      simp only [map_mul, map_zpow₀, ha σ τ, chordAbel (rootAbel z t.1.den_pos hz) σ τ]

theorem Abel.pow {a : A} (h : Abel a) (n : ℕ) : Abel (a ^ n) := by
  intro σ τ
  simp only [map_pow, h σ τ]

theorem Abel.scale {a : A} (h : Abel a) (q : ℚ) : Abel ((q : A) * a) := by
  intro σ τ
  simp only [map_mul, map_ratCast, h σ τ]

theorem NonnegConj.pow {a : A} (h : NonnegConj a) (n : ℕ) : NonnegConj (a ^ n) := by
  intro σ
  obtain ⟨x, hx, ex⟩ := h σ
  exact ⟨x ^ n, pow_nonneg hx _, by rw [map_pow, map_pow, ex, Complex.ofReal_pow]⟩

theorem chord_product (z : A) (hz : z ≠ 0) :
    4 * chord z = (1 - z) * (1 - z⁻¹) := by
  unfold chord
  field_simp
  ring

end Trig194181
end

noncomputable section
namespace Trig194181
open OMA.S_mo_194181 IntermediateField

theorem integralA (a : A) : IsIntegral ℚ a :=
  (isIntegral_algHom_iff inc inc.injective).mp (mem_algebraicClosure_iff'.mp a.property)

theorem galoisA : IsGalois ℚ A := by
  have h : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  exact isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ A, IsAlgClosure.normal ℚ A⟩

theorem NonnegConj.fixed {c : A} (hc : NonnegConj c) (σ : Aut)
    {n : ℕ} (hn : 0 < n) (he : σ (c ^ n) = c ^ n) : σ c = c := by
  obtain ⟨x, hx, ex⟩ := hc σ
  obtain ⟨y, hy, ey⟩ := hc (AlgEquiv.refl : Aut)
  change inc c = (y : ℂ) at ey
  rw [map_pow] at he
  have hp := congrArg inc he
  rw [map_pow, map_pow, ex, ey, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_inj] at hp
  apply (show Function.Injective inc from inc.injective)
  rw [ex, ey, (pow_left_inj₀ hx hy hn.ne').mp hp]

theorem NonnegConj.descent {c : A} (hc : NonnegConj c) (K : IntermediateField ℚ A)
    {n : ℕ} (hn : 0 < n) (hp : c ^ n ∈ K) : c ∈ K := by
  have : IsGalois ℚ A := galoisA
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, mem_fixedField_iff]
  exact fun σ hσ => hc.fixed σ hn ((mem_fixingSubgroup_iff K σ).mp hσ _ hp)

theorem Rad.normPower {r : ℝ} (hr : Rad r) (K : IntermediateField ℚ A)
    [FiniteDimensional ℚ K] (v : K) (hv : inc (K.val v) = r) :
    ∃ b : ℚ, 0 < b ∧ r ^ Module.finrank ℚ K = b := by
  obtain ⟨hr, n, hn, q, hq⟩ := hr
  have he : v ^ n = algebraMap ℚ K q := by
    apply (show Function.Injective K.val from K.val.injective)
    apply (show Function.Injective inc from inc.injective)
    rw [map_pow, map_pow, hv, ← Complex.ofReal_pow, hq, Complex.ofReal_ratCast,
      eq_ratCast, map_ratCast, map_ratCast]
  have hnorm := congrArg (Algebra.norm ℚ) he
  rw [map_pow, Algebra.norm_algebraMap] at hnorm
  have eq : r ^ Module.finrank ℚ K = (↑|Algebra.norm ℚ v| : ℝ) := by
    apply (pow_left_inj₀ (pow_pos hr _).le (by positivity) hn.ne').mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq, ← Rat.cast_pow, ← Rat.cast_pow, ← abs_pow,
      hnorm, abs_of_nonneg (pow_nonneg (Rat.cast_nonneg (K := ℝ) |>.mp
        (hq ▸ (pow_pos hr n).le)) _)]
  refine ⟨_, Rat.cast_pos (K := ℝ) |>.mp ?_, eq⟩
  rw [← eq]
  exact pow_pos hr _

theorem radicalInField {x r : ℝ} (hx : x ≠ 0) (a : A) (ha : inc a = x)
    (l : List (ℚ × ℤ)) (hr : Rad r) (he : x = r * word l) :
    ∃ v : ℚ⟮a⟯, inc (ℚ⟮a⟯.val v) = ↑(r ^ 2) := by
  obtain ⟨c, hc, hn, _⟩ := wordLift l
  have hw : word l ≠ 0 := fun h => hx (by rw [he, h, mul_zero])
  have hv : inc (a ^ 2 / c) = ↑(r ^ 2) := by
    rw [map_div₀, map_pow, ha, hc, ← Complex.ofReal_pow, ← Complex.ofReal_div, he,
      mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
  obtain ⟨_, n, hp, q, hq⟩ := hr.pow 2
  have hcn : c ^ n = (a ^ 2) ^ n / (q : A) := by
    apply (show Function.Injective inc from inc.injective)
    rw [map_div₀, map_ratCast, ← Complex.ofReal_ratCast, ← hq, map_pow, map_pow, map_pow, ha, hc,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      he, mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (hr.pow 2).1.ne')]
  have hm : a ∈ ℚ⟮a⟯ := mem_adjoin_simple_self ℚ a
  have hmem : c ^ n ∈ ℚ⟮a⟯ := by
    rw [hcn]
    exact div_mem (pow_mem (pow_mem hm _) _) (SubfieldClass.ratCast_mem _ _)
  exact ⟨⟨_, div_mem (pow_mem hm 2) (hn.descent _ hp hmem)⟩, hv⟩

theorem powerTest.necessary {x : ℝ} (a : A) (ha : inc a = x)
    (h : HasSimpleTrigRepresentation x) : powerTest x (minpoly ℚ a).natDegree := by
  obtain ⟨r, l, hr, hl, he⟩ := (normalForm x).mp h
  by_cases hx : x = 0
  · have hw : word l = 0 := (mul_eq_zero.mp (he.symm.trans hx)).resolve_left hr.1.ne'
    exact ⟨l, 1, hl, one_pos, by rw [hx, hw, Rat.cast_one, one_mul]⟩
  obtain ⟨v, hv⟩ := radicalInField hx a ha l hr he
  have hi := integralA a
  let := IntermediateField.adjoin.finiteDimensional hi
  obtain ⟨b, hb, eb⟩ := (hr.pow 2).normPower ℚ⟮a⟯ v hv
  rw [IntermediateField.adjoin.finrank hi] at eb
  exact ⟨l, b, hl, hb, by rw [he, mul_pow, mul_pow, eb]⟩

theorem powerTest.abelian {x : ℝ} {d : ℕ} (h : powerTest x d) (a : A) (ha : inc a = x) :
    Abel ((a ^ 2) ^ d) ∧ NonnegConj ((a ^ 2) ^ d) := by
  obtain ⟨l, q, _, hq, he⟩ := h
  obtain ⟨c, hc, hn, hab⟩ := wordLift l
  have eq : (a ^ 2) ^ d = (q : A) * c ^ d := by
    apply (show Function.Injective inc from inc.injective)
    rw [map_pow, map_pow, ha, ← Complex.ofReal_pow, ← Complex.ofReal_pow, he,
      Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_pow, map_mul, map_ratCast,
      map_pow, hc]
  rw [eq]
  refine ⟨(hab.pow d).scale q, NonnegConj.mul ?_ (hn.pow d)⟩
  intro σ
  exact ⟨q, (Rat.cast_pos.mpr hq).le, by rw [map_ratCast, map_ratCast, Complex.ofReal_ratCast]⟩

theorem degreeCriterion {x : ℝ} (a : A) (ha : inc a = x) :
    HasSimpleTrigRepresentation x ↔ powerTest x (minpoly ℚ a).natDegree :=
  ⟨powerTest.necessary a ha, powerTest.sufficient (minpoly.natDegree_pos (integralA a))⟩

theorem NonnegConj.rational {a : A} (h : NonnegConj a) {n : ℕ} (hn : 0 < n)
    (q : ℚ) (he : a ^ n = q) : ∃ p : ℚ, a = p := by
  have : IsGalois ℚ A := galoisA
  have hm : a ∈ Set.range (algebraMap ℚ A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
    intro σ
    apply h.fixed σ hn
    rw [he, map_ratCast]
  obtain ⟨p, hp⟩ := hm
  rw [eq_ratCast] at hp
  exact ⟨p, hp.symm⟩

theorem NonnegConj.square_rational {a : A} (h : NonnegConj (a ^ 2)) {n : ℕ}
    (hn : 0 < n) (q : ℚ) (he : a ^ n = q) : ∃ p : ℚ, a ^ 2 = p := by
  apply h.rational hn (q ^ 2)
  rw [← pow_mul, Nat.mul_comm, pow_mul, he, Rat.cast_pow]

end Trig194181
end

noncomputable section
namespace Trig194181
open OMA.S_mo_194181

def angles (f : ℕ) (l : List (ℚ × ℤ)) : Prop :=
  ∀ t ∈ l, ∃ k : Fin f, t.1 = (k.val : ℚ) / f

def level (f : ℕ) (c : A) : Prop :=
  ∃ (l : List (ℚ × ℤ)) (q : ℚ), valid l ∧ angles f l ∧ 0 < q ∧
    inc c = ↑((q : ℝ) * word l ^ 2)

def atLevel (x : ℝ) (d f : ℕ) : Prop :=
  ∃ (l : List (ℚ × ℤ)) (q : ℚ), valid l ∧ angles f l ∧ 0 < q ∧
    (x ^ 2) ^ d = (q : ℝ) * (word l ^ 2) ^ d

def allLevels (c : A) : Prop :=
  c ≠ 0 ∧ ∃ l, valid l ∧ inc c = ↑(word l ^ 2)

theorem allLevels.nonneg {c : A} (h : allLevels c) : NonnegConj c := by
  obtain ⟨_, l, _, he⟩ := h
  obtain ⟨u, hu, hn, _⟩ := wordLift l
  have e : c = u := inc.injective (he.trans hu.symm)
  exact e.symm ▸ hn

theorem allLevels.abel {c : A} (h : allLevels c) : Abel c := by
  obtain ⟨_, l, _, he⟩ := h
  obtain ⟨u, hu, _, ha⟩ := wordLift l
  have e : c = u := inc.injective (he.trans hu.symm)
  exact e.symm ▸ ha

theorem atLevel.unbounded {x : ℝ} {d f : ℕ} (h : atLevel x d f) : powerTest x d := by
  obtain ⟨l, q, hl, _, hq, he⟩ := h
  exact ⟨l, q, hl, hq, he⟩

theorem level.toTest {x : ℝ} {d f : ℕ} {q : ℚ} {c : A} (hq : 0 < q)
    (hc : level f c) (he : ↑((x ^ 2) ^ d) = (q : ℂ) * inc c ^ d) :
    atLevel x d f := by
  obtain ⟨l, p, hl, hf, hp, e⟩ := hc
  refine ⟨l, q * p ^ d, hl, hf, mul_pos hq (pow_pos hp _), ?_⟩
  apply Complex.ofReal_injective
  rw [he, e]
  push_cast
  rw [mul_pow, mul_assoc]

theorem powerTest.factor {x : ℝ} {d : ℕ} (h : powerTest x d) (hx : x ≠ 0) :
    ∃ (c : A) (q : ℚ), allLevels c ∧ 0 < q ∧ ↑((x ^ 2) ^ d) = (q : ℂ) * inc c ^ d := by
  obtain ⟨l, q, hl, hq, he⟩ := h
  obtain ⟨c, hc, _, _⟩ := wordLift l
  by_cases hd : d = 0
  · refine ⟨1, 1, ⟨one_ne_zero, [], by simp [valid], by simp [word]⟩, one_pos, ?_⟩
    simp [hd]
  have hw : word l ≠ 0 := by
    intro hw
    rw [hw, zero_pow (by decide : 2 ≠ 0), zero_pow hd, mul_zero] at he
    exact pow_ne_zero _ (pow_ne_zero _ hx) he
  have hne : c ≠ 0 := by
    intro e
    rw [e, map_zero, eq_comm, Complex.ofReal_eq_zero] at hc
    exact pow_ne_zero _ hw hc
  refine ⟨c, q, ⟨hne, l, hl, hc⟩, hq, ?_⟩
  rw [he, Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_pow, hc]

theorem powerTest.inField {x : ℝ} {d : ℕ} (h : powerTest x d) (hx : x ≠ 0)
    (hd : 0 < d) (K : IntermediateField ℚ A) (y : A) (hy : inc y = ↑((x ^ 2) ^ d))
    (hm : y ∈ K) :
    ∃ (c : A) (q : ℚ), allLevels c ∧ 0 < q ∧ c ∈ K ∧ y = (q : A) * c ^ d := by
  obtain ⟨c, q, hc, hq, he⟩ := h.factor hx
  have eq : y = (q : A) * c ^ d := by
    apply (show Function.Injective inc from inc.injective)
    rw [hy, he, map_mul, map_ratCast, map_pow]
  refine ⟨c, q, hc, hq, hc.nonneg.descent K hd ?_, eq⟩
  have hq0 : (q : A) ≠ 0 := by exact_mod_cast hq.ne'
  rw [eq] at hm
  simpa only [mul_div_cancel_left₀ _ hq0] using
    div_mem hm (SubfieldClass.ratCast_mem K q)

def descends (K : IntermediateField ℚ A) (f : ℕ) : Prop :=
  ∀ c : A, allLevels c → c ∈ K → level f c

theorem descends_of_projection (K : IntermediateField ℚ A) (f : ℕ) (P : A → A)
    (bounded : ∀ c, allLevels c → level f (P c))
    (powers : ∀ c, allLevels c → ∀ n : ℕ, P (c ^ n) = P c ^ n)
    (fixed : ∀ c, level f c → P c = c)
    (norm : ∀ c : A, allLevels c → c ∈ K → ∃ n : ℕ, 0 < n ∧ level f (c ^ n)) :
    descends K f := by
  intro c hc hm
  obtain ⟨n, hn, he⟩ := norm c hc hm
  have hp := (powers c hc n).symm.trans (fixed _ he)
  have hb := bounded c hc
  have eq : P c = c := by
    obtain ⟨l, q, _, _, hq, h⟩ := hb
    obtain ⟨_, u, _, hu⟩ := hc
    apply (show Function.Injective inc from inc.injective)
    have ha := congrArg inc hp
    rw [map_pow, map_pow, h, hu, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.ofReal_inj] at ha
    rw [h, hu, (pow_left_inj₀ (mul_nonneg (Rat.cast_pos.mpr hq).le (sq_nonneg _))
      (sq_nonneg _) hn.ne').mp ha]
  exact eq ▸ hb

theorem powerTest.restrict {x : ℝ} {d f : ℕ} (h : powerTest x d) (hd : 0 < d)
    (K : IntermediateField ℚ A) (y : A) (hy : inc y = ↑((x ^ 2) ^ d)) (hm : y ∈ K)
    (hK : descends K f) : x = 0 ∨ atLevel x d f := by
  by_cases hx : x = 0
  · exact Or.inl hx
  obtain ⟨c, q, hc, hq, hmem, he⟩ := h.inField hx hd K y hy hm
  right
  apply level.toTest hq (hK c hc hmem)
  rw [← hy, he, map_mul, map_ratCast, map_pow]

theorem boundedCriterion {x : ℝ} {d f : ℕ} (hd : 0 < d)
    (hn : HasSimpleTrigRepresentation x → powerTest x d)
    (K : IntermediateField ℚ A) (y : A) (hy : inc y = ↑((x ^ 2) ^ d)) (hm : y ∈ K)
    (hK : descends K f) :
    HasSimpleTrigRepresentation x ↔ x = 0 ∨ atLevel x d f := by
  refine ⟨fun h => (hn h).restrict hd K y hy hm hK, ?_⟩
  rintro (rfl | h)
  · exact zeroRep
  · exact h.unbounded.sufficient hd

end Trig194181
end

noncomputable section
namespace Trig194181.Machine
open Turing PartrecToTM2 ToPartrec TM2.Stmt
open Function (update update_self update_of_ne)
open StateTransition

abbrev Letter := Computability.Γ'
abbrev Key := Option K'
abbrev Store := Option Γ'

abbrev alphabet : Key → Type
  | none => Letter
  | some _ => Γ'

def tapes (w : List Letter) (s : K' → List Γ') : ∀ k, List (alphabet k)
  | none => w
  | some k => s k

theorem put (w : List Letter) (s : K' → List Γ') (k : K') (v : List Γ') :
    update (tapes w s) (some k) v = tapes w (update s k v) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    by_cases h : i = k
    · subst i
      rw [update_self]
      change v = update s k v k
      rw [update_self]
    · rw [update_of_ne (mt Option.some.inj h)]
      change s i = update s k v i
      rw [update_of_ne h]

abbrev support (c : Code) := codeSupp c Cont'.halt
abbrev Label (c : Code) := Bool ⊕ Option ↥(support c)
abbrev Instr (c : Code) := TM2.Stmt alphabet (Label c) Store
abbrev Config (c : Code) := TM2.Cfg alphabet (Label c) Store

variable (c : Code)

def jump (l : Λ') : Label c :=
  if h : l ∈ support c then .inr (some ⟨l, h⟩) else .inr none

def translate : TM2.Stmt (fun _ : K' => Γ') Λ' Store → Instr c
  | .push k f q => .push (some k) f (translate q)
  | .peek k f q => .peek (some k) f (translate q)
  | .pop k f q => .pop (some k) f (translate q)
  | .load f q => .load f (translate q)
  | .branch f u v => .branch f (translate u) (translate v)
  | .goto f => .goto fun v => jump c (f v)
  | .halt => .goto fun _ => .inr none

abbrev Old := TM2.Cfg (fun _ : K' => Γ') Λ' Store

def embed (a : Old) : Config c :=
  ⟨some (a.l.elim (.inr none) (jump c)), a.var, tapes [] a.stk⟩

theorem simulateAux (q : TM2.Stmt (fun _ : K' => Γ') Λ' Store)
    (v : Store) (s : K' → List Γ') :
    TM2.stepAux (translate c q) v (tapes [] s) = embed c (TM2.stepAux q v s) := by
  induction q generalizing s v with
  | push k f q ih =>
    rw [translate, TM2.stepAux, put, TM2.stepAux]
    exact ih _ _
  | peek k f q ih =>
    rw [translate, TM2.stepAux, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    rw [translate, TM2.stepAux, put, TM2.stepAux]
    exact ih _ _
  | load f q ih =>
    rw [translate, TM2.stepAux, TM2.stepAux]
    exact ih _ _
  | branch f q r iq ir =>
    rw [translate, TM2.stepAux, TM2.stepAux]
    cases f v
    · exact ir _ _
    · exact iq _ _
  | goto => rfl
  | halt => rfl

theorem simulate (m : Label c → Instr c)
    (hm : ∀ l : ↥(support c), m (.inr (some l)) = translate c (tr l.val))
    (v w : List ℕ) (he : w ∈ c.eval v) :
    Reaches (TM2.step m) (embed c (PartrecToTM2.init c v)) (embed c (PartrecToTM2.halt w)) := by
  let _ : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  have hs := tr_supports c Cont'.halt
  have run : PartrecToTM2.halt w ∈ StateTransition.eval (TM2.step tr)
      (PartrecToTM2.init c v) := by
    rw [PartrecToTM2.tr_eval]
    erw [Part.map_eq_map, Part.mem_map_iff]
    exact ⟨w, he, rfl⟩
  have hr : Reaches (TM2.step tr) (PartrecToTM2.init c v) (PartrecToTM2.halt w) :=
    (StateTransition.mem_eval.mp run).1
  suffices ∀ b : Old, Reaches (TM2.step tr) (PartrecToTM2.init c v) b →
      b.l ∈ Finset.insertNone (support c) ∧
      Reaches (TM2.step m) (embed c (PartrecToTM2.init c v)) (embed c b) from (this _ hr).2
  intro b hb
  induction hb with
  | refl => exact ⟨Finset.some_mem_insertNone.mpr hs.1, .refl⟩
  | @tail a b _ h ih =>
    refine ⟨TM2.step_supports tr hs h ih.1, ih.2.tail ?_⟩
    rcases a with ⟨_ | l, u, s⟩
    · cases h
    · have hl : l ∈ support c := Finset.some_mem_insertNone.mp ih.1
      change some (TM2.stepAux (tr l) u s) = some b at h
      replace h := Option.some.inj h
      subst b
      change TM2.step m ⟨some (jump c l), u, tapes [] s⟩ = _
      rw [jump, dif_pos hl, TM2.step, hm]
      exact congrArg some (simulateAux c (tr l) u s)

theorem toSteps {α : Type} {f : α → Option α} {a b : α} (h : Reaches f a b) :
    Nonempty (EvalsTo f a (some b)) := by
  induction h with
  | refl => exact ⟨EvalsTo.refl _ _⟩
  | @tail u v _ h ih =>
    obtain ⟨e⟩ := ih
    exact ⟨EvalsTo.trans f a u (some v) e ⟨1, h⟩⟩

end Trig194181.Machine
end

noncomputable section
namespace Trig194181.Machine
open Turing PartrecToTM2 ToPartrec StateTransition

def digit : Letter → Γ'
  | .bit false => .bit0
  | .bit true => .bit1
  | _ => .cons

def low : Store → Γ'
  | some .bit1 => .bit1
  | _ => .bit0

def high : Store → Γ'
  | some .cons => .bit1
  | _ => .bit0

def bump (p : PosNum) : Letter → PosNum
  | .bit false => .bit0 (.bit0 p)
  | .bit true => .bit1 (.bit0 p)
  | _ => .bit0 (.bit1 p)

def pack (w : List Letter) : ℕ := (w.foldl bump PosNum.one : PosNum)

theorem bump_eq (p : PosNum) (a : Letter) :
    trPosNum (bump p a) =
    low (some (digit a)) :: high (some (digit a)) :: trPosNum p := by
  cases a with
  | bit b => cases b <;> rfl
  | _ => rfl

def outputBit (v : Store) : Bool := decide (v = some Γ'.bit1)

variable (c : Code)

def program : Label c → Instr c
  | .inl false => .push (some .main) (fun _ => Γ'.cons)
      (.push (some .main) (fun _ => Γ'.bit1) (.goto fun _ => .inl true))
  | .inl true => .pop none (fun _ a => a.map digit)
      (.branch Option.isSome
        (.push (some .main) high
          (.push (some .main) low (.load (fun _ => none) (.goto fun _ => .inl true))))
        (.goto fun _ => jump c (trNormal c Cont'.halt)))
  | .inr none => .pop (some .main) (fun _ a => a)
      (.pop (some .main) (fun a _ => a)
        (.push none (fun a => Computability.Γ'.bit (outputBit a)) (.load (fun _ => none) .halt)))
  | .inr (some l) => translate c (tr l.val)

def stage (w : List Letter) (p : PosNum) : Config c :=
  ⟨some (.inl true), none, tapes w (K'.elim (trPosNum p ++ [.cons]) [] [] [])⟩

theorem scanStep (a : Letter) (w : List Letter) (p : PosNum) :
    TM2.step (program c) (stage c (a :: w) p) = some (stage c w (bump p a)) := by
  unfold stage
  rw [bump_eq]
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (.inl true)) none : _ → Config c) ?_
  funext k
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

theorem scan (w : List Letter) (p : PosNum) :
    Reaches (TM2.step (program c)) (stage c w p)
      (embed c (PartrecToTM2.init c [((w.foldl bump p : PosNum) : ℕ)])) := by
  induction w generalizing p with
  | nil =>
    rw [List.foldl_nil]
    have ht : trList [(p : ℕ)] = trPosNum p ++ [.cons] := by
      rw [trList, trNat, PosNum.of_to_nat]
      rfl
    unfold PartrecToTM2.init
    rw [ht]
    apply Relation.ReflTransGen.single
    apply congrArg some
    refine congrArg (TM2.Cfg.mk (some (jump c (trNormal c Cont'.halt))) none : _ → Config c) ?_
    funext k
    rcases k with _ | k
    · rfl
    · cases k <;> rfl
  | cons a w ih => exact .head (scanStep c a w p) (ih _)

abbrev keys : Fintype K' :=
  Fintype.ofList [.main, .rev, .aux, .stack] (by intro k; cases k <;> simp)

def machine : FinTM2 where
  K := Key
  kFin := by let _ := keys; infer_instance
  k₀ := none
  k₁ := none
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Letter)
  Λ := Label c
  main := .inl false
  σ := Store
  initialState := none
  m := program c

theorem start (w : List Letter) :
    TM2.step (program c) (initList (machine c) w) = some (stage c w .one) := by
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (.inl true)) none : _ → Config c) ?_
  funext k
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

theorem finish (b : Bool) :
    TM2.step (program c) (embed c (PartrecToTM2.halt [b.toNat])) =
      some (haltList (machine c) [Computability.Γ'.bit b]) := by
  cases b <;> apply congrArg some <;>
    refine congrArg (TM2.Cfg.mk none none : _ → Config c) ?_ <;>
    funext k <;> rcases k with _ | k
  · rfl
  · cases k <;> rfl
  · rfl
  · cases k <;> rfl

theorem outputs (w : List Letter) (b : Bool) (h : [b.toNat] ∈ c.eval [pack w]) :
    Nonempty (TM2Outputs (machine c) w (some [Computability.Γ'.bit b])) := by
  have run := simulate c (program c) (fun _ => rfl) [pack w] [b.toNat] h
  have hr : Reaches (TM2.step (program c)) (initList (machine c) w)
      (haltList (machine c) [Computability.Γ'.bit b]) :=
    .head (start c w) (((scan c w .one).trans run).tail (finish c b))
  exact toSteps hr

theorem compileCode {α : Type} (ea : α → List Letter) (answer : α → Bool)
    (h : ∀ a, [(answer a).toNat] ∈ c.eval [pack (ea a)]) :
    Nonempty (TM2Computable ea (fun b : Bool => [Computability.Γ'.bit b]) answer) := by
  refine ⟨{ tm := machine c
            inputAlphabet := Equiv.refl Letter
            outputAlphabet := Equiv.refl Letter
            outputsFun := fun a => ?_ }⟩
  change TM2Outputs (machine c) (List.map id (ea a)) (some [Computability.Γ'.bit (answer a)])
  erw [List.map_id]
  exact Classical.choice (outputs c _ _ (h a))

theorem compilePart {α : Type} (ea : α → List Letter) (answer : α → Bool)
    (f : ℕ →. ℕ) (hf : Partrec f) (h : ∀ a, (answer a).toNat ∈ f (pack (ea a))) :
    Nonempty (TM2Computable ea (fun b : Bool => [Computability.Γ'.bit b]) answer) := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  apply compileCode c ea answer
  intro a
  have he := hc ⟨[pack (ea a)], rfl⟩
  change c.eval [pack (ea a)] = _ at he
  rw [he, Part.map_eq_map, Part.mem_map_iff]
  exact ⟨_, h a, rfl⟩

end Trig194181.Machine
end

noncomputable section
namespace Trig194181
open OMA.S_mo_194181 Polynomial

def poly : List ℤ → ℚ[X]
  | [] => 0
  | a :: l => C (a : ℚ) + X * poly l

theorem evalPoly (x : ℝ) (l : List ℤ) :
    aeval (x : ℂ) (poly l) = ↑(l.foldr (fun a b => (a : ℝ) + x * b) 0) := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    rw [poly, map_add, map_mul, aeval_C, aeval_X, ih]
    change _ = Complex.ofReal ((a : ℝ) + x * (l.foldr (fun u v => (u : ℝ) + x * v) 0))
    rw [Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_intCast, eq_ratCast, Rat.cast_intCast]

theorem degreeBound (l : List ℤ) : (poly l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    rw [poly, List.length_cons]
    apply natDegree_add_le_of_degree_le
    · simp
    · apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega

theorem polyNonzero (i : RootInput) (hu : ∃! x : ℝ, IsRootInInterval i x) :
    poly i.coefficients ≠ 0 := by
  intro h
  obtain ⟨x, hx, uniq⟩ := hu
  obtain ⟨a, b, _⟩ := hx
  obtain ⟨y, hy, hyx⟩ := exists_between a
  have hz := evalPoly y i.coefficients
  rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero] at hz
  exact hyx.ne (uniq y ⟨hy, hyx.trans b, hz⟩)

theorem liftInput {i : RootInput} {x : ℝ} (hu : ∃! y : ℝ, IsRootInInterval i y)
    (hx : IsRootInInterval i x) :
    ∃ a : A, inc a = x ∧ (minpoly ℚ a).natDegree ≤ i.coefficients.length := by
  have he : aeval (x : ℂ) (poly i.coefficients) = 0 := by
    rw [evalPoly, hx.2.2, Complex.ofReal_zero]
  have hp := polyNonzero i hu
  have ha : IsAlgebraic ℚ (x : ℂ) := ⟨_, hp, he⟩
  let a : A := ⟨x, mem_algebraicClosure_iff.mpr ha⟩
  have e : inc a = x := rfl
  refine ⟨a, e, ?_⟩
  rw [← minpoly.algHom_eq inc inc.injective a, e]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ (x : ℂ) he) hp).trans (degreeBound _)

def exponent (i : RootInput) : ℕ := i.coefficients.length.factorial

theorem inputCriterion {i : RootInput} {x : ℝ} (hu : ∃! y : ℝ, IsRootInInterval i y)
    (hx : IsRootInInterval i x) :
    HasSimpleTrigRepresentation x ↔ powerTest x (exponent i) := by
  refine ⟨fun h => ?_, powerTest.sufficient (Nat.factorial_pos _)⟩
  obtain ⟨a, ha, hle⟩ := liftInput hu hx
  have hi : IsIntegral ℚ a := integralA a
  exact (powerTest.necessary a ha h).multiple (Nat.dvd_factorial (minpoly.natDegree_pos hi) hle)

def testInput (i : RootInput) : Prop :=
  ∃ x : ℝ, IsRootInInterval i x ∧ powerTest x (exponent i)

theorem inputIff {i : RootInput} {x : ℝ} (hu : ∃! y : ℝ, IsRootInInterval i y)
    (hx : IsRootInInterval i x) :
    testInput i ↔ HasSimpleTrigRepresentation x := by
  rw [inputCriterion hu hx]
  constructor
  · rintro ⟨y, hy, ht⟩
    exact hu.unique hy hx ▸ ht
  · exact fun h => ⟨x, hx, h⟩

theorem abelianFilter {i : RootInput} {x : ℝ} (hu : ∃! y : ℝ, IsRootInInterval i y)
    (hx : IsRootInInterval i x) (h : HasSimpleTrigRepresentation x) :
    ∃ a : A, inc a = x ∧ Abel ((a ^ 2) ^ exponent i) ∧ NonnegConj ((a ^ 2) ^ exponent i) := by
  obtain ⟨a, ha, _⟩ := liftInput hu hx
  exact ⟨a, ha, ((inputCriterion hu hx).mp h).abelian a ha⟩

theorem reduceToMachine (answer : RootInput → Bool)
    (hm : Nonempty (Turing.TM2Computable encodeInput
      (fun b : Bool => [Computability.Γ'.bit b]) answer))
    (hc : ∀ i : RootInput, (∃! x : ℝ, IsRootInInterval i x) →
      (answer i = true ↔ testInput i)) : type_of% @OMA.S_mo_194181.main := by
  refine ⟨answer, hm, ?_⟩
  intro i hu x hx
  exact (hc i hu).trans (inputIff hu hx)

def inputCode (i : RootInput) := Machine.pack (encodeInput i)

theorem reduceToPartrec (f : ℕ →. ℕ) (hf : Partrec f)
    (hc : ∀ i : RootInput, ∃ b : Bool, b.toNat ∈ f (inputCode i) ∧
      ((∃! x : ℝ, IsRootInInterval i x) → (b = true ↔ testInput i))) :
    type_of% @OMA.S_mo_194181.main := by
  choose answer hmem htest using hc
  exact reduceToMachine answer (Machine.compilePart encodeInput answer f hf hmem) htest

theorem compileBool (f : ℕ → Bool) (hf : Computable f) :
    Nonempty (Turing.TM2Computable encodeInput (fun b : Bool => [Computability.Γ'.bit b])
      (fun i => f (inputCode i))) := by
  let g : ℕ → ℕ := fun n => cond (f n) 1 0
  have hg : Computable g := hf.cond (Computable.const _) (Computable.const _)
  apply Machine.compilePart _ _ (g : ℕ →. ℕ) hg
  intro i
  change (f (inputCode i)).toNat ∈ Part.some (cond (f (inputCode i)) 1 0)
  cases f (inputCode i) <;> exact Part.mem_some_iff.mpr rfl

theorem reduceToComputable (f : ℕ → Bool) (hf : Computable f)
    (hc : ∀ i : RootInput, (∃! x : ℝ, IsRootInInterval i x) →
      (f (inputCode i) = true ↔ testInput i)) : type_of% @OMA.S_mo_194181.main :=
  reduceToMachine _ (compileBool f hf) hc

theorem exponent_pos (i : RootInput) : 0 < exponent i :=
  Nat.factorial_pos _

end Trig194181
end

namespace Trig194181
open OMA.S_mo_194181

theorem bitsCancel (a b : List Bool) (u v : List Alphabet)
    (h : a.map Computability.Γ'.bit ++ (.comma :: u) =
      b.map Computability.Γ'.bit ++ (.comma :: v)) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons => cases h
  | cons a l ih =>
    cases b with
    | nil => cases h
    | cons b r =>
      have e := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih r e.2
      exact ⟨congrArg (fun x => x :: l) (Computability.Γ'.bit.inj e.1), rfl⟩

theorem natCancel {a b : ℕ} {u v : List Alphabet}
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  simp only [encodeNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨he, rfl⟩ := bitsCancel _ _ _ _ h
  exact ⟨by simpa using congrArg Computability.decodeNat he, rfl⟩

theorem intCancel {a b : ℤ} {u v : List Alphabet}
    (h : encodeInt a ++ u = encodeInt b ++ v) : a = b ∧ u = v := by
  simp only [encodeInt, List.cons_append, List.cons.injEq,
    Computability.Γ'.bit.injEq] at h
  obtain ⟨ha, rfl⟩ := natCancel h.2
  have hs : a < 0 ↔ b < 0 := by
    have he := congrArg (fun b => b = true) h.1
    simpa using he
  exact ⟨by omega, rfl⟩

theorem ratCancel {a b : ℚ} {u v : List Alphabet}
    (h : encodeRat a ++ u = encodeRat b ++ v) : a = b ∧ u = v := by
  rw [encodeRat, encodeRat, List.append_assoc, List.append_assoc] at h
  obtain ⟨hn, h⟩ := intCancel h
  obtain ⟨hd, rfl⟩ := natCancel h
  exact ⟨by rw [← Rat.num_div_den a, hn, hd, Rat.num_div_den], rfl⟩

theorem intsCancel {l r : List ℤ} {u v : List Alphabet} (hl : l.length = r.length)
    (h : l.flatMap encodeInt ++ u = r.flatMap encodeInt ++ v) : l = r ∧ u = v := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨rfl, h⟩
    | cons => cases hl
  | cons a l ih =>
    cases r with
    | nil => cases hl
    | cons b r =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, e⟩ := intCancel h
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj hl) e
      exact ⟨rfl, rfl⟩

theorem encodeInj : Function.Injective encodeInput := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [encodeInput, List.append_assoc] at h
  obtain ⟨hl, heq⟩ := natCancel h
  obtain ⟨rfl, hr⟩ := intsCancel hl heq
  obtain ⟨rfl, hu⟩ := ratCancel hr
  have he : encodeRat c ++ [] = encodeRat f ++ [] := by rw [hu]
  obtain ⟨rfl, _⟩ := ratCancel he
  rfl

def clean : Alphabet → Alphabet
  | .bit b => .bit b
  | _ => .comma

theorem cleanNat (n : ℕ) : (encodeNat n).map clean = encodeNat n := by
  simp only [encodeNat, List.map_append, List.map_map]
  rfl

theorem cleanInt (a : ℤ) : (encodeInt a).map clean = encodeInt a := by
  rw [encodeInt, List.map_append, cleanNat]
  rfl

theorem cleanRat (q : ℚ) : (encodeRat q).map clean = encodeRat q := by
  rw [encodeRat, List.map_append, cleanInt, cleanNat]

theorem cleanInput (i : RootInput) : (encodeInput i).map clean = encodeInput i := by
  have h (l : List ℤ) : (l.flatMap encodeInt).map clean = l.flatMap encodeInt := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.map_append, cleanInt, ih]
  simp only [encodeInput, List.map_append, cleanNat, h, cleanRat]

def unpack : PosNum → List Alphabet
  | .bit0 (.bit0 p) => .bit false :: unpack p
  | .bit1 (.bit0 p) => .bit true :: unpack p
  | .bit0 (.bit1 p) => .comma :: unpack p
  | _ => []

theorem unpackFold (w : List Alphabet) (p : PosNum) :
    unpack (w.foldl Machine.bump p) = (w.map clean).reverse ++ unpack p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    cases a with
    | bit b => cases b <;> rfl
    | _ => rfl

theorem inputCodeInj : Function.Injective inputCode := by
  intro i j e
  have h := congrArg (fun n : ℕ => (n : Num)) e
  simp only [inputCode, Machine.pack, PosNum.of_to_nat, Num.pos.injEq] at h
  have u := congrArg unpack h
  rw [unpackFold, unpackFold, cleanInput, cleanInput] at u
  exact encodeInj (List.reverse_injective (List.append_cancel_right u))

theorem inputCode_eq_iff (i j : RootInput) : inputCode i = inputCode j ↔ i = j :=
  inputCodeInj.eq_iff

end Trig194181

noncomputable section
namespace Trig194181

open Polynomial IntermediateField

theorem agreeOnGenerator {z t : A} (ht : t ∈ ℚ⟮z⟯)
    {σ τ : Aut} (he : σ z = τ z) : σ t = τ t := by
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx => simpa only [Set.mem_singleton_iff.mp hx] using he
  | algebraMap x => rw [σ.commutes, τ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem rootAction {H : ℤ[X]} (hm : H.Monic) {t : A} (ht : aeval t H = 0)
    (σ : Aut) : (σ ^ H.natDegree.factorial) t = t := by
  classical
  let T := H.rootSet A
  let : Fintype T := (H.rootSet_finite A).fintype
  have hcard : Fintype.card T ≤ H.natDegree := by
    simpa only [T, Set.fintypeCard_eq_ncard] using H.ncard_rootSet_le A
  have hd : Fintype.card (Equiv.Perm T) ∣ H.natDegree.factorial := by
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial hcard
  let ρ := MulAction.toPermHom Aut T
  have he : ρ (σ ^ H.natDegree.factorial) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_card.trans hd)
  let x : T := ⟨t, hm.mem_rootSet.mpr ht⟩
  exact congrArg (fun g : Equiv.Perm T => (g x).val) he

theorem autOfCoprime {z : A} {n a : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (ha : a.Coprime n) : ∃ σ : Aut, σ z = z ^ a := by
  let : IsGalois ℚ A := galoisA
  let : NeZero n := ⟨hn.ne'⟩
  have h : IsConjRoot ℚ z (z ^ a) :=
    (hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)).symm.trans
      ((hz.pow_of_coprime a ha).minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat hn))
  exact h.symm.exists_algEquiv

theorem autIterate {z : A} {a : ℕ} {σ : Aut} (h : σ z = z ^ a) (k : ℕ) :
    (σ ^ k) z = z ^ (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h, map_pow, ih, ← pow_mul, pow_succ]

theorem liftExponent {p u : ℕ} (hp : p.Prime) (hu : p ∣ u)
    (hu2 : p = 2 → p ^ 2 ∣ u) (k e : ℕ) :
    ∃ y : ℕ, (1 + u * k) ^ (p ^ e) = 1 + p ^ e * u * (k + p * y) := by
  have hd : p * u * p ∣ u ^ p := by
    rw [mul_right_comm, ← sq]
    by_cases h : p = 2
    · exact (mul_dvd_mul_right (hu2 h) u).trans (by rw [h, sq])
    · have hl : 3 ≤ p := by have := hp.two_le; omega
      exact (mul_dvd_mul_right (pow_dvd_pow_of_dvd hu 2) u).trans
        (by rw [← pow_succ]; exact pow_dvd_pow _ hl)
  simpa only [Nat.cast_id] using
    ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) hp hu hd k e

theorem liftAction {p u e r : ℕ} (hp : p.Prime) (hu : p ∣ u)
    (hu2 : p = 2 → p ^ 2 ∣ u) (hr : ¬p ∣ r) {z : A}
    (hz : IsPrimitiveRoot z (p * (p ^ e * u))) (hu0 : 0 < u)
    (τ : Aut) (hτ : τ (z ^ p) = z ^ p) :
    ∃ σ : Aut, (σ ^ (p ^ e * r)) z = τ z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let n := p ^ e * u
  have hn : 0 < p * n := Nat.mul_pos hp.pos (Nat.mul_pos (pow_pos hp.pos _) hu0)
  have hw : IsPrimitiveRoot (z ^ n) p := hz.pow hn (Nat.mul_comm _ _)
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  have hc := (hp.coprime_iff_not_dvd.mpr hr).symm
  obtain ⟨k, _, hk⟩ := (hw.pow_of_coprime r hc).eq_pow_of_pow_eq_one
    (show (τ z / z) ^ p = 1 by rw [div_pow, ← map_pow, hτ, div_self (pow_ne_zero _ hz0)])
  have hcu : (1 + u * k).Coprime u :=
    (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  have hcp := hcu.of_dvd_right hu
  obtain ⟨σ, hσ⟩ := autOfCoprime hn hz
    (hcp.mul_right ((hcp.pow_right e).mul_right hcu))
  obtain ⟨y, hy⟩ := liftExponent hp hu hu2 k e
  have key : (σ ^ p ^ e) z = z * (z ^ n) ^ k := by
    rw [autIterate hσ, hy, pow_add, pow_one, pow_mul, pow_add, pow_mul _ p,
      hw.pow_eq_one, one_pow, mul_one]
  have fixed : (σ ^ p ^ e) (z ^ n) = z ^ n := by
    have hd : p ∣ n := dvd_mul_of_dvd_right hu _
    rw [map_pow, key, mul_pow, ← pow_mul, (hw.pow_eq_one_iff_dvd _).mpr
      (dvd_mul_of_dvd_right hd _), mul_one]
  refine ⟨σ, ?_⟩
  rw [pow_mul]
  have iter (i : ℕ) : ((σ ^ p ^ e) ^ i) z = z * ((z ^ n) ^ k) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, key, fixed,
        mul_assoc, ← pow_succ']
  rw [iter, ← pow_mul, Nat.mul_comm k, pow_mul, hk, mul_div_cancel₀ _ hz0]

theorem ramifiedStep {p n : ℕ} (hp : p.Prime) {H : ℤ[X]} (hm : H.Monic)
    (hd : 4 * p * H.natDegree.factorial ∣ n) (hn : 0 < n) {z t : A}
    (hz : IsPrimitiveRoot z (p * n)) (ht : t ∈ ℚ⟮z⟯) (ha : aeval t H = 0)
    (τ : Aut) (hτ : τ (z ^ p) = z ^ p) : τ t = t := by
  obtain ⟨e, r, hr, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_ne_zero H.natDegree) p hp.ne_one
  obtain ⟨k, hk⟩ := hd
  let u := 4 * p * r * k
  have eq : n = p ^ e * u := by rw [hk, he]; unfold u; ring
  have hu : 0 < u := Nat.pos_of_ne_zero fun h => hn.ne' (by rw [eq, h, mul_zero])
  have hd1 : p ∣ u := by unfold u; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_left _ _) _) _
  have hd2 : p = 2 → p ^ 2 ∣ u := by
    rintro rfl
    unfold u
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rw [eq] at hz
  obtain ⟨σ, hσ⟩ := liftAction hp hd1 hd2 hr hz hu τ hτ
  rw [← he] at hσ
  exact (agreeOnGenerator ht hσ).symm.trans (rootAction hm ha σ)

end Trig194181
end

/-
When an automorphism fixes the pth power of a primitive root,
reduction modulo a prime above p identifies the two generators.
Integral expansion transfers this congruence to the target.
The discriminant separates its possible images.
-/

noncomputable section
namespace Trig194181
open Polynomial IntermediateField

theorem integralExpansion {m : ℕ} (hm : 0 < m) {z t : A} (hz : IsPrimitiveRoot z m)
    (ht : t ∈ ℚ⟮z⟯) (hi : IsIntegral ℤ t) : ∃ P : ℤ[X], aeval z P = t := by
  let : NeZero m := ⟨hm.ne'⟩
  let : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have hc : IsCyclotomicExtension {m} ℚ ℚ⟮z⟯ := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let ζ := AdjoinSimple.gen ℚ z
  have hζ : IsPrimitiveRoot ζ m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  let v := ℚ⟮z⟯.val.restrictScalars ℤ
  have ht' : IsIntegral ℤ (⟨t, ht⟩ : ℚ⟮z⟯) :=
    (isIntegral_algHom_iff v v.injective).mp hi
  obtain ⟨y, hy⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton
    (hcycl := hc) hζ).isIntegral_iff.mp ht'
  have hy' : (⟨t, ht⟩ : ℚ⟮z⟯) ∈ Algebra.adjoin ℤ {ζ} := hy ▸ y.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨P, hP⟩ := hy'
  exact ⟨P, (aeval_algHom_apply v ζ P).trans (congrArg v hP)⟩

theorem charReduction {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.IsIntegral ℤ R] {p : ℕ} (hp : p.Prime) :
    ∃ I : Ideal R, I.IsPrime ∧ CharP (R ⧸ I) p := by
  let J := Ideal.span {(p : ℤ)}
  have h : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  let : J.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  obtain ⟨I, hI, he⟩ := J.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := R) (by
      intro x hx
      have h0 : (x : R) = 0 := hx
      rw [Int.cast_eq_zero] at h0
      exact h0.symm ▸ J.zero_mem)
  refine ⟨I, hI, ⟨fun k => ?_⟩⟩
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
  change _ ↔ (k : ℤ) ∈ J
  rw [← he, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  simp

theorem rootSeparation {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (φ : R →+* S) {P : R[X]} {x y : R} (hx : P.eval x = 0) (hy : P.eval y = 0)
    (hφ : φ x = φ y) (h : φ (P.derivative.eval x) ≠ 0) : x = y := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot x from hx)
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hy
  have hy' := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  apply h
  rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  obtain ⟨a, ha⟩ := sub_dvd_eval_sub x y Q
  rw [hy', sub_zero] at ha
  rw [ha, map_mul, map_sub, hφ, sub_self, zero_mul]

theorem discrSeparation {R S : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] (φ : R →+* S) {p : ℕ} [CharP S p]
    {H : ℤ[X]} (hm : H.Monic) (hp : ¬p ∣ H.discr.natAbs)
    {x y : R} (hx : aeval x H = 0) (hy : aeval y H = 0) (hφ : φ x = φ y) : x = y := by
  have hn := natDegree_pos_of_monic_of_aeval_eq_zero hm hx
  apply rootSeparation φ (P := H.map (algebraMap ℤ R)) _ _ hφ
  · rw [derivative_map, eval_map, ← aeval_def]
    intro he
    obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant H H.derivative
      le_rfl H.natDegree_derivative_le (Or.inl hn.ne')
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hn), hm.leadingCoeff,
      mul_one] at huv
    have e := congrArg φ (congrArg (aeval x) huv)
    rw [map_add, map_mul, hx, zero_mul, zero_add, map_mul, map_mul, he, zero_mul,
      aeval_C, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one,
      eq_intCast, map_intCast] at e
    have h0 := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact hp (Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff S p _).mp h0))
  · rw [eval_map]; exact hx
  · rw [eval_map]; exact hy

abbrev Oint := ↥(integralClosure ℤ A)

theorem unramifiedStep {p m : ℕ} (hp : p.Prime) {H : ℤ[X]} (hm : H.Monic)
    (hd : ¬p ∣ H.discr.natAbs) (hn : 0 < m) {z t : A}
    (hz : IsPrimitiveRoot z m) (ht : t ∈ ℚ⟮z⟯) (ha : aeval t H = 0)
    (τ : Aut) (hτ : τ (z ^ p) = z ^ p) : τ t = t := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := integralExpansion hn hz ht ⟨H, hm, ha⟩
  let a : Oint := ⟨z, hz.isIntegral hn⟩
  let b : Oint := ⟨τ z, (hz.map_of_injective τ.injective).isIntegral hn⟩
  let v := (integralClosure ℤ A).val
  let w := τ.toAlgHom.restrictScalars ℤ
  have ea : v (aeval a P) = t := (aeval_algHom_apply v a P).symm.trans hP
  have eb : v (aeval b P) = τ t :=
    (aeval_algHom_apply v b P).symm.trans ((aeval_algHom_apply w z P).trans (congrArg w hP))
  have ax : aeval (aeval a P) H = 0 := by
    apply (show Function.Injective v from Subtype.val_injective)
    rw [← aeval_algHom_apply, ea, ha, map_zero]
  have bx : aeval (aeval b P) H = 0 := by
    apply (show Function.Injective v from Subtype.val_injective)
    rw [← aeval_algHom_apply, eb, map_zero]
    exact (aeval_algHom_apply w t H).trans (by rw [ha, map_zero])
  have hab : b ^ p = a ^ p := by
    apply (show Function.Injective v from Subtype.val_injective)
    rw [map_pow, map_pow]
    exact (map_pow τ z p).symm.trans hτ
  obtain ⟨I, hI, hc⟩ := charReduction (R := Oint) hp
  let φ := Ideal.Quotient.mk I
  have he : φ b = φ a := by
    apply frobenius_inj _ p
    change φ b ^ p = φ a ^ p
    rw [← map_pow, ← map_pow, hab]
  have he' : φ (aeval b P) = φ (aeval a P) := by
    let f : Oint →ₐ[ℤ] Oint ⧸ I := φ.toIntAlgHom
    exact (aeval_algHom_apply f b P).symm.trans
      ((congrArg (fun x => aeval x P) he).trans (aeval_algHom_apply f a P))
  exact eb.symm.trans ((congrArg v (discrSeparation φ hm hd bx ax he')).trans ea)

end Trig194181
end

/-
The field at level m is generated by all mth roots of unity.
For a monic integral annihilator H the bound is four times
the absolute discriminant times the factorial of the degree.

Start at the product of the original level and the bound.
Each step removes one prime factor of the original level.
This avoids choosing compatible generators for all levels.
-/

noncomputable section
namespace Trig194181
open Polynomial IntermediateField OMA.S_mo_194181

def fieldAt (m : ℕ) : IntermediateField ℚ A :=
  IntermediateField.adjoin ℚ {z | z ^ m = 1}

theorem rootInField {z : A} {m : ℕ} (hz : z ^ m = 1) : z ∈ fieldAt m :=
  IntermediateField.subset_adjoin _ _ hz

theorem fieldAt_mono {n m : ℕ} (hd : n ∣ m) : fieldAt n ≤ fieldAt m := by
  obtain ⟨k, rfl⟩ := hd
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  apply rootInField
  rw [pow_mul, show z ^ n = 1 from hz, one_pow]

theorem fieldAt_eq {n : ℕ} (hn : 0 < n) {z : A} (hz : IsPrimitiveRoot z n) :
    fieldAt n = ℚ⟮z⟯ := by
  let : NeZero n := ⟨hn.ne'⟩
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (adjoin_simple_le_iff.mpr (rootInField hz.pow_eq_one))
  intro w hw
  obtain ⟨i, _, rfl⟩ := hz.eq_pow_of_pow_eq_one (ξ := w) hw
  exact pow_mem (mem_adjoin_simple_self _ _) _

def bound (H : ℤ[X]) : ℕ := 4 * H.discr.natAbs * H.natDegree.factorial

theorem bound_pos {H : ℤ[X]} (hd : H.discr ≠ 0) : 0 < bound H :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)) (Nat.factorial_pos _)

theorem lowerPrime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {H : ℤ[X]} (hm : H.Monic)
    (hd : bound H ∣ n) {t : A} (ht : aeval t H = 0)
    (h : t ∈ fieldAt (p * n)) : t ∈ fieldAt n := by
  let : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsGalois ℚ A := galoisA
  have hpn := Nat.mul_pos hp.pos hn
  let : NeZero (p * n) := ⟨hpn.ne'⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have : NeZero ((p * n : ℕ) : A) := ⟨by exact_mod_cast hpn.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (p * n)
  rw [fieldAt_eq hpn hz] at h
  rw [← InfiniteGalois.fixedField_fixingSubgroup (fieldAt n), mem_fixedField_iff]
  intro τ hτ
  have he : τ (z ^ p) = z ^ p := (mem_fixingSubgroup_iff _ _).mp hτ _
    (rootInField (by rw [← pow_mul, hz.pow_eq_one]))
  by_cases hbad : p ∣ H.discr.natAbs
  · have hdiv : 4 * p * H.natDegree.factorial ∣ n :=
      (mul_dvd_mul_right (mul_dvd_mul_left 4 hbad) _).trans hd
    exact ramifiedStep hp hm hdiv hn hz h ht τ he
  exact unramifiedStep hp hm hbad hpn hz h ht τ he

theorem conductorBound {H : ℤ[X]} (hm : H.Monic) (hd : H.discr ≠ 0)
    {t : A} (ht : aeval t H = 0) {m : ℕ} (hn : 0 < m) (h : t ∈ fieldAt m) :
    t ∈ fieldAt (bound H) := by
  have hb := bound_pos hd
  have aux (k : ℕ) (hk : 0 < k) (he : t ∈ fieldAt (k * bound H)) :
      t ∈ fieldAt (bound H) := by
    induction k using induction_on_primes with
    | zero => exact (lt_irrefl 0 hk).elim
    | one => simpa only [one_mul] using he
    | prime_mul p a hp ih =>
      have ha : 0 < a := Nat.pos_of_ne_zero (fun h0 => hk.ne' (by rw [h0, mul_zero]))
      rw [Nat.mul_assoc] at he
      exact ih ha (lowerPrime hp (Nat.mul_pos ha hb) hm (dvd_mul_left _ _) ht he)
  exact aux m hn (fieldAt_mono (dvd_mul_right _ _) h)

theorem sineInField (q : ℚ) :
    ∃ z ∈ fieldAt q.den, inc z = ↑(Real.sin ((q : ℝ) * Real.pi) ^ 2) := by
  obtain ⟨z, hz, he⟩ := sineChord q
  have h := rootInField hz
  exact ⟨chord z, sub_mem (div_mem (one_mem _) (ofNat_mem _ 2))
    (div_mem (div_mem (add_mem h (inv_mem h)) (ofNat_mem _ 2)) (ofNat_mem _ 2)), he⟩

theorem wordInField (l : List (ℚ × ℤ)) :
    ∃ (m : ℕ) (z : A), 0 < m ∧ z ∈ fieldAt m ∧ inc z = ↑(word l ^ 2) := by
  induction l with
  | nil => exact ⟨1, 1, one_pos, one_mem _, by simp [word]⟩
  | cons t l ih =>
    obtain ⟨m, c, hm, hc, he⟩ := ih
    obtain ⟨z, hz, ez⟩ := sineInField t.1
    refine ⟨t.1.den * m, z ^ t.2 * c, Nat.mul_pos t.1.den_pos hm,
      mul_mem (zpow_mem (fieldAt_mono (dvd_mul_right _ _) hz) _)
        (fieldAt_mono (dvd_mul_left _ _) hc), ?_⟩
    change inc _ = ↑((Real.sin ((t.1 : ℝ) * Real.pi) ^ t.2 * word l) ^ 2)
    rw [map_mul, map_zpow₀, ez, he, mul_pow, Complex.ofReal_mul, ← Complex.ofReal_zpow,
      sq, mul_zpow, sq, sq]

theorem powerTest.cyclotomic {x : ℝ} {d : ℕ} (h : powerTest x d)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ d)) : ∃ m : ℕ, 0 < m ∧ y ∈ fieldAt m := by
  obtain ⟨l, q, _, _, e⟩ := h
  obtain ⟨m, z, hm, hz, he⟩ := wordInField l
  have eq : y = (q : A) * z ^ d := by
    apply (show Function.Injective inc from inc.injective)
    rw [hy, e, Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_pow,
      map_mul, map_ratCast, map_pow, he]
  rw [eq]
  exact ⟨m, hm, mul_mem (SubfieldClass.ratCast_mem _ _) (pow_mem hz _)⟩

theorem powerTest.boundedField {x : ℝ} {d : ℕ} (h : powerTest x d)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ d)) {a : ℕ} (ha : 0 < a)
    {H : ℤ[X]} (hm : H.Monic) (hd : H.discr ≠ 0) (ht : aeval ((a : A) * y) H = 0) :
    y ∈ fieldAt (bound H) := by
  obtain ⟨m, hn, he⟩ := h.cyclotomic hy
  have hmem := conductorBound hm hd ht hn (mul_mem (_root_.natCast_mem _ _) he)
  have hnz : (a : A) ≠ 0 := by exact_mod_cast ha.ne'
  simpa only [mul_div_cancel_left₀ _ hnz] using div_mem hmem (_root_.natCast_mem _ a)

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial OMA.S_mo_194181

theorem discrNonzero {H : ℤ[X]} (hs : (H.map (algebraMap ℤ ℚ)).Separable)
    (hn : 0 < H.natDegree) : H.discr ≠ 0 := by
  let i := algebraMap ℤ ℚ
  have e := resultant_ne_zero (H.map i) (H.map i).derivative hs
  rw [natDegree_derivative, natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
    derivative_map, resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)] at e
  intro h
  exact e (by rw [h, mul_zero, map_zero])

theorem simultaneousIntegral (s : Finset A) :
    ∃ a : ℕ, 0 < a ∧ ∀ z ∈ s, IsIntegral ℤ ((a : A) * z) := by
  have : Algebra.IsAlgebraic ℤ A :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr (integralA x).isAlgebraic⟩
  obtain ⟨r, hr, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨r.natAbs, Int.natAbs_pos.mpr hr, fun z hz => ?_⟩
  have h := hi z hz
  rw [zsmul_eq_mul] at h
  rcases le_total 0 r with hp | hn
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hp]; simpa using h
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hn]; simpa using h.neg

theorem simultaneousMonic (s : Finset A) (hi : ∀ z ∈ s, IsIntegral ℤ z)
    (h0 : (0 : A) ∈ s) :
    ∃ H : ℤ[X], H.Monic ∧ H.discr ≠ 0 ∧ ∀ z ∈ s, aeval z H = 0 := by
  classical
  let i := algebraMap ℤ ℚ
  let B := s.image (minpoly ℤ)
  have good (P : ℤ[X]) (hP : P ∈ B) : P.Monic ∧ Irreducible (P.map i) := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨minpoly.monic (hi z hz), ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hi z hz)]
    exact minpoly.irreducible (integralA _)
  let H := ∏ P ∈ B, P
  have hm : H.Monic := monic_prod_of_monic B _ fun P hp => (good P hp).1
  have ha (z : A) (hz : z ∈ s) : aeval z H = 0 := by
    unfold H
    rw [_root_.map_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem (minpoly ℤ) hz) (minpoly.aeval ℤ z)
  refine ⟨H, hm, discrNonzero ?_ (natDegree_pos_of_monic_of_aeval_eq_zero hm (ha 0 h0)), ha⟩
  unfold H
  rw [Polynomial.map_prod]
  refine separable_prod' ?_ (fun P hp => (good P hp).2.separable)
  intro P hp Q hq hne
  obtain ⟨hp1, hp2⟩ := good P hp
  obtain ⟨hq1, hq2⟩ := good Q hq
  apply hp2.coprime_iff_not_dvd.mpr
  intro hd
  exact hne (Polynomial.map_injective i (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (eq_of_monic_of_associated (hp1.map i) (hq1.map i) (hp2.associated_of_dvd hq2 hd)))

def covers (P Q : ℚ[X]) : Prop := P ∣ P.derivative * Q

theorem covers_iff {P Q : ℚ[X]} (hp : P ≠ 0) :
    covers P Q ↔ ∀ z : A, aeval z P = 0 → aeval z Q = 0 := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let i := algebraMap ℚ A
  have hp' : P.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).mpr hp
  rw [covers, ← Polynomial.map_dvd_map' i, Polynomial.map_mul, ← derivative_map,
    ← isRoot_of_isRoot_iff_dvd_derivative_mul hp']
  simp only [Polynomial.IsRoot, eval_map, aeval_def, i]

def targetPoly (d a : ℕ) (H : ℤ[X]) : ℚ[X] :=
  (H.map (algebraMap ℤ ℚ)).comp (C (a : ℚ) * (X ^ 2) ^ d)

theorem evalTarget (z : A) (d a : ℕ) (H : ℤ[X]) :
    aeval z (targetPoly d a H) = aeval ((a : A) * (z ^ 2) ^ d) H := by
  rw [targetPoly, aeval_comp, map_mul, aeval_C, map_pow, map_pow, aeval_X, map_natCast,
    aeval_map_algebraMap]

def certificate (i : RootInput) (a : ℕ) (H : ℤ[X]) : Prop :=
  0 < a ∧ H.Monic ∧ H.discr ≠ 0 ∧ covers (poly i.coefficients) (targetPoly (exponent i) a H)

theorem existsCertificate (i : RootInput) (hp : poly i.coefficients ≠ 0) :
    ∃ (a : ℕ) (H : ℤ[X]), certificate i a H := by
  classical
  let P := poly i.coefficients
  let R := (P.rootSet_finite A).toFinset
  let y := fun z : A => (z ^ 2) ^ exponent i
  obtain ⟨a, ha, hi⟩ := simultaneousIntegral (R.image y)
  let S := insert 0 ((R.image y).image fun b => (a : A) * b)
  have hs (z : A) (hz : z ∈ S) : IsIntegral ℤ z := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact isIntegral_zero
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact hi b hb
  obtain ⟨H, hm, hd, hv⟩ := simultaneousMonic S hs (Finset.mem_insert_self _ _)
  refine ⟨a, H, ha, hm, hd, (covers_iff hp).mpr ?_⟩
  intro z hz
  have hR : z ∈ R := ((P.rootSet_finite A).mem_toFinset).mpr ((mem_rootSet_of_ne hp).mpr hz)
  rw [evalTarget]
  exact hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem y hR)))

theorem inputBound {i : RootInput} {x : ℝ} (hu : ∃! w : ℝ, IsRootInInterval i w)
    (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    (h : HasSimpleTrigRepresentation x) :
    ∃ y ∈ fieldAt (bound H), inc y = ↑((x ^ 2) ^ exponent i) := by
  obtain ⟨z, hz, _⟩ := liftInput hu hx
  have he : aeval z (poly i.coefficients) = 0 := by
    apply (show Function.Injective inc from inc.injective)
    rw [← aeval_algHom_apply, hz, evalPoly, hx.2.2, Complex.ofReal_zero, map_zero]
  obtain ⟨ha, hm, hd, hcov⟩ := hc
  have ht := (covers_iff (polyNonzero i hu)).mp hcov z he
  rw [evalTarget] at ht
  have hy : inc ((z ^ 2) ^ exponent i) = ↑((x ^ 2) ^ exponent i) := by
    rw [map_pow, map_pow, hz, Complex.ofReal_pow, Complex.ofReal_pow]
  exact ⟨_, ((inputCriterion hu hx).mp h).boundedField hy ha hm hd ht, hy⟩

theorem inputLevelCriterion {i : RootInput} {x : ℝ} (hu : ∃! w : ℝ, IsRootInInterval i w)
    (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    (hs : descends (fieldAt (bound H)) (bound H)) :
    HasSimpleTrigRepresentation x ↔ x = 0 ∨ atLevel x (exponent i) (bound H) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hm, hy⟩ := inputBound hu hx hc h
    exact ((inputCriterion hu hx).mp h).restrict (exponent_pos i) _ y hy hm hs
  rintro (rfl | h)
  · exact zeroRep
  exact h.unbounded.sufficient (exponent_pos i)

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset

def squareChord (z : A) := (1 - z) * (1 - z⁻¹)

theorem squareChord_ne {z : A} (hz : z ≠ 1) : squareChord z ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz)) (sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp hz)))

inductive Span (m : ℕ) : A → Prop where
  | rat (q : ℚ) (hq : 0 < q) : Span m (q : A)
  | atom {z : A} (hz : z ^ m = 1) (hne : z ≠ 1) : Span m (squareChord z)
  | mul {x y : A} (hx : Span m x) (hy : Span m y) : Span m (x * y)
  | pow {x : A} (hx : Span m x) (e : ℤ) : Span m (x ^ e)

theorem Span.natPow {m : ℕ} {x : A} (hx : Span m x) (e : ℕ) : Span m (x ^ e) := by
  simpa only [zpow_natCast] using hx.pow (e : ℤ)

theorem Span.div {m : ℕ} {x y : A} (hx : Span m x) (hy : Span m y) : Span m (x / y) := by
  simpa only [zpow_neg_one, div_eq_mul_inv] using hx.mul (hy.pow (-1))

theorem Span.mono {m n : ℕ} (hd : m ∣ n) {x : A} (hx : Span m x) : Span n x := by
  induction hx with
  | rat _ h => exact .rat _ h
  | atom h he =>
    obtain ⟨k, rfl⟩ := hd
    exact .atom (by rw [pow_mul, h, one_pow]) he
  | mul _ _ ha hb => exact ha.mul hb
  | pow _ e ha => exact ha.pow e

theorem distribution {p : ℕ} (hp : 0 < p) {ζ : A} (hz : IsPrimitiveRoot ζ p) (w : A) :
    ∏ i ∈ range p, (1 - ζ ^ i * w) = 1 - w ^ p := by
  have he := congrArg (eval (1 : A)) (X_pow_sub_C_eq_prod hz hp (rfl : w ^ p = w ^ p))
  simpa only [eval_prod, eval_sub, eval_X, eval_pow, eval_C, one_pow] using he.symm

theorem distributionErase {p j : ℕ} (hp : 0 < p) {ζ w : A} (hz : IsPrimitiveRoot ζ p)
    (hj : j ∈ range p) (he : ζ ^ j * w = 1) :
    ∏ i ∈ (range p).erase j, (1 - ζ ^ i * w) = (p : A) := by
  have h := X_pow_sub_C_eq_prod hz hp (rfl : w ^ p = w ^ p)
  rw [← Finset.mul_prod_erase _ _ hj, he] at h
  have e := congrArg (fun P : A[X] => eval 1 (derivative P)) h
  simpa only [derivative_mul, derivative_sub, derivative_X_pow, derivative_C, derivative_X,
    sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, one_pow,
    mul_one, sub_self, zero_mul, add_zero, eval_prod] using e.symm

theorem squareDistribution {p n : ℕ} (hp : 0 < p) {w : A} (hw : IsPrimitiveRoot (w ^ n) p) :
    ∏ i ∈ range p, squareChord (w ^ (1 + n * i)) = squareChord (w ^ p) := by
  simp only [squareChord, prod_mul_distrib, pow_add, pow_one, pow_mul, mul_inv, ← inv_pow]
  rw [show (∏ i ∈ range p, (1 - w * (w ^ n) ^ i)) = 1 - w ^ p by
    simpa only [mul_comm] using distribution hp hw w]
  congr 1
  simpa only [mul_comm, inv_pow] using distribution hp hw.inv w⁻¹

theorem squareErase {p n j : ℕ} (hp : 0 < p) {w : A} (hw : IsPrimitiveRoot (w ^ n) p)
    (hj : j ∈ range p) (he : w ^ (1 + n * j) = 1) :
    ∏ i ∈ (range p).erase j, squareChord (w ^ (1 + n * i)) = (p : A) ^ 2 := by
  rw [pow_add, pow_one, pow_mul, mul_comm] at he
  have hi : ((w ^ n)⁻¹) ^ j * w⁻¹ = 1 := by rw [inv_pow, ← mul_inv, he, inv_one]
  rw [sq]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (distributionErase hp hw hj he)
    (distributionErase hp hw.inv hj hi))
  simp only [squareChord, prod_mul_distrib, pow_add, pow_one, pow_mul, mul_inv, inv_pow,
    mul_comm]

def lifts (p n : ℕ) : Finset ℕ := (range p).filter fun i => ¬p ∣ 1 + n * i

theorem lifts_pos {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 < (lifts p n).card :=
  card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hp.pos, by simp [hp.not_dvd_one]⟩⟩

theorem lift_coprime {p n i : ℕ} (hp : p.Prime) (hi : i ∈ lifts p n) :
    (1 + n * i).Coprime (p * n) :=
  (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm.mul_right
    ((Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _))

theorem lifts_cases {p : ℕ} (hp : p.Prime) (n : ℕ) :
    lifts p n = range p ∨
      ∃ j ∈ range p, p ∣ 1 + n * j ∧ lifts p n = (range p).erase j := by
  by_cases h : ∃ j ∈ range p, p ∣ 1 + n * j
  · obtain ⟨j, hj, hd⟩ := h
    refine Or.inr ⟨j, hj, hd, ?_⟩
    let : Fact p.Prime := ⟨hp⟩
    have key (i : ℕ) (hi : i ∈ range p) : p ∣ 1 + n * i ↔ i = j := by
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      push_cast at hd ⊢
      have h0 : (n : ZMod p) ≠ 0 := by intro h0; simp [h0] at hd
      refine ⟨fun he => ?_, fun e => e.symm ▸ hd⟩
      have e := mul_left_cancel₀ h0 (add_left_cancel (he.trans hd.symm))
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
    ext i
    by_cases hi : i ∈ range p
    · simp [lifts, hi, key i hi]
    · simp [lifts, hi]
  · exact Or.inl (filter_true_of_mem fun i hi hd => h ⟨i, hi, hd⟩)

theorem primeChordNorm {p n : ℕ} (hp : p.Prime) {w : A} (hw : w ^ (p * n) = 1)
    (hne : w ≠ 1) :
    Span n (∏ i ∈ lifts p n, squareChord (w ^ (1 + n * i))) := by
  by_cases h : w ^ n = 1
  · simpa only [pow_add, pow_one, pow_mul, h, one_pow, mul_one, prod_const] using
      (Span.atom h hne).natPow (lifts p n).card
  let : Fact p.Prime := ⟨hp⟩
  have hz : IsPrimitiveRoot (w ^ n) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by rw [← pow_mul, Nat.mul_comm, hw]) h)
  have hpn : (w ^ p) ^ n = 1 := by rw [← pow_mul, hw]
  rcases lifts_cases hp n with hfull | ⟨j, hj, hd, he⟩
  · have hne' : w ^ p ≠ 1 := by
      intro h0
      have he := squareDistribution hp.pos hz
      rw [h0, show squareChord 1 = 0 by simp [squareChord]] at he
      obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.mp he
      have hprim : IsPrimitiveRoot w p := IsPrimitiveRoot.iff_orderOf.mpr
        (orderOf_eq_prime h0 hne)
      exact squareChord_ne (fun e => (mem_filter.mp (show i ∈ lifts p n by rwa [hfull])).2
        (hprim.dvd_of_pow_eq_one _ e)) hi0
    rw [hfull, squareDistribution hp.pos hz]
    exact .atom hpn hne'
  rw [he]
  by_cases h0 : w ^ (1 + n * j) = 1
  · rw [squareErase hp.pos hz hj h0]
    exact Span.natPow (by simpa using Span.rat (m := n) p (by exact_mod_cast hp.pos)) _
  have h1 : w ^ p ≠ 1 := by
    obtain ⟨k, hk⟩ := hd
    exact fun e => h0 (by rw [hk, pow_mul, e, one_pow])
  have h2 : (w ^ (1 + n * j)) ^ n = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul, ← pow_mul, Nat.mul_comm k, pow_mul, hpn, one_pow]
  have eq := Finset.prod_erase_mul (range p) (fun i => squareChord (w ^ (1 + n * i))) hj
  rw [squareDistribution hp.pos hz] at eq
  rw [(eq_div_iff (squareChord_ne h0)).mpr eq]
  exact (Span.atom hpn h1).div (.atom h2 h0)

end Trig194181
end

noncomputable section
namespace Trig194181
open IntermediateField Finset

theorem primeActions {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ σ : ℕ → Aut, ∀ i ∈ lifts p n,
      (∀ z : A, z ^ (p * n) = 1 → σ i z = z ^ (1 + n * i)) ∧
      (∀ x ∈ fieldAt n, σ i x = x) := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have hpn := Nat.mul_pos hp.pos hn
  have : NeZero (p * n) := ⟨hpn.ne'⟩
  have : NeZero ((p * n : ℕ) : A) := ⟨by exact_mod_cast hpn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (p * n)
  have ex (i : ℕ) : ∃ τ : Aut, i ∈ lifts p n → τ ζ = ζ ^ (1 + n * i) := by
    by_cases hi : i ∈ lifts p n
    · obtain ⟨τ, hτ⟩ := autOfCoprime hpn hζ (lift_coprime hp hi)
      exact ⟨τ, fun _ => hτ⟩
    exact ⟨1, fun h => (hi h).elim⟩
  choose σ hσ using ex
  refine ⟨σ, fun i hi => ?_⟩
  have h (z : A) (hz : z ^ (p * n) = 1) : σ i z = z ^ (1 + n * i) := by
    obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hσ i hi, ← pow_mul, Nat.mul_comm, pow_mul]
  refine ⟨h, fun x hx => ?_⟩
  have hr : IsPrimitiveRoot (ζ ^ p) n := hζ.pow hpn rfl
  rw [fieldAt_eq hn hr] at hx
  apply agreeOnGenerator hx (σ := σ i) (τ := 1)
  rw [h _ (by rw [Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]), pow_add, pow_one, pow_mul,
    hr.pow_eq_one, one_pow, mul_one]
  rfl

theorem Span.normPrime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) {x : A}
    (hx : Span (p * n) x) (hm : x ∈ fieldAt n) : Span n (x ^ (lifts p n).card) := by
  obtain ⟨σ, hσ⟩ := primeActions hp hn
  have e : x ^ (lifts p n).card = ∏ i ∈ lifts p n, σ i x := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => ((hσ i hi).2 x hm).symm
  rw [e]
  clear hm e
  induction hx with
  | rat q hq =>
    simp only [map_ratCast, prod_const]
    exact (Span.rat q hq).natPow _
  | @atom z hz hne =>
    convert primeChordNorm hp hz hne using 1
    exact Finset.prod_congr rfl fun i hi => by
      simp only [squareChord, map_mul, map_sub, map_one, map_inv₀, (hσ i hi).1 z hz]
  | mul _ _ h1 h2 =>
    simp only [map_mul, prod_mul_distrib]
    exact h1.mul h2
  | pow _ k h1 =>
    simp only [map_zpow₀, prod_zpow]
    exact h1.pow k

theorem Span.normDown {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x : A} (hx : Span m x)
    (hf : x ∈ fieldAt n) : ∃ k : ℕ, 0 < k ∧ Span n (x ^ k) := by
  have aux (a : ℕ) (ha : 0 < a) {z : A} (hz : Span (a * n) z) (he : z ∈ fieldAt n) :
      ∃ k : ℕ, 0 < k ∧ Span n (z ^ k) := by
    induction a using induction_on_primes generalizing z with
    | zero => exact (lt_irrefl 0 ha).elim
    | one =>
      rw [one_mul] at hz
      exact ⟨1, one_pos, by rwa [pow_one]⟩
    | prime_mul p b hp ih =>
      have hb : 0 < b := Nat.pos_of_ne_zero (fun h => ha.ne' (by rw [h, mul_zero]))
      rw [Nat.mul_assoc] at hz
      have ht := hz.normPrime hp (Nat.mul_pos hb hn) (fieldAt_mono (dvd_mul_left n b) he)
      obtain ⟨k, hk, hs⟩ := ih hb ht (pow_mem he _)
      exact ⟨_, Nat.mul_pos (lifts_pos hp (b * n)) hk, by rwa [pow_mul]⟩
  exact aux m hm (hx.mono (dvd_mul_right _ _)) hf

theorem chordSpan {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : chord z ≠ 0) : Span m (chord z) := by
  have h0 : z ≠ 0 := by intro h; simp [h, hm.ne'] at hz
  have h1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num [chord])
  have h : Span m (4 * chord z) := (chord_product z h0).symm ▸
    (show Span m ((1 - z) * (1 - z⁻¹)) from .atom hz h1)
  have h4 : Span m 4 := by simpa using Span.rat (m := m) 4 (by decide)
  simpa using h.div h4

theorem wordSpan (l : List (ℚ × ℤ)) (hne : word l ≠ 0) :
    ∃ (m : ℕ) (z : A), 0 < m ∧ Span m z ∧ inc z = ↑(word l ^ 2) := by
  induction l with
  | nil => exact ⟨1, 1, one_pos, by simpa using Span.rat (m := 1) 1 one_pos, by simp [word]⟩
  | cons t l ih =>
    change Real.sin ((t.1 : ℝ) * Real.pi) ^ t.2 * word l ≠ 0 at hne
    obtain ⟨m, c, hm, hc, he⟩ := ih (right_ne_zero_of_mul hne)
    obtain ⟨z, hz, ez⟩ := sineChord t.1
    have hs : Span t.1.den (chord z ^ t.2) := by
      by_cases h0 : t.2 = 0
      · rw [h0, zpow_zero]
        simpa using Span.rat (m := t.1.den) 1 one_pos
      apply Span.pow
      apply chordSpan t.1.den_pos hz
      intro h
      rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero, sq_eq_zero_iff] at ez
      exact hne (by rw [ez, zero_zpow _ h0, zero_mul])
    refine ⟨t.1.den * m, _, Nat.mul_pos t.1.den_pos hm,
      (hs.mono (dvd_mul_right _ m)).mul (hc.mono (dvd_mul_left _ _)), ?_⟩
    change inc _ = ↑((Real.sin ((t.1 : ℝ) * Real.pi) ^ t.2 * word l) ^ 2)
    rw [map_mul, map_zpow₀, ez, he, mul_pow, Complex.ofReal_mul, ← Complex.ofReal_zpow,
      sq, mul_zpow, sq, sq]

theorem allLevels.span {x : A} (h : allLevels x) : ∃ m : ℕ, 0 < m ∧ Span m x := by
  obtain ⟨hne, l, _, he⟩ := h
  have hw : word l ≠ 0 := by
    intro h0
    apply hne
    apply (show Function.Injective inc from inc.injective)
    rw [he, h0, sq, zero_mul, Complex.ofReal_zero, map_zero]
  obtain ⟨m, z, hm, hz, e⟩ := wordSpan l hw
  exact ⟨m, hm, (inc.injective (e.trans he.symm)) ▸ hz⟩

end Trig194181
end

/-
Translate the integral powers of squared chords into lists of
rational angles. The rational part absorbs the powers of four.
An atom excludes the identity root, so a negative exponent
never introduces division by zero.

The norm proves membership at the lower level for some positive
power. The last step requires saturation of the lower group
inside the higher group. The statements here separate this
condition from the projection formulation and from the proof
of the field bound.
-/

noncomputable section
namespace Trig194181
open OMA.S_mo_194181 Polynomial

theorem level.mul {n : ℕ} {x y : A} (hx : level n x) (hy : level n y) :
    level n (x * y) := by
  obtain ⟨l, q, hl, hf, hq, ex⟩ := hx
  obtain ⟨r, p, hr, hg, hp, ey⟩ := hy
  refine ⟨l ++ r, q * p, ?_, ?_, mul_pos hq hp, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hl t) (hr t)
  · intro t ht
    exact (List.mem_append.mp ht).elim (hf t) (hg t)
  · have h : word (l ++ r) = word l * word r := by simp [word]
    rw [map_mul, ex, ey, ← Complex.ofReal_mul, Rat.cast_mul, h, mul_pow, mul_mul_mul_comm]

theorem level.rat {n : ℕ} {q : ℚ} (hq : 0 < q) : level n (q : A) :=
  ⟨[], q, by simp [valid], by simp [angles], hq, by simp [word]⟩

theorem chordAngle {n : ℕ} (hn : 0 < n) {z : A} (hz : z ^ n = 1) :
    ∃ k : Fin n, inc (chord z) = ↑(Real.sin ((((k.val : ℚ) / n : ℚ) : ℝ) * Real.pi) ^ 2) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, he⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one
    (show inc z ^ n = 1 by rw [← map_pow, hz, map_one])
  have e : inc z = phase ((i : ℚ) / n) := by
    rw [← he, ← Complex.exp_nat_mul, phase]
    push_cast
    congr 1
    ring
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [Real.sin_sq_eq_half_sub]
  simp only [chord, map_sub, map_div₀, map_one, map_ofNat, map_add, map_inv₀, e,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.cos,
    neg_mul, Complex.exp_neg, phase]

theorem atomLevel {n : ℕ} (hn : 0 < n) {z : A} (hz : z ^ n = 1)
    (hne : z ≠ 1) (e : ℤ) : level n (squareChord z ^ e) := by
  have hz0 : z ≠ 0 := by intro h; simp [h, hn.ne'] at hz
  have eq : squareChord z = 4 * chord z := (chord_product z hz0).symm
  obtain ⟨k, hk⟩ := chordAngle hn hz
  let q := (k.val : ℚ) / n
  have hs : Real.sin ((q : ℝ) * Real.pi) ≠ 0 := by
    intro h0
    apply squareChord_ne hne
    apply (show Function.Injective inc from inc.injective)
    rw [eq, map_mul, hk, show Real.sin _ = 0 from h0, sq, zero_mul, Complex.ofReal_zero,
      mul_zero, map_zero]
  refine ⟨[(q, e)], 4 ^ e, ?_, ?_, zpow_pos (by decide) _, ?_⟩
  · simpa only [valid, List.mem_singleton, forall_eq] using (fun _ : e < 0 => hs)
  · intro t ht
    rw [List.mem_singleton.mp ht]
    exact ⟨k, rfl⟩
  · have hw : word [(q,e)] = Real.sin ((q : ℝ) * Real.pi) ^ e := by simp [word]
    rw [eq, mul_zpow, map_mul, map_zpow₀, map_zpow₀, hk, hw, map_ofNat,
      ← Complex.ofReal_zpow, Complex.ofReal_mul, Rat.cast_zpow, Rat.cast_ofNat,
      Complex.ofReal_zpow 4, Complex.ofReal_ofNat, sq, mul_zpow, sq]

theorem Span.toLevel {n : ℕ} (hn : 0 < n) {x : A} (hx : Span n x) : level n x := by
  suffices h : ∀ e : ℤ, level n (x ^ e) by simpa using h 1
  induction hx with
  | rat q hq =>
    intro e
    rw [← Rat.cast_zpow]
    exact level.rat (zpow_pos hq _)
  | atom hz he => exact atomLevel hn hz he
  | mul _ _ hl hr =>
    intro e
    rw [mul_zpow]
    exact (hl e).mul (hr e)
  | pow _ k h =>
    intro e
    rw [← zpow_mul]
    exact h _

theorem allLevels.norm {n : ℕ} (hn : 0 < n) {x : A} (hx : allLevels x)
    (hf : x ∈ fieldAt n) : ∃ k : ℕ, 0 < k ∧ level n (x ^ k) := by
  obtain ⟨m, hm, hs⟩ := hx.span
  obtain ⟨k, hk, he⟩ := hs.normDown hn hm hf
  exact ⟨k, hk, he.toLevel hn⟩

theorem descendProjection {n : ℕ} (hn : 0 < n) (P : A → A)
    (bounded : ∀ c, allLevels c → level n (P c))
    (powers : ∀ c, allLevels c → ∀ e : ℕ, P (c ^ e) = P c ^ e)
    (fixed : ∀ c, level n c → P c = c) : descends (fieldAt n) n :=
  descends_of_projection _ _ P bounded powers fixed fun _ hc => hc.norm hn

def saturatedAt (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → n ∣ m → ∀ x : A, Span m x → ∀ k : ℕ, 0 < k → Span n (x ^ k) → Span n x

theorem descendSaturated {n : ℕ} (hn : 0 < n) (hs : saturatedAt n) :
    descends (fieldAt n) n := by
  intro x hx hf
  obtain ⟨m, hm, h⟩ := hx.span
  obtain ⟨k, hk, he⟩ := h.normDown hn hm hf
  exact (hs (m * n) (Nat.mul_pos hm hn) (dvd_mul_left _ _) x
    (h.mono (dvd_mul_right _ _)) k hk he).toLevel hn

theorem boundedInput {i : RootInput} {x : ℝ} (hu : ∃! w : ℝ, IsRootInInterval i w)
    (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    (hs : saturatedAt (bound H)) :
    HasSimpleTrigRepresentation x ↔ x = 0 ∨ atLevel x (exponent i) (bound H) :=
  inputLevelCriterion hu hx hc (descendSaturated (bound_pos hc.2.2.1) hs)

end Trig194181
end

/-
Choose a solution of minimal maximum absolute coordinate m.
Round the coordinates of k/m times this solution down to integers.
Two equal images along the resulting path would allow deleting
the intervening segment. Each new coordinate then has absolute
value strictly less than m, including negative coordinates.
-/

noncomputable section
namespace Trig194181
open Finset

def interpolate (m k : ℕ) (x : ℤ) : ℤ := x * k / m

theorem shortenCoord {m i j : ℕ} (hij : i < j) (hj : j ≤ m) {x : ℤ}
    (hx : x.natAbs ≤ m) :
    (x + interpolate m i x - interpolate m j x).natAbs < m := by
  have hm : (0 : ℤ) < m := by omega
  have h1 := Int.ediv_mul_add_emod (x * i) m
  have h2 := Int.ediv_mul_add_emod (x * j) m
  have h3 := Int.emod_nonneg (x * i) hm.ne'
  have h4 := Int.emod_lt_of_pos (x * i) hm
  have h5 := Int.emod_nonneg (x * j) hm.ne'
  have h6 := Int.emod_lt_of_pos (x * j) hm
  let d := (m : ℤ) + i - j
  have hd : 0 ≤ d := by unfold d; omega
  have hl : d ≤ (m : ℤ) - 1 := by unfold d; omega
  have hu := mul_le_mul_of_nonneg_right (show x ≤ (m : ℤ) by omega) hd
  have hv := mul_le_mul_of_nonneg_right (show -(m : ℤ) ≤ x by omega) hd
  have hw := mul_le_mul_of_nonneg_left hl hm.le
  unfold d at hu hv hw
  let y := x + interpolate m i x - interpolate m j x
  have hya : y < m := by
    apply lt_of_mul_lt_mul_right _ hm.le
    unfold y interpolate
    linarith only [h1,h2,h3,h6,hu,hw]
  have hyb : -(m : ℤ) < y := by
    apply lt_of_mul_lt_mul_right _ hm.le
    unfold y interpolate
    linarith only [h1,h2,h4,h5,hv,hw]
  change y.natAbs < m
  omega

variable {ι J : Type*} [Fintype ι]

def linLogs (v : ι → J → ℝ) (e : ι → ℤ) (j : J) : ℝ :=
  ∑ i, (e i : ℝ) * v i j

theorem interpolatedBound (v : ι → J → ℝ) (e : ι → ℤ)
    {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ m) (j : J) :
    |linLogs v (fun i => interpolate m k (e i)) j| ≤ |linLogs v e j| + ∑ i, |v i j| := by
  let r (i : ι) := e i * (k : ℤ) % m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have eq : linLogs v (fun i => interpolate m k (e i)) j * m =
      linLogs v e j * k - linLogs v r j := by
    unfold linLogs
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have h : (interpolate m k (e i) : ℝ) * m + r i = (e i : ℝ) * k := by
      exact_mod_cast Int.ediv_mul_add_emod (e i * (k : ℤ)) m
    linear_combination (v i j) * h
  apply le_of_mul_le_mul_right _ hm'
  calc
    _ = |linLogs v e j * k - linLogs v r j| := by rw [← eq, abs_mul, abs_of_pos hm']
    _ ≤ |linLogs v e j * k| + |linLogs v r j| := abs_sub _ _
    _ ≤ (|linLogs v e j| + ∑ i, |v i j|) * m := by
      rw [add_mul, abs_mul, Nat.abs_cast]
      refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (abs_nonneg _)) ?_
      rw [linLogs, sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hmi : (0 : ℤ) < m := by exact_mod_cast hm
      have h0 : 0 ≤ r i := Int.emod_nonneg _ hmi.ne'
      have h1 : r i < m := Int.emod_lt_of_pos _ hmi
      rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ r i)]
      exact_mod_cast h1.le

theorem boundedWitness (v : ι → J → ℝ) (t : J → ℝ) (B : Finset (J → ℝ))
    (hb : ∀ e, (∀ j, |linLogs v e j| ≤ |t j| + ∑ i, |v i j|) → linLogs v e ∈ B)
    (h : ∃ e, linLogs v e = t) :
    ∃ e, linLogs v e = t ∧ ∀ i, (e i).natAbs ≤ B.card := by
  classical
  have ex : ∃ m : ℕ, ∃ e, linLogs v e = t ∧ ∀ i, (e i).natAbs ≤ m := by
    obtain ⟨e, he⟩ := h
    exact ⟨univ.sup fun i => (e i).natAbs, e, he, fun i => le_sup (f := fun i => (e i).natAbs) (mem_univ i)⟩
  let m := Nat.find ex
  obtain ⟨e, he, hm⟩ := Nat.find_spec ex
  change ∀ i, (e i).natAbs ≤ m at hm
  refine ⟨e, he, fun i => (hm i).trans ?_⟩
  by_cases h0 : m = 0
  · exact h0 ▸ Nat.zero_le _
  let u (k : ℕ) (a : ι) := interpolate m k (e a)
  have inj {k l : ℕ} (hkl : k < l) (hl : l ≤ m) (eq : linLogs v (u k) = linLogs v (u l)) :
      False := by
    let f := fun a => e a + u k a - u l a
    have hf : linLogs v f = t := by
      funext j
      have hsum : linLogs v f j = linLogs v e j + linLogs v (u k) j - linLogs v (u l) j := by
        simp only [f, linLogs, Int.cast_sub, Int.cast_add, sub_mul, add_mul, sum_sub_distrib,
          sum_add_distrib]
      rw [hsum, he, eq, add_sub_cancel_right]
    have hs (a : ι) : (f a).natAbs ≤ m - 1 :=
      Nat.le_pred_of_lt (shortenCoord hkl hl (hm a))
    exact (Nat.not_le_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos))
      (Nat.find_min' ex ⟨f, hf, hs⟩)
  rw [← card_range m]
  apply card_le_card_of_injOn (fun k => linLogs v (u k))
  · intro k hk
    apply hb
    rw [← he]
    exact interpolatedBound v e (Nat.pos_of_ne_zero h0) (mem_range.mp hk).le
  · intro k hk l hl eq
    rcases lt_trichotomy k l with h | h | h
    · exact (inj h (mem_range.mp hl).le eq).elim
    · exact h
    · exact (inj h (mem_range.mp hk).le eq.symm).elim

end Trig194181
end

noncomputable section
namespace Trig194181
open IntermediateField

theorem rootRatio {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : z ≠ 1) (σ τ : Aut) : IsIntegral ℤ ((1 - σ z) / (1 - τ z)) := by
  have hn : 0 < orderOf z := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hz⟩)
  let : NeZero (orderOf z) := ⟨hn.ne'⟩
  have hτ := (IsPrimitiveRoot.orderOf z).map_of_injective τ.injective
  obtain ⟨i, _, hi⟩ := hτ.eq_pow_of_pow_eq_one
    (show σ z ^ orderOf z = 1 by rw [← map_pow, pow_orderOf_eq_one, map_one])
  have he : (1 - σ z) / (1 - τ z) = ∑ j ∈ Finset.range i, τ z ^ j := by
    have h : τ z ≠ 1 := by simpa using hne
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
    rw [← hi]
    linear_combination geom_sum_mul (τ z) i
  rw [he]
  exact IsIntegral.sum _ (fun j _ => (hτ.isIntegral hn).pow j)

theorem Span.ratio {m : ℕ} (hm : 0 < m) {x : A} (h : Span m x) (σ τ : Aut) :
    IsIntegral ℤ (σ x / τ x) := by
  induction h generalizing σ τ with
  | rat q hq =>
    have h0 : (q : A) ≠ 0 := by exact_mod_cast hq.ne'
    rw [map_ratCast, map_ratCast, div_self h0]
    exact isIntegral_one
  | @atom z hz he =>
    simp only [squareChord, map_mul, map_sub, map_one]
    rw [mul_div_mul_comm]
    exact (rootRatio hm hz he σ τ).mul
      (rootRatio hm (z := z⁻¹) (by rw [inv_pow, hz, inv_one]) (mt inv_eq_one.mp he) σ τ)
  | mul _ _ h1 h2 =>
    rw [map_mul, map_mul, mul_div_mul_comm]
    exact (h1 σ τ).mul (h2 σ τ)
  | pow _ k ih =>
    rw [map_zpow₀, map_zpow₀, ← div_zpow]
    cases k with
    | ofNat k => exact (ih σ τ).pow k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, inv_div]
      exact (ih τ σ).pow _

theorem Span.ne {m : ℕ} {x : A} (h : Span m x) : x ≠ 0 := by
  induction h with
  | rat _ h => exact_mod_cast h.ne'
  | atom _ he => exact squareChord_ne he
  | mul _ _ ha hb => exact mul_ne_zero ha hb
  | pow _ k h => exact zpow_ne_zero k h

theorem Span.nonneg {m : ℕ} (hm : 0 < m) {x : A} (h : Span m x) : NonnegConj x := by
  induction h with
  | rat q h =>
    exact fun σ => ⟨q, (Rat.cast_pos.mpr h).le, by
      rw [map_ratCast, map_ratCast, Complex.ofReal_ratCast]⟩
  | @atom z hz _ =>
    have h0 : z ≠ 0 := by intro h; simp [h, hm.ne'] at hz
    rw [show squareChord z = 4 * chord z from (chord_product z h0).symm]
    exact NonnegConj.mul (fun σ => ⟨4, by norm_num, by rw [map_ofNat, map_ofNat, Complex.ofReal_ofNat]⟩) (chordNonneg _ hm hz)
  | mul _ _ ha hb => exact ha.mul hb
  | pow _ k h => exact h.zpow k

theorem Span.mem {m : ℕ} {x : A} (h : Span m x) : x ∈ fieldAt m := by
  induction h with
  | rat q _ => exact SubfieldClass.ratCast_mem _ _
  | atom hz _ =>
    have h := rootInField hz
    exact mul_mem (sub_mem (one_mem _) h) (sub_mem (one_mem _) (inv_mem h))
  | mul _ _ ha hb => exact mul_mem ha hb
  | pow _ _ h => exact zpow_mem h _

theorem integralGap {x : A} (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    ∃ σ : Aut, 1 ≤ ‖inc (σ x)‖ := by
  let K := ℚ⟮x⟯
  let := IntermediateField.adjoin.finiteDimensional (integralA x)
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : IsGalois ℚ A := galoisA
  let a : K := AdjoinSimple.gen ℚ x
  have ha : IsIntegral ℤ a :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hi
  let b : NumberField.RingOfIntegers K := ⟨a, ha⟩
  have hb : b ≠ 0 := fun h => hx (congrArg (fun t : NumberField.RingOfIntegers K =>
    K.val t.val) h)
  obtain ⟨f, hf⟩ := NumberField.exists_conjugate_one_le_norm hb
  have hfa : IsIntegral ℚ (f a) := (IsIntegral.of_finite ℚ a).map f.toRatAlgHom
  let y : A := ⟨f a, mem_algebraicClosure_iff'.mpr hfa⟩
  have e : IsConjRoot ℚ y x := by
    change minpoly ℚ y = minpoly ℚ (K.val a)
    rw [← minpoly.algHom_eq inc inc.injective y, minpoly.algHom_eq K.val K.val.injective]
    exact minpoly.algHom_eq f.toRatAlgHom f.toRatAlgHom.injective a
  obtain ⟨σ, hσ⟩ := e.exists_algEquiv
  exact ⟨σ, hσ.symm ▸ (show 1 ≤ ‖inc y‖ from hf)⟩

def logVec (x : A) (σ : Aut) : ℝ := Real.log ‖inc (σ x)‖ - Real.log ‖inc x‖

theorem logVec_mul {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (σ : Aut) :
    logVec (x * y) σ = logVec x σ + logVec y σ := by
  simp only [logVec, map_mul, norm_mul]
  rw [Real.log_mul (by simp [hx]) (by simp [hy]), Real.log_mul (by simp [hx]) (by simp [hy])]
  ring

theorem logVec_zpow (x : A) (k : ℤ) (σ : Aut) :
    logVec (x ^ k) σ = k * logVec x σ := by
  simp only [logVec, map_zpow₀, norm_zpow, Real.log_zpow, mul_sub]

theorem logVec_div {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (σ : Aut) :
    logVec (x / y) σ = logVec x σ - logVec y σ := by
  rw [div_eq_mul_inv, logVec_mul hx (inv_ne_zero hy), ← zpow_neg_one y, logVec_zpow]
  simp [sub_eq_add_neg]

theorem Span.small {m : ℕ} (hm : 0 < m) {x : A} (h : Span m x)
    (hb : ∀ σ, |logVec x σ| < 1 / 4) : ∃ q : ℚ, x = q := by
  have : IsGalois ℚ A := galoisA
  suffices x ∈ Set.range (algebraMap ℚ A) by
    obtain ⟨q, he⟩ := this
    rw [eq_ratCast] at he
    exact ⟨q, he.symm⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  by_contra he
  have h0 : σ x / x - 1 ≠ 0 := sub_ne_zero.mpr (fun h1 => he ((div_eq_one_iff_eq h.ne).mp h1))
  obtain ⟨τ, ht⟩ := integralGap ((h.ratio hm σ 1).sub isIntegral_one) h0
  obtain ⟨a, ha, ea⟩ := h.nonneg hm (τ * σ)
  obtain ⟨b, hb', eb⟩ := h.nonneg hm τ
  have ha0 : 0 < a := ha.lt_of_ne' (by
    intro he
    have hh : inc ((τ * σ) x) ≠ 0 := by simp [h.ne]
    exact hh (by rw [ea, he, Complex.ofReal_zero]))
  have hb0 : 0 < b := hb'.lt_of_ne' (by
    intro he
    have hh : inc (τ x) ≠ 0 := by simp [h.ne]
    exact hh (by rw [eb, he, Complex.ofReal_zero]))
  have hu := (abs_lt.mp (hb (τ * σ))).2
  have hl := (abs_lt.mp (hb τ)).1
  rw [logVec, ea, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hu
  rw [logVec, eb, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb'] at hl
  have hd : 0 < a / b := div_pos ha0 hb0
  have he2 : a / b < 2 := by
    apply (Real.log_lt_log_iff hd (by norm_num)).mp
    rw [Real.log_div ha0.ne' hb0.ne']
    linarith [Real.log_two_gt_d9]
  rw [AlgEquiv.mul_apply] at ea
  change 1 ≤ ‖inc (τ (σ x / x - 1))‖ at ht
  rw [map_sub, map_one, map_div₀, map_sub, map_one, map_div₀, ea, eb,
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at ht
  exact (not_lt.mpr ht) (abs_lt.mpr ⟨by linarith, by linarith⟩)

end Trig194181
end

/-
Sampling a conjugate at each possible image of one primitive root
suffices to identify a log vector at the given level.
-/

noncomputable section
namespace Trig194181
open IntermediateField Finset

theorem sampleAut {m : ℕ} (hm : 0 < m) :
    ∃ a : Fin m → Aut, ∀ σ : Aut, ∃ i, ∀ x ∈ fieldAt m, σ x = a i x := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : A) := ⟨by exact_mod_cast hm.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A m
  have ex (i : Fin m) : ∃ τ : Aut, ∀ σ : Aut, z ^ i.val = σ z → σ z = τ z := by
    by_cases h : ∃ σ : Aut, z ^ i.val = σ z
    · obtain ⟨σ, hσ⟩ := h
      exact ⟨σ, fun _ he => he.symm.trans hσ⟩
    exact ⟨1, fun σ he => (h ⟨σ, he⟩).elim⟩
  choose a ha using ex
  refine ⟨a, fun σ => ?_⟩
  obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one
    (show (σ z) ^ m = 1 by rw [← map_pow, hz.pow_eq_one, map_one])
  rw [fieldAt_eq hm hz]
  exact ⟨⟨i, hi⟩, fun _ hx => agreeOnGenerator hx (ha _ σ he)⟩

def binIndex (b : ℕ) (x : ℝ) := ⌊4 * (x + b)⌋₊

theorem binIndex_lt {b : ℕ} {x : ℝ} (h : |x| ≤ b) : binIndex b x < 8 * b + 1 := by
  unfold binIndex
  apply Nat.lt_succ_of_le
  have e := abs_le.mp h
  have he := Nat.floor_le (show 0 ≤ 4 * (x + b) by linarith)
  have : (⌊4 * (x + b)⌋₊ : ℝ) ≤ 8 * b := by linarith
  exact_mod_cast this

theorem binIndex_close {b : ℕ} {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b)
    (he : binIndex b x = binIndex b y) : |x - y| < 1 / 4 := by
  unfold binIndex at he
  have h1 := Nat.floor_le (show 0 ≤ 4 * (x + b) by linarith [(abs_le.mp hx).1])
  have h2 := Nat.floor_le (show 0 ≤ 4 * (y + b) by linarith [(abs_le.mp hy).1])
  have h3 := Nat.lt_floor_add_one (4 * (x + b))
  have h4 := Nat.lt_floor_add_one (4 * (y + b))
  rw [he] at h1 h3
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def logSet (m b : ℕ) : Set (Aut → ℝ) :=
  {v | (∃ x, Span m x ∧ v = logVec x) ∧ ∀ σ, |v σ| ≤ b}

theorem logPacking {m : ℕ} (hm : 0 < m) (b : ℕ) :
    ∃ S : Finset (Aut → ℝ), S.card ≤ (8 * b + 1) ^ m ∧ ∀ v ∈ logSet m b, v ∈ S := by
  classical
  obtain ⟨a, ha⟩ := sampleAut hm
  let T := logSet m b
  let f : T → Fin m → Fin (8 * b + 1) :=
    fun v i => ⟨binIndex b (v.val (a i)), binIndex_lt (v.property.2 (a i))⟩
  have hf : Function.Injective f := by
    intro u v he
    obtain ⟨x, hx, ex⟩ := u.property.1
    obtain ⟨y, hy, ey⟩ := v.property.1
    have hb (σ : Aut) : |logVec (x / y) σ| < 1 / 4 := by
      obtain ⟨i, hi⟩ := ha σ
      rw [logVec_div hx.ne hy.ne]
      have e1 : logVec x σ = logVec x (a i) := by rw [logVec, logVec, hi x hx.mem]
      have e2 : logVec y σ = logVec y (a i) := by rw [logVec, logVec, hi y hy.mem]
      rw [e1, e2, ← ex, ← ey]
      exact binIndex_close (u.property.2 _) (v.property.2 _) (congrArg Fin.val (congrFun he i))
    obtain ⟨q, hq⟩ := (hx.div hy).small hm hb
    apply Subtype.ext
    rw [ex, ey]
    funext σ
    have h0 : logVec (x / y) σ = 0 := by rw [hq, logVec, map_ratCast, sub_self]
    exact sub_eq_zero.mp ((logVec_div hx.ne hy.ne σ).symm.trans h0)
  let : Fintype T := Fintype.ofInjective f hf
  refine ⟨T.toFinset, ?_, fun v hv => Set.mem_toFinset.mpr hv⟩
  simpa only [Set.toFinset_card, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

variable {ι : Type*} [Fintype ι]

def monomial (g : ι → A) (e : ι → ℤ) := ∏ i, g i ^ e i

theorem spanMonomial {m : ℕ} {g : ι → A} (hg : ∀ i, Span m (g i)) (e : ι → ℤ) :
    Span m (monomial g e) := by
  classical
  unfold monomial
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; simpa using Span.rat (m := m) 1 one_pos
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact ((hg i).pow _).mul ih

theorem logMonomial {g : ι → A} (hg : ∀ i, g i ≠ 0) (e : ι → ℤ) :
    logVec (monomial g e) = linLogs (fun i => logVec (g i)) e := by
  classical
  funext σ
  unfold linLogs monomial
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [logVec]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, logVec_mul (zpow_ne_zero _ (hg i))
      (prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j)), logVec_zpow, ih]

theorem boundedLogs {m b : ℕ} (hm : 0 < m) {g : ι → A} (hg : ∀ i, Span m (g i))
    (t : Aut → ℝ) (hb : ∀ σ, |t σ| + ∑ i, |logVec (g i) σ| ≤ b)
    (he : ∃ e, logVec (monomial g e) = t) :
    ∃ e, logVec (monomial g e) = t ∧ ∀ i, (e i).natAbs ≤ (8 * b + 1) ^ m := by
  obtain ⟨S, hs, hv⟩ := logPacking hm b
  have h0 (i : ι) := (hg i).ne
  simp only [logMonomial h0] at he ⊢
  have H (e : ι → ℤ) (h : ∀ σ, |linLogs (fun i => logVec (g i)) e σ| ≤
      |t σ| + ∑ i, |logVec (g i) σ|) : linLogs (fun i => logVec (g i)) e ∈ S :=
    hv _ ⟨⟨_, spanMonomial hg e, (logMonomial h0 e).symm⟩, fun σ => (h σ).trans (hb σ)⟩
  obtain ⟨e, he, he'⟩ := boundedWitness _ _ _ H he
  exact ⟨e, he, fun i => (he' i).trans hs⟩

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset

theorem ratioBound {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : z ≠ 1) (σ τ : Aut) : ‖inc ((1 - σ z) / (1 - τ z))‖ ≤ m := by
  have hn : 0 < orderOf z := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hz⟩)
  let : NeZero (orderOf z) := ⟨hn.ne'⟩
  have hτ := (IsPrimitiveRoot.orderOf z).map_of_injective τ.injective
  obtain ⟨i, hi, hi'⟩ := hτ.eq_pow_of_pow_eq_one
    (show σ z ^ orderOf z = 1 by rw [← map_pow, pow_orderOf_eq_one, map_one])
  have he : (1 - σ z) / (1 - τ z) = ∑ j ∈ Finset.range i, τ z ^ j := by
    have h : τ z ≠ 1 := by simpa using hne
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
    rw [← hi']
    linear_combination geom_sum_mul (τ z) i
  have hn1 : ‖inc (τ z)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := m) (by
      rw [← map_pow, ← map_pow, hz, map_one, map_one]) hm.ne'
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have him : i ≤ m := hi.le.trans (Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one hz))
  simpa [map_pow, norm_pow, hn1] using him

theorem atomRatioBound {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : z ≠ 1) (σ τ : Aut) : ‖inc (σ (squareChord z) / τ (squareChord z))‖ ≤ (m : ℝ)^2 := by
  simp only [squareChord, map_mul, map_sub, map_one]
  rw [mul_div_mul_comm, map_mul, norm_mul, sq]
  exact mul_le_mul (ratioBound hm hz hne σ τ)
    (ratioBound hm (z := z⁻¹) (by rw [inv_pow, hz, inv_one]) (mt inv_eq_one.mp hne) σ τ)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem logRatioBound {x y : A} (hx : x ≠ 0) (hy : y ≠ 0)
    {b : ℝ} (hb : ‖inc (x / y)‖ ≤ b) :
    Real.log ‖inc x‖ - Real.log ‖inc y‖ ≤ b := by
  have h : 0 < ‖inc (x / y)‖ := norm_pos_iff.mpr (by simp [hx, hy])
  have he := Real.log_le_sub_one_of_pos h
  rw [map_div₀, norm_div, Real.log_div (by simp [hx]) (by simp [hy])] at he
  rw [map_div₀, norm_div] at hb
  linarith

theorem atomLogBound {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : z ≠ 1) (σ : Aut) : |logVec (squareChord z) σ| ≤ (m : ℝ)^2 := by
  have h := squareChord_ne hne
  have he : σ (squareChord z) ≠ 0 := by simpa using h
  exact abs_sub_le_iff.mpr ⟨logRatioBound he h (atomRatioBound hm hz hne σ 1),
    logRatioBound h he (atomRatioBound hm hz hne 1 σ)⟩

def rootHeight (H : ℤ[X]) : ℕ :=
  (range H.natDegree).sup (fun i => (H.coeff i).natAbs) + 1

theorem rootUpper {H : ℤ[X]} (hH : H ≠ 0) {x : A} (hx : aeval x H = 0) :
    ‖inc x‖ ≤ rootHeight H := by
  let i := algebraMap ℤ ℂ
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hr : (H.map i).IsRoot (inc x) := by
    rw [IsRoot, eval_map, ← aeval_def]
    exact (aeval_algHom_apply (inc.restrictScalars ℤ) x H).trans (by rw [hx, map_zero])
  have hu := hr.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff hi).mpr hH)
  suffices h : (H.map i).cauchyBound ≤ (rootHeight H : NNReal) by
    exact_mod_cast NNReal.coe_le_coe.mpr (hu.le.trans h)
  rw [cauchyBound, rootHeight, Nat.cast_add, Nat.cast_one, natDegree_map_eq_of_injective hi]
  have hl : 1 ≤ ‖(H.map i).leadingCoeff‖₊ := by
    rw [leadingCoeff_map_of_injective hi, eq_intCast, ← NNReal.coe_le_coe, NNReal.coe_one,
      coe_nnnorm, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hH)
  refine add_le_add_left ((div_le_self (bot_le : (0 : NNReal) ≤ _) hl).trans ?_) _
  apply Finset.sup_le
  intro j hj
  rw [coeff_map, eq_intCast, ← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_intCast,
    NNReal.coe_natCast]
  have h := le_sup (f := fun k => (H.coeff k).natAbs) hj
  exact_mod_cast (show |H.coeff j| ≤ ((range H.natDegree).sup
    (fun i => (H.coeff i).natAbs) : ℕ) by rw [← Int.natCast_natAbs]; exact_mod_cast h)

def ratioHeight (H : ℤ[X]) := rootHeight H * rootHeight H.reverse

theorem rootRatioHeight {H : ℤ[X]} (hH : H ≠ 0) {x : A} (hx : aeval x H = 0)
    (h0 : x ≠ 0) (σ τ : Aut) : ‖inc (σ x / τ x)‖ ≤ ratioHeight H := by
  have hr (ρ : Aut) : aeval (ρ x) H = 0 :=
    (aeval_algHom_apply (ρ.toAlgHom.restrictScalars ℤ) x H).trans (by rw [hx, map_zero])
  have he : τ x ≠ 0 := by simpa using h0
  let := invertibleOfNonzero he
  have ht : aeval (τ x)⁻¹ H.reverse = 0 := by
    rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff]
    exact hr τ
  rw [div_eq_mul_inv, map_mul, norm_mul, ratioHeight, Nat.cast_mul]
  exact mul_le_mul (rootUpper hH (hr σ)) (rootUpper (mt reverse_eq_zero.mp hH) ht)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem scaledLogHeight {H : ℤ[X]} (hH : H ≠ 0) {x : A} (hx : x ≠ 0)
    {a : ℕ} (ha : 0 < a) (ht : aeval ((a : A) * x) H = 0) (σ : Aut) :
    |logVec x σ| ≤ ratioHeight H := by
  have ha0 : (a : A) ≠ 0 := by exact_mod_cast ha.ne'
  have h0 := mul_ne_zero ha0 hx
  have hσ : σ (a * x) ≠ 0 := by simpa using h0
  have h : |logVec (a * x) σ| ≤ ratioHeight H :=
    abs_sub_le_iff.mpr ⟨logRatioBound hσ h0 (rootRatioHeight hH ht h0 σ 1),
      logRatioBound h0 hσ (rootRatioHeight hH ht h0 1 σ)⟩
  rwa [logVec_mul ha0 hx, show logVec a σ = 0 by rw [logVec, map_natCast, sub_self],
    zero_add] at h

def budget (H : ℤ[X]) (m d : ℕ) := ratioHeight H + m * (d * m ^ 2)

def exponentLimit (H : ℤ[X]) (m d : ℕ) := (8 * budget H m d + 1) ^ m

theorem logBudget {m : ℕ} {g : Fin m → A} (d : ℕ)
    (hg : ∀ i σ, |logVec (g i) σ| ≤ (m : ℝ)^2) {H : ℤ[X]} (hH : H ≠ 0)
    {x : A} (hx : x ≠ 0) {a : ℕ} (ha : 0 < a) (ht : aeval ((a : A) * x) H = 0)
    (σ : Aut) : |logVec x σ| + ∑ i, |logVec (g i ^ d) σ| ≤ budget H m d := by
  rw [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  refine add_le_add (scaledLogHeight hH hx ha ht σ) ?_
  calc
    _ ≤ ∑ _i : Fin m, (d : ℝ) * (m : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← zpow_natCast, logVec_zpow, Int.cast_natCast, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hg i σ) (Nat.cast_nonneg _)
    _ = _ := by simp

end Trig194181
end

/-
Index the generators by the powers of a primitive root.
The zero index contributes the multiplicative identity.
This convention gives a uniform index type even at level one.

Every element of the span is a positive rational times one
monomial. The factor for an individual root has a single
nonzero exponent. Multiplication adds the exponents and
raising to an integer power scales them.

The log vector records ratios of conjugates. Two monomials
with the same vector differ by a rational factor because the
quotient satisfies the small vector criterion. Positivity fixes
the sign of that factor. This lets the bound for an additive
problem supply an exact multiplicative witness without
constructing a basis for the logarithms.
-/

noncomputable section
namespace Trig194181
open Finset

def generators {m : ℕ} (ζ : A) (i : Fin m) : A :=
  if i.val = 0 then 1 else squareChord (ζ ^ i.val)

theorem generatorSpan {m : ℕ} {ζ : A} (hz : IsPrimitiveRoot ζ m) (i : Fin m) :
    Span m (generators ζ i) := by
  unfold generators
  split
  · simpa using Span.rat (m := m) 1 one_pos
  · rename_i h
    exact .atom (by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow])
      (hz.pow_ne_one_of_pos_of_lt h i.isLt)

theorem monomialOne {ι : Type*} [Fintype ι] (g : ι → A) :
    monomial g (fun _ => 0) = 1 := by simp [monomial]

theorem monomialAdd {ι : Type*} [Fintype ι] {g : ι → A} (h : ∀ i, g i ≠ 0)
    (e f : ι → ℤ) : monomial g (fun i => e i + f i) = monomial g e * monomial g f := by
  simp only [monomial, zpow_add₀ (h _), prod_mul_distrib]

theorem monomialScale {ι : Type*} [Fintype ι] (g : ι → A) (e : ι → ℤ) (k : ℤ) :
    monomial g (fun i => e i * k) = monomial g e ^ k := by
  simp only [monomial, zpow_mul, prod_zpow]

theorem monomialPower {ι : Type*} [Fintype ι] (g : ι → A) (e : ι → ℤ) (d : ℕ) :
    monomial (fun i => g i ^ d) e = monomial g e ^ d := by
  simp only [monomial, ← prod_pow]
  exact prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_natCast, zpow_comm]

theorem spanNormal {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    {x : A} (hx : Span m x) :
    ∃ (e : Fin m → ℤ) (q : ℚ), 0 < q ∧ x = q * monomial (generators ζ) e := by
  let : NeZero m := ⟨hm.ne'⟩
  induction hx with
  | rat q hq => exact ⟨fun _ => 0, q, hq, by rw [monomialOne, mul_one]⟩
  | @atom z h he =>
    obtain ⟨k, hk, rfl⟩ := hz.eq_pow_of_pow_eq_one h
    have hk0 : k ≠ 0 := fun h0 => he (by rw [h0, pow_zero])
    let j : Fin m := ⟨k, hk⟩
    refine ⟨fun i => if i = j then 1 else 0, 1, one_pos, ?_⟩
    rw [Rat.cast_one, one_mul, monomial]
    rw [Finset.prod_eq_single j]
    · simp [generators, j, hk0]
    · intro i _ hne
      simp [hne]
    · simp
  | mul _ _ h1 h2 =>
    obtain ⟨e, q, hq, rfl⟩ := h1
    obtain ⟨f, r, hr, rfl⟩ := h2
    refine ⟨fun i => e i + f i, q * r, mul_pos hq hr, ?_⟩
    rw [monomialAdd (fun i => (generatorSpan hz i).ne), Rat.cast_mul, mul_mul_mul_comm]
  | pow _ k h =>
    obtain ⟨e, q, hq, rfl⟩ := h
    exact ⟨fun i => e i * k, q ^ k, zpow_pos hq _, by
      rw [monomialScale, Rat.cast_zpow, mul_zpow]⟩

theorem Span.posRat {m : ℕ} (hm : 0 < m) {x : A} (hx : Span m x)
    {q : ℚ} (hq : x = q) : 0 < q := by
  obtain ⟨a, ha, he⟩ := hx.nonneg hm 1
  change inc x = (a : ℂ) at he
  rw [hq, map_ratCast, ← Complex.ofReal_ratCast, Complex.ofReal_inj] at he
  have h0 : q ≠ 0 := fun h => hx.ne (by rw [hq, h, Rat.cast_zero])
  exact lt_of_le_of_ne (Rat.cast_nonneg (K := ℝ) |>.mp (he.symm ▸ ha)) h0.symm

theorem Span.sameLogs {m : ℕ} (hm : 0 < m) {x y : A} (hx : Span m x)
    (hy : Span m y) (he : logVec x = logVec y) :
    ∃ q : ℚ, 0 < q ∧ x = (q : A) * y := by
  have hr := hx.div hy
  obtain ⟨q, hq⟩ := hr.small hm (fun σ => by
    rw [logVec_div hx.ne hy.ne, he, sub_self, abs_zero]
    norm_num)
  exact ⟨q, hr.posRat hm hq, (div_eq_iff hy.ne).mp hq⟩

theorem Span.compress {ι : Type*} [Fintype ι] {m b : ℕ} (hm : 0 < m)
    {g : ι → A} (hg : ∀ i, Span m (g i)) {x : A} (hx : Span m x)
    (hb : ∀ σ, |logVec x σ| + ∑ i, |logVec (g i) σ| ≤ b)
    (h : ∃ (e : ι → ℤ) (q : ℚ), 0 < q ∧ x = q * monomial g e) :
    ∃ (e : ι → ℤ) (q : ℚ), (∀ i, (e i).natAbs ≤ (8 * b + 1) ^ m) ∧
      0 < q ∧ x = q * monomial g e := by
  obtain ⟨e, q, hq, eq⟩ := h
  have h0 : (q : A) ≠ 0 := by exact_mod_cast hq.ne'
  have he : logVec (monomial g e) = logVec x := by
    funext σ
    rw [eq, logVec_mul h0 (spanMonomial hg e).ne,
      show logVec q σ = 0 by rw [logVec, map_ratCast, sub_self], zero_add]
  obtain ⟨f, hf, hle⟩ := boundedLogs hm hg _ hb ⟨e, he⟩
  obtain ⟨r, hr, er⟩ := hx.sameLogs hm (spanMonomial hg f) hf.symm
  exact ⟨f, r, hle, hr, er⟩

theorem powerSpan {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    {c : A} (hc : Span m c) {q : ℚ} (hq : 0 < q) (d : ℕ) :
    ∃ (e : Fin m → ℤ) (r : ℚ), 0 < r ∧ (q : A) * c ^ d =
      r * monomial (fun i => generators ζ i ^ d) e := by
  obtain ⟨e, s, hs, he⟩ := spanNormal hm hz hc
  exact ⟨e, q * s ^ d, mul_pos hq (pow_pos hs _), by
    rw [he, mul_pow, monomialPower, Rat.cast_mul, Rat.cast_pow, mul_assoc]⟩

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset

def Sized (x : A) (b : ℕ) := IsIntegral ℤ x ∧ ‖inc x‖ ≤ b

theorem Sized.mul {x y : A} {b c : ℕ} (hx : Sized x b) (hy : Sized y c) :
    Sized (x * y) (b * c) :=
  ⟨hx.1.mul hy.1, by rw [map_mul, norm_mul, Nat.cast_mul]; gcongr <;> first | exact hx.2 | exact hy.2⟩

theorem Sized.pow {x : A} {b : ℕ} (hx : Sized x b) (d : ℕ) :
    Sized (x ^ d) (b ^ d) :=
  ⟨hx.1.pow d, by rw [map_pow, norm_pow, Nat.cast_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx.2 _⟩

theorem Sized.mono {x : A} {b c : ℕ} (hx : Sized x b) (h : b ≤ c) : Sized x c :=
  ⟨hx.1, hx.2.trans (by exact_mod_cast h)⟩

theorem sizedSum {ι : Type*} {s : Finset ι} {f : ι → A} {b : ℕ}
    (hf : ∀ i ∈ s, Sized (f i) b) : Sized (∑ i ∈ s, f i) (s.card * b) := by
  refine ⟨IsIntegral.sum _ (fun i hi => (hf i hi).1), ?_⟩
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s := s) fun i hi => (hf i hi).2)

theorem sizedRoot {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1) : Sized z 1 := by
  refine ⟨IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one), ?_⟩
  rw [Nat.cast_one]
  exact (Complex.norm_eq_one_of_pow_eq_one (n := m) (by rw [← map_pow, hz, map_one]) hm.ne').le

theorem sizedNat (m : ℕ) : Sized m m := ⟨isIntegral_natCast _, by simp⟩

theorem sizedDifference {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1) :
    Sized ((m : A) * (1 - z)) (m * (m + 2)) := by
  apply (sizedNat m).mul
  have h := sizedRoot hm hz
  refine ⟨isIntegral_one.sub h.1, ?_⟩
  rw [map_sub, map_one]
  apply (norm_sub_le _ _).trans
  rw [norm_one, Nat.cast_add, Nat.cast_ofNat]
  have he := h.2
  rw [Nat.cast_one] at he
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem sizedReciprocal {m : ℕ} (hm : 0 < m) {z : A} (hz : z ^ m = 1)
    (hne : z ≠ 1) : Sized ((m : A) / (1 - z)) (m * (m + 2)) := by
  have h0 := sub_ne_zero.mpr hne.symm
  have hsum : ∑ i ∈ range m, z ^ i = 0 := by
    apply mul_right_cancel₀ h0
    rw [geom_sum_mul_neg, hz, sub_self, zero_mul]
  have e : (m : A) / (1 - z) = ∑ i ∈ range m, ∑ j ∈ range i, z ^ j := by
    apply (div_eq_iff h0).mpr
    rw [sum_mul]
    simp only [geom_sum_mul_neg, sum_sub_distrib, hsum, sub_zero, sum_const,
      card_range, nsmul_eq_mul, mul_one]
  rw [e]
  refine Sized.mono (sizedSum (b := m+2) ?_) (by rw [card_range])
  intro i hi
  have h (j : ℕ) (_ : j ∈ range i) : Sized (z ^ j) 1 := by
    simpa only [one_pow] using (sizedRoot hm hz).pow j
  apply (sizedSum h).mono
  simp only [card_range, mul_one]
  exact (mem_range.mp hi).le.trans (Nat.le_add_right _ _)

def factorHeight (m : ℕ) := (m * (m + 2)) ^ 2

theorem sizedGenerator {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (i : Fin m) : Sized ((m : A)^2 * generators ζ i) (factorHeight m) ∧
      Sized ((m : A)^2 / generators ζ i) (factorHeight m) := by
  unfold generators
  split
  · have h := ((sizedNat m).mono (Nat.le_mul_of_pos_right m (by omega : 0 < m+2))).pow 2
    rw [mul_one, div_one]
    exact ⟨h,h⟩
  · rename_i h
    have he := hz.pow_ne_one_of_pos_of_lt h i.isLt
    have h1 : (ζ ^ i.val) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have h2 : ((ζ ^ i.val)⁻¹) ^ m = 1 := by rw [inv_pow, h1, inv_one]
    rw [factorHeight, sq, sq, squareChord, mul_mul_mul_comm, mul_div_mul_comm]
    exact ⟨(sizedDifference hm h1).mul (sizedDifference hm h2),
      (sizedReciprocal hm h1 he).mul (sizedReciprocal hm h2 (mt inv_eq_one.mp he))⟩

theorem sizedPower {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (i : Fin m) (k : ℤ) : Sized (((m : A)^2)^k.natAbs / generators ζ i ^ k)
      (factorHeight m ^ k.natAbs) := by
  obtain ⟨h1, h2⟩ := sizedGenerator hm hz i
  cases k with
  | ofNat k => simpa [div_pow] using h2.pow k
  | negSucc k => simpa [mul_pow, zpow_negSucc] using h1.pow (k+1)

def mass {m : ℕ} (e : Fin m → ℤ) := ∑ i, (e i).natAbs

theorem sizedMonomial {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (e : Fin m → ℤ) : Sized (((m : A)^2)^mass e / monomial (generators ζ) e)
      (factorHeight m ^ mass e) := by
  unfold monomial mass
  generalize (univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp [Sized, isIntegral_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, pow_add, pow_add, mul_div_mul_comm]
    exact (sizedPower hm hz i (e i)).mul ih

theorem sizedInteger {q : ℚ} {b : ℕ} (h : Sized (q : A) b) :
    ∃ k : ℤ, k.natAbs ≤ b ∧ q = k := by
  have hi : IsIntegral ℤ q := (isIntegral_algHom_iff (algebraMap ℚ A).toIntAlgHom
    (algebraMap ℚ A).injective).mp (by rw [RingHom.toIntAlgHom_apply, eq_ratCast]; exact h.1)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [eq_intCast] at hk
  refine ⟨k, ?_, hk.symm⟩
  have hb := h.2
  rw [← hk, Rat.cast_intCast, map_intCast, Complex.norm_intCast] at hb
  have : |k| ≤ (b : ℤ) := by exact_mod_cast hb
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

end Trig194181
end

/-
At a fixed level, the test bounds each exponent and the numerator
of a rational factor. Its denominator is determined by the
exponents, the scale of the target and the level.

The compression theorem applies to the generators already raised
to the requested power. This preserves the divisibility condition
on the exponents. The resulting quotient is a positive rational.
Clearing the denominators of the inverse monomial turns the
quotient into an algebraic integer. Its norm in the chosen
embedding gives a bound for the resulting integer numerator.

The equivalence at a fixed level is unconditional. Passing from
arbitrary levels to the field bound uses saturation. The zero
root is handled separately since the span contains only
nonzero elements.
-/

noncomputable section
namespace Trig194181
open Polynomial OMA.S_mo_194181

def denScale {m : ℕ} (a d : ℕ) (e : Fin m → ℤ) := a * ((m ^ 2) ^ mass e) ^ d

def numLimit {m : ℕ} (H : ℤ[X]) (d : ℕ) (e : Fin m → ℤ) :=
  rootHeight H * (factorHeight m ^ mass e) ^ d

theorem clearScale {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    {H : ℤ[X]} (hH : H.Monic) {a : ℕ} (ha : 0 < a) {y : A}
    (ht : aeval ((a : A) * y) H = 0) {d : ℕ} {e : Fin m → ℤ} {q : ℚ}
    (hy : y = (q : A) * monomial (generators ζ) e ^ d) :
    ∃ k : ℤ, k.natAbs ≤ numLimit H d e ∧ q = (k : ℚ) / denScale a d e := by
  have hs : Sized ((a : A) * y) (rootHeight H) :=
    ⟨⟨H, hH, ht⟩, rootUpper hH.ne_zero ht⟩
  have h0 := (spanMonomial (generatorSpan hz) e).ne
  have he : ((q * denScale a d e : ℚ) : A) = (a * y) *
      (((m : A)^2)^mass e / monomial (generators ζ) e) ^ d := by
    rw [hy, denScale]
    push_cast
    rw [div_pow]
    field_simp
  have hb : Sized ((q * denScale a d e : ℚ) : A) (numLimit H d e) := by
    rw [he]
    exact hs.mul ((sizedMonomial hm hz e).pow d)
  obtain ⟨k, hk, eq⟩ := sizedInteger hb
  have hp : 0 < denScale a d e := by unfold denScale; positivity
  exact ⟨k, hk, (eq_div_iff (by exact_mod_cast hp.ne')).mpr eq⟩

theorem generatorLog {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (i : Fin m) (σ : Aut) : |logVec (generators ζ i) σ| ≤ (m : ℝ)^2 := by
  unfold generators
  split
  · simp [logVec]
  · rename_i hi
    exact atomLogBound hm (by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow])
      (hz.pow_ne_one_of_pos_of_lt hi i.isLt) σ

def finiteTest (m a d : ℕ) (H : ℤ[X]) (ζ y : A) : Prop :=
  ∃ (e : Fin m → ℤ) (k : ℤ), (∀ i, (e i).natAbs ≤ exponentLimit H m d) ∧
    k.natAbs ≤ numLimit H d e ∧ 0 < (k : ℚ) / denScale a d e ∧
    y = (((k : ℚ) / denScale a d e : ℚ) : A) * monomial (generators ζ) e ^ d

theorem finiteTest_iff {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    {H : ℤ[X]} (hH : H.Monic) {a : ℕ} (ha : 0 < a) {y : A}
    (ht : aeval ((a : A) * y) H = 0) (d : ℕ) :
    finiteTest m a d H ζ y ↔ ∃ (c : A) (q : ℚ), Span m c ∧ 0 < q ∧ y = (q : A) * c ^ d := by
  constructor
  · rintro ⟨e, k, _, _, hq, he⟩
    exact ⟨_, _, spanMonomial (generatorSpan hz) e, hq, he⟩
  rintro ⟨c, q, hc, hq, he⟩
  have hy : Span m y := he.symm ▸ (Span.rat q hq).mul (hc.natPow d)
  have hg (i : Fin m) := (generatorSpan hz i).natPow d
  have hd := logBudget d (generatorLog hm hz) hH.ne_zero hy.ne ha ht
  have hp := powerSpan hm hz hc hq d
  rw [← he] at hp
  obtain ⟨e, r, hle, hr, eq⟩ := hy.compress hm hg hd hp
  rw [monomialPower] at eq
  obtain ⟨k, hk, rfl⟩ := clearScale hm hz hH ha ht eq
  exact ⟨e, k, hle, hk, hr, eq⟩

theorem certifiedRoot {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ exponent i)) : aeval ((a : A) * y) H = 0 := by
  obtain ⟨z, hz, _⟩ := liftInput hu hx
  have he : aeval z (poly i.coefficients) = 0 := by
    apply (show Function.Injective inc from inc.injective)
    rw [← aeval_algHom_apply, hz, evalPoly, hx.2.2, Complex.ofReal_zero, map_zero]
  have ht := (covers_iff (polyNonzero i hu)).mp hc.2.2.2 z he
  have eq : y = (z ^ 2) ^ exponent i := by
    apply (show Function.Injective inc from inc.injective)
    rw [hy, map_pow, map_pow, hz, Complex.ofReal_pow, Complex.ofReal_pow]
  rwa [evalTarget, ← eq] at ht

theorem finiteCriterion {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ exponent i)) {ζ : A} (hz : IsPrimitiveRoot ζ (bound H))
    (hs : saturatedAt (bound H)) :
    HasSimpleTrigRepresentation x ↔ x = 0 ∨ finiteTest (bound H) a (exponent i) H ζ y := by
  have hn := bound_pos hc.2.2.1
  have ht := certifiedRoot hu hx hc hy
  rw [finiteTest_iff hn hz hc.2.1 hc.1 ht]
  constructor
  · intro h
    by_cases h0 : x = 0
    · exact Or.inl h0
    have hp := (inputCriterion hu hx).mp h
    have hf := hp.boundedField hy hc.1 hc.2.1 hc.2.2.1 ht
    obtain ⟨c, q, hcl, hq, hm, he⟩ := hp.inField h0 (exponent_pos i) _ y hy hf
    obtain ⟨m, hb, hcm⟩ := hcl.span
    obtain ⟨k, hk, hpow⟩ := hcm.normDown hn hb hm
    exact Or.inr ⟨c, q, hs (m * bound H) (Nat.mul_pos hb hn) (dvd_mul_left _ _) c
      (hcm.mono (dvd_mul_right _ _)) k hk hpow, hq, he⟩
  rintro (rfl | ⟨c, q, hcl, hq, he⟩)
  · exact zeroRep
  apply powerTest.sufficient (exponent_pos i)
  apply atLevel.unbounded (f := bound H)
  apply level.toTest hq (hcl.toLevel hn)
  rw [← hy, he, map_mul, map_ratCast, map_pow]

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset OMA.S_mo_194181

def inverseDiff (m : ℕ) (P : ℚ[X]) : ℚ[X] :=
  C (m : ℚ)⁻¹ * ∑ i ∈ range m, ∑ j ∈ range i, P ^ j

theorem evalInverseDiff {m : ℕ} (hm : 0 < m) {z : A} (P : ℚ[X])
    (hz : aeval z P ^ m = 1) (hne : aeval z P ≠ 1) :
    aeval z (inverseDiff m P) = (1 - aeval z P)⁻¹ := by
  have h0 := sub_ne_zero.mpr hne.symm
  have hsum : ∑ i ∈ range m, aeval z P ^ i = 0 := by
    apply mul_right_cancel₀ h0
    rw [geom_sum_mul_neg, hz, sub_self, zero_mul]
  have hm0 : (m : A) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [inverseDiff, map_mul, aeval_C, map_inv₀, map_natCast, _root_.map_sum, map_pow]
  apply mul_right_cancel₀ h0
  rw [inv_mul_cancel₀ h0, mul_assoc, sum_mul]
  simp only [geom_sum_mul_neg, sum_sub_distrib, hsum, sub_zero, sum_const, card_range,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ hm0]

def signedFactor {m : ℕ} (i : Fin m) (k : ℤ) : ℚ[X] :=
  if i.val = 0 then 1 else
    let P := (X : ℚ[X]) ^ i.val
    let Q := P ^ (m - 1)
    if k < 0 then (inverseDiff m P * inverseDiff m Q) ^ k.natAbs
    else ((1 - P) * (1 - Q)) ^ k.natAbs

theorem evalFactor {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (i : Fin m) (k : ℤ) : aeval ζ (signedFactor i k) = generators ζ i ^ k := by
  unfold signedFactor generators
  by_cases hi : i.val = 0
  · simp [hi]
  simp only [if_neg hi]
  let P := (X : ℚ[X]) ^ i.val
  let Q := P ^ (m - 1)
  have hP : aeval ζ P = ζ ^ i.val := by rw [show P = X ^ i.val from rfl, map_pow, aeval_X]
  have h1 : aeval ζ P ^ m = 1 := by
    rw [hP, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have he : aeval ζ P ≠ 1 := by rw [hP]; exact hz.pow_ne_one_of_pos_of_lt hi i.isLt
  have hQ : aeval ζ Q = (aeval ζ P)⁻¹ := by
    have h0 : aeval ζ P ≠ 0 := by intro h; simp [h, hm.ne'] at h1
    apply mul_right_cancel₀ h0
    rw [show Q = P ^ (m - 1) from rfl, map_pow, ← pow_succ, Nat.sub_add_cancel hm,
      h1, inv_mul_cancel₀ h0]
  have h2 : aeval ζ Q ^ m = 1 := by rw [hQ, inv_pow, h1, inv_one]
  have he' : aeval ζ Q ≠ 1 := by rw [hQ]; exact mt inv_eq_one.mp he
  cases k with
  | ofNat k =>
    rw [if_neg (show ¬ Int.ofNat k < 0 from not_lt.mpr (Int.natCast_nonneg k)), map_pow, map_mul, map_sub, map_one, map_sub, map_one, hQ, hP]
    rfl
  | negSucc k =>
    rw [if_pos (by omega), map_pow, map_mul, evalInverseDiff hm P h1 he,
      evalInverseDiff hm Q h2 he', hQ, hP, zpow_negSucc, squareChord, ← mul_inv, inv_pow]
    rfl

def candidate {m : ℕ} (e : Fin m → ℤ) (q : ℚ) (d : ℕ) : ℚ[X] :=
  C q * (∏ i, signedFactor i (e i)) ^ d

theorem evalCandidate {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (e : Fin m → ℤ) (q : ℚ) (d : ℕ) :
    aeval ζ (candidate e q d) = q * monomial (generators ζ) e ^ d := by
  simp only [candidate, map_mul, aeval_C, eq_ratCast, map_pow, _root_.map_prod,
    evalFactor hm hz, monomial]

def rationalTest (m a d : ℕ) (H : ℤ[X]) (P : ℚ[X]) : Prop :=
  ∃ (e : Fin m → ℤ) (k : ℤ), (∀ i, (e i).natAbs ≤ exponentLimit H m d) ∧
    k.natAbs ≤ numLimit H d e ∧ 0 < (k : ℚ) / denScale a d e ∧
    cyclotomic m ℚ ∣ P.comp (candidate e (k / (denScale a d e : ℚ)) d)

theorem cycloCheck {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    (P Q : ℚ[X]) : cyclotomic m ℚ ∣ P.comp Q ↔ aeval (aeval ζ Q) P = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := cyclotomic.irreducible_rat hm
  have he : aeval ζ (cyclotomic m ℚ) = 0 := by
    rw [hz.minpoly_eq_cyclotomic_of_irreducible h, minpoly.aeval]
  rw [← h.dvd_iff_aeval_eq_zero he, aeval_comp]

theorem Span.map {m : ℕ} {x : A} (h : Span m x) (σ : Aut) : Span m (σ x) := by
  induction h with
  | rat q hq => rw [map_ratCast]; exact .rat _ hq
  | @atom z hz he =>
    simp only [squareChord, map_mul, map_sub, map_one, map_inv₀]
    exact Span.atom (z := σ z) (by rw [← map_pow, hz, map_one]) (by simpa using he)
  | mul _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
  | pow _ _ h => rw [map_zpow₀]; exact h.pow _

theorem rationalTest_iff {m : ℕ} (hm : 0 < m) {ζ : A} (hz : IsPrimitiveRoot ζ m)
    {H : ℤ[X]} (hH : H.Monic) {a : ℕ} (ha : 0 < a) {y : A}
    (ht : aeval ((a : A) * y) H = 0) (d : ℕ) :
    rationalTest m a d H (minpoly ℚ y) ↔ finiteTest m a d H ζ y := by
  have : IsGalois ℚ A := galoisA
  constructor
  · rintro ⟨e, k, _, _, hq, he⟩
    rw [cycloCheck hm hz, evalCandidate hm hz] at he
    obtain ⟨σ, hσ⟩ := ((isConjRoot_iff_aeval_eq_zero (integralA y)).mpr he).exists_algEquiv
    rw [map_mul, map_ratCast, map_pow] at hσ
    exact (finiteTest_iff hm hz hH ha ht d).mpr
      ⟨_, _, (spanMonomial (generatorSpan hz) e).map σ, hq, hσ.symm⟩
  rintro ⟨e, k, h1, h2, hq, he⟩
  refine ⟨e, k, h1, h2, hq, ?_⟩
  rw [cycloCheck hm hz, evalCandidate hm hz, ← he, minpoly.aeval]

theorem rationalCriterion {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ exponent i)) (hs : saturatedAt (bound H)) :
    HasSimpleTrigRepresentation x ↔ x = 0 ∨
      rationalTest (bound H) a (exponent i) H (minpoly ℚ y) := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have hn := bound_pos hc.2.2.1
  have : NeZero ((bound H : ℕ) : A) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (bound H)
  rw [finiteCriterion hu hx hc hy hζ hs,
    rationalTest_iff hn hζ hc.2.1 hc.1 (certifiedRoot hu hx hc hy)]

end Trig194181
end

/-
For a promised input, select the monic irreducible factor whose
values at the two rational endpoints have opposite signs.
Its root in the interval is simple even when the input has
repeated factors. It cannot vanish at a rational endpoint
since such a factor would be linear.

Divide out the simple real root. The remaining factor has
constant sign on the closed interval by continuity and uniqueness.
This proves the endpoint test. The polynomial of the powered
root is then characterized by divisibility after composition
with a power of the indeterminate.
-/

noncomputable section
namespace Trig194181
open Polynomial OMA.S_mo_194181

theorem signRoot {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.mp hs with h | h
  · exact intermediate_value_Ioo' hab hf.continuousOn ⟨h.2, h.1⟩
  · exact intermediate_value_Ioo hab hf.continuousOn h

theorem simpleSign {P : ℝ[X]} {a x b : ℝ} (ha : a < x) (hb : x < b)
    (hx : P.eval x = 0) (hd : P.derivative.eval x ≠ 0)
    (hu : ∀ t ∈ Set.Icc a b, P.eval t = 0 → t = x) : P.eval a * P.eval b < 0 := by
  obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr (show P.IsRoot x from hx)
  have hn (t : ℝ) (ht : t ∈ Set.Icc a b) : Q.eval t ≠ 0 := by
    intro h
    have htx := hu t ht (by rw [he, eval_mul, h, mul_zero])
    subst t
    apply hd
    rw [he, derivative_mul, eval_add, eval_mul, h, mul_zero, zero_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hab := ha.trans hb
  have hpos : 0 < Q.eval a * Q.eval b := by
    have hne := mul_ne_zero (hn a ⟨le_rfl,hab.le⟩) (hn b ⟨hab.le,le_rfl⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨y, hy, hy'⟩ := signRoot hab.le Q.continuous h
      exact (hn y ⟨hy.1.le,hy.2.le⟩ hy').elim
    exact h
  rw [he, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
    mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)) hpos

theorem evalReal (i : RootInput) (x : ℝ) : aeval x (poly i.coefficients) =
    i.coefficients.foldr (fun c b => (c : ℝ) + x * b) 0 := by
  apply Complex.ofReal_injective
  exact (aeval_algHom_apply Complex.ofRealHom.toRatAlgHom x (poly i.coefficients)).symm.trans
    (evalPoly x i.coefficients)

theorem aevalRat (P : ℚ[X]) (q : ℚ) : aeval (q : ℝ) P = (↑(P.eval q) : ℝ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval q P

theorem avoidsEndpoint {P : ℚ[X]} (hp : Irreducible P) {x : ℝ}
    (hx : aeval x P = 0) {q : ℚ} (hne : x ≠ q) : aeval (q : ℝ) P ≠ 0 := by
  intro hq
  have hd : P ∣ X - C q := (hp.dvd_iff_aeval_eq_zero hq).mp
    (by rw [map_sub, aeval_X, aeval_C, eq_ratCast, sub_self])
  have h := (hp.dvd_iff_aeval_eq_zero hx).mpr hd
  rw [map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at h
  exact hne h

def selected (i : RootInput) (P : ℚ[X]) : Prop :=
  P.Monic ∧ Irreducible P ∧ P ∣ poly i.coefficients ∧ P.eval i.lower * P.eval i.upper < 0

theorem selectRoot {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) {P : ℚ[X]} :
    selected i P ↔ P = minpoly ℚ x := by
  have hv : aeval x (poly i.coefficients) = 0 := (evalReal i x).trans hx.2.2
  have hi : IsIntegral ℚ x := isAlgebraic_iff_isIntegral.mp ⟨_, polyNonzero i hu, hv⟩
  have key (hir : Irreducible P) (hd : P ∣ poly i.coefficients)
      (t : ℝ) (ht : t ∈ Set.Ioo (i.lower : ℝ) (i.upper : ℝ)) (he : aeval t P = 0) : t = x :=
    hu.unique ⟨ht.1, ht.2, (evalReal i t).symm.trans
      ((hir.dvd_iff_aeval_eq_zero he).mpr hd)⟩ hx
  constructor
  · rintro ⟨hm, hir, hd, hs⟩
    have h : aeval (i.lower : ℝ) P * aeval (i.upper : ℝ) P < 0 := by
      rw [aevalRat, aevalRat, ← Rat.cast_mul]
      exact_mod_cast hs
    obtain ⟨t, ht, he⟩ := signRoot (hx.1.trans hx.2.1).le P.continuous_aeval h
    rw [key hir hd t ht he] at he
    exact minpoly.eq_of_irreducible_of_monic hir he hm
  intro h
  have hir : Irreducible P := h.symm ▸ minpoly.irreducible hi
  have hd : P ∣ poly i.coefficients := h.symm ▸ minpoly.dvd ℚ x hv
  have he : aeval x P = 0 := by rw [h, minpoly.aeval]
  refine ⟨h.symm ▸ minpoly.monic hi, hir, hd, ?_⟩
  let Q := P.map (algebraMap ℚ ℝ)
  have eq (t : ℝ) : Q.eval t = aeval t P := eval_map _ _
  have hd' : Q.derivative.eval x ≠ 0 := by
    unfold Q
    rw [derivative_map, eval_map]
    exact hir.separable.aeval_derivative_ne_zero he
  have huniq (t : ℝ) (ht : t ∈ Set.Icc (i.lower : ℝ) (i.upper : ℝ))
      (ht' : Q.eval t = 0) : t = x := by
    rw [eq] at ht'
    rcases ht.1.eq_or_lt with h1 | h1
    · exact (avoidsEndpoint hir he hx.1.ne' (h1.symm ▸ ht')).elim
    rcases ht.2.eq_or_lt with h2 | h2
    · exact (avoidsEndpoint hir he hx.2.1.ne (h2 ▸ ht')).elim
    exact key hir hd _ ⟨h1,h2⟩ ht'
  have hs := simpleSign hx.1 hx.2.1 ((eq x).trans he) hd' huniq
  rw [eq, eq, aevalRat, aevalRat, ← Rat.cast_mul] at hs
  exact_mod_cast hs

def powerSelected (d : ℕ) (P Q : ℚ[X]) : Prop :=
  Q.Monic ∧ Irreducible Q ∧ P ∣ Q.comp ((X ^ 2) ^ d)

theorem selectPower {x : ℝ} (hi : IsIntegral ℚ x) (d : ℕ) (Q : ℚ[X]) :
    powerSelected d (minpoly ℚ x) Q ↔ Q = minpoly ℚ ((x ^ 2) ^ d) := by
  rw [powerSelected, ← (minpoly.irreducible hi).dvd_iff_aeval_eq_zero (minpoly.aeval ℚ x),
    aeval_comp, map_pow, map_pow, aeval_X]
  have h := (hi.pow 2).pow d
  exact ⟨fun ⟨h1,h2,h3⟩ => minpoly.eq_of_irreducible_of_monic h2 h3 h1,
    fun he => he.symm ▸ ⟨minpoly.monic h, minpoly.irreducible h, minpoly.aeval ℚ _⟩⟩

end Trig194181
end

/-
Both searches over polynomials use the finite multiset of
monic irreducible factors. The first selects the input root.
The second selects the powered root in the polynomial obtained
by undoing the integer scale of the certificate.

The remaining quantifiers range over finite boxes of integers.
All candidate equalities are polynomial divisibility tests
over the rationals. Correctness only needs the promise of
one root in the open interval. The separate zero check uses
the original polynomial and strict endpoint inequalities.
-/

noncomputable section
namespace Trig194181
open Polynomial OMA.S_mo_194181 UniqueFactorizationMonoid

def integerBox (b : ℕ) : Finset ℤ := Finset.Icc (-(b : ℤ)) b

theorem integerBox_iff (b : ℕ) (z : ℤ) : z ∈ integerBox b ↔ z.natAbs ≤ b := by
  rw [integerBox, Finset.mem_Icc]
  omega

def expBox (m b : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => integerBox b

theorem expBox_iff {m : ℕ} (b : ℕ) (e : Fin m → ℤ) :
    e ∈ expBox m b ↔ ∀ i, (e i).natAbs ≤ b := by
  simp only [expBox, Fintype.mem_piFinset, integerBox_iff]

def checkBox (m a d : ℕ) (H : ℤ[X]) (Q : ℚ[X]) : Prop :=
  ∃ e ∈ expBox m (exponentLimit H m d), ∃ k ∈ integerBox (numLimit H d e),
    0 < (k : ℚ) / denScale a d e ∧
    cyclotomic m ℚ ∣ Q.comp (candidate e (k / (denScale a d e : ℚ)) d)

theorem checkBox_iff (m a d : ℕ) (H : ℤ[X]) (Q : ℚ[X]) :
    checkBox m a d H Q ↔ rationalTest m a d H Q := by
  simp only [checkBox, expBox_iff, integerBox_iff, rationalTest]
  constructor
  · rintro ⟨e, he, k, hk, h⟩
    exact ⟨e, k, he, hk, h⟩
  rintro ⟨e, k, he, hk, h⟩
  exact ⟨e, he, k, hk, h⟩

def unscaledPoly (a : ℕ) (H : ℤ[X]) :=
  (H.map (algebraMap ℤ ℚ)).comp (C (a : ℚ) * X)

def zeroCheck (i : RootInput) : Prop :=
  i.lower < 0 ∧ 0 < i.upper ∧ (poly i.coefficients).eval 0 = 0

def algorithm (i : RootInput) (a : ℕ) (H : ℤ[X]) : Prop :=
  zeroCheck i ∨
    ∃ P ∈ normalizedFactors (poly i.coefficients), P.eval i.lower * P.eval i.upper < 0 ∧
      ∃ Q ∈ normalizedFactors (unscaledPoly a H),
        P ∣ Q.comp ((X ^ 2) ^ exponent i) ∧ checkBox (bound H) a (exponent i) H Q

theorem zeroCheck_iff {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) : zeroCheck i ↔ x = 0 := by
  have he := aevalRat (poly i.coefficients) 0
  rw [Rat.cast_zero, evalReal] at he
  have h : zeroCheck i ↔ IsRootInInterval i 0 := by
    rw [zeroCheck, IsRootInInterval, he]
    norm_cast
  exact h.trans ⟨fun hz => hu.unique hx hz, fun e => e ▸ hx⟩

theorem polynomialCheck {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {x : ℝ} (hx : IsRootInInterval i x) {a : ℕ} {H : ℤ[X]} (hc : certificate i a H)
    {y : A} (hy : inc y = ↑((x ^ 2) ^ exponent i)) :
    algorithm i a H ↔ x = 0 ∨ rationalTest (bound H) a (exponent i) H (minpoly ℚ y) := by
  have hx0 : aeval x (poly i.coefficients) = 0 := (evalReal i x).trans hx.2.2
  have hi : IsIntegral ℚ x := isAlgebraic_iff_isIntegral.mp ⟨_, polyNonzero i hu, hx0⟩
  have he : minpoly ℚ y = minpoly ℚ ((x ^ 2) ^ exponent i) := by
    rw [← minpoly.algHom_eq inc inc.injective, hy]
    exact minpoly.algHom_eq Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective _
  have ha : (a : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hn : unscaledPoly a H ≠ 0 := by
    unfold unscaledPoly
    exact mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ha)).mp
      (hc.2.1.map _).ne_zero
  have hd : minpoly ℚ y ∣ unscaledPoly a H := by
    apply minpoly.dvd
    rw [unscaledPoly, aeval_comp, map_mul, aeval_C, map_natCast, aeval_X, aeval_map_algebraMap]
    exact certifiedRoot hu hx hc hy
  have hP (P : ℚ[X]) :
      (P ∈ normalizedFactors (poly i.coefficients) ∧ P.eval i.lower * P.eval i.upper < 0) ↔
        P = minpoly ℚ x := by
    rw [← selectRoot hu hx, Polynomial.mem_normalizedFactors_iff (polyNonzero i hu), selected]
    tauto
  have hQ (Q : ℚ[X]) :
      (Q ∈ normalizedFactors (unscaledPoly a H) ∧
        minpoly ℚ x ∣ Q.comp ((X ^ 2) ^ exponent i)) ↔ Q = minpoly ℚ y := by
    rw [Polynomial.mem_normalizedFactors_iff hn]
    constructor
    · rintro ⟨⟨hir, hm, _⟩, hv⟩
      exact ((selectPower hi _ Q).mp ⟨hm, hir, hv⟩).trans he.symm
    rintro rfl
    have h := (selectPower hi (exponent i) _).mpr he
    exact ⟨⟨h.2.1,h.1,hd⟩,h.2.2⟩
  rw [algorithm, zeroCheck_iff hu hx, ← checkBox_iff]
  apply or_congr_right
  constructor
  · rintro ⟨P, hp, hs, Q, hq, hv, h⟩
    rw [(hP P).mp ⟨hp, hs⟩] at hv
    exact (hQ Q).mp ⟨hq,hv⟩ ▸ h
  intro h
  obtain ⟨hp, hs⟩ := (hP _).mpr rfl
  obtain ⟨hq, hv⟩ := (hQ _).mpr rfl
  exact ⟨_, hp, hs, _, hq, hv, h⟩

theorem algorithmCorrect {i : RootInput} (hu : ∃! w : ℝ, IsRootInInterval i w)
    {a : ℕ} {H : ℤ[X]} (hc : certificate i a H) (hs : saturatedAt (bound H)) :
    algorithm i a H ↔ testInput i := by
  obtain ⟨x, hx⟩ := hu.exists
  obtain ⟨z, hz, _⟩ := liftInput hu hx
  have hy : inc ((z ^ 2) ^ exponent i) = ↑((x ^ 2) ^ exponent i) := by
    rw [map_pow, map_pow, hz, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [polynomialCheck hu hx hc hy, inputIff hu hx, rationalCriterion hu hx hc hy hs]

end Trig194181
end

/-
Enumerate candidate inputs and certificates together.
A zero input polynomial can return immediately. Every nonzero
input polynomial admits a certificate, including on inputs
that violate the uniqueness promise. Only correctness uses
the promise. The recursive search theorem assumes a computable
implementation of one trial.
-/

noncomputable section
namespace Trig194181
open Polynomial OMA.S_mo_194181

abbrev RawInput := List ℤ × (ℤ × ℕ) × (ℤ × ℕ)
abbrev Guess := RawInput × ℕ × List ℤ

def readInput (r : RawInput) : RootInput :=
  ⟨r.1, r.2.1.1 / (r.2.1.2 : ℚ), r.2.2.1 / (r.2.2.2 : ℚ)⟩

def rawInput (i : RootInput) : RawInput :=
  (i.coefficients, (i.lower.num, i.lower.den), (i.upper.num, i.upper.den))

theorem readRaw (i : RootInput) : readInput (rawInput i) = i := by
  simp [readInput, rawInput, Rat.num_div_den]

def readPoly (l : List ℤ) : ℤ[X] := Polynomial.ofFn l.length l.get

theorem readPoly_surjective : Function.Surjective readPoly := by
  intro H
  let n := H.natDegree + 1
  let f := Polynomial.toFn n H
  refine ⟨List.ofFn f, ?_⟩
  have e : readPoly (List.ofFn f) = Polynomial.ofFn n f := by
    ext i
    by_cases hi : i < n
    · unfold readPoly
      rw [ofFn_coeff_eq_val_of_lt _ (by simpa only [List.length_ofFn] using hi : i < (List.ofFn f).length),
        ofFn_coeff_eq_val_of_lt _ hi, List.get_ofFn]
      rfl
    · have h := not_lt.mp hi
      unfold readPoly
      rw [ofFn_coeff_eq_zero_of_ge _ (by simpa only [List.length_ofFn] using h : (List.ofFn f).length ≤ i),
        ofFn_coeff_eq_zero_of_ge _ h]
  exact e.trans (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _))

open scoped Classical in
def attempt (i : RootInput) (a : ℕ) (H : ℤ[X]) : Option ℕ :=
  if poly i.coefficients = 0 then some 0
  else if certificate i a H then some (decide (algorithm i a H)).toNat else none

def trial (n : ℕ) (g : Guess) : Option ℕ :=
  let i := readInput g.1
  if inputCode i = n then attempt i g.2.1 (readPoly g.2.2) else none

def guessAt (k : ℕ) : Guess := (Encodable.decode k).getD default

theorem guessComputable : Computable guessAt :=
  (Primrec.option_getD_default.comp Primrec.decode).to_comp

def runSearch (n : ℕ) := Nat.rfindOpt fun k => trial n (guessAt k)

theorem searchPartrec (ht : Computable₂ trial) : Partrec runSearch :=
  Partrec.rfindOpt (ht.comp Computable.fst (guessComputable.comp Computable.snd)).to₂

theorem searchHalts (i : RootInput) : (runSearch (inputCode i)).Dom := by
  apply Nat.rfindOpt_dom.mpr
  have h : ∃ (a : ℕ) (H : ℤ[X]) (v : ℕ), v ∈ attempt i a H := by
    by_cases hp : poly i.coefficients = 0
    · exact ⟨0, 0, 0, by simp [attempt, hp]⟩
    obtain ⟨a, H, hc⟩ := existsCertificate i hp
    refine ⟨a, H, ?_⟩
    simp [attempt, hp, hc]
  obtain ⟨a, H, v, hv⟩ := h
  obtain ⟨l, rfl⟩ := readPoly_surjective H
  have hg : Function.Surjective guessAt := Encodable.surjective_decode_getD Guess default
  obtain ⟨k, hk⟩ := hg (rawInput i, a, l)
  exact ⟨k, v, by simpa [hk, trial, readRaw] using hv⟩

def neededSaturation : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → saturatedAt m

theorem attemptCorrect (hs : neededSaturation) (i : RootInput) (a : ℕ) (H : ℤ[X])
    (v : ℕ) (h : v ∈ attempt i a H) :
    ∃ b : Bool, v = b.toNat ∧
      ((∃! x : ℝ, IsRootInInterval i x) → (b = true ↔ testInput i)) := by
  classical
  unfold attempt at h
  split at h
  · rename_i he
    exact ⟨false, (Option.mem_some_iff.mp h).symm, fun hu => (polyNonzero i hu he).elim⟩
  split at h
  · rename_i hc
    refine ⟨_, (Option.mem_some_iff.mp h).symm, fun hu => ?_⟩
    have hd : 4 ∣ bound H := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [decide_eq_true_eq, algorithmCorrect hu hc (hs _ (bound_pos hc.2.2.1) hd)]
  simp at h

theorem searchCorrect (hs : neededSaturation) (i : RootInput) :
    ∃ b : Bool, b.toNat ∈ runSearch (inputCode i) ∧
      ((∃! x : ℝ, IsRootInInterval i x) → (b = true ↔ testInput i)) := by
  have hd := searchHalts i
  let v := (runSearch (inputCode i)).get hd
  have hv : v ∈ runSearch (inputCode i) := ⟨hd, rfl⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hv
  change v ∈ trial (inputCode i) (guessAt k) at hk
  unfold trial at hk
  dsimp only at hk
  split at hk
  · rename_i he
    rw [inputCodeInj he] at hk
    obtain ⟨b, hb, hc⟩ := attemptCorrect hs i _ _ v hk
    exact ⟨b, hb ▸ hv, hc⟩
  simp at hk

theorem reduceToTrial (hs : neededSaturation) (ht : Computable₂ trial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceToPartrec runSearch (searchPartrec ht) (searchCorrect hs)

end Trig194181
end

/-
Local criteria for saturation in a single prime extension.
-/

noncomputable section
namespace Trig194181

def relativeGenerators (m n : ℕ) {r : ℕ} (g : Fin r → A) : Prop :=
  ∀ z : A, z ^ m = 1 → z ≠ 1 →
    ∃ e : Fin r → ℤ, Span n (squareChord z / monomial g e)

def relativeIndependent (n : ℕ) {r : ℕ} (g : Fin r → A) : Prop :=
  ∀ e : Fin r → ℤ, Span n (monomial g e) → ∀ i, e i = 0

def relativeBasis (m n : ℕ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → A), (∀ i, Span m (g i)) ∧
    relativeGenerators m n g ∧ relativeIndependent n g

theorem relativeExpansion {m n r : ℕ} {g : Fin r → A} (hg : ∀ i, Span m (g i))
    (hs : relativeGenerators m n g) {x : A} (hx : Span m x) :
    ∃ e : Fin r → ℤ, Span n (x / monomial g e) := by
  induction hx with
  | rat q hq =>
    exact ⟨fun _ => 0, by rw [monomialOne, div_one]; exact .rat q hq⟩
  | atom hz he => exact hs _ hz he
  | mul _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨fun i => a i + b i, by
      rw [monomialAdd (fun i => (hg i).ne), mul_div_mul_comm]
      exact ha.mul hb⟩
  | pow _ k h =>
    obtain ⟨e, he⟩ := h
    exact ⟨fun i => e i * k, by rw [monomialScale, ← div_zpow]; exact he.pow _⟩

theorem saturatedStep {m n : ℕ} (hb : relativeBasis m n) {x : A} (hx : Span m x)
    {k : ℕ} (hk : 0 < k) (he : Span n (x ^ k)) : Span n x := by
  obtain ⟨r, g, hg, hs, hi⟩ := hb
  obtain ⟨e, hv⟩ := relativeExpansion hg hs hx
  have h0 : x ^ k ≠ 0 := he.ne
  have ht : Span n (monomial g (fun i => e i * (k : ℤ))) := by
    rw [monomialScale, zpow_natCast]
    have h := he.div (hv.natPow k)
    rw [div_pow, div_div_cancel₀ h0] at h
    exact h
  have hzero : e = fun _ => 0 := by
    funext i
    exact (mul_eq_zero.mp (hi _ ht i)).resolve_right (by exact_mod_cast hk.ne')
  rwa [hzero, monomialOne, div_one] at hv

def primeSaturation : Prop :=
  ∀ p n : ℕ, Nat.Prime p → 0 < n → 4 ∣ n → ∀ x : A, Span (p * n) x →
    ∀ k : ℕ, 0 < k → Span n (x ^ k) → Span n x

theorem saturation_iff : neededSaturation ↔ primeSaturation := by
  constructor
  · intro h p n hp hn hd
    exact h n hn hd (p * n) (Nat.mul_pos hp.pos hn) (dvd_mul_left _ _)
  intro h n hn hd m hm hdv x hx k hk he
  obtain ⟨a, rfl⟩ := hdv
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h0 => hm.ne' (by rw [h0, mul_zero]))
  clear hm
  induction a using induction_on_primes with
  | zero => exact (lt_irrefl 0 ha).elim
  | one => rwa [mul_one] at hx
  | prime_mul p b hp ih =>
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h0 => ha.ne' (by rw [h0, mul_zero]))
    rw [mul_left_comm] at hx
    have hd' : n ∣ n * b := dvd_mul_right _ _
    exact ih (h p (n * b) hp (Nat.mul_pos hn hb) (hd.trans hd') x hx k hk (he.mono hd')) hb

def primeBases : Prop :=
  ∀ p n : ℕ, Nat.Prime p → 0 < n → 4 ∣ n → relativeBasis (p * n) n

theorem primeBases.saturation (hb : primeBases) : neededSaturation :=
  saturation_iff.mpr fun p n hp hn hd _ hx _ hk he => saturatedStep (hb p n hp hn hd) hx hk he

theorem relativeIndependent_of_logs {n r : ℕ} (hn : 0 < n) {ζ : A}
    (hz : IsPrimitiveRoot ζ n) (g : Fin r → A) (hg : ∀ i, g i ≠ 0)
    (hi : ∀ (e : Fin r → ℤ) (f : Fin n → ℤ),
      linLogs (fun i => logVec (g i)) e = linLogs (fun j => logVec (generators ζ j)) f →
        ∀ i, e i = 0) : relativeIndependent n g := by
  intro e he
  obtain ⟨f, q, hq, hf⟩ := spanNormal hn hz he
  apply hi e f
  have h0 : (q : A) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← logMonomial hg, ← logMonomial (fun j => (generatorSpan hz j).ne), hf]
  funext σ
  rw [logVec_mul h0 (spanMonomial (generatorSpan hz) f).ne,
    show logVec q σ = 0 by rw [logVec, map_ratCast, sub_self], zero_add]

theorem reduceToPrimeBases (hb : primeBases) (ht : Computable₂ trial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceToTrial hb.saturation ht

def localTorsion : Prop :=
  ∀ p n q : ℕ, Nat.Prime p → 0 < n → 4 ∣ n → Nat.Prime q → q ∣ (lifts p n).card →
    ∀ x : A, Span (p * n) x → Span n (x ^ q) → Span n x

theorem saturation_local : neededSaturation ↔ localTorsion := by
  rw [saturation_iff]
  constructor
  · exact fun hs p n q hp hn hd hq _ x hx he => hs p n hp hn hd x hx q hq.pos he
  intro hs p n hp hn hd x hx k hk he
  have hf := (hx.nonneg (Nat.mul_pos hp.pos hn)).descent (fieldAt n) hk he.mem
  have aux (b : ℕ) (hb : b ∣ (lifts p n).card) (hv : Span n (x ^ b)) : Span n x := by
    induction b using induction_on_primes with
    | zero => exact ((lifts_pos hp n).ne' (zero_dvd_iff.mp hb)).elim
    | one => rwa [pow_one] at hv
    | prime_mul q a hq ih =>
      rw [Nat.mul_comm, pow_mul] at hv
      exact ih ((dvd_mul_left _ _).trans hb)
        (hs p n q hp hn hd hq ((dvd_mul_right _ _).trans hb) _ (hx.natPow a) hv)
  exact aux _ dvd_rfl (hx.normPrime hp hn hf)

theorem reduceToLocal (hl : localTorsion) (ht : Computable₂ trial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceToTrial (saturation_local.mpr hl) ht

end Trig194181
end

namespace Trig194181
open OMA.S_mo_194181

theorem bitStep (n : ℕ) (hn : n ≠ 0) :
    Computability.encodeNat n = (n % 2 == 1) :: Computability.encodeNat (n / 2) := by
  obtain ⟨k,hk⟩ : ∃ k : Num, (k : ℕ) = n := ⟨n, Num.to_of_nat _⟩
  subst n
  cases k with
  | zero => exact (hn rfl).elim
  | pos k =>
    rw [Num.cast_pos]
    cases k with
    | one => rfl
    | bit0 k =>
      unfold Computability.encodeNat
      rw [PosNum.of_to_nat, PosNum.cast_bit0, show (k : ℕ) + k = 2 * k by omega,
        Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide), PosNum.of_to_nat]
      rfl
    | bit1 k =>
      unfold Computability.encodeNat
      rw [PosNum.of_to_nat, PosNum.cast_bit1, show ((k : ℕ) + k + 1) % 2 = 1 by omega,
        show ((k : ℕ) + k + 1) / 2 = k by omega, PosNum.of_to_nat]
      rfl

def bitNext (l : List (List Bool)) : List Bool :=
  bif l.length == 0 then [] else
    (l.length % 2 == 1) :: l.getD (l.length / 2) []

theorem bitsPrim : Primrec Computability.encodeNat := by
  have hn : Primrec bitNext :=
    Primrec.cond (Primrec.beq.comp Primrec.list_length (.const _)) (.const _)
      (Primrec.list_cons.comp
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.list_length (.const 2)) (.const 1))
        ((Primrec.list_getD []).comp .id (Primrec.nat_div.comp Primrec.list_length (.const 2))))
  have h : Primrec₂ (fun (_ : ℕ) n => Computability.encodeNat n) := by
    apply Primrec.nat_strong_rec _ (g := fun _ l => some (bitNext l))
      (Primrec.option_some.comp (hn.comp Primrec.snd)).to₂
    intro _ n
    simp only [bitNext, List.length_map, List.length_range]
    by_cases he : n = 0
    · subst n; rfl
    rw [Bool.cond_eq_ite, if_neg (by simpa using he), bitStep n he]
    have hd : n / 2 < n := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hd),
      List.getElem_map, List.getElem_range]
    rfl
  exact h.comp (.const 0) .id

theorem signPrim : Primrec (fun z : ℤ => decide (z < 0)) := by
  apply (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (.const 2))
    (.const 1)).of_eq
  rintro (n | n)
  · change (2 * n % 2 == 1) = decide ((n : ℤ) < 0)
    simp
  · change ((2 * n + 1) % 2 == 1) = decide (Int.negSucc n < 0)
    simp

theorem absPrim : Primrec Int.natAbs := by
  apply (Primrec.nat_div.comp (Primrec.succ.comp (Primrec.encode (α := ℤ))) (.const 2)).of_eq
  rintro (n | n)
  · change (2 * n + 1) / 2 = n
    omega
  · change (2 * n + 1 + 1) / 2 = n + 1
    omega

def symbol : Alphabet → ℕ
  | .bit b => b.toNat
  | _ => 2

theorem packFold (l : List Alphabet) (p : PosNum) :
    (↑(l.foldl Machine.bump p) : ℕ) =
      (l.map symbol).foldl (fun a b => 4 * a + b) (p : ℕ) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
    congr 1
    cases a with
    | bit b => cases b <;> simp [Machine.bump, symbol] <;> omega
    | _ => simp [Machine.bump, symbol] ; omega

theorem natDigits : Primrec fun n => (encodeNat n).map symbol := by
  simp only [encodeNat, List.map_append, List.map_map]
  exact Primrec.list_append.comp
    (Primrec.list_map bitsPrim ((Primrec.dom_bool _).comp Primrec.snd).to₂) (.const _)

theorem intDigits : Primrec fun z => (encodeInt z).map symbol := by
  simp only [encodeInt, List.map_cons, List.singleton_append]
  exact Primrec.list_cons.comp ((Primrec.dom_bool Bool.toNat).comp signPrim) (natDigits.comp absPrim)

def rawDigits (r : RawInput) : List ℕ :=
  ((encodeNat r.1.length ++ r.1.flatMap encodeInt ++
    (encodeInt r.2.1.1 ++ encodeNat r.2.1.2) ++
    (encodeInt r.2.2.1 ++ encodeNat r.2.2.2)).map symbol)

theorem rawDigitsPrim : Primrec rawDigits := by
  have h : Primrec (fun l : List ℤ => (l.flatMap encodeInt).map symbol) := by
    simp only [List.map_flatMap]
    exact Primrec.list_flatMap .id (intDigits.comp Primrec.snd).to₂
  have hr : Primrec fun r : ℤ × ℕ => (encodeInt r.1 ++ encodeNat r.2).map symbol := by
    simp only [List.map_append]
    exact Primrec.list_append.comp (intDigits.comp .fst) (natDigits.comp .snd)
  unfold rawDigits
  simp only [List.map_append]
  simp only [List.map_append] at hr
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (natDigits.comp (Primrec.list_length.comp .fst)) (h.comp .fst))
    (hr.comp (Primrec.fst.comp .snd))) (hr.comp (Primrec.snd.comp .snd))

def rawPack (r : RawInput) : ℕ := (rawDigits r).foldl (fun a b => 4 * a + b) 1

theorem rawPackPrim : Primrec rawPack :=
  Primrec.list_foldl rawDigitsPrim (.const 1)
    (h := fun _ ab => 4 * ab.1 + ab.2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem rawPack_eq (i : RootInput) : rawPack (rawInput i) = inputCode i :=
  (packFold (encodeInput i) PosNum.one).symm

end Trig194181

/-
The enumeration permits unreduced rational pairs and zero
denominators. Reconstruct the canonical numerator and denominator
before comparing the packed input. This isolates the remaining
computability question from the input representation.
-/

noncomputable section
namespace Trig194181
open OMA.S_mo_194181

theorem gcdPrim : Primrec₂ Nat.gcd := by
  let P := fun a : ℕ × ℕ => fun d : ℕ => a.1 % d = 0 ∧ a.2 % d = 0
  have hp : PrimrecRel P :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp .fst) .snd) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp .fst) .snd) (.const 0))
  have hd := Primrec.nat_findGreatest (p := P) Primrec.snd hp
  apply (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0)) Primrec.fst hd).to₂.of_eq
  intro a b
  change (if b = 0 then a else Nat.findGreatest (P (a,b)) b) = a.gcd b
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hb := Nat.pos_of_ne_zero h
    have h1 : P (a,b) (a.gcd b) :=
      ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩
    have h2 := Nat.findGreatest_spec (P := P (a,b)) (Nat.gcd_le_right a hb) h1
    exact le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hb)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2.1) (Nat.dvd_of_mod_eq_zero h2.2)))
      (Nat.le_findGreatest (Nat.gcd_le_right a hb) h1)

def signedNat (s : Bool) (n : ℕ) : ℤ := bif s then -(n : ℤ) else n

theorem signedPrim : Primrec₂ signedNat := by
  apply Primrec₂.encode_iff.mp
  apply (Primrec.cond Primrec.fst
    (Primrec.nat_sub.comp (Primrec.nat_double.comp Primrec.snd) (.const 1))
    (Primrec.nat_double.comp Primrec.snd)).to₂.of_eq
  intro b n
  cases b with
  | false => rfl
  | true =>
    cases n with
    | zero => rfl
    | succ n =>
      change 2 * (n + 1) - 1 = 2 * n + 1
      omega

theorem signed_abs (z : ℤ) : signedNat (decide (z < 0)) z.natAbs = z := by
  simp only [signedNat, Bool.cond_eq_ite, decide_eq_true_eq, Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h, neg_neg]
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]

def reducePair (r : ℤ × ℕ) : ℤ × ℕ :=
  let q := (r.1 : ℚ) / r.2
  (q.num, q.den)

theorem pairFormula (z : ℤ) (n : ℕ) (hn : n ≠ 0) :
    reducePair (z,n) =
      (signedNat (decide (z < 0)) (z.natAbs / z.natAbs.gcd n), n / z.natAbs.gcd n) := by
  have e : (z : ℚ) / n = Rat.normalize z n hn := by
    rw [Rat.normalize_eq_mkRat, ← Rat.divInt_ofNat, Rat.divInt_eq_div, Int.cast_natCast]
  have hd : (↑(z.natAbs.gcd n) : ℤ) ∣ z :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _)
  have hg : 0 < (↑(z.natAbs.gcd n) : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right z.natAbs (Nat.pos_of_ne_zero hn)
  have he := signed_abs (z / (↑(z.natAbs.gcd n) : ℤ))
  simp only [Int.ediv_lt_iff_lt_mul hg, zero_mul, Int.natAbs_ediv_of_dvd hd,
    Int.natAbs_natCast] at he
  simp only [reducePair, e, Rat.num_normalize, Rat.den_normalize, he]

theorem reducePairPrim : Primrec reducePair := by
  have hg : Primrec (fun r : ℤ × ℕ => r.1.natAbs.gcd r.2) :=
    gcdPrim.comp (absPrim.comp .fst) .snd
  apply (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0)) (.const ((0 : ℤ), (1 : ℕ)))
    ((signedPrim.comp (signPrim.comp .fst)
      (Primrec.nat_div.comp (absPrim.comp .fst) hg)).pair (Primrec.nat_div.comp .snd hg))).of_eq
  rintro ⟨z,n⟩
  dsimp only
  split
  · rename_i h
    simp [reducePair, h]
  · exact (pairFormula z n ‹n ≠ 0›).symm

theorem packedPrim : Primrec fun r : RawInput => inputCode (readInput r) := by
  have h : Primrec fun r : RawInput => rawInput (readInput r) :=
    Primrec.fst.pair ((reducePairPrim.comp (Primrec.fst.comp .snd)).pair
      (reducePairPrim.comp (Primrec.snd.comp .snd)))
  exact (rawPackPrim.comp h).of_eq fun _ => rawPack_eq _

def arithmeticTrial (g : Guess) :=
  attempt (readInput g.1) g.2.1 (readPoly g.2.2)

theorem trialComputable (ht : Computable arithmeticTrial) : Computable₂ trial := by
  have h : Primrec (fun p : ℕ × Guess => inputCode (readInput p.2.1) == p.1) :=
    Primrec.beq.comp (packedPrim.comp (Primrec.fst.comp .snd)) .fst
  exact (h.to_comp.cond (ht.comp .snd) (.const none)).of_eq fun ⟨n,g⟩ => by
    simp only [trial, arithmeticTrial, Bool.cond_eq_ite, beq_iff_eq]

theorem recursiveSearch (ht : Computable arithmeticTrial) : Partrec runSearch :=
  searchPartrec (trialComputable ht)

theorem reduceToArithmetic (hl : localTorsion) (ht : Computable arithmeticTrial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceToLocal hl (trialComputable ht)

theorem reduceViaBases (hb : primeBases) (ht : Computable arithmeticTrial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceToPrimeBases hb (trialComputable ht)

end Trig194181
end

noncomputable section
namespace Trig194181
open Filter Finset Topology Complex
open scoped ComplexConjugate

theorem geometricTail {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i) (ha : Antitone f) (N k : ℕ) :
    ‖∑ i ∈ range k, f (N+i) • z ^ (N+i+1)‖ ≤ f N * (2 / ‖z - 1‖) := by
  let B := 2 / ‖z - 1‖
  let g := fun i : ℕ => z ^ (N+i+1)
  have hg (n : ℕ) : ‖∑ i ∈ range n, g i‖ ≤ B := by
    have e : ∑ i ∈ range n, g i = z ^ (N+1) * ∑ i ∈ range n, z ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [← pow_add]; unfold g; congr 1; omega
    rw [e, geom_sum_eq hne, norm_mul, norm_pow, hz, one_pow, one_mul, norm_div]
    exact div_le_div_of_nonneg_right (by simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ n) 1) (norm_nonneg _)
  let F := fun i : ℕ => f (N+i)
  have hm (i : ℕ) : F (i+1) ≤ F i := ha (by omega)
  rw [sum_range_by_parts F g k]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hg k) (hp _))
    (norm_sum_le_of_le _ (n := fun i => (F i - F (i+1)) * B) ?_)).trans ?_
  swap
  · rw [← sum_mul, sum_range_sub', ← add_mul]
    change (F (k-1) + (F 0 - F (k-1))) * B ≤ f N * B
    rw [add_sub_cancel, show F 0 = f N by simp [F]]
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm _))]
  exact mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr (hm _))

theorem chordBoundary {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (L : ℝ → ℂ) (hc : ContinuousAt L 1)
    (hs : ∀ s : ℝ, 1 < s → HasSum (fun i : ℕ =>
      (1 / ((i : ℝ) + 1) ^ s) • z ^ (i+1)) (L s)) :
    Tendsto (fun n => ∑ i ∈ range n, z ^ i / (i : ℂ)) atTop (𝓝 (L 1)) := by
  let F := fun (s : ℝ) (i : ℕ) => 1 / ((i : ℝ) + 1) ^ s
  let P := fun (s : ℝ) (n : ℕ) => ∑ i ∈ range n, F s i • z ^ (i+1)
  let B := 2 / ‖z - 1‖
  have h (n : ℕ) : ‖L 1 - P 1 n‖ ≤ 1 / ((n : ℝ) + 1) * B := by
    have hP : ContinuousAt (fun s => P s n) 1 := by
      unfold P F
      fun_prop (disch := positivity)
    refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1)
      (hc.tendsto.sub hP.tendsto).norm) ?_
    filter_upwards [self_mem_nhdsWithin] with s h1
    change 1 < s at h1
    have ht : Tendsto (fun k => P s (n+k)) atTop (𝓝 (L s)) :=
      (hs s h1).tendsto_sum_nat.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n)
        tendsto_id)
    refine le_of_tendsto (ht.sub_const (P s n)).norm (Eventually.of_forall fun k => ?_)
    dsimp only [P]
    rw [sum_range_add, add_sub_cancel_left]
    have ha : Antitone (F s) := by
      intro a b hab
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith))
    refine (geometricTail hz hne (F s) (fun i => by unfold F; positivity) ha n k).trans ?_
    refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_)
      (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n : ℝ) + 1 by simp) h1.le
  have ht : Tendsto (fun n => P 1 n) atTop (𝓝 (L 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have hb : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * B) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const B
    filter_upwards [hb.eventually (gt_mem_nhds he)] with n hn
    rw [dist_comm, dist_eq_norm]
    exact (h n).trans_lt hn
  rw [← tendsto_add_atTop_iff_nat 1]
  convert ht using 1
  funext n
  rw [sum_range_succ']
  simp [P, F, Complex.real_smul, div_eq_inv_mul]

variable {m : ℕ} [NeZero m]

def wave (j : ZMod m) (k : ZMod m) := ZMod.stdAddChar (k * j)

theorem waveLimit (j : ZMod m) (hj : j ≠ 0) :
    Tendsto (fun n => ∑ i ∈ range n, ZMod.stdAddChar j ^ i / (i : ℂ))
      atTop (𝓝 (ZMod.LFunction (wave j) 1)) := by
  have hz : ‖ZMod.stdAddChar j‖ = 1 := Circle.norm_coe _
  have hn : ZMod.stdAddChar j ≠ 1 := fun e => hj (ZMod.injective_stdAddChar
    (e.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have he : ∑ k, wave j k = 0 := by
    unfold wave
    rw [AddChar.sum_mulShift j (ZMod.isPrimitive_stdAddChar m), if_neg hj, Nat.cast_zero]
  have hd := (ZMod.differentiableAt_LFunction (wave j) 1 (.inr he)).continuousAt
  have hc : ContinuousAt (fun s : ℝ => ZMod.LFunction (wave j) s) 1 :=
    (show ContinuousAt (ZMod.LFunction (wave j)) ((1 : ℝ) : ℂ) by simpa using hd).comp
      continuous_ofReal.continuousAt
  rw [← Complex.ofReal_one]
  apply chordBoundary hz hn _ hc
  intro s hs
  have hr : 1 < (s : ℂ).re := hs
  have h0 : (s : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hs).ne'
  rw [ZMod.LFunction_eq_LSeries _ hr]
  have ht := (hasSum_nat_add_iff' 1).mpr
    (show HasSum _ _ from (ZMod.LSeriesSummable_of_one_lt_re (wave j) hr).LSeriesHasSum)
  simp only [LSeries.term_of_ne_zero' h0, sum_range_one, Nat.cast_zero, zero_cpow h0,
    div_zero, sub_zero] at ht
  apply ht.congr_fun
  intro i
  symm
  rw [Complex.real_smul, ofReal_div, ofReal_one, ofReal_cpow (by positivity),
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, wave, ofReal_add, ofReal_natCast, ofReal_one,
    Nat.cast_add, Nat.cast_one, one_div, div_eq_inv_mul]
  push_cast
  rfl

theorem waveReal (j : ZMod m) (hj : j ≠ 0) :
    (ZMod.LFunction (wave j) 1).re = - Real.log ‖1 - ZMod.stdAddChar j‖ := by
  let z := ZMod.stdAddChar j
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr fun e => hj (ZMod.injective_stdAddChar
    (e.symm.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have h := (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (waveLimit j hj)).comp
    (show Tendsto Complex.ofReal (𝓝[<] (1 : ℝ)) (Filter.map Complex.ofReal (𝓝[<] 1)) from Filter.tendsto_map)
  have ht : Tendsto (fun r : ℝ => 1 - z * r) (𝓝[<] 1) (𝓝 (1 - z)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((continuous_ofReal.continuousWithinAt (x := (1 : ℝ)) (s := Set.Iio 1)).tendsto.const_mul z)
  refine tendsto_nhds_unique (continuous_re.continuousAt.tendsto.comp h)
    (((ht.norm.log (norm_ne_zero_iff.mpr hn)).neg).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by exact zero_lt_one))] with r hr hp
  have hzr : ‖z * r‖ < 1 := by
    rw [norm_mul, hz, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact hr
  simp only [Function.comp_apply, ← Complex.log_re, ← Complex.neg_re,
    ← (Complex.hasSum_taylorSeries_neg_log hzr).tsum_eq, mul_pow, div_mul_eq_mul_div, z]

theorem wavePair (j : ZMod m) (hj : j ≠ 0) :
    ZMod.LFunction (wave j) 1 + ZMod.LFunction (wave (-j)) 1 =
      -2 * (Real.log ‖1 - ZMod.stdAddChar j‖ : ℂ) := by
  have hz : ‖ZMod.stdAddChar j‖ = 1 := Circle.norm_coe _
  have hv := (Complex.continuous_conj.continuousAt.tendsto.comp (waveLimit j hj))
  have he : ZMod.LFunction (wave (-j)) 1 = conj (ZMod.LFunction (wave j) 1) := by
    apply tendsto_nhds_unique (waveLimit _ (neg_ne_zero.mpr hj))
    convert hv using 1
    funext n
    simp only [Function.comp_apply, AddChar.map_neg_eq_inv, inv_eq_conj hz,
      map_sum, map_div₀, map_pow, conj_natCast]
  rw [he, add_conj, waveReal j hj]
  push_cast
  ring

end Trig194181
end

noncomputable section
namespace Trig194181
open Finset
variable {m : ℕ} [NeZero m]

def chordLog (j : ZMod m) : ℂ := (Real.log ‖1 - ZMod.stdAddChar j‖ : ℂ)

theorem transformShift (χ : DirichletCharacter ℂ m) (a : (ZMod m)ˣ) (j : ZMod m) :
    χ a * ZMod.dft (⇑χ) ((a : ZMod m) * j) = ZMod.dft (⇑χ) j := by
  rw [ZMod.dft_apply, ZMod.dft_apply, mul_sum]
  refine Fintype.sum_bijective _ a.mulLeft_bijective _ _ fun x => ?_
  simp only [smul_eq_mul, map_mul, mul_comm (a : ZMod m) x, mul_assoc, mul_left_comm]
  ring

theorem transformNonzero (χ : DirichletCharacter ℂ m) (he : χ.Even) (hn : χ ≠ 1) :
    ∑ j, ZMod.dft (⇑χ) j * ZMod.LFunction (wave (-j)) 1 ≠ 0 := by
  have h0 : ZMod.dft (⇑χ) 0 = 0 := by
    rw [ZMod.dft_apply_zero, MulChar.sum_eq_zero_of_ne_one hn]
  have h : ZMod.LFunction (ZMod.dft (ZMod.dft (⇑χ))) 1 =
      ∑ j, ZMod.dft (⇑χ) j * ZMod.LFunction (wave (-j)) 1 := by
    rw [ZMod.LFunction_dft _ (.inl h0)]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · rw [hj, h0, zero_mul, zero_mul]
    rw [← ZMod.LFunction_stdAddChar_eq_expZeta _ 1 (.inl (neg_ne_zero.mpr hj))]
    simp only [mul_comm (-j)]
    rfl
  have e : ZMod.LFunction (ZMod.dft (ZMod.dft (⇑χ))) 1 =
      (m : ℂ) * DirichletCharacter.LFunction χ 1 := by
    rw [ZMod.dft_dft, DirichletCharacter.LFunction, ZMod.LFunction, ZMod.LFunction]
    simp only [smul_eq_mul, he.eval_neg, mul_assoc, ← mul_sum]
    ring
  rw [← h, e]
  exact mul_ne_zero (by exact_mod_cast NeZero.ne m)
    (DirichletCharacter.LFunction_apply_one_ne_zero hn)

theorem logTransform (χ : DirichletCharacter ℂ m) (he : χ.Even) (hn : χ ≠ 1) :
    ∑ j, ZMod.dft (⇑χ) j * chordLog j ≠ 0 := by
  let D := ZMod.dft (⇑χ)
  have h0 : D 0 = 0 := by
    unfold D
    rw [ZMod.dft_apply_zero, MulChar.sum_eq_zero_of_ne_one hn]
  have hneg (j : ZMod m) : D (-j) = D j := by
    simpa only [Units.val_neg, Units.val_one, show χ (-1) = 1 from he, one_mul,
      neg_mul] using transformShift χ (-1) j
  let W := fun j : ZMod m => ZMod.LFunction (wave j) 1
  have ht : ∑ j, D j * W j = ∑ j, D j * W (-j) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
    simp [hneg]
  have hw : ∑ j, D j * W j + ∑ j, D j * W (-j) = -2 * ∑ j, D j * chordLog j := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj, h0]
    rw [← mul_add, show W j + W (-j) = -2 * chordLog j from wavePair j hj, mul_left_comm]
  intro hh
  change ∑ j, D j * chordLog j = 0 at hh
  rw [ht, hh, mul_zero, ← two_mul] at hw
  exact transformNonzero χ he hn ((mul_eq_zero.mp hw).resolve_left two_ne_zero)

def spectral (χ : DirichletCharacter ℂ m) (f : (ZMod m)ˣ → ℂ) : ℂ :=
  ∑ a : (ZMod m)ˣ, χ (↑(a⁻¹) : ZMod m) * f a

theorem characterChord (χ : DirichletCharacter ℂ m) (he : χ.Even) (hn : χ ≠ 1) :
    ∃ j : ZMod m, j ≠ 0 ∧ spectral χ (fun a => chordLog (a.val * j)) ≠ 0 := by
  let D := ZMod.dft (⇑χ)
  have h (a : (ZMod m)ˣ) :
      ∑ j, D j * (χ (↑(a⁻¹) : ZMod m) * chordLog (a.val * j)) =
      ∑ j, D j * chordLog j := by
    refine Fintype.sum_bijective _ a.mulLeft_bijective _ _ fun j => ?_
    have hv := transformShift χ a⁻¹ (a.val * j)
    rw [← mul_assoc, Units.inv_mul, one_mul] at hv
    rw [← mul_assoc, mul_comm (D j), show χ (↑(a⁻¹) : ZMod m) * D j = D (a.val * j) from hv]
  by_contra! hzero
  have ht : ∑ j, D j * spectral χ (fun a => chordLog (a.val * j)) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj, D, ZMod.dft_apply_zero, MulChar.sum_eq_zero_of_ne_one hn]
    rw [hzero j hj, mul_zero]
  unfold spectral at ht
  simp_rw [mul_sum] at ht
  rw [sum_comm] at ht
  simp_rw [h] at ht
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  exact logTransform χ he hn ((mul_eq_zero.mp ht).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero))

theorem spectralShift (χ : DirichletCharacter ℂ m) (a : (ZMod m)ˣ)
    (f : (ZMod m)ˣ → ℂ) :
    spectral χ (fun b => f (a*b)) = χ a * spectral χ f := by
  unfold spectral
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
  rw [show Equiv.mulLeft a b = a*b from rfl, ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv, mul_inv_cancel_left]

theorem spectralOrthogonal (χ ψ : DirichletCharacter ℂ m) (hne : ψ ≠ χ) :
    spectral χ (fun a => ψ a) = 0 := by
  let f := fun a : (ZMod m)ˣ => ψ a
  by_contra h
  apply hne
  apply MulChar.equivToUnitHom.injective
  ext a
  rw [MulChar.coe_equivToUnitHom, MulChar.coe_equivToUnitHom]
  apply mul_right_cancel₀ (show spectral χ f ≠ 0 from h)
  rw [← spectralShift]
  unfold spectral f
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [Units.val_mul, map_mul, mul_left_comm]

theorem spectralSelf (χ : DirichletCharacter ℂ m) :
    spectral χ (fun a => χ a) ≠ 0 := by
  unfold spectral
  simp only [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_ne_zero

end Trig194181
end

noncomputable section
namespace Trig194181
open Finset DirichletCharacter
variable {n m : ℕ} [NeZero n] [NeZero m]

open scoped Classical in
def evenChars (m : ℕ) [NeZero m] : Finset (DirichletCharacter ℂ m) :=
  univ.filter DirichletCharacter.Even

theorem memEven {χ : DirichletCharacter ℂ m} : χ ∈ evenChars m ↔ χ.Even := by
  simp [evenChars]

theorem evenCard (hm : 4 ∣ m) : 2 * (evenChars m).card = m.totient := by
  classical
  have hne : (-1 : ZMod m) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp h
    exact (by decide : ¬ 4 ∣ 2) (hm.trans ((ZMod.natCast_eq_zero_iff _ _).mp h2))
  have h (χ : DirichletCharacter ℂ m) :
      (2 : ℂ) * (if χ.Even then 1 else 0) = χ 1 + χ (-1) := by
    rw [map_one]
    rcases χ.even_or_odd with he|ho
    · rw [if_pos he, show χ (-1) = 1 from he, mul_one, one_add_one_eq_two]
    rw [if_neg ho.not_even, show χ (-1) = -1 from ho, mul_zero, add_neg_cancel]
  have e : (2 : ℂ) * (evenChars m).card = (m.totient : ℂ) := by
    rw [evenChars, ← sum_boole, mul_sum]
    simp_rw [h]
    rw [sum_add_distrib, sum_characters_eq, sum_characters_eq, if_pos rfl, if_neg hne, add_zero]
  exact_mod_cast e

open scoped Classical in
def freshChars (n m : ℕ) [NeZero m] : Finset (DirichletCharacter ℂ m) :=
  (evenChars m).filter fun χ => ¬χ.FactorsThrough n

omit [NeZero n] in
theorem memFresh {χ : DirichletCharacter ℂ m} :
    χ ∈ freshChars n m ↔ χ.Even ∧ ¬χ.FactorsThrough n := by
  simp [freshChars, memEven]

omit [NeZero n] [NeZero m] in
theorem changeEven (hd : n ∣ m) (χ : DirichletCharacter ℂ n) :
    (changeLevel hd χ).Even ↔ χ.Even := by
  have h := changeLevel_eq_cast_of_dvd χ hd (-1)
  rw [Units.val_neg, Units.val_one, ← ZMod.castHom_apply (h := hd), map_neg (ZMod.castHom hd (ZMod n)), map_one (ZMod.castHom hd (ZMod n))] at h
  simp only [DirichletCharacter.Even, h]

theorem freshCard (hd : n ∣ m) (hn : 4 ∣ n) :
    (freshChars n m).card = (m.totient - n.totient) / 2 := by
  classical
  have h : (evenChars m).filter (fun χ => χ.FactorsThrough n) =
      (evenChars n).image (changeLevel hd) := by
    ext χ
    rw [mem_filter, memEven, mem_image]
    constructor
    · rintro ⟨he, _, ψ, rfl⟩
      exact ⟨ψ, memEven.mpr ((changeEven hd ψ).mp he), rfl⟩
    rintro ⟨ψ, hp, rfl⟩
    exact ⟨(changeEven hd ψ).mpr (memEven.mp hp), ψ.changeLevel_factorsThrough hd⟩
  have he := card_filter_add_card_filter_not (s := evenChars m) (fun χ => χ.FactorsThrough n)
  rw [h, card_image_of_injective _ (changeLevel_injective hd)] at he
  change (evenChars n).card + (freshChars n m).card = _ at he
  have h1 := evenCard hn
  have h2 := evenCard (hn.trans hd)
  omega

omit [NeZero n]

theorem freshUnit (hd : n ∣ m) {χ : DirichletCharacter ℂ m} (h : χ ∈ freshChars n m) :
    ∃ a : (ZMod m)ˣ, ZMod.unitsMap hd a = 1 ∧ χ a ≠ 1 := by
  by_contra! hn
  apply (memFresh.mp h).2
  rw [factorsThrough_iff_ker_unitsMap hd]
  intro a ha
  rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one]
  exact hn a ha

theorem freshNontrivial (hd : n ∣ m) {χ : DirichletCharacter ℂ m} (h : χ ∈ freshChars n m) :
    χ ≠ 1 := by
  obtain ⟨a, _, ha⟩ := freshUnit hd h
  rintro rfl
  exact ha (MulChar.one_apply_coe a)

theorem spectralLower (hd : n ∣ m) {χ : DirichletCharacter ℂ m} (h : χ ∈ freshChars n m)
    (f : (ZMod m)ˣ → ℂ) (hf : ∀ a b, ZMod.unitsMap hd a = ZMod.unitsMap hd b → f a = f b) :
    spectral χ f = 0 := by
  obtain ⟨a, ha, he⟩ := freshUnit hd h
  have e : (fun b => f (a*b)) = f := by
    funext b
    apply hf
    rw [map_mul, ha, one_mul]
  have hs := spectralShift χ a f
  rw [e] at hs
  by_contra hne
  exact he (mul_right_cancel₀ hne (hs.symm.trans (one_mul _).symm))

theorem spectralRat (hd : n ∣ m) {χ : DirichletCharacter ℂ m} (h : χ ∈ freshChars n m)
    (x : ℂ) : spectral χ (fun _ => x) = 0 :=
  spectralLower hd h _ (fun _ _ _ => rfl)

theorem spectralAdd (χ : DirichletCharacter ℂ m) (f g : (ZMod m)ˣ → ℂ) :
    spectral χ (fun a => f a + g a) = spectral χ f + spectral χ g := by
  simp only [spectral, mul_add, sum_add_distrib]

theorem spectralMul (χ : DirichletCharacter ℂ m) (c : ℂ) (f : (ZMod m)ˣ → ℂ) :
    spectral χ (fun a => c * f a) = c * spectral χ f := by
  simp only [spectral, mul_sum, mul_left_comm]

end Trig194181
end

noncomputable section
namespace Trig194181
open Finset
open scoped ComplexConjugate
variable {m n : ℕ} [NeZero m]

def Acts (σ : (ZMod m)ˣ → Aut) : Prop :=
  ∀ a, ∀ z : A, z ^ m = 1 → σ a z = z ^ a.val.val

theorem existsActions (m : ℕ) [NeZero m] : ∃ σ : (ZMod m)ˣ → Aut, Acts σ := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have : NeZero (m : A) := ⟨by exact_mod_cast NeZero.ne m⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A m
  choose σ hs using fun a : (ZMod m)ˣ =>
    autOfCoprime (NeZero.pos m) hz (ZMod.val_coe_unit_coprime a)
  refine ⟨σ, fun a z h => ?_⟩
  obtain ⟨j, _, rfl⟩ := hz.eq_pow_of_pow_eq_one h
  rw [map_pow, hs, ← pow_mul, Nat.mul_comm, pow_mul]

def spectrum (n : ℕ) (σ : (ZMod m)ˣ → Aut) (x : A) (χ : freshChars n m) : ℂ :=
  spectral χ.val fun a => ↑(Real.log ‖inc (σ a x)‖)

theorem lowerSpectrum [NeZero n] (hd : n ∣ m) {σ : (ZMod m)ˣ → Aut} (hs : Acts σ)
    {x : A} (hx : Span n x) : spectrum n σ x = 0 := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have : NeZero (n : A) := ⟨by exact_mod_cast NeZero.ne n⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A n
  have hζ : ζ ^ m = 1 := by
    obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, hz.pow_eq_one, one_pow]
  have hx' := hx.mem
  rw [fieldAt_eq (NeZero.pos n) hz] at hx'
  funext χ
  apply spectralLower hd χ.property
  intro a b hab
  have he : (a.val.val : ZMod n) = b.val.val := by
    have h := congrArg Units.val hab
    rw [ZMod.unitsMap_val, ZMod.unitsMap_val] at h
    rw [← ZMod.cast_natCast hd, ← ZMod.cast_natCast hd b.val.val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
  have hag : σ a ζ = σ b ζ := by
    rw [hs a ζ hζ, hs b ζ hζ]
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) hz.pow_eq_one
  rw [agreeOnGenerator hx' hag]

theorem spectrumDiv (n : ℕ) (σ : (ZMod m)ˣ → Aut) {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    spectrum n σ (x/y) = spectrum n σ x - spectrum n σ y := by
  funext χ
  simp only [spectrum, spectral, Pi.sub_apply, map_div₀, norm_div]
  have h (a : (ZMod m)ˣ) : ‖inc (σ a x)‖ ≠ 0 := by simp [hx]
  have k (a : (ZMod m)ˣ) : ‖inc (σ a y)‖ ≠ 0 := by simp [hy]
  simp_rw [Real.log_div (h _) (k _), Complex.ofReal_sub, mul_sub,
    sum_sub_distrib]

theorem spectrumMonomial {r : ℕ} (n : ℕ) (σ : (ZMod m)ˣ → Aut)
    {g : Fin r → A} (hg : ∀ i, g i ≠ 0) (e : Fin r → ℤ) :
    spectrum n σ (monomial g e) = ∑ i, (e i : ℂ) • spectrum n σ (g i) := by
  funext χ
  simp only [spectrum, spectral, monomial, map_prod, map_zpow₀, norm_prod, norm_zpow,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h (a : (ZMod m)ˣ) (i : Fin r) (_ : i ∈ univ) :
      ‖inc (σ a (g i))‖ ^ e i ≠ 0 := zpow_ne_zero _ (by simp [hg i])
  simp_rw [Real.log_prod (h _), Real.log_zpow, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem stdRoot (j : ZMod m) (hj : j ≠ 0) :
    ∃ z : A, z ^ m = 1 ∧ z ≠ 1 ∧ inc z = ZMod.stdAddChar j := by
  have he : ZMod.stdAddChar j ^ m = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hi : IsIntegral ℚ (ZMod.stdAddChar j) :=
    IsIntegral.of_pow (NeZero.pos m) (by rw [he]; exact isIntegral_one)
  let z : A := ⟨_, mem_algebraicClosure_iff'.mpr hi⟩
  have ez : inc z = ZMod.stdAddChar j := rfl
  refine ⟨z, inc.injective ?_, ?_, ez⟩
  · change inc (z ^ m) = inc 1
    rw [map_pow, ez, he, map_one]
  intro h
  apply hj
  apply ZMod.injective_stdAddChar
  rw [← ez, h, map_one, AddChar.map_zero_eq_one]

theorem squareLog {w : ℂ} (hw : ‖w‖ = 1) :
    Real.log ‖(1-w) * (1-w⁻¹)‖ = 2 * Real.log ‖1-w‖ := by
  have h : ‖1-w⁻¹‖ = ‖1-w‖ := by
    rw [Complex.inv_eq_conj hw, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj,
      map_one]
  rw [norm_mul, h, ← sq, Real.log_pow, Nat.cast_ofNat]

theorem chordSpectrum (n : ℕ) {σ : (ZMod m)ˣ → Aut} (hs : Acts σ)
    (j : ZMod m) (hj : j ≠ 0) :
    ∃ x, Span m x ∧ ∀ χ : freshChars n m,
      spectrum n σ x χ = 2 * spectral χ.val (fun a => chordLog (a.val * j)) := by
  obtain ⟨z, hz, hn, he⟩ := stdRoot j hj
  refine ⟨squareChord z, .atom hz hn, fun χ => ?_⟩
  unfold spectrum
  rw [← spectralMul]
  congr 1
  funext a
  have h : inc (σ a z) = ZMod.stdAddChar (a.val * j) := by
    rw [hs a z hz, map_pow, he, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  simp only [squareChord, map_mul, map_sub, map_one, map_inv₀, h]
  rw [squareLog (show ‖ZMod.stdAddChar (a.val * j)‖ = 1 from Circle.norm_coe _),
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

end Trig194181
end

noncomputable section
namespace Trig194181
open Finset
variable {m n : ℕ} [NeZero m]

theorem isolateCoordinate (χ : freshChars n m) (v : freshChars n m → ℂ) (hv : v χ ≠ 0)
    (S : Submodule ℂ (freshChars n m → ℂ))
    (hs : ∀ a : (ZMod m)ˣ, (fun ψ : freshChars n m => ψ.val a * v ψ) ∈ S)
    (c : ℂ) : Pi.single χ c ∈ S := by
  let d := spectral χ.val (fun a => χ.val a) * v χ
  have hd : d ≠ 0 := mul_ne_zero (spectralSelf _) hv
  let w := ∑ a : (ZMod m)ˣ, χ.val (↑(a⁻¹) : ZMod m) •
    (fun ψ : freshChars n m => ψ.val a * v ψ)
  have hw : w ∈ S := S.sum_mem fun a _ => S.smul_mem _ (hs a)
  have he : (c / d) • w = Pi.single χ c := by
    funext ψ
    have e : w ψ = spectral χ.val (fun a => ψ.val a) * v ψ := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spectral, sum_mul, mul_assoc]
    rw [Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    split
    · rename_i h
      subst ψ
      exact div_mul_cancel₀ c hd
    rename_i h
    rw [spectralOrthogonal χ.val ψ.val (fun he => h (Subtype.ext he)), zero_mul, mul_zero]
  exact he ▸ S.smul_mem (c / d) hw

theorem spectrumFull [NeZero n] (hd : n ∣ m) {σ : (ZMod m)ˣ → Aut} (ha : Acts σ)
    (S : Submodule ℂ (freshChars n m → ℂ))
    (hS : ∀ x, Span m x → spectrum n σ x ∈ S) : ⊤ ≤ S := by
  intro f _
  have hf : f = ∑ χ, Pi.single χ (f χ) := by
    funext χ
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [hf]
  apply S.sum_mem
  intro χ _
  obtain ⟨j, hj, hv⟩ := characterChord χ.val (memFresh.mp χ.property).1
    (freshNontrivial hd χ.property)
  let v := fun ψ : freshChars n m => 2 * spectral ψ.val (fun b => chordLog (b.val * j))
  apply isolateCoordinate χ v (mul_ne_zero two_ne_zero hv) S
  intro a
  have hne : a.val * j ≠ 0 := by
    intro e
    exact hj (a.mulLeft_bijective.injective (e.trans (mul_zero _).symm))
  obtain ⟨x, hx, he⟩ := chordSpectrum n ha (a.val * j) hne
  have h : (fun ψ : freshChars n m => ψ.val a * v ψ) = spectrum n σ x := by
    funext ψ
    rw [he]
    unfold v
    rw [mul_left_comm, ← spectralShift]
    simp only [Units.val_mul, mul_left_comm, mul_comm]
  rw [h]
  exact hS x hx

theorem spectrumSpans [NeZero n] (hd : n ∣ m) {σ : (ZMod m)ˣ → Aut} (ha : Acts σ)
    {r : ℕ} {g : Fin r → A} (hg : ∀ i, Span m (g i)) (hs : relativeGenerators m n g) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun i => spectrum n σ (g i))) := by
  apply spectrumFull hd ha
  intro x hx
  obtain ⟨e, he⟩ := relativeExpansion hg hs hx
  have h := lowerSpectrum hd ha he
  rw [spectrumDiv _ _ hx.ne (spanMonomial hg e).ne, sub_eq_zero,
    spectrumMonomial _ _ (fun i => (hg i).ne)] at h
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => (e i : ℂ), h.symm⟩

theorem independentByCount [NeZero n] (hd : n ∣ m) (hn : 4 ∣ n) {r : ℕ}
    (hr : r ≤ (m.totient - n.totient) / 2) {g : Fin r → A}
    (hg : ∀ i, Span m (g i)) (hs : relativeGenerators m n g) :
    relativeIndependent n g := by
  obtain ⟨σ, ha⟩ := existsActions m
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank
    (spectrumSpans hd ha hg hs) (by
      rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe, freshCard hd hn]
      exact hr)
  intro e he i
  have h := lowerSpectrum hd ha he
  rw [spectrumMonomial _ _ (fun j => (hg j).ne)] at h
  exact_mod_cast Fintype.linearIndependent_iff.mp hi (fun j => (e j : ℂ)) h i

def smallSpanning (m n : ℕ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → A), r ≤ (m.totient - n.totient) / 2 ∧
    (∀ i, Span m (g i)) ∧ relativeGenerators m n g

def primeSpanning : Prop :=
  ∀ p n : ℕ, Nat.Prime p → 0 < n → 4 ∣ n → smallSpanning (p * n) n

theorem basisByCount [NeZero n] (hd : n ∣ m) (hn : 4 ∣ n)
    (h : smallSpanning m n) : relativeBasis m n := by
  obtain ⟨r, g, hr, hg, hs⟩ := h
  exact ⟨r, g, hg, hs, independentByCount hd hn hr hg hs⟩

theorem primeSpanning.bases (h : primeSpanning) : primeBases := by
  intro p n hp hn hd
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (p*n) := ⟨(Nat.mul_pos hp.pos hn).ne'⟩
  exact basisByCount (dvd_mul_left _ _) hd (h p n hp hn hd)

theorem reduceViaSpanning (h : primeSpanning) (ht : Computable arithmeticTrial) :
    type_of% @OMA.S_mo_194181.main :=
  reduceViaBases h.bases ht

end Trig194181
end

noncomputable section
namespace Trig194181

theorem castPrim : Primrec (fun n : ℕ => (n : ℤ)) :=
  signedPrim.comp (.const false) .id

theorem diffPrim : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  apply (Primrec.ite (Primrec.nat_le.comp .snd .fst)
    (castPrim.comp (Primrec.nat_sub.comp .fst .snd))
    (signedPrim.comp (.const true) (Primrec.nat_sub.comp .snd .fst))).to₂.of_eq
  intro a b
  simp only [signedNat, Bool.cond_true]
  split <;> omega

theorem posPrim : Primrec Int.toNat := by
  apply (Primrec.cond signPrim (.const 0) absPrim).of_eq
  intro z
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]
  split <;> omega

theorem negPartPrim : Primrec (fun z : ℤ => (-z).toNat) := by
  apply (Primrec.cond signPrim absPrim (.const 0)).of_eq
  intro z
  simp only [Bool.cond_eq_ite, decide_eq_true_eq]
  split <;> omega

theorem intNegPrim : Primrec (fun z : ℤ => -z) :=
  (diffPrim.comp negPartPrim posPrim).of_eq fun _ => by omega

theorem intAddPrim : Primrec₂ (fun a b : ℤ => a + b) := by
  apply (diffPrim.comp (Primrec.nat_add.comp (posPrim.comp .fst) (posPrim.comp .snd))
    (Primrec.nat_add.comp (negPartPrim.comp .fst) (negPartPrim.comp .snd))).to₂.of_eq
  intro a b
  omega

theorem intMulPrim : Primrec₂ (fun a b : ℤ => a * b) := by
  apply (signedPrim.comp ((Primrec.dom_bool₂ Bool.xor).comp (signPrim.comp .fst)
    (signPrim.comp .snd)) (Primrec.nat_mul.comp (absPrim.comp .fst) (absPrim.comp .snd))).to₂.of_eq
  intro a b
  conv_rhs => rw [← signed_abs a, ← signed_abs b]
  cases ha : decide (a < 0) <;> cases hb : decide (b < 0) <;> simp [signedNat]

abbrev retractCode {α β : Type} [Primcodable β] (f : α → β) (g : β → α)
    (hi : ∀ a, g (f a) = a) (hp : Primrec (fun b => f (g b))) : Primcodable α where
  toEncodable := Encodable.ofLeftInverse f g hi
  prim := by
    apply (Primrec.nat_iff.mp (Primrec.encode.comp
      (Primrec.option_map Primrec.decode (hp.comp Primrec.snd).to₂))).of_eq
    intro n
    change Encodable.encode ((Encodable.decode (α := β) n).map (fun b => f (g b))) = _
    unfold Encodable.ofLeftInverse Encodable.ofLeftInjection
    dsimp only
    cases Encodable.decode (α := β) n <;> rfl

def ratPair (q : ℚ) := (q.num, q.den)
def fromPair (p : ℤ × ℕ) : ℚ := p.1 / (p.2 : ℚ)

scoped instance ratCode : Primcodable ℚ :=
  retractCode ratPair fromPair Rat.num_div_den reducePairPrim

theorem ratPairPrim : Primrec ratPair := Primrec.encode_iff.mp (Primrec.encode (α := ℚ))

theorem fromPairPrim : Primrec fromPair :=
  Primrec.encode_iff.mp (Primrec.encode.comp reducePairPrim)

theorem numPrim : Primrec Rat.num := Primrec.fst.comp ratPairPrim
theorem denPrim : Primrec Rat.den := Primrec.snd.comp ratPairPrim

theorem ratIntPrim : Primrec (fun z : ℤ => (z : ℚ)) :=
  (fromPairPrim.comp (Primrec.id.pair (.const 1))).of_eq fun z => by simp [fromPair]

theorem ratNatPrim : Primrec (fun n : ℕ => (n : ℚ)) :=
  (ratIntPrim.comp castPrim).of_eq fun n => by simp

theorem ratMulPrim : Primrec₂ (fun x y : ℚ => x * y) := by
  apply (fromPairPrim.comp ((intMulPrim.comp (numPrim.comp .fst) (numPrim.comp .snd)).pair
    (Primrec.nat_mul.comp (denPrim.comp .fst) (denPrim.comp .snd)))).to₂.of_eq
  intro x y
  simp only [fromPair, Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm, Rat.num_div_den]

theorem ratAddPrim : Primrec₂ (fun x y : ℚ => x + y) := by
  have h := castPrim.comp denPrim
  apply (fromPairPrim.comp ((intAddPrim.comp
    (intMulPrim.comp (numPrim.comp .fst) (h.comp .snd))
    (intMulPrim.comp (h.comp .fst) (numPrim.comp .snd))).pair
    (Primrec.nat_mul.comp (denPrim.comp .fst) (denPrim.comp .snd)))).to₂.of_eq
  intro x y
  simp only [fromPair, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  field_simp

theorem ratNegPrim : Primrec (fun x : ℚ => -x) :=
  (ratMulPrim.comp (.const (-1)) .id).of_eq fun _ => by simp

theorem ratInvPrim : Primrec (fun x : ℚ => x⁻¹) := by
  have h : Primrec (fun z : ℤ => z.sign) := by
    apply (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 0)
      (Primrec.cond signPrim (.const (-1)) (.const 1))).of_eq
    intro z
    simp only [Bool.cond_eq_ite, decide_eq_true_eq]
    simp only [id_eq]
    cases z with
    | ofNat n => cases n <;> simp [Int.sign]; split_ifs <;> omega
    | negSucc n => simp [Int.sign]
  apply Primrec.encode_iff.mp
  have hp : Primrec fun x : ℚ => ratPair x⁻¹ := by
    simp only [ratPair, Rat.num_inv, Rat.den_inv]
    exact (intMulPrim.comp (h.comp numPrim) (castPrim.comp denPrim)).pair
      (Primrec.ite (Primrec.eq.comp numPrim (.const 0)) (.const 1) (absPrim.comp numPrim))
  exact Primrec.encode.comp hp

theorem ratDivPrim : Primrec₂ (fun x y : ℚ => x / y) :=
  (ratMulPrim.comp Primrec.fst (ratInvPrim.comp Primrec.snd)).to₂.of_eq div_eq_mul_inv

theorem ratLtPrim : PrimrecRel (fun x y : ℚ => x < y) := by
  have h : PrimrecPred (fun x : ℚ => x.num < 0) := ⟨_, signPrim.comp numPrim⟩
  exact (h.comp (ratAddPrim.comp .fst (ratNegPrim.comp .snd))).of_eq
    fun a => by simp [Rat.num_neg, ← sub_eq_add_neg]

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial

variable {R : Type} [Semiring R] [DecidableEq R] [Primcodable R]

def coeffList (P : R[X]) := (List.range (P.natDegree + 1)).map P.coeff
def ofList (l : List R) := Polynomial.ofFn l.length l.get

omit [Primcodable R] in
theorem listCoeff (l : List R) (i : ℕ) : (ofList l).coeff i = l.getD i 0 := by
  unfold ofList
  by_cases h : i < l.length
  · rw [ofFn_coeff_eq_val_of_lt _ h, List.getD_eq_getElem _ _ h]
    rfl
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h), List.getD_eq_default _ _ (le_of_not_gt h)]

omit [DecidableEq R] [Primcodable R] in
theorem coeffGet (P : R[X]) (i : ℕ) : (coeffList P).getD i 0 = P.coeff i := by
  by_cases h : i < P.natDegree + 1
  · unfold coeffList
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
  rw [List.getD_eq_default _ _ (by simpa [coeffList] using le_of_not_gt h),
    coeff_eq_zero_of_natDegree_lt (by omega)]

omit [Primcodable R] in
theorem fromCoeffs (P : R[X]) : ofList (coeffList P) = P := by
  ext i
  rw [listCoeff, coeffGet]

theorem listDegreePrim : Primrec (fun l : List R => (ofList l).natDegree) := by
  let f := fun (l : List R) (i : ℕ) => l.getD i 0 ≠ 0
  have hf : PrimrecRel f := (Primrec.eq.comp ((Primrec.list_getD 0).comp .fst .snd) (.const 0)).not
  apply (Primrec.nat_findGreatest (p := f) Primrec.list_length hf).of_eq
  intro l
  rw [Nat.findGreatest_eq_iff]
  have h (hn : (ofList l).natDegree ≠ 0) : f l (ofList l).natDegree := by
    unfold f
    rw [← listCoeff, coeff_natDegree, leadingCoeff_ne_zero]
    rintro he
    exact hn (by rw [he, natDegree_zero])
  refine ⟨?_, h, fun i hi _ => ?_⟩
  · by_contra! ht
    exact h (by omega) (List.getD_eq_default _ _ ht.le)
  unfold f
  rw [← listCoeff, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem roundPrim : Primrec (fun l : List R => coeffList (ofList l)) := by
  unfold coeffList
  apply (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp listDegreePrim))
    (Primrec.list_getD 0)).of_eq
  intro l
  rw [show (ofList l).coeff = (fun i => l.getD i 0) from funext (listCoeff l)]

scoped instance polynomialCode : Primcodable R[X] :=
  retractCode coeffList ofList fromCoeffs roundPrim

theorem coeffListPrim : Primrec (coeffList (R := R)) :=
  Primrec.encode_iff.mp (Primrec.encode (α := R[X]))

theorem ofListPrim : Primrec (ofList (R := R)) :=
  Primrec.encode_iff.mp ((Primrec.encode (α := List R)).comp roundPrim)

theorem degreePrim : Primrec (fun P : R[X] => P.natDegree) :=
  (listDegreePrim.comp coeffListPrim).of_eq fun P => by rw [fromCoeffs]

theorem coeffPrim : Primrec₂ (fun (P : R[X]) (i : ℕ) => P.coeff i) :=
  ((Primrec.list_getD 0).comp (coeffListPrim.comp Primrec.fst) Primrec.snd).to₂.of_eq coeffGet

theorem leadingPrim : Primrec (fun P : R[X] => P.leadingCoeff) :=
  coeffPrim.comp .id degreePrim

theorem monicPrim : PrimrecPred (fun P : R[X] => P.Monic) :=
  Primrec.eq.comp leadingPrim (.const 1)

theorem readPolyPrim : Primrec readPoly := ofListPrim

variable {α : Type} [Primcodable α]

theorem buildPoly {f : α → R[X]} {b : α → ℕ} (hb : Primrec b)
    (hd : ∀ a, (f a).natDegree ≤ b a)
    (hc : Primrec₂ fun a i => (f a).coeff i) : Primrec f := by
  apply (ofListPrim.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hb))
    hc)).of_eq
  intro a
  ext i
  rw [listCoeff]
  by_cases hi : i < b a + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt hi),
    coeff_eq_zero_of_natDegree_lt ((hd a).trans_lt (by omega))]

theorem constPolyPrim : Primrec (Polynomial.C : R → R[X]) := by
  apply buildPoly (.const 0) (fun _ => by simp)
  simp only [coeff_C]
  exact (Primrec.ite (Primrec.eq.comp .snd (.const 0)) .fst (.const 0)).to₂

theorem polyAddPrim (ha : Primrec₂ (fun x y : R => x + y)) :
    Primrec₂ (fun P Q : R[X] => P + Q) := by
  apply buildPoly (Primrec.nat_max.comp (degreePrim.comp .fst) (degreePrim.comp .snd))
    (fun _ => natDegree_add_le _ _)
  simp only [coeff_add]
  exact (ha.comp (coeffPrim.comp (Primrec.fst.comp .fst) .snd)
    (coeffPrim.comp (Primrec.snd.comp .fst) .snd)).to₂

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem recPrim {u : α → ℕ → β} (h0 : Primrec fun x => u x 0)
    {f : α → ℕ × β → β} (hf : Primrec₂ f)
    (hs : ∀ x n, u x (n+1) = f x (n, u x n)) : Primrec₂ u := by
  apply (Primrec.nat_rec h0 hf).of_eq
  intro x n
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun v => f x (n,v)) ih).trans (hs x n).symm

theorem sumPrim [AddCommMonoid β] (ha : Primrec₂ (fun x y : β => x + y))
    {b : α → ℕ} (hb : Primrec b) {f : α → ℕ → β} (hf : Primrec₂ f) :
    Primrec fun x => ∑ i ∈ range (b x), f x i := by
  have h : Primrec₂ fun x n => ∑ i ∈ range n, f x i := by
    apply recPrim (f := fun x p => p.2 + f x p.1)
    · simpa using (Primrec.const (α := α) (0 : β))
    · exact (ha.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))).to₂
    · exact fun _ _ => sum_range_succ _ _
  exact h.comp .id hb

theorem prodPrim [CommMonoid β] (ha : Primrec₂ (fun x y : β => x * y))
    {b : α → ℕ} (hb : Primrec b) {f : α → ℕ → β} (hf : Primrec₂ f) :
    Primrec fun x => ∏ i ∈ range (b x), f x i := by
  have h : Primrec₂ fun x n => ∏ i ∈ range n, f x i := by
    apply recPrim (f := fun x p => p.2 * f x p.1)
    · simpa using (Primrec.const (α := α) (1 : β))
    · exact (ha.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))).to₂
    · exact fun _ _ => prod_range_succ _ _
  exact h.comp .id hb

theorem powPrim [Monoid β] (hm : Primrec₂ (fun x y : β => x * y)) :
    Primrec₂ (fun x : β => fun n : ℕ => x ^ n) := by
  refine recPrim ?_ (f := fun x p => p.2 * x) ?_ ?_
  · simp only [pow_zero]; exact .const _
  · exact (hm.comp (Primrec.snd.comp .snd) .fst).to₂
  · exact pow_succ

theorem factorialPrim : Primrec Nat.factorial := by
  apply (Primrec.nat_rec₁ 1 (f := fun n v => (n+1)*v)
    (Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.rec_add_one, ih, Nat.factorial_succ]

variable {R : Type} [Semiring R] [DecidableEq R] [Primcodable R]

theorem polyMulPrim (ha : Primrec₂ (fun x y : R => x + y))
    (hm : Primrec₂ (fun x y : R => x * y)) : Primrec₂ (fun P Q : R[X] => P * Q) := by
  apply buildPoly (Primrec.nat_add.comp (degreePrim.comp .fst) (degreePrim.comp .snd))
    (fun _ => natDegree_mul_le)
  have h (p q : R[X]) (n : ℕ) :
      (p*q).coeff n = ∑ k ∈ range (n+1), p.coeff k * q.coeff (n-k) := by
    rw [coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n
  simp only [h]
  apply sumPrim ha (Primrec.succ.comp .snd)
  exact (hm.comp (coeffPrim.comp (Primrec.fst.comp (Primrec.fst.comp .fst)) .snd)
    (coeffPrim.comp (Primrec.snd.comp (Primrec.fst.comp .fst))
      (Primrec.nat_sub.comp (Primrec.snd.comp .fst) .snd))).to₂

theorem polyEvalPrim (ha : Primrec₂ (fun x y : R => x + y))
    (hm : Primrec₂ (fun x y : R => x * y)) : Primrec₂ (fun (P : R[X]) x => P.eval x) := by
  simp only [eval_eq_sum_range]
  apply sumPrim ha (Primrec.succ.comp (degreePrim.comp .fst))
  exact (hm.comp (coeffPrim.comp (Primrec.fst.comp .fst) .snd)
    ((powPrim hm).comp (Primrec.snd.comp .fst) .snd)).to₂

theorem polyCompPrim (ha : Primrec₂ (fun x y : R => x + y))
    (hm : Primrec₂ (fun x y : R => x * y)) : Primrec₂ (fun P Q : R[X] => P.comp Q) := by
  have h (p q : R[X]) : p.comp q =
      ∑ i ∈ range (p.natDegree+1), C (p.coeff i) * q ^ i := by
    rw [comp_eq_sum_left, sum_over_range]
    simp
  simp only [h]
  apply sumPrim (polyAddPrim ha) (Primrec.succ.comp (degreePrim.comp .fst))
  exact ((polyMulPrim ha hm).comp (constPolyPrim.comp (coeffPrim.comp (Primrec.fst.comp .fst) .snd))
    ((powPrim (polyMulPrim ha hm)).comp (Primrec.snd.comp .fst) .snd)).to₂

theorem derivativePrim (ha : Primrec₂ (fun x y : R => x + y))
    (hm : Primrec₂ (fun x y : R => x * y)) (hn : Primrec (fun n : ℕ => (n : R))) :
    Primrec (fun P : R[X] => derivative P) := by
  apply buildPoly degreePrim (fun p => (natDegree_derivative_le p).trans (Nat.sub_le _ _))
  simp only [coeff_derivative]
  exact (hm.comp (coeffPrim.comp .fst (Primrec.succ.comp .snd))
    (ha.comp (hn.comp .snd) (.const 1))).to₂

theorem polyMapPrim {S : Type} [Semiring S] [DecidableEq S] [Primcodable S]
    (φ : R →+* S) (hp : Primrec φ) : Primrec fun P : R[X] => P.map φ := by
  apply buildPoly degreePrim (fun _ => natDegree_map_le)
  simp only [coeff_map]
  exact hp.comp₂ coeffPrim

theorem inputPolyPrim : Primrec poly := by
  apply (Primrec.list_foldr Primrec.id (.const (0 : ℚ[X]))
    (h := fun _ (p : ℤ × ℚ[X]) => C (p.1 : ℚ) + X * p.2)
    ((polyAddPrim ratAddPrim).comp
      (constPolyPrim.comp (ratIntPrim.comp (Primrec.fst.comp .snd)))
      ((polyMulPrim ratAddPrim ratMulPrim).comp (.const X) (Primrec.snd.comp .snd))).to₂).of_eq
  intro l
  simp only [id_eq]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, poly]

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial

theorem qAdd : Primrec₂ (fun x y : ℚ[X] => x + y) := polyAddPrim ratAddPrim
theorem qMul : Primrec₂ (fun x y : ℚ[X] => x * y) := polyMulPrim ratAddPrim ratMulPrim
theorem qPow : Primrec₂ (fun x : ℚ[X] => fun n : ℕ => x ^ n) := powPrim qMul
theorem qComp : Primrec₂ (fun x y : ℚ[X] => x.comp y) := polyCompPrim ratAddPrim ratMulPrim
theorem qSub : Primrec₂ (fun x y : ℚ[X] => x - y) :=
  (qAdd.comp Primrec.fst (qMul.comp (.const (-1)) Primrec.snd)).to₂.of_eq fun x y => by
    simp [sub_eq_add_neg]

def divTerm (q p : ℚ[X]) := C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)

def divStep (q : ℚ[X]) (t : ℚ[X] × ℚ[X]) :=
  if q.natDegree ≤ t.2.natDegree ∧ t.2 ≠ 0 then
    (t.1 + divTerm q t.2, t.2 - q * divTerm q t.2)
  else t

theorem termPrim : Primrec₂ divTerm :=
  (qMul.comp (constPolyPrim.comp (leadingPrim.comp .snd))
    (qPow.comp (.const X) (Primrec.nat_sub.comp (degreePrim.comp .snd) (degreePrim.comp .fst)))).to₂

theorem stepPrim : Primrec₂ divStep := by
  have h : Primrec fun x : ℚ[X] × ℚ[X] × ℚ[X] => divTerm x.1 x.2.2 :=
    termPrim.comp .fst (Primrec.snd.comp .snd)
  exact (Primrec.ite ((Primrec.nat_le.comp (degreePrim.comp .fst)
    (degreePrim.comp (Primrec.snd.comp .snd))).and
    (Primrec.eq.comp (Primrec.snd.comp .snd) (.const 0)).not)
    ((qAdd.comp (Primrec.fst.comp .snd) h).pair
      (qSub.comp (Primrec.snd.comp .snd) (qMul.comp .fst h))) .snd).to₂

theorem divIter {q : ℚ[X]} (hq : q.Monic) (k : ℕ) (t : ℚ[X] × ℚ[X])
    (ht : t.2.degree < (k : WithBot ℕ)) :
    let s := (divStep q)^[k] t
    s.2 + q * s.1 = t.2 + q * t.1 ∧ s.2.degree < q.degree := by
  have stop (h : ¬(q.natDegree ≤ t.2.natDegree ∧ t.2 ≠ 0)) :
      (divStep q)^[k] t = t ∧ t.2.degree < q.degree := by
    refine ⟨Function.iterate_fixed (show divStep q t = t by rw [divStep, if_neg h]) _, ?_⟩
    by_cases e : t.2 = 0
    · rw [e, degree_zero, degree_eq_natDegree hq.ne_zero]
      exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree e, degree_eq_natDegree hq.ne_zero, Nat.cast_lt]
    exact lt_of_not_ge fun hh => h ⟨hh, e⟩
  by_cases h : q.natDegree ≤ t.2.natDegree ∧ t.2 ≠ 0
  · have hle : q.degree ≤ t.2.degree := by
      rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree h.2, Nat.cast_le]
      exact h.1
    have hl : (divStep q t).2.degree < t.2.degree := by
      rw [divStep, if_pos h]
      exact div_wf_lemma ⟨hle,h.2⟩ hq
    rw [degree_eq_natDegree h.2, Nat.cast_lt] at ht
    cases k with
    | zero => omega
    | succ k =>
      have hb : (divStep q t).2.degree < (k : WithBot ℕ) :=
        hl.trans_le (by rw [degree_eq_natDegree h.2, Nat.cast_le]; omega)
      have hi := divIter hq k (divStep q t) hb
      rw [Function.iterate_succ_apply]
      refine ⟨hi.1.trans ?_, hi.2⟩
      rw [divStep, if_pos h]
      dsimp only
      ring
  obtain ⟨he,hlt⟩ := stop h
  rw [he]
  exact ⟨rfl,hlt⟩

def divPair (p q : ℚ[X]) :=
  if q.Monic then (divStep q)^[p.natDegree+1] (0,p) else (0,p)

theorem divRunPrim : Primrec fun t : ℚ[X] × ℚ[X] =>
    (divStep t.2)^[t.1.natDegree+1] (0,t.1) :=
  Primrec.nat_iterate (α := ℚ[X] × ℚ[X]) (β := ℚ[X] × ℚ[X])
    (f := fun t => t.1.natDegree + 1) (g := fun t => (0,t.1)) (h := fun t => divStep t.2)
    (Primrec.succ.comp (degreePrim.comp .fst)) ((Primrec.const (0 : ℚ[X])).pair .fst)
    (stepPrim.comp (Primrec.snd.comp .fst) .snd).to₂

theorem divPairPrim : Primrec₂ divPair := by
  apply (Primrec.ite (monicPrim.comp .snd) divRunPrim ((Primrec.const 0).pair .fst)).to₂.of_eq
  intro p q
  unfold divPair
  dsimp only

theorem divPair_eq (p q : ℚ[X]) : divPair p q = (p /ₘ q, p %ₘ q) := by
  unfold divPair
  split
  · rename_i h
    have hi := divIter h (p.natDegree+1) (0,p) (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
    simp only [mul_zero, add_zero] at hi
    obtain ⟨h1,h2⟩ := div_modByMonic_unique _ _ h hi
    exact Prod.ext h1.symm h2.symm
  rename_i h
  rw [modByMonic_eq_of_not_monic _ h, divByMonic_eq_of_not_monic _ h]

theorem monicDivPrim : Primrec₂ (fun p q : ℚ[X] => p /ₘ q) :=
  (Primrec.fst.comp₂ divPairPrim).of_eq fun p q => by rw [divPair_eq]

theorem monicModPrim : Primrec₂ (fun p q : ℚ[X] => p %ₘ q) :=
  (Primrec.snd.comp₂ divPairPrim).of_eq fun p q => by rw [divPair_eq]

theorem qMod : Primrec₂ (fun p q : ℚ[X] => p % q) :=
  (monicModPrim.comp Primrec.fst (qMul.comp .snd
    (constPolyPrim.comp (ratInvPrim.comp (leadingPrim.comp .snd))))).to₂.of_eq
      fun _ _ => Polynomial.mod_def.symm

theorem qDvd : PrimrecRel (fun p q : ℚ[X] => p ∣ q) :=
  (Primrec.eq.comp (qMod.comp .snd .fst) (.const 0)).of_eq
    fun _ => EuclideanDomain.mod_eq_zero

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset

def nextCyclo (l : List ℚ[X]) :=
  if l.length = 0 then cyclotomic 0 ℚ else
    (X ^ l.length - 1) /ₘ ∏ i ∈ range l.length,
      if l.length % i = 0 then l.getD i 0 else 1

theorem nextCycloPrim : Primrec nextCyclo := by
  have h : Primrec fun l : List ℚ[X] => ∏ i ∈ range l.length,
      if l.length % i = 0 then l.getD i 0 else 1 :=
    prodPrim qMul Primrec.list_length
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.list_length.comp .fst) .snd)
        (.const 0)) ((Primrec.list_getD 0).comp .fst .snd) (.const 1)).to₂
  exact Primrec.ite (Primrec.eq.comp Primrec.list_length (.const 0)) (.const _)
    (monicDivPrim.comp (qSub.comp (qPow.comp (.const X) Primrec.list_length) (.const 1)) h)

theorem cycloPrim : Primrec fun n => cyclotomic n ℚ := by
  have h : Primrec₂ fun (_ : ℕ) n => cyclotomic n ℚ := by
    apply Primrec.nat_strong_rec _ (g := fun _ l => some (nextCyclo l))
      (Primrec.option_some.comp (nextCycloPrim.comp Primrec.snd)).to₂
    intro _ n
    simp only [nextCyclo, List.length_map, List.length_range, Option.some.injEq]
    split
    · rename_i he
      rw [he]
    rename_i he
    conv_rhs => rw [cyclotomic_eq_X_pow_sub_one_div (Nat.pos_of_ne_zero he)]
    congr 1
    rw [← prod_filter]
    have h : (range n).filter (fun i => n % i = 0) = n.properDivisors := by
      ext i
      simp only [mem_filter, mem_range, Nat.mem_properDivisors, Nat.dvd_iff_mod_eq_zero, and_comm]
    rw [h]
    refine prod_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using (Nat.mem_properDivisors.mp hi).2),
      List.getElem_map, List.getElem_range]
  exact h.comp (.const 0) .id

theorem invDiffPrim : Primrec₂ inverseDiff := by
  unfold inverseDiff
  apply qMul.comp (constPolyPrim.comp (ratInvPrim.comp (ratNatPrim.comp .fst)))
  apply sumPrim qAdd .fst
  apply sumPrim qAdd .snd
  exact (qPow.comp (Primrec.snd.comp (Primrec.fst.comp .fst)) .snd).to₂

def factorAt (m i : ℕ) (k : ℤ) : ℚ[X] :=
  if i = 0 then 1 else
    let P := (X : ℚ[X]) ^ i
    let Q := P ^ (m - 1)
    if k < 0 then (inverseDiff m P * inverseDiff m Q) ^ k.natAbs
    else ((1 - P) * (1 - Q)) ^ k.natAbs

theorem factorAtPrim : Primrec fun t : ℕ × ℕ × ℤ => factorAt t.1 t.2.1 t.2.2 := by
  have hP : Primrec fun t : ℕ × ℕ × ℤ => (X : ℚ[X]) ^ t.2.1 :=
    qPow.comp (.const X) (Primrec.fst.comp .snd)
  have hQ := qPow.comp hP (Primrec.nat_sub.comp .fst (.const 1))
  have hk : PrimrecPred fun z : ℤ => z < 0 := ⟨_, signPrim⟩
  have he : Primrec fun t : ℕ × ℕ × ℤ => t.2.2.natAbs := absPrim.comp (Primrec.snd.comp .snd)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)) (.const 1)
    (Primrec.ite (hk.comp (Primrec.snd.comp .snd))
      (qPow.comp (qMul.comp (invDiffPrim.comp .fst hP) (invDiffPrim.comp .fst hQ)) he)
      (qPow.comp (qMul.comp (qSub.comp (.const 1) hP) (qSub.comp (.const 1) hQ)) he))

def listProduct (l : List ℤ) :=
  ∏ i ∈ range l.length, factorAt l.length i (l.getD i 0)

theorem listProductPrim : Primrec listProduct :=
  prodPrim qMul Primrec.list_length (factorAtPrim.comp ((Primrec.list_length.comp .fst).pair
    (Primrec.snd.pair ((Primrec.list_getD 0).comp .fst .snd)))).to₂

def listMass (l : List ℤ) := ∑ i ∈ range l.length, (l.getD i 0).natAbs

theorem listMassPrim : Primrec listMass :=
  sumPrim Primrec.nat_add Primrec.list_length (absPrim.comp₂ (Primrec.list_getD 0))

theorem listProduct_eq {m : ℕ} (e : Fin m → ℤ) :
    listProduct (List.ofFn e) = ∏ i, signedFactor i (e i) := by
  unfold listProduct
  rw [List.length_ofFn, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

theorem listMass_eq {m : ℕ} (e : Fin m → ℤ) : listMass (List.ofFn e) = mass e := by
  unfold listMass mass
  rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def listCandidate (l : List ℤ) (q : ℚ) (d : ℕ) := C q * listProduct l ^ d

theorem listCandidatePrim : Primrec fun t : List ℤ × ℚ × ℕ => listCandidate t.1 t.2.1 t.2.2 :=
  qMul.comp (constPolyPrim.comp (Primrec.fst.comp .snd))
    (qPow.comp (listProductPrim.comp .fst) (Primrec.snd.comp .snd))

theorem listCandidate_eq {m : ℕ} (e : Fin m → ℤ) (q : ℚ) (d : ℕ) :
    listCandidate (List.ofFn e) q d = candidate e q d := by
  rw [listCandidate, listProduct_eq, candidate]

end Trig194181
end

noncomputable section
namespace Trig194181
open Finset Polynomial

def intList (b : ℕ) := (List.range (2*b+1)).map fun n : ℕ => (n : ℤ) - b

theorem intListPrim : Primrec intList :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ) diffPrim.swap

theorem memIntList (b : ℕ) (k : ℤ) : k ∈ intList b ↔ k.natAbs ≤ b := by
  simp only [intList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  intro h
  exact ⟨(k+b).toNat, by omega, by omega⟩

def tuples {α : Type} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => l.flatMap fun a => (tuples l n).map (a :: ·)

theorem tuplesPrim {α : Type} [Primcodable α] : Primrec₂ (tuples (α := α)) := by
  refine recPrim ?_ (f := fun l p => l.flatMap fun a => p.2.map (a :: ·)) ?_ ?_
  · exact .const _
  · apply Primrec.list_flatMap .fst
    exact Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst))
      (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂
  · exact fun _ _ => rfl

theorem memTuples {α : Type} (l : List α) (m : ℕ) (v : List α) :
    v ∈ tuples l m ↔ v.length = m ∧ ∀ a ∈ v, a ∈ l := by
  induction m generalizing v with
  | zero => cases v <;> simp [tuples]
  | succ m ih =>
    cases v with
    | nil => simp [tuples]
    | cons a v =>
      simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨_, ha, _, hv, rfl, rfl⟩
        exact ⟨(ih _).mp hv |>.1, ha, (ih _).mp hv |>.2⟩
      rintro ⟨hl, ha, hv⟩
      exact ⟨a,ha,v,(ih _).mpr ⟨hl,hv⟩,rfl,rfl⟩

theorem tupleBox (b m : ℕ) (v : List ℤ) :
    v ∈ tuples (intList b) m ↔ ∃ e ∈ expBox m b, List.ofFn e = v := by
  rw [memTuples]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨v.get, (expBox_iff b _).mpr fun i => (memIntList _ _).mp
      (h _ (v.get_mem i)), List.ofFn_get v⟩
  rintro ⟨e,he,rfl⟩
  refine ⟨List.length_ofFn, fun a ha => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact (memIntList _ _).mpr ((expBox_iff b _).mp he i)

theorem existsListPrim {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Primrec f) {P : α → β → Prop} (h : PrimrecRel P) :
    PrimrecPred (fun a => ∃ b ∈ f a, P a b) :=
  h.swap.exists_mem_list.comp hf .id

theorem supPrim {α : Type} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => (range n).sup (f a) := by
  refine recPrim ?_ (f := fun a p => max (f a p.1) p.2) ?_ ?_
  · simp only [range_zero, sup_empty]; exact .const _
  · exact (Primrec.nat_max.comp (hf.comp .fst (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  · intro a n
    rw [range_add_one, sup_insert]

theorem heightPrim : Primrec rootHeight :=
  Primrec.succ.comp ((supPrim (absPrim.comp₂ coeffPrim)).comp .id degreePrim)

theorem reversePrim : Primrec (fun p : ℤ[X] => p.reverse) := by
  apply buildPoly degreePrim (fun p => p.reverse_natDegree_le)
  simp only [coeff_reverse]
  exact (coeffPrim.comp .fst (Primrec.ite (Primrec.nat_le.comp .snd (degreePrim.comp .fst))
    (Primrec.nat_sub.comp (degreePrim.comp .fst) .snd) .snd)).to₂

theorem ratioPrim : Primrec ratioHeight :=
  Primrec.nat_mul.comp heightPrim (heightPrim.comp reversePrim)

theorem natPowPrim : Primrec₂ fun a b : ℕ => a ^ b := powPrim Primrec.nat_mul

theorem limitPrim : Primrec fun t : ℤ[X] × ℕ × ℕ => exponentLimit t.1 t.2.1 t.2.2 := by
  have hm : Primrec fun t : ℤ[X] × ℕ × ℕ => t.2.1 := Primrec.fst.comp .snd
  have h : Primrec fun t : ℤ[X] × ℕ × ℕ => budget t.1 t.2.1 t.2.2 :=
    Primrec.nat_add.comp (ratioPrim.comp .fst) (Primrec.nat_mul.comp hm
      (Primrec.nat_mul.comp (Primrec.snd.comp .snd) (natPowPrim.comp hm (.const 2))))
  exact natPowPrim.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 8) h)) hm

theorem factorHeightPrim : Primrec factorHeight :=
  natPowPrim.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 2))) (.const 2)

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial

def resCoeff (p q : ℚ[X]) :=
  (-1 : ℚ) ^ (p.natDegree * q.natDegree) *
    q.leadingCoeff ^ (p.natDegree - (p % q).natDegree)

theorem resStepEq (p q : ℚ[X]) (hpq : q.natDegree ≤ p.natDegree)
    (hq : q.natDegree ≠ 0) :
    resultant p q = resCoeff p q * resultant q (p % q) := by
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, natDegree_zero])
  have hr := Polynomial.natDegree_mod_lt p hq
  have hle : (p / q).natDegree + q.natDegree ≤ p.natDegree := by
    by_cases h : p / q = 0
    · simpa [h]
    rw [Nat.add_comm, ← natDegree_mul hq0 h, eq_sub_of_add_eq'
      (EuclideanDomain.mod_add_div p q)]
    exact natDegree_sub_le _ _ |>.trans (max_le le_rfl (hr.le.trans hpq))
  have e := resultant_add_mul_right q (p % q) (p / q) _ _ hle le_rfl
  rw [EuclideanDomain.mod_add_div] at e
  have h := resultant_add_right_deg q (p % q) q.natDegree (p % q).natDegree
    (p.natDegree - (p % q).natDegree) le_rfl
  rw [Nat.add_sub_of_le (hr.le.trans hpq), coeff_natDegree] at h
  rw [resultant_comm, e, h, resCoeff, mul_assoc]

abbrev ResState := ℚ[X] × ℚ[X] × ℚ

def resNext (t : ResState) : ResState :=
  if t.2.1.natDegree = 0 then t else
    (t.2.1, t.1 % t.2.1, t.2.2 * resCoeff t.1 t.2.1)

def resOut (t : ResState) := t.2.2 * (t.2.1.coeff 0) ^ t.1.natDegree

theorem resRun (k : ℕ) (t : ResState) (h : t.2.1.natDegree ≤ t.1.natDegree)
    (hk : t.2.1.natDegree ≤ k) :
    resOut (resNext^[k] t) = t.2.2 * resultant t.1 t.2.1 := by
  by_cases he : t.2.1.natDegree = 0
  · rw [Function.iterate_fixed (show resNext t = t by rw [resNext, if_pos he]),
      he, resultant_zero_right_deg]
    rfl
  cases k with
  | zero => omega
  | succ k =>
    have hr := Polynomial.natDegree_mod_lt t.1 he
    rw [Function.iterate_succ_apply, resStepEq _ _ h he, ← mul_assoc]
    rw [show resNext t = _ from if_neg he]
    exact resRun k _ hr.le (by dsimp only; omega)

theorem resCoeffPrim : Primrec₂ resCoeff := by
  have h := powPrim ratMulPrim
  exact (ratMulPrim.comp (h.comp (.const (-1))
    (Primrec.nat_mul.comp (degreePrim.comp .fst) (degreePrim.comp .snd)))
    (h.comp (leadingPrim.comp .snd) (Primrec.nat_sub.comp (degreePrim.comp .fst)
      (degreePrim.comp (qMod.comp .fst .snd))))).to₂

theorem resNextPrim : Primrec resNext :=
  Primrec.ite (Primrec.eq.comp (degreePrim.comp (Primrec.fst.comp .snd)) (.const 0)) .id
    ((Primrec.fst.comp .snd).pair ((qMod.comp .fst (Primrec.fst.comp .snd)).pair
      (ratMulPrim.comp (Primrec.snd.comp .snd) (resCoeffPrim.comp .fst (Primrec.fst.comp .snd)))))

theorem resOutPrim : Primrec resOut :=
  ratMulPrim.comp (Primrec.snd.comp .snd) ((powPrim ratMulPrim).comp
    (coeffPrim.comp (Primrec.fst.comp .snd) (.const 0)) (degreePrim.comp .fst))

theorem resultantPrim : Primrec (fun p : ℚ[X] => resultant p p.derivative) := by
  have h : Primrec fun p : ℚ[X] => (p, p.derivative, (1 : ℚ)) :=
    Primrec.id.pair ((derivativePrim ratAddPrim ratMulPrim ratNatPrim).pair (.const 1))
  apply (resOutPrim.comp (Primrec.nat_iterate degreePrim h (h := fun _ => resNext)
    (resNextPrim.comp Primrec.snd).to₂)).of_eq
  intro p
  have hd : p.derivative.natDegree ≤ p.natDegree := (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  exact (resRun _ (p, p.derivative, 1) hd hd).trans (one_mul _)

def toQ (p : ℤ[X]) := p.map (algebraMap ℤ ℚ)

theorem toQPrim : Primrec toQ := polyMapPrim (algebraMap ℤ ℚ) ratIntPrim

theorem toQDegree (p : ℤ[X]) : (toQ p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _

theorem discrFormula (p : ℤ[X]) :
    (p.discr : ℚ) = if p.natDegree = 0 then 1 else
      resultant (toQ p) (toQ p).derivative /
        ((-1 : ℚ) ^ (p.natDegree * (p.natDegree - 1) / 2) * (p.leadingCoeff : ℚ)) := by
  split
  · rename_i h
    rw [eq_C_of_natDegree_eq_zero h, discr_C, Int.cast_one]
  rename_i h
  have hp : p ≠ 0 := fun e => h (by rw [e, natDegree_zero])
  have hc : (p.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hp
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc),
    natDegree_derivative, toQDegree, toQ, derivative_map, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

theorem discrPrim : Primrec (fun p : ℤ[X] => p.discr) := by
  have h : Primrec (fun p : ℤ[X] => (p.discr : ℚ)) := by
    simp only [discrFormula]
    exact Primrec.ite (Primrec.eq.comp degreePrim (.const 0)) (.const 1)
      (ratDivPrim.comp (resultantPrim.comp toQPrim) (ratMulPrim.comp
        ((powPrim ratMulPrim).comp (.const (-1)) (Primrec.nat_div.comp
          (Primrec.nat_mul.comp degreePrim (Primrec.nat_sub.comp degreePrim (.const 1))) (.const 2)))
        (ratIntPrim.comp leadingPrim)))
  exact (numPrim.comp h).of_eq fun _ => by simp

theorem boundPrim : Primrec bound :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) (absPrim.comp discrPrim))
    (factorialPrim.comp degreePrim)

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial

def listDen (a d : ℕ) (l : List ℤ) := a * ((l.length ^ 2) ^ listMass l) ^ d
def listNum (H : ℤ[X]) (d : ℕ) (l : List ℤ) :=
  rootHeight H * (factorHeight l.length ^ listMass l) ^ d

def listCheck (a d : ℕ) (Q : ℚ[X]) (l : List ℤ) (k : ℤ) :=
  let q := (k : ℚ) / listDen a d l
  0 < q ∧ cyclotomic l.length ℚ ∣ Q.comp (listCandidate l q d)

theorem boxList (m a d : ℕ) (H : ℤ[X]) (Q : ℚ[X]) :
    checkBox m a d H Q ↔
      ∃ l ∈ tuples (intList (exponentLimit H m d)) m,
        ∃ k ∈ intList (listNum H d l), listCheck a d Q l k := by
  have h (e : Fin m → ℤ) :
      (∃ k ∈ intList (listNum H d (List.ofFn e)), listCheck a d Q (List.ofFn e) k) ↔
      ∃ k ∈ integerBox (numLimit H d e),
        0 < (k : ℚ) / denScale a d e ∧
          cyclotomic m ℚ ∣ Q.comp (candidate e (k / (denScale a d e : ℚ)) d) := by
    simp only [memIntList, integerBox_iff, listNum, numLimit, listCheck, listDen, denScale,
      listMass_eq, List.length_ofFn, listCandidate_eq]
  constructor
  · rintro ⟨e,he,hk⟩
    exact ⟨_, (tupleBox _ _ _).mpr ⟨e,he,rfl⟩, (h e).mpr hk⟩
  rintro ⟨l,hl,hk⟩
  obtain ⟨e,he,rfl⟩ := (tupleBox _ _ _).mp hl
  exact ⟨e,he,(h e).mp hk⟩

variable {α : Type} [Primcodable α]

theorem listDenPrim {a d : α → ℕ} {l : α → List ℤ}
    (ha : Primrec a) (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => listDen (a x) (d x) (l x) :=
  Primrec.nat_mul.comp ha (natPowPrim.comp (natPowPrim.comp
    (natPowPrim.comp (Primrec.list_length.comp hl) (.const 2)) (listMassPrim.comp hl)) hd)

theorem listNumPrim {H : α → ℤ[X]} {d : α → ℕ} {l : α → List ℤ}
    (hh : Primrec H) (hd : Primrec d) (hl : Primrec l) :
    Primrec fun x => listNum (H x) (d x) (l x) :=
  Primrec.nat_mul.comp (heightPrim.comp hh) (natPowPrim.comp
    (natPowPrim.comp (factorHeightPrim.comp (Primrec.list_length.comp hl))
      (listMassPrim.comp hl)) hd)

theorem listCheckPrim {a d : α → ℕ} {Q : α → ℚ[X]} {l : α → List ℤ} {k : α → ℤ}
    (ha : Primrec a) (hd : Primrec d) (hq : Primrec Q) (hl : Primrec l) (hk : Primrec k) :
    PrimrecPred fun x => listCheck (a x) (d x) (Q x) (l x) (k x) := by
  have hq' := ratDivPrim.comp (ratIntPrim.comp hk) (ratNatPrim.comp (listDenPrim ha hd hl))
  have hc := listCandidatePrim.comp (hl.pair (hq'.pair hd))
  exact (ratLtPrim.comp (.const 0) hq').and (qDvd.comp
    (cycloPrim.comp (Primrec.list_length.comp hl)) (qComp.comp hq hc))

theorem listTestPrim {a d : α → ℕ} {H : α → ℤ[X]} {Q : α → ℚ[X]} {l : α → List ℤ}
    (ha : Primrec a) (hd : Primrec d) (hh : Primrec H) (hq : Primrec Q) (hl : Primrec l) :
    PrimrecPred fun x => ∃ k ∈ intList (listNum (H x) (d x) (l x)),
      listCheck (a x) (d x) (Q x) (l x) k := by
  refine existsListPrim (intListPrim.comp (listNumPrim hh hd hl)) ?_
  exact listCheckPrim (ha.comp .fst) (hd.comp .fst) (hq.comp .fst) (hl.comp .fst) .snd

theorem checkBoxPrim {m a d : α → ℕ} {H : α → ℤ[X]} {Q : α → ℚ[X]}
    (hm : Primrec m) (ha : Primrec a) (hd : Primrec d) (hh : Primrec H) (hq : Primrec Q) :
    PrimrecPred fun x => checkBox (m x) (a x) (d x) (H x) (Q x) := by
  simp only [boxList]
  have hb := limitPrim.comp (hh.pair (hm.pair hd))
  refine existsListPrim (tuplesPrim.comp (intListPrim.comp hb) hm) ?_
  exact listTestPrim (ha.comp .fst) (hd.comp .fst) (hh.comp .fst) (hq.comp .fst) .snd

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial Finset
open scoped nonZeroDivisors

def coeffSum (H : ℤ[X]) := ∑ i ∈ range (H.natDegree + 1), (H.coeff i).natAbs
def factorBound (H : ℤ[X]) := 2 ^ H.natDegree * coeffSum H

theorem coeffSumPrim : Primrec coeffSum :=
  sumPrim Primrec.nat_add (Primrec.succ.comp degreePrim) (absPrim.comp₂ coeffPrim)

theorem factorBoundPrim : Primrec factorBound :=
  Primrec.nat_mul.comp (natPowPrim.comp (.const 2) degreePrim) coeffSumPrim

theorem measureBound (H : ℤ[X]) :
    (H.map (Int.castRingHom ℂ)).mahlerMeasure ≤ coeffSum H := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [sum_over_range _ (by simp), natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
  simp [coeffSum, coeff_map]

theorem factorCoeff {H G : ℤ[X]} (h : H ≠ 0) (hd : G ∣ H) (i : ℕ) :
    (G.coeff i).natAbs ≤ factorBound H := by
  have hl := natDegree_le_of_dvd hd h
  obtain ⟨K,rfl⟩ := hd
  let f := Int.castRingHom ℂ
  have hk := one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul h)
  have he := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (G.map f)
    (K.map f) hk
  rw [← Polynomial.map_mul] at he
  have hb : (G.map f).natDegree.choose i ≤ 2 ^ (G*K).natDegree :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
      (natDegree_map_le.trans hl))
  have hn : ‖(G.map f).coeff i‖ ≤ (factorBound (G*K) : ℝ) := by
    rw [factorBound, Nat.cast_mul, Nat.cast_pow]
    exact he.trans (mul_le_mul (by exact_mod_cast hb) (measureBound _)
      (mahlerMeasure_nonneg _) (by positivity))
  have hh : |(G.coeff i : ℝ)| ≤ (factorBound (G*K) : ℝ) := by simpa [f, coeff_map] using hn
  rw [← Int.cast_abs] at hh
  have hZ : |G.coeff i| ≤ (factorBound (G*K) : ℤ) := by exact_mod_cast hh
  rw [← Int.natCast_natAbs] at hZ
  exact_mod_cast hZ

def canon (P : ℚ[X]) := P * C P.leadingCoeff⁻¹

theorem canonPrim : Primrec canon :=
  qMul.comp .id (constPolyPrim.comp (ratInvPrim.comp leadingPrim))

theorem primitiveRep (P : ℚ[X]) (hp : P.Monic) :
    ∃ G : ℤ[X], G.IsPrimitive ∧ toQ G ∣ P ∧ canon (toQ G) = P := by
  let B := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨b,hb,(he : B.map _ = _)⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, B.eq_C_content_mul_primPart,
    Polynomial.map_mul, map_C] at he
  change C (B.content : ℚ) * toQ B.primPart = C (b : ℚ) * P at he
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hc : (B.content : ℚ) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at he
    exact (mul_ne_zero (C_ne_zero.mpr hb') hp.ne_zero) he.symm
  let a := (B.content : ℚ)⁻¹ * b
  have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero hc) hb'
  have e : toQ B.primPart = C a * P := by
    unfold a
    rw [map_mul, mul_assoc, ← he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  refine ⟨B.primPart, B.isPrimitive_primPart, ?_, ?_⟩
  · exact ⟨C a⁻¹, by rw [e, mul_right_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]⟩
  rw [e, canon, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one,
    mul_right_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

def factorList (H : ℤ[X]) :=
  (tuples (intList (factorBound H)) (H.natDegree + 1)).map fun l => canon (toQ (readPoly l))

theorem factorListPrim : Primrec factorList :=
  Primrec.list_map (tuplesPrim.comp (intListPrim.comp factorBoundPrim)
    (Primrec.succ.comp degreePrim))
    (canonPrim.comp (toQPrim.comp (readPolyPrim.comp Primrec.snd))).to₂

theorem factorList_complete {H : ℤ[X]} (hh : H ≠ 0) {P : ℚ[X]} (hp : P.Monic)
    (hd : P ∣ toQ H) : P ∈ factorList H := by
  obtain ⟨G,hg,hgp,he⟩ := primitiveRep P hp
  have hv : G ∣ H := hg.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) (hgp.trans hd)
  let l := (List.range (H.natDegree+1)).map G.coeff
  have hl : l ∈ tuples (intList (factorBound H)) (H.natDegree+1) := by
    rw [memTuples]
    refine ⟨by simp [l], ?_⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (memIntList _ _).mpr (factorCoeff hh hv i)
  have hr : readPoly l = G := by
    change ofList l = G
    ext i
    rw [listCoeff]
    by_cases hi : i < H.natDegree+1
    · unfold l
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [List.getD_eq_default _ _ (by simpa [l] using le_of_not_gt hi),
      coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_dvd hv hh).trans_lt (by omega))]
  exact List.mem_map.mpr ⟨l,hl,by rw [hr,he]⟩

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial UniqueFactorizationMonoid

def smallDivisor (P Q : ℚ[X]) :=
  Q.Monic ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ P.natDegree / 2 ∧ Q ∣ P

def isFactor (H : ℤ[X]) (P : ℚ[X]) :=
  toQ H ≠ 0 ∧ P.Monic ∧ P ∣ toQ H ∧ P ≠ 1 ∧
    ¬ ∃ Q ∈ factorList H, smallDivisor P Q

theorem toQ_ne {H : ℤ[X]} (h : toQ H ≠ 0) : H ≠ 0 := by
  rintro rfl
  exact h (by simp [toQ])

theorem isFactor_iff (H : ℤ[X]) (P : ℚ[X]) :
    isFactor H P ↔ P ∈ normalizedFactors (toQ H) := by
  by_cases h : toQ H = 0
  · simp [isFactor, h]
  rw [Polynomial.mem_normalizedFactors_iff h]
  constructor
  · rintro ⟨_,hm,hd,h1,hn⟩
    refine ⟨(hm.irreducible_iff_lt_natDegree_lt h1).mpr ?_, hm, hd⟩
    intro Q hq he hv
    exact hn ⟨Q, factorList_complete (toQ_ne h) hq (hv.trans hd),
      hq, (Finset.mem_Ioc.mp he).1, (Finset.mem_Ioc.mp he).2, hv⟩
  rintro ⟨hi,hm,hd⟩
  refine ⟨h,hm,hd,hi.ne_one,?_⟩
  rintro ⟨Q,_,hq,hp,hl,hv⟩
  exact (hm.irreducible_iff_lt_natDegree_lt hi.ne_one).mp hi Q hq (Finset.mem_Ioc.mpr ⟨hp,hl⟩) hv

theorem factorExists_iff (H : ℤ[X]) (P : ℚ[X] → Prop) :
    (∃ q ∈ normalizedFactors (toQ H), P q) ↔ ∃ q ∈ factorList H, isFactor H q ∧ P q := by
  constructor
  · rintro ⟨q,hq,hp⟩
    have h := (isFactor_iff H q).mpr hq
    exact ⟨q,factorList_complete (toQ_ne h.1) h.2.1 h.2.2.1,h,hp⟩
  rintro ⟨q,_,hq,hp⟩
  exact ⟨q,(isFactor_iff H q).mp hq,hp⟩

theorem smallDivisorPrim : PrimrecRel smallDivisor := by
  have h : Primrec fun p : ℚ[X] × ℚ[X] => p.2.natDegree := degreePrim.comp .snd
  exact (monicPrim.comp .snd).and ((Primrec.nat_lt.comp (.const 0) h).and
    ((Primrec.nat_le.comp h (Primrec.nat_div.comp (degreePrim.comp .fst) (.const 2))).and
      (qDvd.comp .snd .fst)))

theorem isFactorPrim : PrimrecRel isFactor := by
  have hh : Primrec fun t : ℤ[X] × ℚ[X] => toQ t.1 := toQPrim.comp .fst
  have h : PrimrecPred fun t : ℤ[X] × ℚ[X] => ∃ Q ∈ factorList t.1, smallDivisor t.2 Q :=
    existsListPrim (factorListPrim.comp .fst) (smallDivisorPrim.comp (Primrec.snd.comp .fst) .snd)
  exact (Primrec.eq.comp hh (.const 0)).not.and ((monicPrim.comp .snd).and
    ((qDvd.comp .snd hh).and ((Primrec.eq.comp .snd (.const 1)).not.and h.not)))

theorem factorExistsPrim {α : Type} [Primcodable α] {H : α → ℤ[X]} (hh : Primrec H)
    {P : α → ℚ[X] → Prop} (hp : PrimrecRel P) :
    PrimrecPred fun x => ∃ q ∈ normalizedFactors (toQ (H x)), P x q := by
  simp only [factorExists_iff]
  apply existsListPrim (factorListPrim.comp hh)
  exact (isFactorPrim.comp (hh.comp .fst) .snd).and hp

def intInput : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * intInput l

theorem intInputPrim : Primrec intInput := by
  apply (Primrec.list_foldr Primrec.id (.const (0 : ℤ[X]))
    (h := fun _ (p : ℤ × ℤ[X]) => C p.1 + X * p.2)
    ((polyAddPrim intAddPrim).comp (constPolyPrim.comp (Primrec.fst.comp .snd))
      ((polyMulPrim intAddPrim intMulPrim).comp (.const X) (Primrec.snd.comp .snd))).to₂).of_eq
  intro l
  simp only [id_eq]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, intInput]

theorem intInput_eq (l : List ℤ) : poly l = toQ (intInput l) := by
  induction l with
  | nil => simp [poly,intInput,toQ]
  | cons a l ih =>
    unfold toQ at *
    simp [poly, intInput, ih]

def intUnscaled (a : ℕ) (H : ℤ[X]) := H.comp (C (a : ℤ) * X)

theorem intUnscaledPrim : Primrec₂ intUnscaled :=
  ((polyCompPrim intAddPrim intMulPrim).comp Primrec.snd
    ((polyMulPrim intAddPrim intMulPrim).comp (constPolyPrim.comp (castPrim.comp .fst))
      (.const X))).to₂

theorem intUnscaled_eq (a : ℕ) (H : ℤ[X]) : unscaledPoly a H = toQ (intUnscaled a H) := by
  simp [unscaledPoly, intUnscaled, toQ, map_comp]

end Trig194181
end

noncomputable section
namespace Trig194181
open Polynomial UniqueFactorizationMonoid

theorem lowerPrim : Primrec fun i : RawInput => (readInput i).lower :=
  fromPairPrim.comp (Primrec.fst.comp .snd)

theorem upperPrim : Primrec fun i : RawInput => (readInput i).upper :=
  fromPairPrim.comp (Primrec.snd.comp .snd)

theorem exponentPrim : Primrec fun i : RawInput => exponent (readInput i) :=
  factorialPrim.comp (Primrec.list_length.comp .fst)

theorem rawPolyPrim : Primrec fun i : RawInput => poly (readInput i).coefficients :=
  inputPolyPrim.comp .fst

theorem qEval : Primrec₂ (fun (P : ℚ[X]) x => P.eval x) := polyEvalPrim ratAddPrim ratMulPrim

theorem zeroCheckPrim : PrimrecPred fun i : RawInput => zeroCheck (readInput i) :=
  (ratLtPrim.comp lowerPrim (.const 0)).and ((ratLtPrim.comp (.const 0) upperPrim).and
    (Primrec.eq.comp (qEval.comp rawPolyPrim (.const 0)) (.const 0)))

variable {α : Type} [Primcodable α]

theorem powerBoxPrim {a d : α → ℕ} {H : α → ℤ[X]} {P : α → ℚ[X]}
    (ha : Primrec a) (hd : Primrec d) (hh : Primrec H) (hp : Primrec P) :
    PrimrecPred fun x => ∃ Q ∈ normalizedFactors (unscaledPoly (a x) (H x)),
      P x ∣ Q.comp ((X ^ 2) ^ d x) ∧ checkBox (bound (H x)) (a x) (d x) (H x) Q := by
  simp only [intUnscaled_eq]
  refine factorExistsPrim (intUnscaledPrim.comp ha hh) ?_
  exact (qDvd.comp (hp.comp .fst) (qComp.comp .snd
    (qPow.comp (.const (X ^ 2)) (hd.comp .fst)))).and
    (checkBoxPrim ((boundPrim.comp hh).comp .fst) (ha.comp .fst)
      (hd.comp .fst) (hh.comp .fst) .snd)

theorem algorithmPrim {i : α → RawInput} {a : α → ℕ} {H : α → ℤ[X]}
    (hi : Primrec i) (ha : Primrec a) (hh : Primrec H) :
    PrimrecPred fun x => algorithm (readInput (i x)) (a x) (H x) := by
  unfold algorithm
  refine (zeroCheckPrim.comp hi).or ?_
  simp only [intInput_eq]
  refine factorExistsPrim (intInputPrim.comp (Primrec.fst.comp hi)) ?_
  have h := hi.comp (Primrec.fst (β := ℚ[X]))
  exact (ratLtPrim.comp (ratMulPrim.comp (qEval.comp .snd (lowerPrim.comp h))
    (qEval.comp .snd (upperPrim.comp h))) (.const 0)).and
    (powerBoxPrim (ha.comp .fst) (exponentPrim.comp h) (hh.comp .fst) .snd)

theorem targetPolyPrim {a d : α → ℕ} {H : α → ℤ[X]}
    (ha : Primrec a) (hd : Primrec d) (hh : Primrec H) :
    Primrec fun x => targetPoly (d x) (a x) (H x) :=
  qComp.comp (toQPrim.comp hh)
    (qMul.comp (constPolyPrim.comp (ratNatPrim.comp ha)) (qPow.comp (.const (X ^ 2)) hd))

theorem certificatePrim {i : α → RawInput} {a : α → ℕ} {H : α → ℤ[X]}
    (hi : Primrec i) (ha : Primrec a) (hh : Primrec H) :
    PrimrecPred fun x => certificate (readInput (i x)) (a x) (H x) := by
  have hp := rawPolyPrim.comp hi
  have he := targetPolyPrim ha (exponentPrim.comp hi) hh
  have hq := (derivativePrim ratAddPrim ratMulPrim ratNatPrim).comp hp
  exact (Primrec.nat_lt.comp (.const 0) ha).and ((monicPrim.comp hh).and
    ((Primrec.eq.comp (discrPrim.comp hh) (.const 0)).not.and (qDvd.comp hp (qMul.comp hq he))))

theorem arithmeticPrim : Primrec arithmeticTrial := by
  classical
  have hi : Primrec fun g : Guess => g.1 := .fst
  have ha : Primrec fun g : Guess => g.2.1 := Primrec.fst.comp .snd
  have hh : Primrec fun g : Guess => readPoly g.2.2 := readPolyPrim.comp (Primrec.snd.comp .snd)
  have hv := (Primrec.dom_bool Bool.toNat).comp (algorithmPrim hi ha hh).decide
  have hc := certificatePrim hi ha hh
  have hz := Primrec.eq.comp (rawPolyPrim.comp hi) (.const 0)
  apply (Primrec.ite hz (.const (some 0)) (Primrec.ite hc
    (Primrec.option_some.comp hv) (.const none))).of_eq
  intro g
  unfold arithmeticTrial attempt
  rfl

theorem arithmeticComputable : Computable arithmeticTrial := arithmeticPrim.to_comp

theorem machineSearch : Partrec runSearch := recursiveSearch arithmeticComputable

theorem onlyLocal (hl : localTorsion) : type_of% @OMA.S_mo_194181.main :=
  reduceToArithmetic hl arithmeticComputable

theorem onlySpanning (h : primeSpanning) : type_of% @OMA.S_mo_194181.main :=
  reduceViaSpanning h arithmeticComputable

end Trig194181
end

noncomputable section
namespace Trig194181

/- An alternating boundary for commuting distribution operators. -/
namespace Signed
variable {ι M : Type} [AddCommGroup M]
variable (D : ι → M →+ M)

def boundary (f : List ι → M) : List ι → M
  | [] => 0
  | i::l => D i (f l) - boundary (fun s => f (i::s)) l

theorem boundary_sub (f g : List ι → M) (l : List ι) :
    boundary D (fun s => f s - g s) l = boundary D f l - boundary D g l := by
  induction l generalizing f g with
  | nil => simp [boundary]
  | cons i l ih =>
    rw [boundary, boundary, boundary, map_sub, ih (fun s => f (i::s)) (fun s => g (i::s))]
    abel

theorem boundary_map (T : M →+ M) (ht : ∀ i x, D i (T x) = T (D i x))
    (f : List ι → M) (l : List ι) :
    boundary D (fun s => T (f s)) l = T (boundary D f l) := by
  induction l generalizing f with
  | nil => simp [boundary]
  | cons i l ih =>
    rw [boundary, boundary, map_sub, ht, ih (fun s => f (i::s))]

theorem boundary_square (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (f : List ι → M) (l : List ι) : boundary D (boundary D f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [boundary]
    simp only [boundary]
    rw [boundary_sub D (fun s => D i (f s)) (boundary D (fun s => f (i::s))),
      ih, sub_zero, boundary_map D (D i) (fun j => hd j i), sub_self]

theorem boundary_zero (l : List ι) : boundary D (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [boundary, map_zero, ih, sub_zero]

theorem boundary_killed {V : Type} [AddCommGroup V] (L : M →+ V)
    (hl : ∀ i x, L (D i x) = 0) (f : List ι → M) (l : List ι) :
    L (boundary D f l) = 0 := by
  induction l generalizing f with
  | nil => exact map_zero _
  | cons i l ih => rw [boundary, map_sub, hl, ih, sub_zero]

def cutChain (H : M →+ M) (b : List ι → M) : ℕ → List ι → M
  | 0 => b
  | n+1 => boundary D (fun s => H (cutChain H b n s))

theorem cutClosed (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (H : M →+ M) (b : List ι → M) (hb : ∀ l, boundary D b l = 0)
    (n : ℕ) (l : List ι) : boundary D (cutChain D H b n) l = 0 := by
  cases n with
  | zero => exact hb l
  | succ n => exact boundary_square D hd _ l

theorem cutFlip (c H : M →+ M) (hc : ∀ i x, D i (c x) = c (D i x))
    (hs : ∀ x, H x + c (H (c x)) = x) (f : List ι → M)
    (hf : ∀ l, boundary D f l = 0) (l : List ι) :
    c (boundary D (fun s => H (c (f s))) l) = -boundary D (fun s => H (f s)) l := by
  have e : (fun s => c (H (c (f s)))) = fun s => f s - H (f s) := by
    funext s
    exact eq_sub_of_add_eq' (hs _)
  rw [← boundary_map D c hc, e, boundary_sub, hf, zero_sub]

theorem cutParity (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (c H : M →+ M) (hc : ∀ i x, D i (c x) = c (D i x))
    (hs : ∀ x, H x + c (H (c x)) = x) (b : List ι → M)
    (hb : ∀ l, boundary D b l = 0) (he : ∀ l, c (b l) = b l) (n : ℕ) :
    ∀ l, c (cutChain D H b n l) =
      if Even n then cutChain D H b n l else -cutChain D H b n l := by
  induction n with
  | zero => simpa [cutChain] using he
  | succ n ih =>
    intro l
    have h := cutFlip D c H hc hs _ (cutClosed D hd H b hb n) l
    rw [cutChain]
    simp only [Nat.even_add_one]
    by_cases hn : Even n
    · simp only [ih, if_pos hn] at h
      rw [if_neg (not_not.mpr hn)]
      exact h
    have hneg (f : List ι → M) : boundary D (fun s => -f s) l = -boundary D f l := by
      simpa only [zero_sub, boundary_zero] using boundary_sub D (fun _ => 0) f l
    simp only [ih, if_neg hn, map_neg, hneg, neg_inj] at h
    rw [if_pos hn]
    exact h

theorem cutRelation (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (c H : M →+ M) (hc : ∀ i x, D i (c x) = c (D i x))
    (hs : ∀ x, H x + c (H (c x)) = x) (b : List ι → M)
    (hb : ∀ l, boundary D b l = 0) (he : ∀ l, c (b l) = b l)
    (L : M →+ ℝ) (hl : ∀ i x, L (D i x) = 0) (hi : ∀ x, L (c x) = L x)
    (n : ℕ) (hn : Even (n+1)) (l : List ι) : L (H (cutChain D H b (n+1) l)) = 0 := by
  have hp := cutParity D hd c H hc hs b hb he (n+1) l
  rw [if_pos hn] at hp
  have h := congrArg L (hs (cutChain D H b (n+1) l))
  rw [hp, map_add, hi] at h
  have hz : L (cutChain D H b (n+1) l) = 0 := boundary_killed D L hl _ l
  linarith

end Signed
end Trig194181
end

noncomputable section
namespace Trig194181.Signed
variable {ι M : Type} [AddCommGroup M]

def seed (B : ι → M) : List ι → M
  | [i] => B i
  | _ => 0

variable (D : ι → M →+ M) (H : M →+ M) (B : ι → M)

theorem seedClosed (hs : ∀ i j, D i (B j) = D j (B i)) :
    ∀ l, boundary D (seed B) l = 0 := by
  intro l
  cases l with
  | nil => rfl
  | cons i l =>
    cases l with
    | nil => simp [boundary, seed]
    | cons j l =>
      rw [boundary, boundary]
      have h : (fun s => seed B (i::j::s)) = fun _ => 0 := by funext; rfl
      rw [h, boundary_zero, sub_zero]
      cases l with
      | nil => exact sub_eq_zero.mpr (hs i j)
      | cons k l => simp [seed]

theorem boundaryInside (U : AddSubgroup M) (l : List ι) (f : List ι → M)
    (h : ∀ i ∈ l, ∀ s : List ι, (∀ j ∈ s, j ∈ l ∧ j ≠ i) → D i (f s) ∈ U)
    (hl : l.Nodup) : boundary D f l ∈ U := by
  induction l generalizing f with
  | nil => exact U.zero_mem
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [boundary]
    refine U.sub_mem (h i (by simp) l (fun j hj => ⟨by simp [hj], by
      rintro rfl; exact hi hj⟩)) (ih _ ?_ ht)
    intro j hj s hs
    apply h j (by simp [hj])
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨by simp, by rintro rfl; exact hi hj⟩
    exact ⟨List.mem_cons_of_mem _ (hs a ha).1, (hs a ha).2⟩

structure Support (U : ι → AddSubgroup M) : Prop where
  start : ∀ i j, j ≠ i → B j ∈ U i
  stable : ∀ i j, j ≠ i → ∀ x ∈ U i, D j x ∈ U i
  cut : ∀ i, ∀ x ∈ U i, H x ∈ U i

variable {U : ι → AddSubgroup M}

theorem cutInside (hs : Support D H B U) (i : ι) (k : ℕ) (l : List ι)
    (hi : i ∉ l) : H (cutChain D H (seed B) k l) ∈ U i := by
  have hb (f : List ι → M) (a : List ι) (ha : i ∉ a)
      (hf : ∀ s, i ∉ s → f s ∈ U i) : boundary D f a ∈ U i := by
    induction a generalizing f with
    | nil => exact (U i).zero_mem
    | cons j a ih =>
      simp only [List.mem_cons, not_or] at ha
      rw [boundary]
      exact (U i).sub_mem (hs.stable i j (Ne.symm ha.1) _ (hf _ ha.2))
        (ih _ ha.2 (fun s h => hf _ (by simp [ha.1,h])))
  induction k generalizing l with
  | zero =>
    apply hs.cut
    cases l with
    | nil => exact (U i).zero_mem
    | cons j l =>
      cases l with
      | nil => exact hs.start i j (by rintro rfl; simp at hi)
      | cons => exact (U i).zero_mem
  | succ k ih => exact hs.cut i _ (hb _ l hi ih)

def cutWord (l : List ι) := H (cutChain D H (seed B) (l.length - 1) l)

theorem cutPivot (hs : Support D H B U) (L : List ι → M →+ ℤ)
    (hstart : ∀ i, L [i] (H (B i)) = 1)
    (l : List ι) (hne : l ≠ []) (hl : l.Nodup)
    (hp : ∀ i t, i::t <:+ l → ∀ x ∈ U i, L (i::t) (H (D i x)) = L t x)
    (hz : ∀ i t, i::t <:+ l → ∀ j ∈ t, ∀ x ∈ U j, L (i::t) (H (D j x)) = 0) :
    L l (cutWord D H B l) = 1 := by
  induction l with
  | nil => contradiction
  | cons i t ih =>
    by_cases h : t = []
    · subst t
      exact hstart i
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have he := ih h ht (fun j s hjs => hp j s (hjs.trans (List.suffix_cons _ _)))
      (fun j s hjs => hz j s (hjs.trans (List.suffix_cons _ _)))
    let k := t.length - 1
    let f := fun s => H (cutChain D H (seed B) k s)
    have hu : boundary D (fun s => f (i::s)) t ∈ ((L (i::t)).comp H).ker := by
      refine boundaryInside D _ _ _ ?_ ht
      intro j hj s hsj
      exact hz i t (List.suffix_refl _) j hj _ (cutInside D H B hs j k _ (by
        rw [List.mem_cons, not_or]
        exact ⟨by rintro rfl; exact hi hj, fun e => (hsj j e).2 rfl⟩))
    change L (i::t) (H (boundary D (fun s => f (i::s)) t)) = 0 at hu
    have eq : (i::t).length - 1 = k+1 := by
      have := List.length_pos_iff.mpr h
      simp only [List.length_cons, k]
      omega
    rw [cutWord, eq, cutChain, boundary, map_sub, map_sub, hu, sub_zero,
      hp i t (List.suffix_refl _) _ (cutInside D H B hs i k t hi)]
    exact he

theorem cutWordRelation (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (c : M →+ M) (hc : ∀ i x, D i (c x) = c (D i x))
    (hs : ∀ x, H x + c (H (c x)) = x)
    (hb : ∀ i j, D i (B j) = D j (B i)) (he : ∀ i, c (B i) = B i)
    (L : M →+ ℝ) (hl : ∀ i x, L (D i x) = 0) (hi : ∀ x, L (c x) = L x)
    (l : List ι) (h : 1 < l.length) (ho : Odd l.length) :
    L (cutWord D H B l) = 0 := by
  have hseed : ∀ s, c (seed B s) = seed B s := by
    intro s
    match s with
    | [] => exact map_zero _
    | [i] => exact he i
    | _::_::_ => exact map_zero _
  have hh : Even (l.length - 2 + 1) := by
    obtain ⟨t,ht⟩ := ho
    exact ⟨t, by omega⟩
  rw [cutWord, show l.length - 1 = l.length - 2 + 1 by omega]
  exact cutRelation D hd c H hc hs (seed B) (seedClosed D B hb) hseed L hl hi _ hh l

end Trig194181.Signed
end

noncomputable section
namespace Trig194181
open Finset Polynomial
abbrev V := Aut → ℝ
def u (a : A) : V := logVec (squareChord a)

theorem uInv (a : A) : u a⁻¹ = u a := by simp [u, squareChord, mul_comm]
theorem uOne : u 1 = 0 := by ext; simp [u, squareChord, logVec]

theorem primitiveA {v : ℕ} (h : 0 < v) : ∃ a : A, IsPrimitiveRoot a v := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let : NeZero v := ⟨h.ne'⟩
  let : NeZero (v : A) := ⟨by exact_mod_cast h.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot A v

theorem sumU {ι : Type} (s : Finset ι) (f : ι → A) (h : ∀ i ∈ s, f i ≠ 1) :
    ∑ i ∈ s, u (f i) = logVec (∏ i ∈ s, squareChord (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [logVec]
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    rw [sum_insert hi, prod_insert hi, ih h.2]
    exact funext fun σ => (logVec_mul (squareChord_ne h.1)
      (prod_ne_zero_iff.mpr fun j hj => squareChord_ne (h.2 j hj)) σ).symm

theorem uDist {v : ℕ} (hv : 0 < v) (w : A) :
    ∑ a ∈ nthRootsFinset v (1 : A), u (a * w) = u (w ^ v) := by
  classical
  obtain ⟨z,hz⟩ := primitiveA hv
  let : NeZero v := ⟨hv.ne'⟩
  rw [show (∑ a ∈ nthRootsFinset v (1 : A), u (a * w)) =
      ∑ i ∈ range v, u (z ^ i * w) from Eq.symm (sum_bij (fun i _ => z ^ i)
        (fun i _ => (mem_nthRootsFinset hv _).mpr (by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]))
        (fun _ hi _ hj => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj))
        (fun _ ha => by
          obtain ⟨j,hj,he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hv _).mp ha)
          exact ⟨j, mem_range.mpr hj, he⟩) (fun _ _ => rfl))]
  by_cases h : ∃ j ∈ range v, z ^ j * w = 1
  · obtain ⟨j,hj,he⟩ := h
    have hw : w ^ v = 1 := by
      have ht := congrArg (· ^ v) he
      rwa [mul_pow, ← pow_mul, Nat.mul_comm j v, pow_mul, hz.pow_eq_one, one_pow, one_mul, one_pow] at ht
    have hw0 := right_ne_zero_of_mul (he ▸ one_ne_zero : z ^ j * w ≠ 0)
    rw [← add_sum_erase _ _ hj, he, uOne, zero_add, hw, uOne,
      sumU _ (fun i => z ^ i * w) (fun i hi e => (mem_erase.mp hi).1
        (hz.pow_inj (mem_range.mp (mem_erase.mp hi).2) (mem_range.mp hj)
          (mul_right_cancel₀ hw0 (e.trans he.symm))))]
    simp only [squareChord, prod_mul_distrib, mul_inv, ← inv_pow]
    rw [distributionErase hv hz hj he, distributionErase hv hz.inv hj
      (by rw [inv_pow, ← mul_inv, he, inv_one])]
    ext; simp [logVec]
  push Not at h
  rw [sumU _ (fun i => z ^ i * w) h]
  simp only [u, squareChord, prod_mul_distrib, mul_inv, ← inv_pow, distribution hv hz,
    distribution hv hz.inv]

structure Frame (ι : Type) where
  p : ι → ℕ
  k : ι → ℕ
  prime : ∀ i, (p i).Prime
  large : ∀ i, 2 < p i ^ (k i + 1)
  distinct : Function.Injective p

namespace Frame
variable {ι : Type} (b : Frame ι)
def v (i : ι) := b.p i ^ (b.k i + 1)
def d (i : ι) := b.p i ^ b.k i
def R (i : ι) := primitiveRoots (b.v i) A
theorem vp (i : ι) : 0 < b.v i := lt_trans (by decide) (b.large i)
theorem dp (i : ι) : 0 < b.d i := pow_pos (b.prime i).pos _
theorem vd (i : ι) : b.v i = b.d i * b.p i := pow_succ _ _
theorem rc (i : ι) : (b.R i).card = (b.v i).totient :=
  (primitiveA (b.vp i)).choose_spec.card_primitiveRoots
theorem cop {i j : ι} (h : i ≠ j) : (b.p i).Coprime (b.p j) :=
  (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (b.distinct.ne h)
theorem vc {i j : ι} (h : i ≠ j) : (b.v i).Coprime (b.v j) :=
  ((b.cop h).pow_left _).pow_right _
theorem dc {i j : ι} (h : i ≠ j) : (b.d i).Coprime (b.v j) :=
  ((b.cop h).pow_left _).pow_right _
theorem root (i : ι) {a : A} (ha : a ∈ b.R i) : IsPrimitiveRoot a (b.v i) :=
  isPrimitiveRoot_of_mem_primitiveRoots ha
theorem invR (i : ι) {a : A} (ha : a ∈ b.R i) : a⁻¹ ∈ b.R i :=
  (mem_primitiveRoots (b.vp i)).mpr (b.root i ha).inv
theorem nofix (i : ι) {a : A} (ha : a ∈ b.R i) : a ≠ a⁻¹ := by
  intro e
  have h := (b.root i ha).ne_zero (b.vp i).ne'
  exact (Nat.not_dvd_of_pos_of_lt (by decide) (b.large i))
    ((b.root i ha).dvd_of_pow_eq_one 2 (by rw [sq, show a * a = a * a⁻¹ from congrArg (a * ·) e, mul_inv_cancel₀ h]))
theorem rne (i : ι) {a : A} (ha : a ∈ b.R i) : a ≠ 1 := by
  rintro rfl
  exact b.nofix i ha inv_one.symm

theorem memR (i : ι) (a : A) : a ∈ b.R i ↔ a ^ b.v i = 1 ∧ a ^ b.d i ≠ 1 := by
  constructor
  · intro h
    exact ⟨(b.root i h).pow_eq_one, (b.root i h).pow_ne_one_of_pos_of_lt (b.dp i).ne'
      (by rw [b.vd]; exact lt_mul_of_one_lt_right (b.dp i) (b.prime i).one_lt)⟩
  rintro ⟨ha,h⟩
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (b.prime i)).mp (orderOf_dvd_of_pow_eq_one ha)
  rw [R, mem_primitiveRoots (b.vp i), IsPrimitiveRoot.iff_orderOf, e]
  by_cases he : j = b.k i + 1
  · rw [he]; rfl
  exact (h (orderOf_dvd_iff_pow_eq_one.mp (e.symm ▸
    (pow_dvd_pow (b.p i) (show j ≤ b.k i by omega))))).elim

theorem line (i : ι) (w : A) :
    ∑ a ∈ b.R i, u (a * w) = u (w ^ b.v i) - u (w ^ b.d i) := by
  classical
  have hj : Disjoint (b.R i) (nthRootsFinset (b.d i) (1 : A)) :=
    disjoint_left.mpr fun a ha h => ((b.memR i a).mp ha).2 ((mem_nthRootsFinset (b.dp i) _).mp h)
  have he : b.R i ∪ nthRootsFinset (b.d i) (1 : A) = nthRootsFinset (b.v i) (1 : A) := by
    ext a
    rw [mem_union, b.memR, mem_nthRootsFinset (b.dp i), mem_nthRootsFinset (b.vp i)]
    by_cases h : a ^ b.d i = 1
    · simp [b.vd, pow_mul, h]
    simp [h]
  rw [eq_sub_iff_add_eq, ← uDist (b.dp i), ← sum_union hj, he, uDist (b.vp i)]

end Frame
end Trig194181
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

def Good (x : ι → A) := (∀ i, x i = 1 ∨ x i ∈ b.R i) ∧ x ≠ 1
abbrev M := FreeAbelianGroup {x // b.Good x}
open scoped Classical in
def sym (x : ι → A) : b.M := if h : b.Good x then of ⟨x,h⟩ else 0
def act {G : Type} [AddCommGroup G] (f : (ι → A) → G) : b.M →+ G :=
  FreeAbelianGroup.lift fun x => f x.val
omit [LinearOrder ι] in
theorem applySym {G : Type} [AddCommGroup G] (f : (ι → A) → G) {x} (hx : b.Good x) :
    b.act f (b.sym x) = f x := by rw [sym, dif_pos hx, act, lift_apply_of]
omit [LinearOrder ι] in
theorem onSym {G : Type} [AddCommGroup G] (f g : b.M →+ G)
    (h : ∀ x, b.Good x → f (b.sym x) = g (b.sym x)) (y) : f y = g y := by
  have e : f = g := lift_ext f g fun ⟨x,hx⟩ => by simpa [sym,hx] using h x hx
  rw [e]

def unitAt (i : ι) (a : A) : ι → A := Pi.mulSingle i a
theorem atI (i : ι) (a : A) : unitAt i a i = a := Pi.mulSingle_eq_same _ _
theorem offI {i j : ι} (h : j ≠ i) (a : A) : unitAt i a j = 1 := Pi.mulSingle_eq_of_ne h _
theorem atInv (i : ι) (a : A) : (unitAt i a)⁻¹ = unitAt i a⁻¹ := by
  ext j
  by_cases h : j = i
  · subst j; simp [atI]
  simp [offI h]
theorem atPow (i : ι) (a : A) (k : ℕ) : unitAt i a ^ k = unitAt i (a ^ k) :=
  by
    ext j
    by_cases h : j = i
    · subst j; simp [atI]
    simp [offI h]

variable {b} {x : ι → A} {i j : ι} {a : A}
theorem goodMul (hx : ∀ i, x i = 1 ∨ x i ∈ b.R i) (hi : x i = 1)
    (ha : a ∈ b.R i) : b.Good (unitAt i a * x) := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j; simp [atI,hi,ha]
    simpa [offI h] using hx j
  intro e
  exact b.rne i ha (by simpa [atI,hi] using congrFun e i)
theorem goodAt (ha : a ∈ b.R i) : b.Good (unitAt i a) := by
  simpa using goodMul (x := 1) (fun _ => Or.inl rfl) rfl ha
omit [LinearOrder ι] in
theorem goodInv (hx : b.Good x) : b.Good x⁻¹ :=
  ⟨fun i => (hx.1 i).imp (fun h => by simp [h]) (b.invR i), fun e =>
    hx.2 (by simpa using congrArg Inv.inv e)⟩

def Twist (b : Frame ι) (i : ι) (k : ℕ) := ∀ j, j ≠ i → k.Coprime (b.v j)
omit [LinearOrder ι] in
theorem tv (b : Frame ι) (i : ι) : b.Twist i (b.v i) := fun _ h => b.vc h.symm
omit [LinearOrder ι] in
theorem td (b : Frame ι) (i : ι) : b.Twist i (b.d i) := fun _ h => b.dc h.symm
omit [LinearOrder ι] in
theorem twist {k : ℕ} (hx : b.Good x) (hi : x i = 1) (hk : b.Twist i k) :
    b.Good (x ^ k) ∧ ∀ j, (x ^ k) j = 1 ↔ x j = 1 := by
  have h (j : ι) : (x ^ k) j = 1 ∧ x j = 1 ∨ (x ^ k) j ∈ b.R j ∧ x j ≠ 1 := by
    rcases hx.1 j with hj|hj
    · exact Or.inl ⟨by simp [hj],hj⟩
    have hn := b.rne j hj
    exact Or.inr ⟨(mem_primitiveRoots (b.vp j)).mpr
      ((b.root j hj).pow_of_coprime k (hk j (by rintro rfl; contradiction))), hn⟩
  have he (j : ι) : (x ^ k) j = 1 ↔ x j = 1 := by
    rcases h j with ⟨e,f⟩|⟨e,f⟩
    · simp [e,f]
    exact iff_of_false (b.rne j e) f
  exact ⟨⟨fun j => (h j).imp And.left And.left, fun e =>
    hx.2 (funext fun j => (he j).mp (congrFun e j))⟩, he⟩

variable (b)
omit [LinearOrder ι] in
theorem permPow {G : Type} [AddCommGroup G] (i : ι) {k : ℕ} (h : k.Coprime (b.v i))
    (f : A → G) : ∑ a ∈ b.R i, f (a ^ k) = ∑ a ∈ b.R i, f a := by
  let : NeZero (b.v i) := ⟨(b.vp i).ne'⟩
  rw [← sum_attach, ← sum_attach (b.R i) f]
  exact Equiv.sum_comp (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime h)
    (fun a : b.R i => f a.val)

open scoped Classical in
def D (i : ι) := b.act fun x => if x i = 1 then
  (∑ a ∈ b.R i, b.sym (unitAt i a * x)) - b.sym (x ^ b.v i) + b.sym (x ^ b.d i) else 0
def B (i : ι) := ∑ a ∈ b.R i, b.sym (unitAt i a)
def C := b.act fun x => b.sym x⁻¹
variable {b}
theorem Dyes (hx : b.Good x) (hi : x i = 1) :
    b.D i (b.sym x) = (∑ a ∈ b.R i, b.sym (unitAt i a * x)) -
      b.sym (x ^ b.v i) + b.sym (x ^ b.d i) := by rw [D,applySym _ _ hx,if_pos hi]
theorem Dno (hx : b.Good x) (hi : x i ≠ 1) : b.D i (b.sym x) = 0 := by
  rw [D,applySym _ _ hx,if_neg hi]
theorem Dz (hx : b.Good x) (hi : x i = 1) (hj : x j ≠ 1) (hne : j ≠ i) :
    b.D j (b.D i (b.sym x)) = 0 := by
  rw [Dyes hx hi,map_add,map_sub,map_sum,Dno (twist hx hi (b.tv i)).1
    (mt ((twist hx hi (b.tv i)).2 j).mp hj),Dno (twist hx hi (b.td i)).1
    (mt ((twist hx hi (b.td i)).2 j).mp hj),sub_zero,add_zero]
  exact sum_eq_zero fun a ha => Dno (goodMul hx.1 hi ha) (by simp [offI hne,hj])

theorem Dexp (hx : b.Good x) (hi : x i = 1) (hj : x j = 1) (hne : j ≠ i) :
    b.D j (b.D i (b.sym x)) =
    ((∑ a ∈ b.R i, ∑ c ∈ b.R j, b.sym (unitAt j c * (unitAt i a * x))) -
    (∑ a ∈ b.R i, b.sym (unitAt i a * x ^ b.v j)) +
    (∑ a ∈ b.R i, b.sym (unitAt i a * x ^ b.d j))) -
    ((∑ a ∈ b.R j, b.sym (unitAt j a * x ^ b.v i)) -
      b.sym ((x ^ b.v i) ^ b.v j) + b.sym ((x ^ b.v i) ^ b.d j)) +
    ((∑ a ∈ b.R j, b.sym (unitAt j a * x ^ b.d i)) -
      b.sym ((x ^ b.d i) ^ b.v j) + b.sym ((x ^ b.d i) ^ b.d j)) := by
  rw [Dyes hx hi,map_add,map_sub,map_sum,Dyes (twist hx hi (b.tv i)).1
    (((twist hx hi (b.tv i)).2 j).mpr hj),Dyes (twist hx hi (b.td i)).1
    (((twist hx hi (b.td i)).2 j).mpr hj)]
  congr 2
  rw [← b.permPow i (b.vc hne) (fun a => b.sym (unitAt i a * x ^ b.v j)),
    ← b.permPow i (b.dc hne) (fun a => b.sym (unitAt i a * x ^ b.d j)),
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a ha => by
    rw [Dyes (goodMul hx.1 hi ha) (show (unitAt i a * x) j = 1 by simp [offI hne,hj]),
      mul_pow, mul_pow, atPow, atPow]

theorem Dcomm (b : Frame ι) (i j : ι) (y : b.M) : b.D i (b.D j y) = b.D j (b.D i y) := by
  by_cases he : i = j
  · rw [he]
  refine b.onSym ((b.D i).comp (b.D j)) ((b.D j).comp (b.D i)) ?_ y
  intro x hx
  simp only [AddMonoidHom.comp_apply]
  by_cases hi : x i = 1 <;> by_cases hj : x j = 1
  · rw [Dexp hx hj hi he, Dexp hx hi hj (Ne.symm he), sum_comm,
      pow_right_comm x (b.v j) (b.v i), pow_right_comm x (b.v j) (b.d i),
      pow_right_comm x (b.d j) (b.v i), pow_right_comm x (b.d j) (b.d i)]
    simp only [mul_left_comm]
    abel
  · rw [Dno hx hj,map_zero,Dz hx hi hj (Ne.symm he)]
  · rw [Dno hx hi,map_zero,Dz hx hj hi he]
  rw [Dno hx hi,Dno hx hj,map_zero,map_zero]
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

def pos (a : A) := WellOrderingRel a a⁻¹
theorem posInv {a : A} (ha : a ≠ a⁻¹) : pos a⁻¹ ↔ ¬pos a := by
  classical
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  unfold pos
  rw [inv_inv]
  exact (lt_iff_le_and_ne.trans (and_iff_left ha.symm)).trans not_lt.symm

omit [LinearOrder ι] in
theorem permInv {G : Type} [AddCommGroup G] (i : ι) (f : A → G) :
    ∑ a ∈ b.R i, f a⁻¹ = ∑ a ∈ b.R i, f a :=
  sum_nbij' Inv.inv Inv.inv (fun _ => b.invR i) (fun _ => b.invR i)
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) (fun _ _ => rfl)

theorem DBaux {i j : ι} (h : i ≠ j) :
    b.D i (b.B j) = ∑ a ∈ b.R j, ∑ c ∈ b.R i, b.sym (unitAt i c * unitAt j a) := by
  have e : b.D i (b.B j) =
      (∑ a ∈ b.R j, ∑ c ∈ b.R i, b.sym (unitAt i c * unitAt j a)) -
      (∑ a ∈ b.R j, b.sym (unitAt j (a ^ b.v i))) +
      (∑ a ∈ b.R j, b.sym (unitAt j (a ^ b.d i))) := by
    rw [B,map_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun a ha => by rw [Dyes (goodAt ha) (offI h a),atPow,atPow]
  rw [e,b.permPow j (b.vc h) (fun a => b.sym (unitAt j a)),
    b.permPow j (b.dc h) (fun a => b.sym (unitAt j a)),sub_add_cancel]

theorem DB (i j : ι) : b.D i (b.B j) = b.D j (b.B i) := by
  by_cases h : i = j
  · rw [h]
  rw [b.DBaux h,b.DBaux (Ne.symm h),sum_comm]
  simp only [mul_comm]

theorem CB (i : ι) : b.C (b.B i) = b.B i := by
  rw [B,map_sum]
  refine Eq.trans ?_ (b.permInv i fun a => b.sym (unitAt i a))
  exact sum_congr rfl fun a ha => by rw [C,applySym _ _ (goodAt ha),atInv]

theorem DC (i : ι) (y : b.M) : b.D i (b.C y) = b.C (b.D i y) := by
  refine b.onSym ((b.D i).comp b.C) (b.C.comp (b.D i)) ?_ y
  intro x hx
  simp only [AddMonoidHom.comp_apply,C,applySym _ _ hx]
  by_cases hi : x i = 1
  · rw [Dyes (goodInv hx) (show x⁻¹ i = 1 by simp [hi]),Dyes hx hi,map_add,map_sub,map_sum,
      applySym _ _ (twist hx hi (b.tv i)).1,applySym _ _ (twist hx hi (b.td i)).1,
      inv_pow,inv_pow]
    congr 2
    refine Eq.trans (b.permInv i fun a => b.sym (unitAt i a * x⁻¹)).symm ?_
    exact sum_congr rfl fun a ha => by
      rw [applySym _ _ (goodMul hx.1 hi ha),mul_inv,atInv]
  rw [Dno hx hi,map_zero,Dno (goodInv hx) (by simpa using hi : x⁻¹ i ≠ 1)]

def firstPos (x : ι → A) := ∃ i, x i ≠ 1 ∧ (∀ j, j < i → x j = 1) ∧ pos (x i)
open scoped Classical in
def H := b.act fun x => if firstPos x then b.sym x else 0

theorem firstEq {x : ι → A} {i : ι} (hi : x i ≠ 1) (ht : ∀ j, j < i → x j = 1) :
    firstPos x ↔ pos (x i) := by
  refine ⟨?_,fun h => ⟨i,hi,ht,h⟩⟩
  rintro ⟨j,hj,hk,h⟩
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact (hi (hk i h')).elim
  · exact h
  exact (hj (ht j h')).elim

variable [Fintype ι]
theorem splitH (y : b.M) : b.H y + b.C (b.H (b.C y)) = y := by
  classical
  refine b.onSym (b.H + b.C.comp (b.H.comp b.C)) (AddMonoidHom.id _) ?_ y
  intro x hx
  let s := univ.filter fun i => x i ≠ 1
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.min' hn
  have hi : x i ≠ 1 := (mem_filter.mp (min'_mem s hn)).2
  have ht (j : ι) (hj : j < i) : x j = 1 := by
    by_contra h
    exact (not_le_of_gt hj) (min'_le s j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have he : firstPos x⁻¹ ↔ ¬firstPos x := by
    rw [firstEq hi ht,firstEq (x := x⁻¹) (i := i) (by simpa using hi)
      (fun j hj => by simp [ht j hj])]
    exact posInv (b.nofix i ((hx.1 i).resolve_left hi))
  simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.id_apply,H,C,
    applySym _ _ hx,applySym _ _ (goodInv hx),he]
  by_cases h : firstPos x <;> simp [h, applySym _ _ (goodInv hx)]

def valLog (σ : Aut) := b.act fun x => u (∏ i, x i) σ
omit [LinearOrder ι] in
theorem logC (σ : Aut) (y : b.M) : b.valLog σ (b.C y) = b.valLog σ y := by
  refine b.onSym ((b.valLog σ).comp b.C) (b.valLog σ) ?_ y
  intro x hx
  rw [AddMonoidHom.comp_apply,C,applySym _ _ hx,valLog,applySym _ _ (goodInv hx),applySym _ _ hx]
  simp only [Pi.inv_apply,prod_inv_distrib,uInv]

theorem logD (σ : Aut) (i : ι) (y : b.M) : b.valLog σ (b.D i y) = 0 := by
  refine b.onSym ((b.valLog σ).comp (b.D i)) 0 ?_ y
  intro x hx
  rw [AddMonoidHom.comp_apply,AddMonoidHom.zero_apply]
  by_cases hi : x i = 1
  · rw [Dyes hx hi,map_add,map_sub,map_sum,valLog,applySym _ _ (twist hx hi (b.tv i)).1,
      applySym _ _ (twist hx hi (b.td i)).1]
    simp only [Pi.pow_apply,prod_pow]
    have e := congrFun (b.line i (∏ j, x j)) σ
    rw [Finset.sum_apply,Pi.sub_apply] at e
    rw [show (∑ a ∈ b.R i, b.act (fun x => u (∏ j, x j) σ) (b.sym (unitAt i a * x))) =
        ∑ a ∈ b.R i, u (a * ∏ j, x j) σ from sum_congr rfl fun a ha => by
          rw [applySym _ _ (goodMul hx.1 hi ha)]
          simp [prod_mul_distrib,unitAt],e]
    abel
  rw [Dno hx hi,map_zero]
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

def U (i : ι) := AddSubgroup.closure {y | ∃ x, b.Good x ∧ x i = 1 ∧ y = b.sym x}
variable {b}
omit [LinearOrder ι] in
theorem miss {x} (hx : b.Good x) {i} (hi : x i = 1) : b.sym x ∈ b.U i :=
  AddSubgroup.subset_closure ⟨x,hx,hi,rfl⟩

omit [LinearOrder ι] in
theorem missLe {i} {K : AddSubgroup b.M}
    (h : ∀ x, b.Good x → x i = 1 → b.sym x ∈ K) : b.U i ≤ K := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,hi,rfl⟩
  exact h x hx hi
variable (b)
theorem supports : Signed.Support b.D b.H b.B b.U where
  start i j h := (b.U i).sum_mem fun a ha => miss (goodAt ha) (offI h.symm a)
  stable i j h := by
    suffices b.U i ≤ (b.U i).comap (b.D j) from fun _ hx => this hx
    apply missLe
    intro x hx hi
    rw [AddSubgroup.mem_comap]
    by_cases hj : x j = 1
    · rw [Dyes hx hj]
      exact (b.U i).add_mem ((b.U i).sub_mem ((b.U i).sum_mem fun a ha =>
        miss (goodMul hx.1 hj ha) (by simp [offI h.symm,hi]))
        (miss (twist hx hj (b.tv j)).1 (by simp [hi])))
        (miss (twist hx hj (b.td j)).1 (by simp [hi]))
    rw [Dno hx hj]
    exact (b.U i).zero_mem
  cut i := by
    suffices b.U i ≤ (b.U i).comap b.H from fun _ hx => this hx
    apply missLe
    intro x hx hi
    rw [AddSubgroup.mem_comap,H,applySym _ _ hx]
    split
    · exact miss hx hi
    exact (b.U i).zero_mem

section
variable [Fintype ι]
theorem onWord {G : Type} [AddCommGroup G] (l : List ι) (f g : b.M →+ G)
    (h : ∀ x, b.Good x → (∀ i ∉ l, x i = 1) → f (b.sym x) = g (b.sym x)) :
    f (Signed.cutWord b.D b.H b.B l) = g (Signed.cutWord b.D b.H b.B l) := by
  classical
  let w := Signed.cutWord b.D b.H b.B l
  have aux (s : Finset ι) (hs : ∀ i ∈ s, i ∉ l) (F : b.M →+ G)
      (hf : ∀ x, b.Good x → (∀ i ∈ s, x i = 1) → F (b.sym x) = 0) : F w = 0 := by
    induction s using Finset.induction_on generalizing F with
    | empty => exact b.onSym F 0 (fun x hx => hf x hx (by simp)) w
    | @insert i s hi ih =>
      let T := b.act fun x => if x i = 1 then b.sym x else 0
      have hu : w ∈ b.U i := Signed.cutInside _ _ _ b.supports _ _ _ (hs i (by simp))
      have ht : b.U i ≤ (T - AddMonoidHom.id _).ker := by
        apply missLe
        intro x hx he
        simp [T,applySym _ _ hx,he]
      have e : T w = w := sub_eq_zero.mp (ht hu)
      rw [← e]
      apply ih (fun j hj => hs j (mem_insert_of_mem hj)) (F.comp T)
      intro x hx he
      rw [AddMonoidHom.comp_apply,show T (b.sym x) = _ from b.applySym (fun x => if x i = 1 then b.sym x else 0) hx]
      split
      · rename_i he'
        exact hf x hx (by rw [forall_mem_insert]; exact ⟨he',he⟩)
      exact map_zero _
  exact sub_eq_zero.mp (aux (univ.filter (· ∉ l)) (by simp) (f-g) (fun x hx he =>
    sub_eq_zero.mpr (h x hx (by simpa using he))))

end
omit [LinearOrder ι] in
theorem pointEx (i : ι) : ∃ a ∈ b.R i, pos a := by
  obtain ⟨a,ha⟩ := primitiveA (b.vp i)
  have h : a ∈ b.R i := (mem_primitiveRoots (b.vp i)).mpr ha
  by_cases hp : pos a
  · exact ⟨a,h,hp⟩
  exact ⟨_,b.invR i h,(posInv (b.nofix i h)).mpr hp⟩
def tip (i : ι) := (b.pointEx i).choose
omit [LinearOrder ι] in
theorem tipR (i : ι) : b.tip i ∈ b.R i := (b.pointEx i).choose_spec.1
omit [LinearOrder ι] in
theorem tipP (i : ι) : pos (b.tip i) := (b.pointEx i).choose_spec.2

open scoped Classical in
def diff (i : ι) (a : A) : ℤ :=
  (if a = b.tip i then 1 else 0) - (if a = (b.tip i)⁻¹ then 1 else 0)
open scoped Classical in
def wt (s : Finset ι) (x : ι → A) : ℤ :=
  if ∀ j ∉ s, x j = 1 then ∏ j ∈ s, b.diff j (x j) else 0
def L (l : List ι) := b.act (b.wt l.toFinset)
omit [LinearOrder ι] in
theorem wtMiss {s : Finset ι} {i} (hi : i ∈ s) {x : ι → A} (he : x i = 1) :
    b.wt s x = 0 := by
  rw [wt]
  split
  · exact prod_eq_zero hi (by simp [he,diff,Ne.symm (b.rne i (b.tipR i)),
      Ne.symm (b.rne i (b.invR i (b.tipR i)))])
  rfl
theorem wtMul {s : Finset ι} {i} (hi : i ∉ s) {x : ι → A} (he : x i = 1) (a : A) :
    b.wt (insert i s) (unitAt i a * x) = b.diff i a * b.wt s x := by
  have h : (∀ j ∉ insert i s, (unitAt i a * x) j = 1) ↔ ∀ j ∉ s, x j = 1 := by
    constructor
    · intro e j hj
      by_cases hji : j = i
      · rwa [hji]
      simpa [offI hji] using e j (by simp [hji,hj])
    intro e j hj
    rw [mem_insert,not_or] at hj
    simp [offI hj.1,e _ hj.2]
  by_cases ho : ∀ j ∉ s, x j = 1
  · rw [wt,if_pos (h.mpr ho),wt,if_pos ho,prod_insert hi,Pi.mul_apply,atI,he,mul_one]
    congr 1
    exact prod_congr rfl fun j hj => by
      simp [offI (show j ≠ i by rintro rfl; contradiction)]
  rw [wt,if_neg (mt h.mp ho),wt,if_neg ho,mul_zero]
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

theorem headSum {s : Finset ι} {i : ι} (hi : i ∉ s) {x : ι → A} (he : x i = 1)
    (hx : ∀ j, x j = 1 ∨ x j ∈ b.R j) (k : ι) (hk : k ∈ insert i s)
    (ht : ∀ j ∈ insert i s, k ≤ j) :
    ∑ a ∈ b.R i, b.act (b.wt (insert i s)) (b.H (b.sym (unitAt i a * x))) =
      if k = i then b.wt s x else 0 := by
  classical
  let F (a : A) := if pos ((unitAt i a * x) k) then b.wt s x else 0
  have e (a : A) (ha : a ∈ b.R i) :
      b.act (b.wt (insert i s)) (b.H (b.sym (unitAt i a * x))) =
      b.diff i a * F a := by
    have hg := goodMul hx he ha
    rw [H,applySym _ _ hg,apply_ite (b.act _),map_zero,applySym _ _ hg,b.wtMul hi he]
    by_cases hz : b.wt s x = 0
    · simp [F,hz]
    have ho (j : ι) (hj : j ∉ s) : x j = 1 := by
      by_contra h
      exact hz (if_neg (fun e => h (e j hj)) : b.wt s x = 0)
    have hn : (unitAt i a * x) k ≠ 1 := by
      rcases mem_insert.mp hk with rfl|hm
      · simp [atI,he,b.rne _ ha]
      have hki : k ≠ i := by rintro rfl; contradiction
      simp [offI hki,show x k ≠ 1 from fun h => hz (b.wtMiss hm h)]
    have hl (j : ι) (hj : j < k) : (unitAt i a * x) j = 1 := by
      have h : j ∉ insert i s := fun h => (not_le.mpr hj) (ht j h)
      rw [mem_insert,not_or] at h
      simp [offI h.1,ho j h.2]
    rw [firstEq hn hl]
    simp [F,mul_ite]
  rw [sum_congr rfl e]
  simp only [diff,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    if_pos (b.tipR i),if_pos (b.invR i (b.tipR i))]
  by_cases h : k = i
  · subst k
    simp [F,atI,he,b.tipP,posInv (b.nofix i (b.tipR i))]
  simp [F,offI h,h]

theorem pivotStep (k : ι) (t : List ι) (ht : ∀ j ∈ t, k < j)
    (i : ι) (hi : i ∈ k::t) (y : b.M) (hy : y ∈ b.U i) :
    b.L (k::t) (b.H (b.D i y)) = (if k = i then b.L t else 0) y := by
  let f := (b.L (k::t)).comp (b.H.comp (b.D i))
  let g := if k = i then b.L t else 0
  suffices b.U i ≤ (f - g).ker from sub_eq_zero.mp (this hy)
  apply missLe
  intro x hx he
  let s := (k::t).toFinset
  have hm : i ∈ s := List.mem_toFinset.mpr hi
  have zero {r : ℕ} (hr : b.Twist i r) : b.L (k::t) (b.H (b.sym (x ^ r))) = 0 := by
    have hg := (twist hx he hr).1
    rw [H,applySym _ _ hg]
    split
    · rw [L,applySym _ _ hg,b.wtMiss hm (by simp [he])]
    exact map_zero _
  rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,sub_eq_zero]
  simp only [f,AddMonoidHom.comp_apply,Dyes hx he,map_add,map_sub,map_sum,zero (b.tv i),
    zero (b.td i),sub_zero,add_zero]
  have hs : insert i (s.erase i) = s := insert_erase hm
  have e := b.headSum (notMem_erase i s) he hx.1 k (by rw [hs]; simp [s]) (by
    rw [hs]
    intro j hj
    rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl|h
    · exact le_rfl
    exact (ht j h).le)
  rw [hs] at e
  refine e.trans ?_
  by_cases h : k = i
  · subst i
    have hn : k ∉ t := fun h => (lt_irrefl k) (ht k h)
    simp [g,L,applySym _ _ hx,s,hn]
  simp [g,h]

theorem pivot (l : List ι) (hl : l.Pairwise (· < ·)) (hne : l ≠ []) :
    b.L l (Signed.cutWord b.D b.H b.B l) = 1 := by
  have hs (k : ι) (t : List ι) (h : k::t <:+ l) := (List.pairwise_cons.mp
    (hl.sublist h.sublist)).1
  refine Signed.cutPivot _ _ _ b.supports b.L ?_ l hne hl.nodup ?_ ?_
  · intro i
    have h := b.headSum (notMem_empty i) (x := 1) rfl (fun _ => Or.inl rfl) i
      (by simp) (by simp)
    simpa [L,B,map_sum,wt] using h
  · intro i t h x hx
    simpa using b.pivotStep i t (hs _ _ h) i (by simp) x hx
  · intro i t h j hj x hx
    simpa [(hs i t h j hj).ne] using b.pivotStep i t (hs _ _ h) j (by simp [hj]) x hx
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

def Grid (s : Finset ι) (x : ι → A) :=
  (∀ i ∈ s, x i ∈ b.R i) ∧ ∀ i ∉ s, x i = 1
def size (s : Finset ι) := ∏ i ∈ s, ((b.R i).card - 1)
variable {b} {s : Finset ι} {i : ι} {x : ι → A} {a : A}
theorem Grid.add (hx : b.Grid s x) (hi : i ∉ s) (ha : a ∈ b.R i) :
    b.Grid (insert i s) (unitAt i a * x) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · simpa [atI,hx.2 _ hi] using ha
    simpa [offI (show j ≠ i by rintro rfl; contradiction)] using hx.1 j h
  intro j hj
  rw [mem_insert, not_or] at hj
  simp [offI hj.1,hx.2 _ hj.2]

theorem Grid.split (hx : b.Grid (insert i s) x) (hi : i ∉ s) :
    ∃ a ∈ b.R i, ∃ y, b.Grid s y ∧ x = unitAt i a * y := by
  let y := Function.update x i 1
  refine ⟨x i,hx.1 _ (mem_insert_self _ _),y,⟨?_,?_⟩,?_⟩
  · intro j hj
    simpa [y,show j ≠ i by rintro rfl; contradiction] using hx.1 j (mem_insert_of_mem hj)
  · intro j hj
    by_cases h : j = i
    · simp [y,h]
    simp [y,h,hx.2 j (by simp [h,hj])]
  ext j
  by_cases h : j = i
  · simp [h,y,atI]
  simp [y,h,offI h]

omit [LinearOrder ι] in
theorem Grid.inv (hx : b.Grid s x) : b.Grid s x⁻¹ :=
  ⟨fun j hj => b.invR j (hx.1 j hj),fun j hj => by simp [hx.2 j hj]⟩

variable {G : Type} [AddCommGroup G] {f : (ι → A) → G}
def Rows (b : Frame ι) (s : Finset ι) (f : (ι → A) → G) :=
  ∀ i t, i ∉ t → insert i t = s → ∀ x, b.Grid t x →
    ∑ a ∈ b.R i, f (unitAt i a * x) = 0

theorem Rows.slice (h : b.Rows (insert i s) f) (hi : i ∉ s) (ha : a ∈ b.R i) :
    b.Rows s (fun x => f (unitAt i a * x)) := by
  intro j t hj he y hy
  subst s
  rw [mem_insert,not_or] at hi
  simpa only [mul_left_comm] using h j (insert i t) (by simp [Ne.symm hi.1,hj])
    (insert_comm _ _ _) _ (hy.add hi.2 ha)

theorem pickSlices (hi : i ∉ s) (r : Finset A) (hr : r ⊆ b.R i)
    (T : Finset (ι → A)) (hT : ∀ y ∈ T, b.Grid s y) :
    ∃ S : Finset (ι → A), S.card ≤ r.card * T.card ∧ (∀ y ∈ S, b.Grid (insert i s) y) ∧
    ∀ a ∈ r, ∀ y ∈ T, unitAt i a * y ∈ S := by
  classical
  refine ⟨(r ×ˢ T).image (fun p => unitAt i p.1 * p.2), by
    simpa using (card_image_le (s := r ×ˢ T) (f := fun p => unitAt i p.1 * p.2)),?_,?_⟩
  · intro y hy
    obtain ⟨⟨a,x⟩,h,rfl⟩ := mem_image.mp hy
    exact (hT x (mem_product.mp h).2).add hi (hr (mem_product.mp h).1)
  exact fun a ha x hx => mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩

theorem plain (b : Frame ι) (s : Finset ι) :
    ∃ T : Finset (ι → A), T.card ≤ b.size s ∧ (∀ y ∈ T, b.Grid s y) ∧
    ∀ {G : Type} [AddCommGroup G] (f : (ι → A) → G), b.Rows s f →
      (∀ y ∈ T, f y = 0) → ∀ x, b.Grid s x → f x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1},by simp [size],by simp [Grid],?_⟩
    intro G _ f _ hf x hx
    rw [show x = 1 from funext fun i => hx.2 i (by simp)]
    exact hf _ (by simp)
  | @insert i s hi ih =>
    obtain ⟨T,hT,ht,ih⟩ := ih
    obtain ⟨a,ha⟩ := primitiveA (b.vp i)
    have ha' : a ∈ b.R i := (mem_primitiveRoots (b.vp i)).mpr ha
    obtain ⟨S,hS,hs,hc⟩ := pickSlices hi ((b.R i).erase a) (erase_subset _ _) T ht
    refine ⟨S,?_,hs,?_⟩
    · rw [card_erase_of_mem ha'] at hS
      rw [size,prod_insert hi]
      exact hS.trans (Nat.mul_le_mul_left _ hT)
    intro G _ f hr hf x hx
    obtain ⟨c,hc',y,hy,rfl⟩ := hx.split hi
    have h (d) (hd : d ∈ (b.R i).erase a) : f (unitAt i d * y) = 0 :=
      ih _ (hr.slice hi (mem_erase.mp hd).2) (fun z hz => hf _ (hc _ hd z hz)) y hy
    by_cases he : c = a
    · subst c
      have e := hr i s hi rfl y hy
      rwa [← add_sum_erase _ _ ha',sum_eq_zero h,add_zero] at e
    exact h c (mem_erase.mpr ⟨he,hc'⟩)

open scoped Classical in
def halfR (b : Frame ι) (i : ι) := (b.R i).filter pos
omit [LinearOrder ι] in
theorem halfCard (b : Frame ι) (i : ι) : 2 * (b.halfR i).card = (b.R i).card := by
  classical
  have h : (b.halfR i).card = ((b.R i).filter (fun a => ¬pos a)).card := by
    apply card_nbij' Inv.inv Inv.inv
    · intro a ha
      obtain ⟨hr,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨b.invR i hr, by simp [posInv (b.nofix i hr),hp]⟩
    · intro a ha
      obtain ⟨hr,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨b.invR i hr,(posInv (b.nofix i hr)).mpr hp⟩
    · exact fun _ _ => inv_inv _
    exact fun _ _ => inv_inv _
  have e : (b.halfR i).card + ((b.R i).filter (fun a => ¬pos a)).card =
    (b.R i).card := card_filter_add_card_filter_not pos
  omega
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

variable {G : Type} [AddCommGroup G]
omit [LinearOrder ι] in
theorem diffPair (i : ι) (f : A → G) (hs : ∑ a ∈ b.R i, f a = 0)
    (h : ∀ a ∈ b.R i, a ≠ b.tip i → a ≠ (b.tip i)⁻¹ → f a = 0) (a : A) (ha : a ∈ b.R i) :
    f a = b.diff i a • f (b.tip i) := by
  classical
  have hn := b.nofix i (b.tipR i)
  have hi := mem_erase.mpr ⟨hn.symm,b.invR i (b.tipR i)⟩
  have he : ∑ a ∈ ((b.R i).erase (b.tip i)).erase (b.tip i)⁻¹, f a = 0 := by
    apply sum_eq_zero
    intro c hc
    simp only [mem_erase] at hc
    exact h c hc.2.2 hc.2.1 hc.1
  rw [← add_sum_erase _ _ (b.tipR i),← add_sum_erase _ _ hi,he,add_zero] at hs
  by_cases hp : a = b.tip i
  · subst a; simp [diff,hn]
  by_cases hm : a = (b.tip i)⁻¹
  · subst a; simpa [diff,hn.symm] using eq_neg_of_add_eq_zero_right hs
  simp [diff,hp,hm,h a ha hp hm]

theorem mixed (s : Finset ι) :
    ∃ (z : ι → A) (T : Finset (ι → A)), b.Grid s z ∧ 2*T.card + 1 ≤ b.size s ∧
    (∀ y ∈ T, b.Grid s y) ∧
    ∀ {G : Type} [AddCommGroup G] (f : (ι → A) → G) (e : ℤ), b.Rows s f →
      (∀ y, b.Grid s y → f y⁻¹ = e • f y) →
      (∀ y ∈ T, f y = 0) → ∀ x, b.Grid s x → f x = b.wt s x • f z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,∅,by simp [Grid],by simp [size],by simp,?_⟩
    intro G _ f _ _ _ _ x hx
    rw [show x = 1 from funext fun i => hx.2 i (by simp)]
    simp [wt]
  | @insert i s hi ih =>
    obtain ⟨z,T,hz,ht,hT,ih⟩ := ih
    obtain ⟨P,hp,hP,plain⟩ := b.plain s
    let r := (b.halfR i).erase (b.tip i)
    have hr : r ⊆ b.R i := (erase_subset _ _).trans (filter_subset _ _)
    obtain ⟨S,hs,hS,he⟩ := pickSlices hi r hr P hP
    let F := fun y => unitAt i (b.tip i) * y
    refine ⟨F z,S ∪ T.image F,hz.add hi (b.tipR i),?_,?_,?_⟩
    · have hm : b.tip i ∈ b.halfR i := mem_filter.mpr ⟨b.tipR i,b.tipP i⟩
      have hc : (b.R i).card - 1 = 2 * r.card + 1 := by
        have := b.halfCard i
        rw [show r.card = _ from card_erase_of_mem hm]
        have := card_pos.mpr ⟨_,hm⟩
        omega
      rw [size,prod_insert hi,hc,add_mul,one_mul,mul_assoc]
      have hu := card_union_le S (T.image F)
      have hv : (T.image F).card ≤ T.card := card_image_le
      have hw := hs.trans (Nat.mul_le_mul_left r.card hp)
      unfold size at ht hw
      omega
    · intro y hy
      rcases mem_union.mp hy with h|h
      · exact hS _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (hT x hx).add hi (b.tipR i)
    intro G _ f e hrow hflip hzero x hx
    have hpos (a : A) (ha : a ∈ r) (y : ι → A) (hy : b.Grid s y) :
        f (unitAt i a * y) = 0 :=
      plain _ (hrow.slice hi (hr ha)) (fun w hw => hzero _ (mem_union_left _ (he _ ha w hw))) y hy
    have hpair (y : ι → A) (hy : b.Grid s y) (a : A) (ha : a ∈ b.R i) :
        f (unitAt i a * y) = b.diff i a • f (F y) := by
      refine b.diffPair i (fun c => f (unitAt i c * y)) (hrow i s hi rfl y hy) ?_ a ha
      intro c hc hn hm
      by_cases h : pos c
      · exact hpos _ (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hc,h⟩⟩) _ hy
      have hc' : c⁻¹ ∈ r := mem_erase.mpr ⟨fun he => hm (by rw [← he,inv_inv]),
        mem_filter.mpr ⟨b.invR i hc,(posInv (b.nofix i hc)).mpr h⟩⟩
      have eq := hflip _ (hy.inv.add hi (b.invR i hc))
      rw [hpos _ hc' _ hy.inv,smul_zero,mul_inv,atInv,inv_inv,inv_inv] at eq
      exact eq
    have hflip' (y) (hy : b.Grid s y) : f (F y⁻¹) = (-e) • f (F y) := by
      have eq := hflip _ (hy.add hi (b.tipR i))
      rw [mul_inv,atInv,hpair _ hy.inv _ (b.invR i (b.tipR i))] at eq
      simp [diff,(b.nofix i (b.tipR i)).symm] at eq
      rw [neg_smul,← eq,neg_neg]
    obtain ⟨a,ha,y,hy,rfl⟩ := hx.split hi
    rw [hpair _ hy _ ha,b.wtMul hi (hy.2 i hi),mul_smul]
    exact congrArg (b.diff i a • ·) (ih (fun x => f (F x)) (-e)
      (hrow.slice hi (b.tipR i)) hflip' (fun w hw => hzero _ (mem_union_right _
        (mem_image_of_mem _ hw))) y hy)
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

open Polynomial
theorem copLift {n v : ℕ} (h : v.Coprime n) {z : A} (hz : z ^ n = 1) :
    ∃ y : A, y ^ n = 1 ∧ y ^ v = z := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · have hv : v = 1 := by simpa using h
      exact ⟨z,hz,by rw [hv,pow_one]⟩
    · exact ⟨z,hz,by simp [show z = 1 by simpa using hz]⟩
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime h (by omega)
  exact ⟨z ^ k,by rw [pow_right_comm,hz,one_pow],by
    rw [← pow_mul,Nat.mul_comm,← pow_mod_orderOf]
    have hv : v*k ≡ 1 [MOD n] := by rw [Nat.ModEq,hk,Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [show v*k % orderOf z = 1 % orderOf z from hv.of_dvd (orderOf_dvd_of_pow_eq_one hz),
      pow_mod_orderOf,pow_one]⟩

def N (s : Finset ι) := ∏ i ∈ s, b.v i
omit [LinearOrder ι] in
theorem np (s : Finset ι) : 0 < b.N s := prod_pos fun _ _ => b.vp _
omit [LinearOrder ι] in
theorem nc {s : Finset ι} {i} (hi : i ∉ s) : (b.v i).Coprime (b.N s) :=
  Nat.Coprime.prod_right fun _ hj => b.vc (by rintro rfl; contradiction)

omit [LinearOrder ι] in
theorem fill {i : ι} (P : A → Prop)
    (pre : ∀ w, P w → ∃ y, P y ∧ y ^ b.p i = w) (K : AddSubgroup V)
    (full : ∀ a ∈ b.R i, ∀ w : A, P w → u (a * w) ∈ K)
    (a : A) (ha : a ^ b.v i = 1) (hne : a ≠ 1) (w : A) (hw : P w) :
    u (a * w) ∈ K := by
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have go (r : ℕ) (hr : r ≤ b.k i) (a : A) (ha : a ^ b.v i = 1)
      (hne : a ^ (b.p i ^ r) ≠ 1) (w : A) (hw : P w) : u (a*w) ∈ K := by
    induction hr using Nat.decreasingInduction generalizing a w with
    | self => exact full _ ((b.memR i _).mpr ⟨ha,hne⟩) w hw
    | of_succ r hr ih =>
      by_cases hd : a ^ b.d i = 1
      · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (b.prime i).pos
        obtain ⟨y,hy,hyp⟩ := pre w hw
        have e : (z*y) ^ b.p i = a*w := by rw [mul_pow,hz,hyp]
        rw [← e,← uDist (b.prime i).pos]
        apply K.sum_mem
        intro c hc'
        have h : (c*z) ^ b.p i = a := by
          rw [mul_pow,(mem_nthRootsFinset (b.prime i).pos _).mp hc',hz,one_mul]
        rw [← mul_assoc]
        exact ih _ (by rw [b.vd,Nat.mul_comm,pow_mul,h,hd])
          (by rwa [pow_succ',pow_mul,h]) _ hy
      exact full _ ((b.memR i _).mpr ⟨ha,hd⟩) _ hw
  exact go 0 (Nat.zero_le _) a ha (by simpa using hne) w hw

variable [Fintype ι]
def val (x : ι → A) := ∏ j, x j
theorem valMul (i : ι) (a : A) (x : ι → A) :
    val (unitAt i a * x) = a * val x := by simp [val,unitAt,prod_mul_distrib]

omit [LinearOrder ι] in
theorem Grid.power {b : Frame ι} {s : Finset ι} {x} (hx : b.Grid s x) :
    val x ^ b.N s = 1 := by
  rw [val,← prod_pow]
  apply prod_eq_one
  intro j _
  by_cases h : j ∈ s
  · exact ((b.root j (hx.1 j h)).pow_eq_one_iff_dvd _).mpr (dvd_prod_of_mem _ h)
  rw [hx.2 j h,one_pow]

theorem fillGrid (s : Finset ι) (K : AddSubgroup V) (t : Finset ι) (hd : Disjoint s t)
    (h : ∀ r ⊆ s, ∀ x, b.Grid (r ∪ t) x → u (val x) ∈ K)
    (z : A) (hz : z ^ b.N s = 1) (x) (hx : b.Grid t x) : u (z * val x) ∈ K := by
  induction s using Finset.induction_on generalizing z t x with
  | empty =>
    simp [N] at hz
    simpa [hz] using h ∅ (by simp) x (by simpa using hx)
  | @insert i s hi ih =>
    rw [disjoint_insert_left] at hd
    rw [show b.N (insert i s) = b.v i * b.N s from prod_insert hi,pow_mul] at hz
    obtain ⟨y,hy,he⟩ := copLift (b.nc hi) hz
    have hy0 : y ≠ 0 := by intro h0; simp [h0,(b.np s).ne'] at hy
    rw [show z*val x = z/y * (y*val x) by field_simp]
    by_cases h0 : z/y = 1
    · rw [h0,one_mul]
      exact ih t hd.2 (fun r hr => h r (hr.trans (subset_insert _ _))) y hy x hx
    let P (w : A) := ∃ y : A, y ^ b.N s = 1 ∧ ∃ x, b.Grid t x ∧ w = y * val x
    refine b.fill P ?_ K ?_ _ (by rw [div_pow,← he,div_self (pow_ne_zero _ hy0)]) h0 _
      ⟨y,hy,x,hx,rfl⟩
    · rintro _ ⟨w,hw,c,hc,rfl⟩
      have hp : (b.p i).Coprime (b.N s) :=
        (b.nc hi).of_dvd_left (by rw [b.vd]; exact dvd_mul_left _ _)
      obtain ⟨w',hw',he'⟩ := copLift hp hw
      have ex (j) : ∃ a : A, (j ∈ t → a ∈ b.R j) ∧ (j ∉ t → a = 1) ∧ a ^ b.p i = c j := by
        by_cases hj : j ∈ t
        · let : NeZero (b.v j) := ⟨(b.vp j).ne'⟩
          have cp : (b.p i).Coprime (b.v j) :=
            (b.cop (show i ≠ j by rintro rfl; exact hd.1 hj)).pow_right _
          obtain ⟨a,ha⟩ := (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime cp).surjective
            (⟨c j,hc.1 _ hj⟩ : b.R j)
          exact ⟨a.val,fun _ => a.property,fun hn => (hn hj).elim,congrArg Subtype.val ha⟩
        exact ⟨1,fun he => (hj he).elim,fun _ => rfl,by rw [one_pow,hc.2 j hj]⟩
      choose d hd' using ex
      refine ⟨_,⟨w',hw',d,⟨fun j => (hd' j).1,fun j => (hd' j).2.1⟩,rfl⟩,?_⟩
      rw [mul_pow,he',val,← prod_pow,val]
      exact congrArg (w * ·) (prod_congr rfl fun j _ => (hd' j).2.2)
    rintro a ha _ ⟨w,hw,c,hc,rfl⟩
    rw [mul_left_comm,← valMul]
    refine ih (insert i t) (disjoint_insert_right.mpr ⟨hi,hd.2⟩) ?_ w hw _ (hc.add hd.1 ha)
    intro r hr d hd'
    apply h (insert i r) (insert_subset_insert i hr)
    simpa [insert_union,union_insert] using hd'
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] [Fintype ι] (b : Frame ι)

def evalU := b.act fun x => u (val x)
theorem wordZero (l : List ι) (ho : Odd l.length) :
    b.evalU (Signed.cutWord b.D b.H b.B l) = 0 := by
  ext σ
  have e (y : b.M) : b.evalU y σ = b.valLog σ y := by
    let E : V →+ ℝ := { toFun := (· σ), map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine b.onSym (E.comp b.evalU) (b.valLog σ) ?_ y
    intro x hx
    rw [AddMonoidHom.comp_apply,evalU,valLog,applySym _ _ hx,applySym _ _ hx]
    rfl
  rw [e,Pi.zero_apply]
  by_cases hl : 1 < l.length
  · exact Signed.cutWordRelation _ _ _ b.Dcomm b.C b.DC b.splitH b.DB b.CB
      (b.valLog σ) (b.logD σ) (b.logC σ) l hl ho
  obtain ⟨k,hk⟩ := ho
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  change b.valLog σ (b.H (b.B i)) = 0
  have he := congrArg (b.valLog σ) (b.splitH (b.B i))
  rw [b.CB,map_add,b.logC] at he
  have hb : b.valLog σ (b.B i) = 0 := by
    have h := congrFun (b.line i 1) σ
    simp only [mul_one,one_pow,sub_self,Pi.zero_apply,Finset.sum_apply] at h
    rw [B,map_sum,← h]
    exact sum_congr rfl fun a ha => by
      rw [← e,evalU,applySym _ _ (goodAt ha)]
      simp [val,unitAt]
  linarith

variable {G : Type} [AddCommGroup G] (π : V →+ G)
def Lower (s : Finset ι) := ∀ t : Finset ι, t ⊂ s → ∀ x, b.Grid t x → π (u (val x)) = 0

theorem rowsOfLower {s} (h : b.Lower π s) : b.Rows s (fun x => π (u (val x))) := by
  intro i t hi he x hx
  subst s
  simp only [valMul,← map_sum,line,map_sub]
  have hv (k : ℕ) (ht : b.Twist i k) : π (u (val x ^ k)) = 0 := by
    rw [show val x ^ k = val (x ^ k) by simp [val,prod_pow]]
    refine h t (ssubset_insert hi) _ ⟨?_,fun j hj => by simp [hx.2 j hj]⟩
    exact fun j hj => (mem_primitiveRoots (b.vp j)).mpr ((b.root _ (hx.1 j hj)).pow_of_coprime k
      (ht j (by rintro rfl; contradiction)))
  rw [hv _ (b.tv i),hv _ (b.td i),sub_zero]

theorem oddZero {s} (h : b.Lower π s) (hs : Odd s.card) (c : G)
    (hw : ∀ x, b.Grid s x → π (u (val x)) = b.wt s x • c) : c = 0 := by
  classical
  let l := s.sort (· ≤ ·)
  have hl : l.toFinset = s := by simp [l]
  have ho : Odd l.length := by simpa [l] using hs
  have hn : l ≠ [] := by intro he; simp [he] at ho
  let F : ℤ →+ G := { toFun := (· • c), map_zero' := zero_smul _ _, map_add' := fun _ _ => add_smul _ _ _ }
  have e := b.onWord l (π.comp b.evalU) (F.comp (b.L l)) (by
    intro x hx he
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,evalU,L,applySym _ _ hx,
      applySym _ _ hx,hl]
    have ht : ∀ i ∉ s, x i = 1 := by simpa [← hl] using he
    by_cases ha : ∀ i ∈ s, x i ≠ 1
    · exact hw x ⟨fun i hi => (hx.1 i).resolve_left (ha i hi),ht⟩
    push Not at ha
    obtain ⟨i,hi,h1⟩ := ha
    let t := s.filter fun j => x j ≠ 1
    have hts : t ⊂ s := ⟨filter_subset _ _,fun h' => (mem_filter.mp (h' hi)).2 h1⟩
    rw [b.wtMiss hi h1,map_zero]
    apply h t hts
    exact ⟨fun j hj => (hx.1 j).resolve_left (mem_filter.mp hj).2,
      fun j hj => by by_contra h'; exact hj (mem_filter.mpr
        ⟨by by_contra h''; exact h' (ht j h''),h'⟩)⟩)
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,b.wordZero l ho,map_zero,
    b.pivot l s.sortedLT_sort.pairwise hn] at e
  simpa [F] using e.symm

theorem usual (s : Finset ι) :
    ∃ T : Finset (ι → A), (∀ y ∈ T, b.Grid s y) ∧
      (2 : ℤ)*T.card ≤ (b.size s : ℤ) + (-1 : ℤ)^s.card ∧
      ∀ {G : Type} [AddCommGroup G] (π : V →+ G), b.Lower π s →
      (∀ y ∈ T, π (u (val y)) = 0) → ∀ x, b.Grid s x → π (u (val x)) = 0 := by
  classical
  obtain ⟨z,T,hz,ht,hT,hm⟩ := b.mixed s
  let S := if Odd s.card then T else insert z T
  refine ⟨S,?_,?_,?_⟩
  · unfold S
    split
    · exact hT
    rw [forall_mem_insert]
    exact ⟨hz,hT⟩
  · by_cases h : Odd s.card
    · rw [show S = T from if_pos h,h.neg_one_pow]
      omega
    rw [show S = insert z T from if_neg h,(Nat.not_odd_iff_even.mp h).neg_one_pow]
    have := card_insert_le z T
    omega
  intro G _ π hl he x hx
  have hsub : T ⊆ S := by unfold S; split <;> simp
  have h := hm (fun y => π (u (val y))) 1 (b.rowsOfLower π hl)
    (fun y _ => by simp [val,prod_inv_distrib,uInv]) (fun y hy => he y (hsub hy))
  have hc : π (u (val z)) = 0 := by
    by_cases ho : Odd s.card
    · exact b.oddZero π hl ho _ h
    exact he z (by simp [S,ho])
  rw [h x hx,hc,smul_zero]
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] (b : Frame ι)

open Polynomial
theorem halfCount (S : Finset A) (h : ∀ a ∈ S, a⁻¹ ∈ S) (f : A → Prop)
    [DecidablePred f] (hf : ∀ a ∈ S, f a⁻¹ ↔ ¬f a) :
    2 * (S.filter f).card = S.card := by
  have e : (S.filter f).card = (S.filter (fun a => ¬f a)).card := by
    apply card_nbij' Inv.inv Inv.inv
    · intro a ha
      obtain ⟨hr,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h a hr, by simp [hf a hr,hp]⟩
    · intro a ha
      obtain ⟨hr,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h a hr,(hf a hr).mpr hp⟩
    · exact fun _ _ => inv_inv _
    exact fun _ _ => inv_inv _
  have he := card_filter_add_card_filter_not (s := S) f
  omega

variable {i : ι}
omit [LinearOrder ι] in
theorem down (hd : 2 < b.d i) (a : A) :
    a ∈ b.R i ↔ a ^ b.p i ∈ primitiveRoots (b.d i) A := by
  rw [mem_primitiveRoots (b.dp i)]
  constructor
  · intro ha
    exact (b.root i ha).pow (b.vp i) ((b.vd i).trans (Nat.mul_comm _ _))
  intro h
  rw [b.memR,b.vd,Nat.mul_comm,pow_mul]
  refine ⟨h.pow_eq_one,?_⟩
  have hk : b.k i ≠ 0 := by intro h0; simp [d,h0] at hd
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [show b.d i = b.p i * b.p i ^ j by rw [d,hj,pow_succ'],pow_mul]
  exact h.pow_ne_one_of_pos_of_lt (pow_pos (b.prime i).pos j).ne'
    (by rw [d,hj,pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (b.prime i).pos _) (b.prime i).one_lt)

omit [LinearOrder ι] in
theorem ramPick (hd : 2 < b.d i) :
    ∃ r : Finset A, r ⊆ b.R i ∧ 2*r.card + (b.d i).totient = (b.R i).card ∧
    ∀ a ∈ b.R i, pos (a ^ b.p i) → a ∉ r →
      ∀ c : A, c ^ b.p i = 1 → c ≠ 1 → c*a ∈ r := by
  classical
  let S := primitiveRoots (b.d i) A
  let T := S.filter pos
  let U := (b.R i).filter fun a => pos (a ^ b.p i)
  have hf (a) (ha : a ∈ S) : pos a⁻¹ ↔ ¬pos a := by
    have h := isPrimitiveRoot_of_mem_primitiveRoots ha
    apply posInv
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by decide) hd (h.dvd_of_pow_eq_one 2
      (by rw [sq,show a * a = a * a⁻¹ from congrArg (a * ·) he,
        mul_inv_cancel₀ (h.ne_zero (b.dp i).ne')]))
  have hT : 2*T.card = (b.d i).totient := by
    rw [← (primitiveA (b.dp i)).choose_spec.card_primitiveRoots]
    exact halfCount S (fun _ ha => (mem_primitiveRoots (b.dp i)).mpr
      (isPrimitiveRoot_of_mem_primitiveRoots ha).inv) pos hf
  have hU : 2*U.card = (b.R i).card := by
    apply halfCount _ (fun _ => b.invR i)
    intro a ha
    rw [inv_pow]
    exact hf _ ((b.down hd a).mp ha)
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  choose f he using fun a : A => IsAlgClosed.exists_pow_nat_eq a (b.prime i).pos
  have hin : T.image f ⊆ U := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [mem_filter,b.down hd,he]
    exact mem_filter.mp ha
  have hinj : Function.Injective f := fun a c h => by rw [← he a,h,he]
  refine ⟨U \ T.image f,(sdiff_subset).trans (filter_subset _ _),?_,?_⟩
  · rw [card_sdiff_of_subset hin,card_image_of_injective _ hinj]
    have := card_le_card hin
    rw [card_image_of_injective _ hinj] at this
    omega
  intro a ha hp hn c hc hc'
  have e : (c*a) ^ b.p i = a ^ b.p i := by rw [mul_pow,hc,one_mul]
  have hau : a ∈ U := mem_filter.mpr ⟨ha,hp⟩
  have ham : a ∈ T.image f := by by_contra h; exact hn (mem_sdiff.mpr ⟨hau,h⟩)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(b.down hd _).mpr (e.symm ▸ (b.down hd a).mp ha),
    by rwa [e]⟩,?_⟩
  intro h
  have key (w) (hw : w ∈ T.image f) : f (w ^ b.p i) = w := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    rw [he]
  have eq := key _ h
  rw [e,key _ ham] at eq
  exact hc' (mul_right_cancel₀ ((b.root i ha).ne_zero (b.vp i).ne')
    (eq.symm.trans (one_mul _).symm))
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] [Fintype ι] (b : Frame ι)

open Polynomial
def budget (i : ι) (s : Finset ι) : ℤ :=
  ((b.v i).totient - ((b.d i).totient : ℤ)) * b.size s -
    if b.d i = 1 then (-1 : ℤ)^s.card else 0

theorem select {i : ι} {s : Finset ι} (hi : i ∉ s) (hd : b.d i = 1 ∨ 2 < b.d i) :
    ∃ T : Finset (ι → A), (∀ y ∈ T, b.Grid (insert i s) y) ∧
      (2 : ℤ)*T.card ≤ b.budget i s ∧
      ∀ {G : Type} [AddCommGroup G] (π : V →+ G), b.Lower π (insert i s) →
      (∀ a : A, a ^ (b.d i * b.N s) = 1 → π (u a) = 0) →
      (∀ y ∈ T, π (u (val y)) = 0) → ∀ x, b.Grid (insert i s) x → π (u (val x)) = 0 := by
  classical
  rcases hd with h|h
  · obtain ⟨T,ht,hc,he⟩ := b.usual (insert i s)
    refine ⟨T,ht,?_,fun π hl _ => he π hl⟩
    have hp := Nat.totient_pos.mpr (b.vp i)
    rw [size,prod_insert hi,b.rc,Nat.cast_mul,Nat.cast_sub hp,card_insert_of_notMem hi,pow_succ] at hc
    rw [budget,h,if_pos rfl,Nat.totient_one,size]
    push_cast at hc ⊢
    linarith
  obtain ⟨r,hr,hc,he⟩ := b.ramPick h
  obtain ⟨P,hp,hP,hplain⟩ := b.plain s
  obtain ⟨T,ht,hT,hs⟩ := pickSlices hi r hr P hP
  refine ⟨T,hT,?_,?_⟩
  · rw [b.rc] at hc
    have eq : ((b.v i).totient : ℤ) - (b.d i).totient = 2 * r.card := by omega
    rw [budget,if_neg (by omega : b.d i ≠ 1),sub_zero,eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.trans (Nat.mul_le_mul_left _ hp))
      (by decide)
  intro G _ π hl hlo hzero x hx
  have hkeep (a) (ha : a ∈ r) (y) (hy : b.Grid s y) : π (u (a * val y)) = 0 := by
    rw [← valMul]
    exact hplain _ ((b.rowsOfLower π hl).slice hi (hr ha))
      (fun w hw => hzero _ (hs _ ha w hw)) y hy
  have hpos (a) (ha : a ∈ b.R i) (hpa : pos (a ^ b.p i)) (y) (hy : b.Grid s y) :
      π (u (a * val y)) = 0 := by
    by_cases har : a ∈ r
    · exact hkeep _ har _ hy
    have hz : ((a * val y) ^ b.p i) ^ (b.d i * b.N s) = 1 := by
      rw [mul_pow,mul_pow,pow_mul,← pow_mul a (b.p i) (b.d i),Nat.mul_comm (b.p i),← b.vd,(b.root i ha).pow_eq_one,
        one_pow,Nat.mul_comm (b.d i),pow_mul,pow_right_comm (val y) (b.p i) (b.N s),hy.power,one_pow,one_pow,one_mul]
    have e := hlo _ hz
    rw [← uDist (b.prime i).pos,map_sum] at e
    have h1 : (1 : A) ∈ nthRootsFinset (b.p i) (1 : A) :=
      (mem_nthRootsFinset (b.prime i).pos _).mpr (one_pow _)
    rw [sum_eq_single_of_mem 1 h1,one_mul] at e
    · exact e
    intro c hc' hn
    rw [← mul_assoc]
    exact hkeep _ (he a ha hpa har c ((mem_nthRootsFinset (b.prime i).pos _).mp hc') hn) _ hy
  obtain ⟨a,ha,y,hy,rfl⟩ := hx.split hi
  rw [valMul]
  by_cases he : pos (a ^ b.p i)
  · exact hpos _ ha he _ hy
  have hd' := isPrimitiveRoot_of_mem_primitiveRoots ((b.down h _).mp ha)
  have hn : a ^ b.p i ≠ (a ^ b.p i)⁻¹ := by
    intro eq
    exact Nat.not_dvd_of_pos_of_lt (by decide) h (hd'.dvd_of_pow_eq_one 2
      (by rw [sq,show (a ^ b.p i) * _ = _ from congrArg (a ^ b.p i * ·) eq,
        mul_inv_cancel₀ (hd'.ne_zero (b.dp i).ne')]))
  rw [← uInv,mul_inv,show (val y)⁻¹ = val y⁻¹ by simp [val,prod_inv_distrib]]
  exact hpos _ (b.invR i ha) (by rw [inv_pow]; exact (posInv hn).mpr he) _ hy.inv

omit [Fintype ι] in
theorem totN (s : Finset ι) : (b.N s).totient = ∏ i ∈ s, (b.R i).card := by
  induction s using Finset.induction_on with
  | empty => simp [N]
  | @insert i s hi ih =>
    rw [show b.N (insert i s) = b.v i * b.N s from prod_insert hi,
      Nat.totient_mul (b.nc hi),ih,prod_insert hi,b.rc]

omit [Fintype ι] [LinearOrder ι] in
theorem sumSize (s : Finset ι) : ∑ t ∈ s.powerset, b.size t = ∏ i ∈ s, (b.R i).card := by
  unfold size
  rw [← prod_add_one]
  exact prod_congr rfl fun i _ => Nat.sub_add_cancel (card_pos.mpr ⟨_,b.tipR i⟩)

omit [Fintype ι] in
theorem total (i : ι) (s : Finset ι) (hi : i ∉ s) (hn : b.d i = 1 → s.Nonempty) :
    ∑ t ∈ s.powerset, b.budget i t =
      ((b.N (insert i s)).totient : ℤ) - (b.d i * b.N s).totient := by
  have h0 : ∑ t ∈ s.powerset, (if b.d i = 1 then (-1 : ℤ)^t.card else 0) = 0 := by
    by_cases h : b.d i = 1
    · simp only [if_pos h,← prod_const,← prod_add_one]
      simp [(hn h).ne_empty]
    simp [h]
  simp only [budget,sum_sub_distrib,h0,sub_zero,← mul_sum,← Nat.cast_sum,b.sumSize,← b.totN]
  have hd : (b.d i).Coprime (b.N s) := (b.nc hi).of_dvd_left (by rw [b.vd]; exact dvd_mul_right _ _)
  rw [show b.N (insert i s) = b.v i * b.N s from prod_insert hi,
    Nat.totient_mul (b.nc hi),Nat.totient_mul hd,Nat.cast_mul,Nat.cast_mul,sub_mul]
end Trig194181.Frame
end

noncomputable section
namespace Trig194181.Frame
open Finset FreeAbelianGroup
variable {ι : Type} [LinearOrder ι] [Fintype ι] (b : Frame ι)

omit [LinearOrder ι] [Fintype ι] in
theorem nDvd {s t : Finset ι} (h : s ⊆ t) : b.N s ∣ b.N t :=
  prod_dvd_prod_of_subset _ _ _ h
theorem gridSet {i : ι} {s : Finset ι} (hi : i ∉ s) (hd : b.d i = 1 ∨ 2 < b.d i)
    (hn : b.d i = 1 → s.Nonempty) :
    ∃ T : Finset (ι → A), (∀ x ∈ T, val x ^ b.N (insert i s) = 1) ∧
      2*T.card ≤ (b.N (insert i s)).totient - (b.d i * b.N s).totient ∧
      ∀ K : AddSubgroup V, (∀ a : A, a ^ (b.d i * b.N s) = 1 → u a ∈ K) →
        (∀ x ∈ T, u (val x) ∈ K) → ∀ z : A, z ^ b.N (insert i s) = 1 → u z ∈ K := by
  classical
  have ex (t : Finset ι) (ht : t ⊆ s) := b.select (show i ∉ t from fun h => hi (ht h)) hd
  choose! T hT hc hgen using ex
  let S := s.powerset.biUnion T
  refine ⟨S,?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hx
    have hts := mem_powerset.mp ht
    obtain ⟨k,hk⟩ := b.nDvd (insert_subset_insert i hts)
    rw [hk,pow_mul,(hT t hts x hm).power,one_pow]
  · have h : (2 : ℤ) * (∑ t ∈ s.powerset, (T t).card : ℕ) ≤
        ((b.N (insert i s)).totient : ℤ) - (b.d i * b.N s).totient := by
      rw [← b.total i s hi hn,Nat.cast_sum,mul_sum]
      exact sum_le_sum fun t ht => hc t (mem_powerset.mp ht)
    have hu : S.card ≤ ∑ t ∈ s.powerset, (T t).card := card_biUnion_le
    omega
  intro K hlo hkeep z hz
  let π := QuotientAddGroup.mk' K
  have hπ (a : A) : π (u a) = 0 ↔ u a ∈ K := QuotientAddGroup.eq_zero_iff _
  have hall (r : Finset ι) (hr : r ⊆ insert i s) (x) (hx : b.Grid r x) :
      π (u (val x)) = 0 := by
    induction r using Finset.strongInductionOn generalizing x with
    | _ r ih =>
      have ht : r.erase i ⊆ s := by
        intro j hj
        exact (mem_insert.mp (hr (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      by_cases hir : i ∈ r
      · have he := insert_erase hir
        have H := hgen _ ht π
        rw [he] at H
        apply H _ _ _ x hx
        · exact fun t hts => ih t hts (hts.1.trans hr)
        · intro a ha
          apply (hπ _).mpr
          apply hlo
          obtain ⟨k,hk⟩ := b.nDvd ht
          rw [hk,← mul_assoc,pow_mul,ha,one_pow]
        exact fun y hy => (hπ _).mpr (hkeep _ (mem_biUnion.mpr ⟨_,mem_powerset.mpr ht,hy⟩))
      rw [erase_eq_of_notMem hir] at ht
      apply (hπ _).mpr
      apply hlo
      obtain ⟨k,hk⟩ := b.nDvd ht
      rw [Nat.mul_comm,hk,pow_mul,pow_mul,hx.power,one_pow,one_pow]
  have h := b.fillGrid (insert i s) K ∅ (by simp) (fun r hr x hx =>
    (hπ _).mp (hall r hr x (by simpa using hx))) z hz 1 (by simp [Grid])
  simpa [val] using h

end Trig194181.Frame
namespace Trig194181
open Finset
def logGroup {r : ℕ} (g : Fin r → A) (n : ℕ) : AddSubgroup V where
  carrier := {v | ∃ (x : A) (e : Fin r → ℤ), Span n x ∧
    v = logVec x + linLogs (fun i => logVec (g i)) e}
  zero_mem' := ⟨1,0,by simpa using Span.rat (m := n) 1 one_pos,by ext; simp [logVec,linLogs]⟩
  add_mem' := by
    rintro _ _ ⟨x,e,hx,rfl⟩ ⟨y,d,hy,rfl⟩
    refine ⟨x*y,e+d,hx.mul hy,?_⟩
    ext σ
    simp only [Pi.add_apply,linLogs,Int.cast_add,add_mul,sum_add_distrib,logVec_mul hx.ne hy.ne]
    abel
  neg_mem' := by
    rintro _ ⟨x,e,hx,rfl⟩
    refine ⟨x ^ (-1 : ℤ),-e,hx.pow _,?_⟩
    ext σ
    simp only [Pi.neg_apply,Pi.add_apply,linLogs,Int.cast_neg,neg_mul,sum_neg_distrib,logVec_zpow]
    push_cast
    ring

theorem logsSpan {m n : ℕ} (hm : 0 < m) (hd : n ∣ m) {r} {g : Fin r → A}
    (hg : ∀ i, Span m (g i))
    (h : ∀ a : A, a ^ m = 1 → u a ∈ logGroup g n) : relativeGenerators m n g := by
  intro a ha hne
  obtain ⟨x,e,hx,he⟩ := h a ha
  rw [← logMonomial (fun i => (hg i).ne)] at he
  have hs := spanMonomial hg e
  have ht := (Span.atom ha hne).div hs
  have hl : logVec (squareChord a / monomial g e) = logVec x := by
    ext σ
    rw [logVec_div (squareChord_ne hne) hs.ne]
    change u a σ - _ = _
    rw [he,Pi.add_apply,add_sub_cancel_right]
  obtain ⟨q,hq,eq⟩ := ht.sameLogs hm (hx.mono hd) hl
  exact ⟨e,by rw [eq]; exact (Span.rat _ hq).mul hx⟩
end Trig194181
end

noncomputable section
namespace Trig194181
open Finset

theorem lowerLog {n r : ℕ} (g : Fin r → A) (z : A) (h : z ^ n = 1) :
    u z ∈ logGroup g n := by
  by_cases he : z = 1
  · rw [he,uOne]
    exact (logGroup g n).zero_mem
  refine ⟨squareChord z,0,Span.atom h he,?_⟩
  ext σ
  simp [linLogs,u]

open scoped Classical in
def safeChord (z : A) := if z = 1 then 1 else squareChord z
theorem safeSpan {m : ℕ} {z : A} (h : z ^ m = 1) : Span m (safeChord z) := by
  rw [safeChord]
  split
  · simpa using Span.rat (m := m) 1 one_pos
  exact Span.atom h (by assumption)

theorem safeLog (z : A) : logVec (safeChord z) = u z := by
  rw [safeChord]
  split
  · rename_i h
    rw [h,uOne]
    ext; simp [logVec]
  rfl

theorem keepLog {n r : ℕ} (g : Fin r → A) (j : Fin r) :
    logVec (g j) ∈ logGroup g n := by
  refine ⟨1,fun i => if i = j then 1 else 0,by simpa using Span.rat (m := n) 1 one_pos,?_⟩
  ext σ
  simp [linLogs,ite_mul,logVec]

namespace Frame
variable {ι : Type} [LinearOrder ι] [Fintype ι] (b : Frame ι)

theorem spanStep (i : ι) (s : Finset ι) (hi : i ∉ s)
    (hn : 4 ∣ b.d i * b.N s) :
    smallSpanning (b.N (insert i s)) (b.d i * b.N s) := by
  classical
  have hd : b.d i = 1 ∨ 2 < b.d i := by
    have h : (b.d i).Coprime (b.N s) :=
      (b.nc hi).of_dvd_left (by rw [b.vd]; exact dvd_mul_right _ _)
    have hne : b.d i ≠ 2 := by
      intro he
      rw [he] at h hn
      exact Nat.prime_two.coprime_iff_not_dvd.mp h (by omega)
    have := b.dp i
    omega
  have hne : b.d i = 1 → s.Nonempty := by
    intro he
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,he,N,prod_empty] at hn
    norm_num at hn
  obtain ⟨T,hT,hc,hg⟩ := b.gridSet hi hd hne
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let g := fun j => safeChord (val (e j).val)
  have hs (j) : Span (b.N (insert i s)) (g j) := safeSpan (hT _ (e j).property)
  refine ⟨T.card,g,by omega,hs,logsSpan (b.np _) ?_ hs ?_⟩
  · rw [show b.N (insert i s) = b.v i * b.N s from prod_insert hi,b.vd]
    exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
  apply hg _ (lowerLog g)
  intro x hx
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  have h := keepLog (n := b.d i * b.N s) g j
  unfold g at h
  rwa [hj,safeLog] at h

end Frame

theorem makeFrame {m : ℕ} (hm : 0 < m) (hd : 4 ∣ m) :
    ∃ b : Frame (↥m.primeFactors), (∀ i, b.p i = i.val) ∧ b.N univ = m := by
  have hp (i : m.primeFactors) : i.val.Prime := Nat.prime_of_mem_primeFactors i.property
  have he (i : m.primeFactors) : m.factorization i.val - 1 + 1 = m.factorization i.val :=
    Nat.sub_add_cancel ((hp i).factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors i.property))
  have hlarge (i : m.primeFactors) : 2 < i.val ^ (m.factorization i.val - 1 + 1) := by
    rw [he]
    by_cases h : i.val = 2
    · rw [h]
      have h2 : 2 ≤ m.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hd
      exact lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) h2)
    have h1 := (hp i).two_le
    have h2 := (hp i).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors i.property)
    exact lt_of_lt_of_le (show 2 < i.val by omega) (Nat.le_self_pow h2.ne' _)
  let b : Frame (↥m.primeFactors) :=
    ⟨Subtype.val,fun i => m.factorization i.val - 1,hp,hlarge,Subtype.val_injective⟩
  refine ⟨b,fun _ => rfl,?_⟩
  calc
    b.N univ = ∏ i : m.primeFactors, i.val ^ m.factorization i.val :=
      prod_congr rfl fun i _ => by change i.val ^ (_ - 1 + 1) = _; rw [he]
    _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      prod_coe_sort _ (fun p => p ^ m.factorization p)
    _ = m := Nat.prod_factorization_pow_eq_self hm.ne'

theorem proveSpanning : primeSpanning := by
  intro p n hp hn hd
  have hm := Nat.mul_pos hp.pos hn
  obtain ⟨b,hb,hN⟩ := makeFrame hm (hd.trans (dvd_mul_left _ _))
  let i : (p*n).primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,hm.ne'⟩⟩
  let s := univ.erase i
  have hi : i ∉ s := notMem_erase _ _
  have he : b.N (insert i s) = p*n := by rw [show insert i s = univ from insert_erase (mem_univ i),hN]
  have hn' : b.d i * b.N s = n := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    refine Eq.trans ?_ he
    rw [show b.N (insert i s) = b.v i * b.N s from prod_insert hi,b.vd,hb]
    change p * _ = b.d i * p * _
    ac_rfl
  have ht := b.spanStep i s hi (by rwa [hn'])
  exact (congrArg₂ smallSpanning he hn').mp ht

end Trig194181
end

theorem OMA.solution : type_of% @OMA.S_mo_194181.main :=
  Trig194181.onlySpanning Trig194181.proveSpanning
