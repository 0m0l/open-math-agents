import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R2

-- Credit: @para1lel

namespace WieferichCyc
/-- Absolute value of the index-`n` cyclotomic polynomial at two. -/
noncomputable def C (n : ℕ) : ℕ := ((Polynomial.cyclotomic n ℤ).eval 2).natAbs
end WieferichCyc

open Polynomial
open scoped BigOperators ArithmeticFunction.Moebius

namespace WieferichCyc

/-- Evaluating the divisor product at two and applying multiplicative Möbius inversion. -/
private theorem eval_two_eq_divisor_product (n : ℕ) (hn : 0 < n) :
    (cyclotomic n ℚ).eval 2 =
      (n.divisorsAntidiagonalList.map (fun d => ((2 : ℚ) ^ d.2 - 1) ^ μ d.1)).prod := by
  rw [← List.prod_toFinset _ Nat.nodup_divisorsAntidiagonalList,
    Nat.toFinset_divisorsAntidiagonalList]
  symm
  refine (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun k => (cyclotomic k ℚ).eval 2) (g := fun k => (2 : ℚ) ^ k - 1)
    (fun k _ => (cyclotomic_pos' k (by norm_num : (1 : ℚ) < 2)).ne')
    (fun k hk => sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hk.ne').ne')).1 ?_ n hn
  intro k hk
  simpa only [map_prod, map_sub, map_pow, map_one, coe_evalRingHom, eval_X] using
    congrArg (evalRingHom (2 : ℚ)) (prod_cyclotomic_eq_X_pow_sub_one hk ℚ)

private theorem value_of_eval_two_eq {n m : ℕ} (h : (cyclotomic n ℚ).eval 2 = (m : ℚ)) :
    C n = m := by
  have hcast : (cyclotomic n ℚ).eval 2 = (((cyclotomic n ℤ).eval 2 : ℤ) : ℚ) := by
    simpa only [map_ofNat, Int.coe_castRingHom] using
      cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℚ)
  rw [hcast] at h
  have hinteger : (cyclotomic n ℤ).eval 2 = (m : ℤ) := by exact_mod_cast h
  exact congrArg Int.natAbs hinteger

/-- The exact value of the 364th cyclotomic polynomial at two. -/
theorem value_364 : C 364 = 27874229774809882510340478978177992948105221 := by
  apply value_of_eval_two_eq
  rw [eval_two_eq_divisor_product 364 (by norm_num)]
  decide +kernel

/-- The exact value of the 1755th cyclotomic polynomial at two. -/
theorem value_1755 : C 1755 =
    123243865481456256467637104079067795238839881713845325788456199216499968869156238900465798565794360694192184971234369059508379308969695609992784418918811941271254748002707308061156242974988357438163841907520705420542301852403823481356411222253515515029612659201 := by
  apply value_of_eval_two_eq
  rw [eval_two_eq_divisor_product 1755 (by norm_num)]
  decide +kernel

end WieferichCyc

namespace WieferichCyc

private theorem single_repeated_of_list {p a v : ℕ} {L : List ℕ}
    (hp : p.Prime) (ha : a.Prime) (hL : L.Forall Nat.Prime) (hv : v = a * L.prod)
    (ht : (L.all fun q => decide (q^2 ∣ v → q = a)) = true) (hs : p^2 ∣ v) : p = a := by
  have hd : p ∣ v := (dvd_pow_self p (by decide)).trans hs
  rw [hv] at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq hp ha).mp hd
  · have hm := mem_list_primes_of_dvd_prod hp.prime
      (fun q hq => (List.forall_iff_forall_mem.mp hL q hq).prime) hd
    exact of_decide_eq_true (List.all_eq_true.mp ht p hm) hs

theorem only_364 (hL : List.Forall Nat.Prime [1093, 4733, 8861085190774909, 556338525912325157]) {p : ℕ} (hp : p.Prime)
    (hs : p^2 ∣ C 364) : p = 1093 := by
  rw [value_364] at hs
  exact single_repeated_of_list hp (by norm_num) hL (by decide +kernel) (by decide +kernel) hs

theorem only_1755 (hL : List.Forall Nat.Prime [3511, 1969111, 4242734772486358591, 85488365519409100951, 559791068131697034376217936561708451475280017605178661418575551, 25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881]) {p : ℕ} (hp : p.Prime)
    (hs : p^2 ∣ C 1755) : p = 3511 := by
  rw [value_1755] at hs
  exact single_repeated_of_list hp (by norm_num) hL (by decide +kernel) (by decide +kernel) hs

end WieferichCyc

namespace WieferichLucasCert

-- Modular squaring, with the kernel-checkable Lucas certificate pattern from FordFinite.
private def modPow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
    if e = 0 then 1 % n else
      let x := modPow n a fuel (e / 2)
      (x * x * (if e % 2 = 0 then 1 else a)) % n

private theorem cast_modPow (n a : ℕ) {fuel e : ℕ} (h : e < 2^fuel) :
    (modPow n a fuel e : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp [modPow, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [hz, modPow, ZMod.natCast_mod]
    have hhalf : e / 2 < 2^fuel := by
      rw [pow_succ] at h
      omega
    have he : e / 2 + e / 2 + e % 2 = e := by omega
    have hparity : ((if e % 2 = 0 then 1 else a : ℕ) : ZMod n) =
        (a : ZMod n)^(e % 2) := by
      have hcases : e % 2 = 0 ∨ e % 2 = 1 := by omega
      rcases hcases with hp | hp <;> simp [hp]
    simp only [modPow, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih hhalf, hparity,
      ← pow_add, he]

private def powerIsOne (n a e : ℕ) : Bool := modPow n a 512 e % n == 1 % n

private theorem powerIsOne_iff {n a e : ℕ} (he : e < 2^512) :
    powerIsOne n a e = true ↔ (a : ZMod n)^e = 1 := by
  rw [powerIsOne, beq_iff_eq, ← cast_modPow n a he]
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (modPow n a 512 e) 1 n).symm

private def check (n a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  ((qs.map (fun t => t.1 ^ t.2)).prod == n - 1) && (n - 1 < 2^512) &&
    powerIsOne n a (n - 1) && qs.all (fun t => !powerIsOne n a ((n - 1) / t.1))

/-- A kernel-checkable Lucas certificate given the complete prime factorization of `n - 1`. -/
theorem prime_of_certificate (n a : ℕ) (qs : List (ℕ × ℕ))
    (hprime : qs.Forall fun t => t.1.Prime) (h : check n a qs = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprod, hbound⟩, hfull⟩, hdivs⟩ := h
  apply lucas_primality n (a : ZMod n) ((powerIsOne_iff hbound).mp hfull)
  intro q hq hdiv hpow
  rw [← hprod] at hdiv
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have htprime := List.forall_iff_forall_mem.mp hprime t ht
  have heq := (Nat.prime_dvd_prime_iff_eq hq htprime).mp (hq.dvd_of_dvd_pow hqv)
  have hlt := (Nat.div_le_self (n - 1) q).trans_lt hbound
  have hfalse := List.all_eq_true.mp hdivs t ht
  rw [← heq, (powerIsOne_iff hlt).mpr hpow] at hfalse
  cases hfalse

end WieferichLucasCert

namespace WieferichEllipticCert

open WeierstrassCurve WeierstrassCurve.Affine

private abbrev XY := ℤ × ℤ

private def curve {F : Type*} [Field F] (a b : ℤ) : Affine F :=
  ⟨0, 0, 0, a, b⟩

private def addCoords (n : ℕ) (pt other : XY) (slope : ℤ) : XY :=
  let x := (slope ^ 2 - pt.1 - other.1) % n
  let y := (-(slope * (x - pt.1) + pt.2)) % n
  (x, y)

private def step (n : ℕ) (a : ℤ) (base pt : XY) (double : Bool) (i : ℤ) : Option XY :=
  let other := if double then pt else base
  let den := if double then 2 * pt.2 else pt.1 - other.1
  let num := if double then 3 * pt.1 ^ 2 + a else pt.2 - other.2
  if (den * i) % n = (1 : ℤ) % n then
    some (addCoords n pt other (num * i))
  else none

-- Each pair supplies an inverse for doubling and, optionally, another for adding the base.
private def run (n : ℕ) (a : ℤ) (base : XY) : List (ℤ × Option ℤ) → ℕ → XY → Option (ℕ × XY)
  | [], k, pt => some (k, pt)
  | (i, addInverse) :: steps, k, pt => do
    let d ← step n a base pt true i
    match addInverse with
    | none => run n a base steps (k + k) d
    | some j =>
      let s ← step n a base d false j
      run n a base steps (k + k + 1) s

private def check (n q : ℕ) (a b : ℤ) (base : XY) (baseInverse : ℤ)
    (steps : List (ℤ × Option ℤ)) : Bool :=
  (1 < n) && (4 * n < (q - 1) ^ 2) &&
  (base.2 ^ 2 % n == (base.1 ^ 3 + a * base.1 + b) % n) &&
  (2 * base.2 * baseInverse % n == (1 : ℤ) % n) &&
  match run n a base steps 1 base with
  | none => false
  | some (k, pt) => (k + 1 == q) && (pt.1 % n == base.1 % n) && (pt.2 % n == (-base.2) % n)

private theorem cast_congr {p n : ℕ} (hpn : p ∣ n) {x y : ℤ} (h : x % n = y % n) :
    (x : ZMod p) = (y : ZMod p) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact (Int.natCast_dvd_natCast.mpr hpn).trans (Int.modEq_iff_dvd.mp h)

private theorem cast_inverse {p n : ℕ} [Fact p.Prime] (hpn : p ∣ n) {d i : ℤ}
    (h : (d * i) % n = (1 : ℤ) % n) :
    (d : ZMod p) ≠ 0 ∧ (i : ZMod p) = (d : ZMod p)⁻¹ := by
  have hmul := cast_congr hpn h
  push_cast at hmul
  have hd : (d : ZMod p) ≠ 0 := by
    intro hzero
    simp [hzero] at hmul
  exact ⟨hd, mul_left_cancel₀ hd (hmul.trans (mul_inv_cancel₀ hd).symm)⟩

private theorem cast_mod_of_dvd {p n : ℕ} (hpn : p ∣ n) (x : ℤ) :
    (↑(x % n) : ZMod p) = (x : ZMod p) :=
  cast_congr hpn (Int.emod_emod x n)

private theorem cast_addCoords {p n : ℕ} [Fact p.Prime] (hpn : p ∣ n) (a b : ℤ)
    (pt other : XY) (m : ℤ)
    (hpt : (curve a b : Affine (ZMod p)).Nonsingular pt.1 pt.2)
    (hother : (curve a b : Affine (ZMod p)).Nonsingular other.1 other.2)
    (hxy : ¬((pt.1 : ZMod p) = other.1 ∧
      (pt.2 : ZMod p) = (curve a b : Affine (ZMod p)).negY other.1 other.2))
    (hm : (m : ZMod p) = (curve a b : Affine (ZMod p)).slope pt.1 other.1 pt.2 other.2) :
    ∃ hout : (curve a b : Affine (ZMod p)).Nonsingular
        (addCoords n pt other m).1 (addCoords n pt other m).2,
      Point.some _ _ hpt + Point.some _ _ hother = Point.some _ _ hout := by
  let W : Affine (ZMod p) := curve a b
  let s := W.slope (pt.1 : ZMod p) other.1 pt.2 other.2
  have hx : ((addCoords n pt other m).1 : ZMod p) = W.addX pt.1 other.1 s := by
    change (↑((m ^ 2 - pt.1 - other.1) % n) : ZMod p) = _
    simp only [cast_mod_of_dvd hpn, Int.cast_sub, Int.cast_pow, hm, s, W, addX, curve, zero_mul,
      add_zero, sub_zero]
  have hy : ((addCoords n pt other m).2 : ZMod p) = W.addY pt.1 other.1 pt.2 s := by
    change (↑((-(m * ((addCoords n pt other m).1 - pt.1) + pt.2)) % n) : ZMod p) = _
    simp only [cast_mod_of_dvd hpn, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_sub, hm, hx,
      s, W, addY, negAddY, negY, curve, zero_mul, sub_zero]
  have hout : W.Nonsingular (addCoords n pt other m).1 (addCoords n pt other m).2 := by
    rw [hx, hy]
    exact nonsingular_add hpt hother hxy
  refine ⟨hout, ?_⟩
  rw [Point.add_some hxy]
  simp only [hx, hy, W, s]

private theorem cast_step {p n : ℕ} [Fact p.Prime] (hpn : p ∣ n) (a b : ℤ)
    (base pt result : XY) (double : Bool) (i : ℤ)
    (hbase : (curve a b : Affine (ZMod p)).Nonsingular base.1 base.2)
    (hpt : (curve a b : Affine (ZMod p)).Nonsingular pt.1 pt.2)
    (hr : step n a base pt double i = some result) :
    ∃ hout : (curve a b : Affine (ZMod p)).Nonsingular result.1 result.2,
      Point.some _ _ hpt + (if double then Point.some _ _ hpt else Point.some _ _ hbase) =
        Point.some _ _ hout := by
  let W : Affine (ZMod p) := curve a b
  rcases base with ⟨bx, by'⟩
  rcases pt with ⟨x, y⟩
  cases double
  · simp only [step, Bool.false_eq_true, if_false] at hr ⊢
    split at hr
    next hg =>
      cases hr
      obtain ⟨hd, hi⟩ := cast_inverse hpn hg
      push_cast at hd hi
      have hne : (x : ZMod p) ≠ bx := sub_ne_zero.mp hd
      apply cast_addCoords hpn a b _ _ _ hpt hbase (fun h => hne h.1)
      change (↑((y - by') * i) : ZMod p) = W.slope x bx y by'
      rw [W.slope_of_X_ne hne, div_eq_mul_inv]
      push_cast [hi]
      rfl
    next => contradiction
  · simp only [step, if_true] at hr ⊢
    split at hr
    next hg =>
      cases hr
      obtain ⟨hd, hi⟩ := cast_inverse hpn hg
      push_cast at hd hi
      have hne : (y : ZMod p) ≠ W.negY x y := by
        intro h
        apply hd
        change (y : ZMod p) = -y - 0 * x - 0 at h
        simp only [zero_mul, sub_zero] at h
        linear_combination h
      apply cast_addCoords hpn a b _ _ _ hpt hpt (fun h => hne h.2)
      change (↑((3 * x ^ 2 + a) * i : ℤ) : ZMod p) = W.slope x x y y
      rw [W.slope_of_Y_ne rfl hne, div_eq_mul_inv]
      push_cast [hi]
      change (3 * (x : ZMod p) ^ 2 + a) * (2 * (y : ZMod p))⁻¹ =
        (3 * (x : ZMod p) ^ 2 + 2 * 0 * x + a - 0 * y) *
          ((y : ZMod p) - (-y - 0 * x - 0))⁻¹
      simp only [mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add, ← two_mul]
    next => contradiction

private theorem cast_run {p n : ℕ} [Fact p.Prime] (hpn : p ∣ n) (a b : ℤ)
    (base : XY) (steps : List (ℤ × Option ℤ)) (k : ℕ) (pt : XY) (j : ℕ) (result : XY)
    (hbase : (curve a b : Affine (ZMod p)).Nonsingular base.1 base.2)
    (hpt : (curve a b : Affine (ZMod p)).Nonsingular pt.1 pt.2)
    (he : Point.some _ _ hpt = k • Point.some _ _ hbase)
    (hr : run n a base steps k pt = some (j, result)) :
    ∃ hout : (curve a b : Affine (ZMod p)).Nonsingular result.1 result.2,
      Point.some _ _ hout = j • Point.some _ _ hbase := by
  induction steps generalizing k pt with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hpt, he⟩
  | cons pair steps ih =>
    obtain ⟨i, addInverse⟩ := pair
    cases hd : step n a base pt true i with
    | none => simp [run, hd] at hr
    | some d =>
      obtain ⟨hdp, hdadd⟩ := cast_step hpn a b base pt d true i hbase hpt hd
      simp only [if_true, he, ← add_nsmul] at hdadd
      cases addInverse with
      | none => exact ih (k + k) d hdp hdadd.symm (by simpa [run, hd] using hr)
      | some m =>
        cases hs : step n a base d false m with
        | none => simp [run, hd, hs] at hr
        | some s =>
          obtain ⟨hsp, hsadd⟩ := cast_step hpn a b base d s false m hbase hdp hs
          simp only [Bool.false_eq_true, if_false, ← hdadd] at hsadd
          exact ih (k + k + 1) s hsp (by simpa only [add_nsmul, one_nsmul] using hsadd.symm)
            (by simpa [run, hd, hs] using hr)

private theorem point_bound (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    ∃ _ : Finite (curve a b : Affine (ZMod p)).Point,
      Nat.card (curve a b : Affine (ZMod p)).Point ≤ 2 * p + 1 := by
  let W : Affine (ZMod p) := curve a b
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let encode : W.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have hi : Function.Injective encode := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h <;> simp only [encode] at h
    · rfl
    · contradiction
    · contradiction
    · rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hd⟩ := h
      have h₁' := (W.equation_iff ..).mp h₁.1
      have h₂' := (W.equation_iff ..).mp h₂.1
      simp only [W, curve, zero_mul, add_zero] at h₁' h₂'
      have hy : y₁ = y₂ ∨ y₁ = -y₂ := by
        have hp : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁' - h₂'
        simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using hp
      have hyeq : y₁ = y₂ := by
        rcases hy with h | h
        · exact h
        · subst y₁
          simp only [neg_neg, decide_eq_decide] at hd
          exact ZMod.val_injective p (le_antisymm (hd.mpr (by omega)) (hd.mp (by omega)))
      simp only [Point.some.injEq]
      exact ⟨trivial, hyeq⟩
  refine ⟨Finite.of_injective encode hi, (Nat.card_le_card_of_injective encode hi).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ZMod.card,
    mul_comm p 2]

/-- A point of prime order `q`, modulo every prime divisor of `n`, certifies primality
when `q` exceeds the elementary curve point bound at every possible small divisor. -/
theorem prime_of_certificate (n q : ℕ) (a b x y baseInverse : ℤ)
    (steps : List (ℤ × Option ℤ)) (hq : q.Prime)
    (h : check n q a b (x, y) baseInverse steps = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn, hbound⟩, heq⟩, hg⟩, hr⟩ := h
  by_contra hnp
  let p := n.minFac
  have hp₀ : n ≠ 1 := by omega
  have : Fact p.Prime := ⟨Nat.minFac_prime hp₀⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  let W : Affine (ZMod p) := curve a b
  have hbase : W.Nonsingular x y := by
    rw [nonsingular_iff', equation_iff]
    have hc := cast_congr hpn heq
    push_cast at hc
    have hd := (cast_inverse hpn hg).1
    push_cast at hd
    simpa only [W, curve, zero_mul, add_zero] using And.intro hc (Or.inr hd : _ ∨ _)
  let P : W.Point := Point.some _ _ hbase
  have hann : q • P = 0 := by
    split at hr
    next => contradiction
    next j result hrun =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨hk, hx⟩, hy⟩ := hr
      obtain ⟨hresult, hsmul⟩ := cast_run hpn a b (x, y) steps 1 (x, y) j result
        hbase hbase (by simp) hrun
      have hx' := cast_congr hpn hx
      have hy' := cast_congr hpn hy
      push_cast at hy'
      rw [← hk, add_nsmul, one_nsmul, ← hsmul]
      apply Point.add_of_Y_eq hx'
      simpa only [W, curve, negY, zero_mul, sub_zero] using hy'
  obtain ⟨hfin, hcard⟩ := point_bound p a b
  have horder : addOrderOf P = q :=
    ((Nat.dvd_prime hq).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hann)).resolve_left
      (fun h => by
        have hz := addOrderOf_nsmul_eq_zero P
        rw [h, one_nsmul] at hz
        exact Point.some_ne_zero hbase hz)
  have hdiv : q ∣ Nat.card W.Point := horder ▸ addOrderOf_dvd_natCard P
  have hqle := (Nat.le_of_dvd Nat.card_pos hdiv).trans hcard
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hsmall : q - 1 ≤ 2 * p := by omega
  apply (not_le_of_gt hbound)
  calc
    (q - 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left hsmall _
    _ = 4 * p ^ 2 := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left _ hsq

private def euclid : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, u, _ => u
  | fuel + 1, r, s, u, v =>
    if s = 0 then u else euclid fuel s (r % s) v (u - (r / s : ℕ) * v)

private def inverse (n : ℕ) (d : ℤ) : ℤ :=
  euclid 1024 n (d % n).toNat 0 1

private def scalarTail : ℕ → ℕ → List Bool → List Bool
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k ≤ 1 then acc else scalarTail fuel (k / 2) ((k % 2 == 1) :: acc)

private def witnesses (n : ℕ) (a : ℤ) (base : XY) :
    List Bool → XY → Option (List (ℤ × Option ℤ))
  | [], _ => some []
  | bit :: bits, pt => do
    let i := inverse n (2 * pt.2)
    let d ← step n a base pt true i
    if bit then
      let j := inverse n (d.1 - base.1)
      let s ← step n a base d false j
      let tail ← witnesses n a base bits s
      some ((i, some j) :: tail)
    else
      let tail ← witnesses n a base bits d
      some ((i, none) :: tail)

private def checkGenerated (n q : ℕ) (a b : ℤ) (base : XY) : Bool :=
  match witnesses n a base (scalarTail 512 (q - 1) []) base with
  | none => false
  | some steps => check n q a b base (inverse n (2 * base.2)) steps

/-- A compact elliptic certificate whose modular inverse witnesses are computed in Lean. -/
theorem prime_of_compact_certificate (n q : ℕ) (a b x y : ℤ) (hq : q.Prime)
    (h : checkGenerated n q a b (x, y) = true) : n.Prime := by
  unfold checkGenerated at h
  split at h
  · contradiction
  · exact prime_of_certificate n q a b x y _ _ hq h

end WieferichEllipticCert

namespace WieferichCompactFactors

-- Lucas certificates use recursive factorizations of n - 1.
-- The elliptic point data are derived from PARI ECPP certificates.

private theorem prime_3 : Nat.Prime 3 :=
  WieferichLucasCert.prime_of_certificate 3 2
    [(2, 1)]
    Nat.prime_two (by decide +kernel)

private theorem prime_5 : Nat.Prime 5 :=
  WieferichLucasCert.prime_of_certificate 5 2
    [(2, 2)]
    Nat.prime_two (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 :=
  WieferichLucasCert.prime_of_certificate 7 3
    [(2, 1), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 :=
  WieferichLucasCert.prime_of_certificate 11 2
    [(2, 1), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_13 : Nat.Prime 13 :=
  WieferichLucasCert.prime_of_certificate 13 2
    [(2, 2), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_17 : Nat.Prime 17 :=
  WieferichLucasCert.prime_of_certificate 17 3
    [(2, 4)]
    Nat.prime_two (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  WieferichLucasCert.prime_of_certificate 19 2
    [(2, 1), (3, 2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  WieferichLucasCert.prime_of_certificate 23 5
    [(2, 1), (11, 1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  WieferichLucasCert.prime_of_certificate 29 2
    [(2, 2), (7, 1)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  WieferichLucasCert.prime_of_certificate 31 3
    [(2, 1), (3, 1), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 :=
  WieferichLucasCert.prime_of_certificate 37 2
    [(2, 2), (3, 2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  WieferichLucasCert.prime_of_certificate 41 6
    [(2, 3), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  WieferichLucasCert.prime_of_certificate 43 3
    [(2, 1), (3, 1), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_47 : Nat.Prime 47 :=
  WieferichLucasCert.prime_of_certificate 47 5
    [(2, 1), (23, 1)]
    ⟨Nat.prime_two, prime_23⟩ (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 :=
  WieferichLucasCert.prime_of_certificate 53 2
    [(2, 2), (13, 1)]
    ⟨Nat.prime_two, prime_13⟩ (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  WieferichLucasCert.prime_of_certificate 59 2
    [(2, 1), (29, 1)]
    ⟨Nat.prime_two, prime_29⟩ (by decide +kernel)

private theorem prime_67 : Nat.Prime 67 :=
  WieferichLucasCert.prime_of_certificate 67 2
    [(2, 1), (3, 1), (11, 1)]
    ⟨Nat.prime_two, prime_3, prime_11⟩ (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  WieferichLucasCert.prime_of_certificate 71 7
    [(2, 1), (5, 1), (7, 1)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  WieferichLucasCert.prime_of_certificate 83 2
    [(2, 1), (41, 1)]
    ⟨Nat.prime_two, prime_41⟩ (by decide +kernel)

private theorem prime_89 : Nat.Prime 89 :=
  WieferichLucasCert.prime_of_certificate 89 3
    [(2, 3), (11, 1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_97 : Nat.Prime 97 :=
  WieferichLucasCert.prime_of_certificate 97 5
    [(2, 5), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_103 : Nat.Prime 103 :=
  WieferichLucasCert.prime_of_certificate 103 5
    [(2, 1), (3, 1), (17, 1)]
    ⟨Nat.prime_two, prime_3, prime_17⟩ (by decide +kernel)

private theorem prime_127 : Nat.Prime 127 :=
  WieferichLucasCert.prime_of_certificate 127 3
    [(2, 1), (3, 2), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_151 : Nat.Prime 151 :=
  WieferichLucasCert.prime_of_certificate 151 6
    [(2, 1), (3, 1), (5, 2)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  WieferichLucasCert.prime_of_certificate 163 2
    [(2, 1), (3, 4)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_167 : Nat.Prime 167 :=
  WieferichLucasCert.prime_of_certificate 167 5
    [(2, 1), (83, 1)]
    ⟨Nat.prime_two, prime_83⟩ (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  WieferichLucasCert.prime_of_certificate 197 2
    [(2, 2), (7, 2)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_199 : Nat.Prime 199 :=
  WieferichLucasCert.prime_of_certificate 199 3
    [(2, 1), (3, 2), (11, 1)]
    ⟨Nat.prime_two, prime_3, prime_11⟩ (by decide +kernel)

private theorem prime_223 : Nat.Prime 223 :=
  WieferichLucasCert.prime_of_certificate 223 3
    [(2, 1), (3, 1), (37, 1)]
    ⟨Nat.prime_two, prime_3, prime_37⟩ (by decide +kernel)

private theorem prime_241 : Nat.Prime 241 :=
  WieferichLucasCert.prime_of_certificate 241 7
    [(2, 4), (3, 1), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_257 : Nat.Prime 257 :=
  WieferichLucasCert.prime_of_certificate 257 3
    [(2, 8)]
    Nat.prime_two (by decide +kernel)

private theorem prime_487 : Nat.Prime 487 :=
  WieferichLucasCert.prime_of_certificate 487 3
    [(2, 1), (3, 5)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_509 : Nat.Prime 509 :=
  WieferichLucasCert.prime_of_certificate 509 2
    [(2, 2), (127, 1)]
    ⟨Nat.prime_two, prime_127⟩ (by decide +kernel)

private theorem prime_523 : Nat.Prime 523 :=
  WieferichLucasCert.prime_of_certificate 523 2
    [(2, 1), (3, 2), (29, 1)]
    ⟨Nat.prime_two, prime_3, prime_29⟩ (by decide +kernel)

private theorem prime_577 : Nat.Prime 577 :=
  WieferichLucasCert.prime_of_certificate 577 5
    [(2, 6), (3, 2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_631 : Nat.Prime 631 :=
  WieferichLucasCert.prime_of_certificate 631 3
    [(2, 1), (3, 2), (5, 1), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_641 : Nat.Prime 641 :=
  WieferichLucasCert.prime_of_certificate 641 3
    [(2, 7), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_659 : Nat.Prime 659 :=
  WieferichLucasCert.prime_of_certificate 659 2
    [(2, 1), (7, 1), (47, 1)]
    ⟨Nat.prime_two, prime_7, prime_47⟩ (by decide +kernel)

private theorem prime_673 : Nat.Prime 673 :=
  WieferichLucasCert.prime_of_certificate 673 5
    [(2, 5), (3, 1), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_683 : Nat.Prime 683 :=
  WieferichLucasCert.prime_of_certificate 683 5
    [(2, 1), (11, 1), (31, 1)]
    ⟨Nat.prime_two, prime_11, prime_31⟩ (by decide +kernel)

private theorem prime_739 : Nat.Prime 739 :=
  WieferichLucasCert.prime_of_certificate 739 3
    [(2, 1), (3, 2), (41, 1)]
    ⟨Nat.prime_two, prime_3, prime_41⟩ (by decide +kernel)

private theorem prime_757 : Nat.Prime 757 :=
  WieferichLucasCert.prime_of_certificate 757 2
    [(2, 2), (3, 3), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_911 : Nat.Prime 911 :=
  WieferichLucasCert.prime_of_certificate 911 17
    [(2, 1), (5, 1), (7, 1), (13, 1)]
    ⟨Nat.prime_two, prime_5, prime_7, prime_13⟩ (by decide +kernel)

private theorem prime_1019 : Nat.Prime 1019 :=
  WieferichLucasCert.prime_of_certificate 1019 2
    [(2, 1), (509, 1)]
    ⟨Nat.prime_two, prime_509⟩ (by decide +kernel)

private theorem prime_1093 : Nat.Prime 1093 :=
  WieferichLucasCert.prime_of_certificate 1093 5
    [(2, 2), (3, 1), (7, 1), (13, 1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_13⟩ (by decide +kernel)

private theorem prime_1129 : Nat.Prime 1129 :=
  WieferichLucasCert.prime_of_certificate 1129 11
    [(2, 3), (3, 1), (47, 1)]
    ⟨Nat.prime_two, prime_3, prime_47⟩ (by decide +kernel)

private theorem prime_1217 : Nat.Prime 1217 :=
  WieferichLucasCert.prime_of_certificate 1217 3
    [(2, 6), (19, 1)]
    ⟨Nat.prime_two, prime_19⟩ (by decide +kernel)

private theorem prime_1511 : Nat.Prime 1511 :=
  WieferichLucasCert.prime_of_certificate 1511 11
    [(2, 1), (5, 1), (151, 1)]
    ⟨Nat.prime_two, prime_5, prime_151⟩ (by decide +kernel)

private theorem prime_1543 : Nat.Prime 1543 :=
  WieferichLucasCert.prime_of_certificate 1543 5
    [(2, 1), (3, 1), (257, 1)]
    ⟨Nat.prime_two, prime_3, prime_257⟩ (by decide +kernel)

private theorem prime_1553 : Nat.Prime 1553 :=
  WieferichLucasCert.prime_of_certificate 1553 3
    [(2, 4), (97, 1)]
    ⟨Nat.prime_two, prime_97⟩ (by decide +kernel)

private theorem prime_2953 : Nat.Prime 2953 :=
  WieferichLucasCert.prime_of_certificate 2953 13
    [(2, 3), (3, 2), (41, 1)]
    ⟨Nat.prime_two, prime_3, prime_41⟩ (by decide +kernel)

private theorem prime_3023 : Nat.Prime 3023 :=
  WieferichLucasCert.prime_of_certificate 3023 5
    [(2, 1), (1511, 1)]
    ⟨Nat.prime_two, prime_1511⟩ (by decide +kernel)

private theorem prime_3511 : Nat.Prime 3511 :=
  WieferichLucasCert.prime_of_certificate 3511 7
    [(2, 1), (3, 3), (5, 1), (13, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_13⟩ (by decide +kernel)

private theorem prime_4733 : Nat.Prime 4733 :=
  WieferichLucasCert.prime_of_certificate 4733 5
    [(2, 2), (7, 1), (13, 2)]
    ⟨Nat.prime_two, prime_7, prime_13⟩ (by decide +kernel)

private theorem prime_6047 : Nat.Prime 6047 :=
  WieferichLucasCert.prime_of_certificate 6047 5
    [(2, 1), (3023, 1)]
    ⟨Nat.prime_two, prime_3023⟩ (by decide +kernel)

private theorem prime_7573 : Nat.Prime 7573 :=
  WieferichLucasCert.prime_of_certificate 7573 2
    [(2, 2), (3, 1), (631, 1)]
    ⟨Nat.prime_two, prime_3, prime_631⟩ (by decide +kernel)

private theorem prime_11801 : Nat.Prime 11801 :=
  WieferichLucasCert.prime_of_certificate 11801 3
    [(2, 3), (5, 2), (59, 1)]
    ⟨Nat.prime_two, prime_5, prime_59⟩ (by decide +kernel)

private theorem prime_15907 : Nat.Prime 15907 :=
  WieferichLucasCert.prime_of_certificate 15907 2
    [(2, 1), (3, 1), (11, 1), (241, 1)]
    ⟨Nat.prime_two, prime_3, prime_11, prime_241⟩ (by decide +kernel)

private theorem prime_23603 : Nat.Prime 23603 :=
  WieferichLucasCert.prime_of_certificate 23603 2
    [(2, 1), (11801, 1)]
    ⟨Nat.prime_two, prime_11801⟩ (by decide +kernel)

private theorem prime_30293 : Nat.Prime 30293 :=
  WieferichLucasCert.prime_of_certificate 30293 2
    [(2, 2), (7573, 1)]
    ⟨Nat.prime_two, prime_7573⟩ (by decide +kernel)

private theorem prime_36643 : Nat.Prime 36643 :=
  WieferichLucasCert.prime_of_certificate 36643 3
    [(2, 1), (3, 1), (31, 1), (197, 1)]
    ⟨Nat.prime_two, prime_3, prime_31, prime_197⟩ (by decide +kernel)

private theorem prime_47207 : Nat.Prime 47207 :=
  WieferichLucasCert.prime_of_certificate 47207 5
    [(2, 1), (23603, 1)]
    ⟨Nat.prime_two, prime_23603⟩ (by decide +kernel)

private theorem prime_67651 : Nat.Prime 67651 :=
  WieferichLucasCert.prime_of_certificate 67651 11
    [(2, 1), (3, 1), (5, 2), (11, 1), (41, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_41⟩ (by decide +kernel)

private theorem prime_78401 : Nat.Prime 78401 :=
  WieferichLucasCert.prime_of_certificate 78401 13
    [(2, 6), (5, 2), (7, 2)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_95443 : Nat.Prime 95443 :=
  WieferichLucasCert.prime_of_certificate 95443 3
    [(2, 1), (3, 1), (15907, 1)]
    ⟨Nat.prime_two, prime_3, prime_15907⟩ (by decide +kernel)

private theorem prime_109321 : Nat.Prime 109321 :=
  WieferichLucasCert.prime_of_certificate 109321 19
    [(2, 3), (3, 1), (5, 1), (911, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_911⟩ (by decide +kernel)

private theorem prime_109717 : Nat.Prime 109717 :=
  WieferichLucasCert.prime_of_certificate 109717 5
    [(2, 2), (3, 1), (41, 1), (223, 1)]
    ⟨Nat.prime_two, prime_3, prime_41, prime_223⟩ (by decide +kernel)

private theorem prime_408959 : Nat.Prime 408959 :=
  WieferichLucasCert.prime_of_certificate 408959 11
    [(2, 1), (11, 1), (29, 1), (641, 1)]
    ⟨Nat.prime_two, prime_11, prime_29, prime_641⟩ (by decide +kernel)

private theorem prime_564307 : Nat.Prime 564307 :=
  WieferichLucasCert.prime_of_certificate 564307 2
    [(2, 1), (3, 1), (163, 1), (577, 1)]
    ⟨Nat.prime_two, prime_3, prime_163, prime_577⟩ (by decide +kernel)

private theorem prime_593627 : Nat.Prime 593627 :=
  WieferichLucasCert.prime_of_certificate 593627 2
    [(2, 1), (11, 3), (223, 1)]
    ⟨Nat.prime_two, prime_11, prime_223⟩ (by decide +kernel)

private theorem prime_658303 : Nat.Prime 658303 :=
  WieferichLucasCert.prime_of_certificate 658303 6
    [(2, 1), (3, 1), (109717, 1)]
    ⟨Nat.prime_two, prime_3, prime_109717⟩ (by decide +kernel)

private theorem prime_774523 : Nat.Prime 774523 :=
  WieferichLucasCert.prime_of_certificate 774523 2
    [(2, 1), (3, 4), (7, 1), (683, 1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_683⟩ (by decide +kernel)

private theorem prime_1969111 : Nat.Prime 1969111 :=
  WieferichLucasCert.prime_of_certificate 1969111 7
    [(2, 1), (3, 4), (5, 1), (11, 1), (13, 1), (17, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_13, prime_17⟩ (by decide +kernel)

private theorem prime_2180051 : Nat.Prime 2180051 :=
  WieferichLucasCert.prime_of_certificate 2180051 2
    [(2, 1), (5, 2), (59, 1), (739, 1)]
    ⟨Nat.prime_two, prime_5, prime_59, prime_739⟩ (by decide +kernel)

private theorem prime_2852249 : Nat.Prime 2852249 :=
  WieferichLucasCert.prime_of_certificate 2852249 3
    [(2, 3), (7, 1), (31, 2), (53, 1)]
    ⟨Nat.prime_two, prime_7, prime_31, prime_53⟩ (by decide +kernel)

private theorem prime_5704499 : Nat.Prime 5704499 :=
  WieferichLucasCert.prime_of_certificate 5704499 2
    [(2, 1), (2852249, 1)]
    ⟨Nat.prime_two, prime_2852249⟩ (by decide +kernel)

private theorem prime_5735599 : Nat.Prime 5735599 :=
  WieferichLucasCert.prime_of_certificate 5735599 3
    [(2, 1), (3, 1), (11, 1), (43, 2), (47, 1)]
    ⟨Nat.prime_two, prime_3, prime_11, prime_43, prime_47⟩ (by decide +kernel)

private theorem prime_18706829 : Nat.Prime 18706829 :=
  WieferichLucasCert.prime_of_certificate 18706829 2
    [(2, 2), (7, 2), (95443, 1)]
    ⟨Nat.prime_two, prime_7, prime_95443⟩ (by decide +kernel)

private theorem prime_23848801 : Nat.Prime 23848801 :=
  WieferichLucasCert.prime_of_certificate 23848801 13
    [(2, 5), (3, 1), (5, 2), (19, 1), (523, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_19, prime_523⟩ (by decide +kernel)

private theorem prime_108538979 : Nat.Prime 108538979 :=
  WieferichLucasCert.prime_of_certificate 108538979 2
    [(2, 1), (23, 1), (71, 1), (167, 1), (199, 1)]
    ⟨Nat.prime_two, prime_23, prime_71, prime_167, prime_199⟩ (by decide +kernel)

private theorem prime_219339509 : Nat.Prime 219339509 :=
  WieferichLucasCert.prime_of_certificate 219339509 2
    [(2, 2), (17, 1), (31, 1), (67, 1), (1553, 1)]
    ⟨Nat.prime_two, prime_17, prime_31, prime_67, prime_1553⟩ (by decide +kernel)

private theorem prime_336722923 : Nat.Prime 336722923 :=
  WieferichLucasCert.prime_of_certificate 336722923 3
    [(2, 1), (3, 2), (18706829, 1)]
    ⟨Nat.prime_two, prime_3, prime_18706829⟩ (by decide +kernel)

private theorem prime_2548410413 : Nat.Prime 2548410413 :=
  WieferichLucasCert.prime_of_certificate 2548410413 2
    [(2, 2), (1129, 1), (564307, 1)]
    ⟨Nat.prime_two, prime_1129, prime_564307⟩ (by decide +kernel)

private theorem prime_5297737321 : Nat.Prime 5297737321 :=
  WieferichLucasCert.prime_of_certificate 5297737321 13
    [(2, 3), (3, 2), (5, 1), (19, 1), (774523, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_19, prime_774523⟩ (by decide +kernel)

private theorem prime_31786423927 : Nat.Prime 31786423927 :=
  WieferichLucasCert.prime_of_certificate 31786423927 3
    [(2, 1), (3, 1), (5297737321, 1)]
    ⟨Nat.prime_two, prime_3, prime_5297737321⟩ (by decide +kernel)

private theorem prime_213636681767 : Nat.Prime 213636681767 :=
  WieferichLucasCert.prime_of_certificate 213636681767 5
    [(2, 1), (487, 1), (219339509, 1)]
    ⟨Nat.prime_two, prime_487, prime_219339509⟩ (by decide +kernel)

private theorem prime_6393625060091 : Nat.Prime 6393625060091 :=
  WieferichLucasCert.prime_of_certificate 6393625060091 6
    [(2, 1), (5, 1), (17, 1), (19, 1), (83, 1), (23848801, 1)]
    ⟨Nat.prime_two, prime_5, prime_17, prime_19, prime_83, prime_23848801⟩ (by decide +kernel)

private theorem prime_52554623714683 : Nat.Prime 52554623714683 :=
  WieferichLucasCert.prime_of_certificate 52554623714683 2
    [(2, 1), (3, 1), (41, 1), (213636681767, 1)]
    ⟨Nat.prime_two, prime_3, prime_41, prime_213636681767⟩ (by decide +kernel)

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 :=
  WieferichLucasCert.prime_of_certificate 8861085190774909 6
    [(2, 2), (3, 2), (7, 1), (13, 1), (1543, 1), (2953, 1), (593627, 1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_13, prime_1543, prime_2953, prime_593627⟩ (by decide +kernel)

private theorem prime_25174538523491239 : Nat.Prime 25174538523491239 :=
  WieferichLucasCert.prime_of_certificate 25174538523491239 7
    [(2, 1), (3, 2), (7, 1), (78401, 1), (2548410413, 1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_78401, prime_2548410413⟩ (by decide +kernel)

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 :=
  WieferichLucasCert.prime_of_certificate 556338525912325157 3
    [(2, 2), (7, 1), (11, 1), (13, 1), (37, 1), (658303, 1), (5704499, 1)]
    ⟨Nat.prime_two, prime_7, prime_11, prime_13, prime_37, prime_658303, prime_5704499⟩ (by decide +kernel)

private theorem prime_4242734772486358591 : Nat.Prime 4242734772486358591 :=
  WieferichLucasCert.prime_of_certificate 4242734772486358591 7
    [(2, 1), (3, 3), (5, 1), (13, 1), (23, 1), (52554623714683, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_13, prime_23, prime_52554623714683⟩ (by decide +kernel)

private theorem prime_85488365519409100951 : Nat.Prime 85488365519409100951 :=
  WieferichLucasCert.prime_of_certificate 85488365519409100951 3
    [(2, 1), (3, 6), (5, 2), (13, 1), (757, 1), (109321, 1), (2180051, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_13, prime_757, prime_109321, prime_2180051⟩ (by decide +kernel)

private theorem prime_1116863232761929033081 : Nat.Prime 1116863232761929033081 :=
  WieferichLucasCert.prime_of_certificate 1116863232761929033081 11
    [(2, 3), (3, 2), (5, 1), (7, 1), (103, 1), (673, 1), (6393625060091, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_103, prime_673, prime_6393625060091⟩ (by decide +kernel)

private theorem prime_2604525058800818505144893 : Nat.Prime 2604525058800818505144893 :=
  WieferichLucasCert.prime_of_certificate 2604525058800818505144893 2
    [(2, 2), (11, 1), (53, 1), (1116863232761929033081, 1)]
    ⟨Nat.prime_two, prime_11, prime_53, prime_1116863232761929033081⟩ (by decide +kernel)

private theorem prime_256448822047449232656602268427 : Nat.Prime 256448822047449232656602268427 :=
  WieferichLucasCert.prime_of_certificate 256448822047449232656602268427 2
    [(2, 1), (3, 1), (30293, 1), (408959, 1), (108538979, 1), (31786423927, 1)]
    ⟨Nat.prime_two, prime_3, prime_30293, prime_408959, prime_108538979, prime_31786423927⟩ (by decide +kernel)

private theorem prime_2594907945361631493353391377844366993393890953 : Nat.Prime 2594907945361631493353391377844366993393890953 :=
  WieferichLucasCert.prime_of_certificate 2594907945361631493353391377844366993393890953 5
    [(2, 3), (3, 1), (17, 1), (97, 1), (25174538523491239, 1), (2604525058800818505144893, 1)]
    ⟨Nat.prime_two, prime_3, prime_17, prime_97, prime_25174538523491239, prime_2604525058800818505144893⟩ (by decide +kernel)

private theorem prime_43668553053750041929259821538310866907060056721613 : Nat.Prime 43668553053750041929259821538310866907060056721613 :=
  WieferichLucasCert.prime_of_certificate 43668553053750041929259821538310866907060056721613 2
    [(2, 2), (3, 1), (17, 1), (36643, 1), (67651, 1), (336722923, 1), (256448822047449232656602268427, 1)]
    ⟨Nat.prime_two, prime_3, prime_17, prime_36643, prime_67651, prime_336722923, prime_256448822047449232656602268427⟩ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_59833375628344311854380604586507876694587010379507602233352057 : Nat.Prime 59833375628344311854380604586507876694587010379507602233352057 :=
  WieferichEllipticCert.prime_of_compact_certificate
    59833375628344311854380604586507876694587010379507602233352057
    43668553053750041929259821538310866907060056721613
    0
    38170046419393343449584038731818077006680587264497140275149650
    27723367437879707145020466593429202575261876071162665876295307
    6136466999359656302670024631582374795853927802175962300712004
    prime_43668553053750041929259821538310866907060056721613 (by decide +kernel)

private theorem prime_559791068131697034376217936561708451475280017605178661418575551 : Nat.Prime 559791068131697034376217936561708451475280017605178661418575551 :=
  WieferichLucasCert.prime_of_certificate 559791068131697034376217936561708451475280017605178661418575551 3
    [(2, 1), (3, 3), (5, 2), (13, 3), (89, 1), (659, 1), (1019, 1), (1217, 1), (2594907945361631493353391377844366993393890953, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_13, prime_89, prime_659, prime_1019, prime_1217, prime_2594907945361631493353391377844366993393890953⟩ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_98593161366191369203191077504388999004182375276006449320804530810468283 : Nat.Prime 98593161366191369203191077504388999004182375276006449320804530810468283 :=
  WieferichEllipticCert.prime_of_compact_certificate
    98593161366191369203191077504388999004182375276006449320804530810468283
    59833375628344311854380604586507876694587010379507602233352057
    7332136272629125595655487629005155105966959361519483459803176410711663
    45785938673148130003176373371645525596373686813435856858956983432973304
    95403791123210994934140996049531028816554458090417004803982495052692071
    50996299196385923963657915802486619635575371981361282803694886689759405
    prime_59833375628344311854380604586507876694587010379507602233352057 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_4831064906943377090956362797715060948606975461339041214344773014072470069 : Nat.Prime 4831064906943377090956362797715060948606975461339041214344773014072470069 :=
  WieferichEllipticCert.prime_of_compact_certificate
    4831064906943377090956362797715060948606975461339041214344773014072470069
    98593161366191369203191077504388999004182375276006449320804530810468283
    0
    4383202954335239112829397734011139962360530131528231419295805166171390626
    842648573944799962377000406757246701941869096510919803432878001723383946
    3172541013951334673733367094896628494668263795142794362473707090982831076
    prime_98593161366191369203191077504388999004182375276006449320804530810468283 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_12105856280027260858056317781316949906057645874680630725600021451321525779458008329 : Nat.Prime 12105856280027260858056317781316949906057645874680630725600021451321525779458008329 :=
  WieferichEllipticCert.prime_of_compact_certificate
    12105856280027260858056317781316949906057645874680630725600021451321525779458008329
    4831064906943377090956362797715060948606975461339041214344773014072470069
    0
    3045141631769460946605045716752013214053116888870641415374936029458750300775442612
    8429598983832106723472602983445269875315177799902053325179794253114808839199120269
    10776139599897981634196256398335791868558119196271793829291877085614351524093134870
    prime_4831064906943377090956362797715060948606975461339041214344773014072470069 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_3556391040432785223064066522161569389307588371210856121105251802316054768820400121658872183 : Nat.Prime 3556391040432785223064066522161569389307588371210856121105251802316054768820400121658872183 :=
  WieferichEllipticCert.prime_of_compact_certificate
    3556391040432785223064066522161569389307588371210856121105251802316054768820400121658872183
    12105856280027260858056317781316949906057645874680630725600021451321525779458008329
    0
    3095574973077306143376695141004035009675581785475268280667773851222228635927982011781886553
    3513202020566184309016667273872045707823107592740486348027247030135808416684817471325330065
    1882882599509474164760782917244442587026096163473433863326538743255403736825324473830252424
    prime_12105856280027260858056317781316949906057645874680630725600021451321525779458008329 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_912601948494416583305247046185358159420830944349405931920327242653425654111342472031600883746543 : Nat.Prime 912601948494416583305247046185358159420830944349405931920327242653425654111342472031600883746543 :=
  WieferichEllipticCert.prime_of_compact_certificate
    912601948494416583305247046185358159420830944349405931920327242653425654111342472031600883746543
    3556391040432785223064066522161569389307588371210856121105251802316054768820400121658872183
    167495273057662026714635194416992634958878407569754891188910777853230817405472311324693423523198
    840298459853770201629964133742781624148725662045930401125776358554382380906884019970036585207576
    173752442897777209187933933452662632108471918838535017216355415347843449401060355120718961157664
    534713588023242029072852310158981438160884550277217740543036512374337454957701853116621851675423
    prime_3556391040432785223064066522161569389307588371210856121105251802316054768820400121658872183 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_94909063164241186050478316182372073944862993299568222482913806627444046840405989325134280609742365280593509 : Nat.Prime 94909063164241186050478316182372073944862993299568222482913806627444046840405989325134280609742365280593509 :=
  WieferichEllipticCert.prime_of_compact_certificate
    94909063164241186050478316182372073944862993299568222482913806627444046840405989325134280609742365280593509
    912601948494416583305247046185358159420830944349405931920327242653425654111342472031600883746543
    82573474986665875386947979852695854442191328879980757695047241502516367073032973476546497116218402334777701
    26920413877166648318877767883621737794107776551922157380132314754143040083122953251156323813284473654843621
    53845551794496662216774816205272466841847680519532192388971646237429827284814090242106771685399959073230404
    84117686918815393868249398354662636351159406926945631026073579439341440678763701706199982348924330292509803
    prime_912601948494416583305247046185358159420830944349405931920327242653425654111342472031600883746543 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_29801445833571732419850191281264831218686979896064421867641018668804237529599857821319600356968615939364130397 : Nat.Prime 29801445833571732419850191281264831218686979896064421867641018668804237529599857821319600356968615939364130397 :=
  WieferichEllipticCert.prime_of_compact_certificate
    29801445833571732419850191281264831218686979896064421867641018668804237529599857821319600356968615939364130397
    94909063164241186050478316182372073944862993299568222482913806627444046840405989325134280609742365280593509
    447673067414845903968067365249841834164729604198901167836094263667664350130567268652416947175046674922545121
    0
    27350579365579836533035562129724396139232309151903908483959516414759113874657457727910522022056362022885012893
    23672852296782821723897528082475475849802022326315490280658452782697949850651537628507094661021939558124261397
    prime_94909063164241186050478316182372073944862993299568222482913806627444046840405989325134280609742365280593509 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_3184344090208806752525832638785709745379141175854275605402238161728972510410946243532021231795067665553629371134937 : Nat.Prime 3184344090208806752525832638785709745379141175854275605402238161728972510410946243532021231795067665553629371134937 :=
  WieferichEllipticCert.prime_of_compact_certificate
    3184344090208806752525832638785709745379141175854275605402238161728972510410946243532021231795067665553629371134937
    29801445833571732419850191281264831218686979896064421867641018668804237529599857821319600356968615939364130397
    1114122145916582255423242002613747708025897589972963389832375594925643874422743464961353306042871369283464723572133
    775238027101204463384086964252726303868949535654694808242831539383111329705813449928304668718729812761525835667280
    444220648283535722785837402264164676395087327339041352441405656749513280976109248363116802460843742332658343608665
    408273768648077345354212829411213059064302878748337589906179808611732944936764474313250976184745445888802439423700
    prime_29801445833571732419850191281264831218686979896064421867641018668804237529599857821319600356968615939364130397 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_826770362205453749998797083003766535451258698334100701084216541609356606667037148071771671971965847589230559776607154201 : Nat.Prime 826770362205453749998797083003766535451258698334100701084216541609356606667037148071771671971965847589230559776607154201 :=
  WieferichEllipticCert.prime_of_compact_certificate
    826770362205453749998797083003766535451258698334100701084216541609356606667037148071771671971965847589230559776607154201
    3184344090208806752525832638785709745379141175854275605402238161728972510410946243532021231795067665553629371134937
    731727384316049735857258512574312616136848896927212608046767981332222153795021126930978201667866941587561485096978506321
    0
    450226203681185023816088891637233839648475643641837519826225045562130347206043442055322203624539350066783507088538199454
    564490138983529320414019831867584141764211751861691255949468741623310551649940727920892910807271827978277512986622934565
    prime_3184344090208806752525832638785709745379141175854275605402238161728972510410946243532021231795067665553629371134937 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_199657726824830838706598966189377354471425630461338423161812376346731450964934272167677292373670397052344906473774932967708591786197 : Nat.Prime 199657726824830838706598966189377354471425630461338423161812376346731450964934272167677292373670397052344906473774932967708591786197 :=
  WieferichEllipticCert.prime_of_compact_certificate
    199657726824830838706598966189377354471425630461338423161812376346731450964934272167677292373670397052344906473774932967708591786197
    826770362205453749998797083003766535451258698334100701084216541609356606667037148071771671971965847589230559776607154201
    120981726990599451243567866394868753311182328142782906015024496447043305675770192533042031111801615368873385420831412612153075796690
    13737758124913566317545910912932311731143833450214998061610371417937942294437211221625240972572413635869448148724317650866089863671
    51027576092877377691451138781977807548622842634019824811280320147251175754204903882401269616782478024701407269805193488988512819420
    22904643745854150131341010491277709876976939916364877504999181066779745777433588912935027056300552710451277000520165015415602432312
    prime_826770362205453749998797083003766535451258698334100701084216541609356606667037148071771671971965847589230559776607154201 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_9659840139238965638302671182174455164036514852980475589414806392407703381219488819890125339119420587983192530146033516892898753971721893 : Nat.Prime 9659840139238965638302671182174455164036514852980475589414806392407703381219488819890125339119420587983192530146033516892898753971721893 :=
  WieferichEllipticCert.prime_of_compact_certificate
    9659840139238965638302671182174455164036514852980475589414806392407703381219488819890125339119420587983192530146033516892898753971721893
    199657726824830838706598966189377354471425630461338423161812376346731450964934272167677292373670397052344906473774932967708591786197
    2110279985391451577719493186284461492194261118112938864810790753569837699308322509258372060265802704420893619367049054604924894736050176
    5387069084943776576339476473024590779174772538952284798776235567201891223403799873181715632870935694045489032953323604516996797976491467
    5675186153062987563272828498140650562332157472433573695308866879533819418063916445364159807073742890800455938326365460071938830785253470
    2820852304664379193238235488686008496365121675140234109435114216400113300264206660659687832749129325945972488339330342229544619819923893
    prime_199657726824830838706598966189377354471425630461338423161812376346731450964934272167677292373670397052344906473774932967708591786197 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_1190790325202701974295912840663516802339451908450470961781995261454544438112593702930155389100721561012789675844669753059987180580984123703256249 : Nat.Prime 1190790325202701974295912840663516802339451908450470961781995261454544438112593702930155389100721561012789675844669753059987180580984123703256249 :=
  WieferichEllipticCert.prime_of_compact_certificate
    1190790325202701974295912840663516802339451908450470961781995261454544438112593702930155389100721561012789675844669753059987180580984123703256249
    9659840139238965638302671182174455164036514852980475589414806392407703381219488819890125339119420587983192530146033516892898753971721893
    525747900921146123428213009770924491976085943808504965027881703759531659624911538266877866079075273547558850549496689244648829911502813592618152
    0
    936383416823717372154313196349526450261249629603388726990490417057064256124198940265784858515467508618677921414452468535707788774607818571952507
    421480101733687207184393176538222906828801297369057366310290972267658111222006195221262144554531647856251234435200321546954727598805220109079733
    prime_9659840139238965638302671182174455164036514852980475589414806392407703381219488819890125339119420587983192530146033516892898753971721893 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_3572370975608105922887738521990550407018355725351412885345985784363633316087465160623734236674398204319302502842584278618710785878584027934687077 : Nat.Prime 3572370975608105922887738521990550407018355725351412885345985784363633316087465160623734236674398204319302502842584278618710785878584027934687077 :=
  WieferichEllipticCert.prime_of_compact_certificate
    3572370975608105922887738521990550407018355725351412885345985784363633316087465160623734236674398204319302502842584278618710785878584027934687077
    1190790325202701974295912840663516802339451908450470961781995261454544438112593702930155389100721561012789675844669753059987180580984123703256249
    0
    2440427522840121654903789112579023423144462157500090020575779163726283781471064422130692010695190702096930027143817316933788799748634806237226328
    1444915565742081066324971624719228521409901150342543439623040025005321578685516454718204522457283967939791167045835656573475650835728895908296298
    2875608885070960366939123523363961475865083482172697760257558095200269050000915409757211445197129572874393147430903349963533573932300744473483713
    prime_1190790325202701974295912840663516802339451908450470961781995261454544438112593702930155389100721561012789675844669753059987180580984123703256249 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881 : Nat.Prime 25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881 :=
  WieferichEllipticCert.prime_of_compact_certificate
    25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881
    3572370975608105922887738521990550407018355725351412885345985784363633316087465160623734236674398204319302502842584278618710785878584027934687077
    0
    2719809839838366222176050884028149023407856799417560800892197781538919849952115520519723986227461573265622657249798181113035900044799791196698222
    2599672156531296318147946800901531106130993134172147368645222885323708376304843321129872247277151954927870323522346692956074670008786489161502150
    10090218873036488142471185823755054012241563757654075501620215231861304339081197435453188013076453996273583279261155102676977042414750047810637775
    prime_3572370975608105922887738521990550407018355725351412885345985784363633316087465160623734236674398204319302502842584278618710785878584027934687077 (by decide +kernel)

/-- The distinct prime factors listed for `Φ_364(2)`, in increasing order. -/
theorem factors364 : List.Forall Nat.Prime
    [1093,
     4733,
     8861085190774909,
     556338525912325157] :=
  ⟨prime_1093,
   prime_4733,
   prime_8861085190774909,
   prime_556338525912325157⟩

/-- The distinct prime factors listed for `Φ_1755(2)`, in increasing order. -/
theorem factors1755 : List.Forall Nat.Prime
    [3511,
     1969111,
     4242734772486358591,
     85488365519409100951,
     559791068131697034376217936561708451475280017605178661418575551,
     25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881] :=
  ⟨prime_3511,
   prime_1969111,
   prime_4242734772486358591,
   prime_85488365519409100951,
   prime_559791068131697034376217936561708451475280017605178661418575551,
   prime_25006596829256741460214169653933852849128490077459890197421900490545433220443136638425782879171530372521984642165350019685875922245867185516694881⟩

end WieferichCompactFactors

theorem OMA.solution : OMA.R_WieferichPrime_isWieferichPrime_iff_R2.H2 := by
  rintro n (rfl | rfl) p hp hs
  · exact Or.inl (WieferichCyc.only_364 WieferichCompactFactors.factors364 hp hs)
  · exact Or.inr (WieferichCyc.only_1755 WieferichCompactFactors.factors1755 hp hs)
