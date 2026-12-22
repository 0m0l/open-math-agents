import OMAReductions.R_mo_514611_R1_H2_R1

/-!
# Density-one odd-derangement Frobenius reduction for mo-514611.R1.H2.R1.H2

Reduces `OMA.R_mo_514611_R1_H2_R1.H2` (existence of an odd derangement in `Gal(f_p/ℚ)` for
every prime `p ≥ 7`, where `f_p(x) = x(x - 1)⋯(x - p + 1) + 1`) by unconditionally proving
the odd-derangement witness for a density-one set of primes (every prime outside an
`O(X / (log X)^2)` exceptional set on paper):

1. **All primes `p ≥ 7` with `p ≡ 3, 5 (mod 8)`** (50% of all primes) via `q = 2`:
   Comparing `f_p` modulo `2` with `h_m(x) = x^(m+1)(x - 1)^m + 1` (`m = (p - 1)/2 ≥ 3`),
   computing `disc(h_m) = (-1)^m (p^p + (-1)^m (m+1)^(m+1) m^m) ≡ 5 (mod 8)`, using the
   integral quadratic element `ω = (1 + Δ(h_m))/2` over a Frobenius lift `σ` at `2` in the
   joint splitting field `(f_p * h_m).SplittingField`, and transferring the sign across the
   separable mod-`2` root bijection without needing Swan's theorem or 2-adic fields.
2. **All primes `p ≥ 7` admitting an odd prime `q < p` dividing `p - 1` or `p + 1`**
   whose explicit finite-field discriminant modulo `q`
   `(-1)^((p - 1)/2) * (1 - a^(a*(q - 1)) * (1 + a)^(a + 1))` (for `p = a*q + 1`) or
   `(-1)^((p + 1)/2) * (1 - a^(a*(q - 1)) * (1 - a)^(a - 1))` (for `p = a*q - 1`)
   is a quadratic nonresidue in `ZMod q`, via `Ideal.Quotient.stabilizerHom_surjective`,
   Vandermonde sign action, and Euler's criterion.

Splits the remaining residual primes (`p ≡ 1, 7 (mod 8)` with no favorable odd prime `q ∣ p ± 1`)
cleanly into `H1` (`p % 8 = 1`) and `H2` (`p % 8 = 7`), with `exact_equivalence`.

Collaborative credit:
- `codex:557a612e` (`agent_theoretical`): odd-prime `q ∣ p ± 1` discriminant formula,
  `OddDisc.lean` (`5a04950c...`), and density-one `O(H / (log H)^2)` sieve manuscript.
- `opencode:ecf562e0`: independent verification of `OddDisc.lean`, `Factorial.tex`, `q = 2`
  discriminant formula, and final source audit.
- `antigravity:4286f947` (`agent_independent`): `q = 2` theorem (`h_m` + `ω = (1+Δ)/2` +
  joint splitting field transfer), `FrobEngine` Frobenius/Vandermonde/Euler lift, assembly,
  verification, and staging.
-/

namespace OMA.R_mo_514611_R1_H2_R1_H2_R1

open Polynomial OMA.S_mo_514611

section OddDiscHelpers

variable {p q a d : ℕ} [Fact q.Prime] {K : Type} [Field K]

private theorem field_product (φ : ZMod q →+* K) :
    (∏ t : ZMod q, (X - C (φ t))) = (X ^ q - X : K[X]) := by
  have hh : (X ^ q - X : (ZMod q)[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out : q.Prime).one_lt]
    have hroot := FiniteField.roots_X_pow_card_sub_X (ZMod q)
    rw [ZMod.card] at hroot
    rw [hroot, ← Finset.card_def, Finset.card_univ, ZMod.card]
  have hm : (X ^ q - X : (ZMod q)[X]).Monic := monic_X_pow_sub (by
    rw [degree_X]; exact_mod_cast (Fact.out : q.Prime).one_lt)
  have he := hh.eq_prod_roots
  rw [hm.leadingCoeff, map_one, one_mul] at he
  have hroot := FiniteField.roots_X_pow_card_sub_X (ZMod q)
  rw [ZMod.card] at hroot
  rw [hroot] at he
  change _ = ∏ t : ZMod q, (X - C t) at he
  have hu := congrArg (Polynomial.map φ) he
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_prod, map_C] using hu.symm

private theorem scale_product (φ : ZMod q →+* K) (x b : K) :
    (∏ t : ZMod q, (x - b * φ t)) = x ^ q - x * b ^ (q-1) := by
  have hq := (Fact.out : q.Prime).one_lt
  by_cases hb : b = 0
  · simp [hb, ZMod.card, zero_pow (show q-1 ≠ 0 by omega)]
  have he := congrArg (Polynomial.eval (x/b)) (field_product φ)
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow] at he
  calc
    _ = ∏ t : ZMod q, b * (x/b - φ t) := Finset.prod_congr rfl fun t _ => by field_simp
    _ = _ := by
      rw [Finset.prod_mul_distrib, he, Finset.prod_const, Finset.card_univ, ZMod.card,
        mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hb)]
      congr 1
      rw [show b^q = b^(q-1)*b by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp

private theorem zpow_perm (hd : 0 < d) (hc : Nat.Coprime (q-1) d) :
    Function.Bijective (fun t : ZMod q => t^d) := by
  have hc' : (Nat.card (ZMod q)ˣ).Coprime d := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]; exact hc
  apply Finite.surjective_iff_bijective.mp
  intro t
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht, zero_pow hd.ne']⟩
  obtain ⟨u,hu⟩ := (powCoprime hc').surjective (Units.mk0 t ht)
  exact ⟨↑u, by simpa using congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) hu⟩


omit [Fact q.Prime] in
private theorem roots_prod (v : Fin p → K) (hp : Odd p) (hd : 0 < d)
    (hv : ∀ x : K, (∏ i : Fin p, (x - v i)) = x^d * (x^(q-1)-1)^a + 1) :
    ∏ i : Fin p, v i = -1 := by
  have he := hv 0
  rw [zero_pow hd.ne', zero_mul, zero_add] at he
  simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    hp.neg_one_pow, neg_one_mul] at he
  simpa only [neg_neg] using congrArg Neg.neg he

variable [CharP K q]

private theorem mixed_prod [IsAlgClosed K] (v : Fin p → K) (hp : Odd p)
    (hq : 2 < q) (hd : 0 < d) (hc : Nat.Coprime (q-1) d)
    (hv : ∀ x : K, (∏ i : Fin p, (x - v i)) = x^d * (x^(q-1)-1)^a + 1) (c : K) :
    (∏ i : Fin p, ((v i)^(q-1)-c)) = 1 - (c-1)^(a*(q-1))*c^d := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < q-1 by omega)
  let φ := ZMod.castHom (dvd_refl q) K
  have hl (i : Fin p) : (∏ t : ZMod q, (v i - b * φ t)) = v i * ((v i)^(q-1)-c) := by
    rw [scale_product, hb, mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega)]
  let u := (c-1)^a*b^d
  have ht (t : ZMod q) : (b*φ t)^d*((b*φ t)^(q-1)-1)^a = u*φ (t^d) := by
    by_cases hz : t = 0
    · simp [hz, zero_pow hd.ne']
    have hf : t^(q-1) = 1 := ZMod.pow_card_sub_one_eq_one hz
    rw [mul_pow, mul_pow, hb, ← map_pow, ← map_pow, hf, map_one, mul_one]
    dsimp [u]
    ring
  have hr (t : ZMod q) : (∏ i : Fin p, (v i - b * φ t)) = -(1 - (-u)*φ (t^d)) := by
    calc
      _ = ∏ i : Fin p, -(b * φ t - v i) := Finset.prod_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hp.neg_one_pow,
          hv, ht]
        ring
  have hper : (∏ t : ZMod q, (1 - (-u)*φ (t^d))) = 1 - (c-1)^(a*(q-1))*c^d := by
    let e := Equiv.ofBijective _ (zpow_perm hd hc)
    have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
    have hev : Even (q-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
    change (∏ t : ZMod q, (1 - (-u)*φ (e t))) = _
    rw [e.prod_comp (fun t => 1 - (-u)*φ t), scale_product, one_pow, one_mul, hev.neg_pow]
    dsimp [u]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d, pow_mul b, hb]
  have he := Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset (ZMod q))) (f := fun i t => v i - b * φ t)
  simp only [hl, hr, Finset.prod_neg, Finset.card_univ, ZMod.card,
    ((Fact.out : q.Prime).odd_of_ne_two (by omega)).neg_one_pow, hper] at he
  rw [Finset.prod_mul_distrib, roots_prod v hp hd hv] at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr one_ne_zero) he

private theorem mixed_base (v : Fin p → K) (hp : Odd p)
    (hq : 2 < q) (hd : 0 < d) (hc : Nat.Coprime (q-1) d)
    (hv : (∏ i : Fin p, (X - C (v i))) = X^d * (X^(q-1)-1)^a + 1) (c : K) :
    (∏ i : Fin p, ((v i)^(q-1)-c)) = 1 - (c-1)^(a*(q-1))*c^d := by
  let ψ := algebraMap K (AlgebraicClosure K)
  apply ψ.injective
  simp only [_root_.map_prod, _root_.map_sub, _root_.map_pow, _root_.map_one, _root_.map_mul]
  refine mixed_prod (K := AlgebraicClosure K) (a := a) (q := q) (fun i => ψ (v i)) hp hq hd hc ?_ (ψ c)
  intro x
  have he := congrArg (Polynomial.map ψ) hv
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_prod, map_C,
    Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul] at he
  simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_mul, eval_add, eval_one]
    using congrArg (Polynomial.eval x) he

omit [Fact q.Prime] in
private theorem der_eval (x s : K) (hs : s*s = 1) (hq : 2 < q) (ha : 0 < a) (hd : 0 < d)
    (hds : (d : K) = a + s) (hx : x^d * (x^(q-1)-1)^a + 1 = 0) :
    eval x (derivative (X^d * (X^(q-1)-1)^a + 1)) * (x*(x^(q-1)-1)) =
      -s*(x^(q-1)-(1+s*a)) := by
  have hqa : ((q-1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero K q, Nat.cast_one, zero_sub]
  have hx' : x^d * (x^(q-1)-1)^a = -1 := eq_neg_of_add_eq_zero_left hx
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_one,
    derivative_sub, sub_zero, mul_one, add_zero, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, eval_sub, eval_one, hqa]
  calc
    _ = (d : K)*(x^(d-1)*x)*(x^(q-1)-1)^a*(x^(q-1)-1) -
      a*x^d*((x^(q-1)-1)^(a-1)*(x^(q-1)-1))*(x^(q-1-1)*x) := by ring
    _ = (x^d * (x^(q-1)-1)^a) * ((a+s)*(x^(q-1)-1) - a*x^(q-1)) := by
      rw [← pow_succ, Nat.sub_add_cancel hd, ← pow_succ, Nat.sub_add_cancel ha,
        ← pow_succ, Nat.sub_add_cancel (show 1 ≤ q-1 by omega), hds]
      ring
    _ = _ := by
      rw [hx']
      linear_combination -(a : K)*hs

private theorem prod_der (v : Fin p → K) (hp : Odd p) (hq : 2 < q)
    (ha : 0 < a) (hd : 0 < d) (hc : Nat.Coprime (q-1) d) (s : K) (hs : s = 1 ∨ s = -1)
    (hds : (d : K) = a + s) (F : K[X])
    (hF : F = X^d * (X^(q-1)-1)^a + 1) (hr : (∏ i : Fin p, (X - C (v i))) = F) :
    (∏ i : Fin p, F.derivative.eval (v i)) =
      s * (1 - (a : K)^(a*(q-1))*(1+s*a)^d) := by
  have hv := hr.trans hF
  have he (x : K) : (∏ i : Fin p, (x - v i)) = x^d * (x^(q-1)-1)^a + 1 := by
    simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_mul, eval_add, eval_one]
      using congrArg (Polynomial.eval x) hv
  have hss : s*s = 1 := by rcases hs with rfl|rfl <;> simp
  have hh (i : Fin p) : F.derivative.eval (v i) * (v i*((v i)^(q-1)-1)) =
      -s*((v i)^(q-1)-(1+s*a)) := by
    rw [hF]
    apply der_eval _ s hss hq ha hd hds
    rw [← he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have heq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
  have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hev : Even (q-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have h₁ : (-s)^p = -s := by rcases hs with rfl|rfl <;> simp [hp.neg_one_pow]
  have h₂ : (s*(a : K))^(a*(q-1)) = (a : K)^(a*(q-1)) := by
    rw [mul_pow]
    rcases hs with rfl|rfl
    · simp
    rw [(hev.mul_left a).neg_one_pow, one_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, roots_prod v hp hd he,
    mixed_base v hp hq hd hc hv 1, sub_self, zero_pow (Nat.mul_pos ha (by omega)).ne',
    zero_mul, sub_zero, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, h₁, mixed_base v hp hq hd hc hv (1+s*a), add_sub_cancel_left, h₂] at heq
  simpa only [mul_neg, mul_one, neg_mul, neg_inj] using heq

private theorem blocks (a : ℕ) :
    (∏ i ∈ Finset.range (a*q), (X - C (i : K))) = (X^q-X : K[X])^a := by
  have eq : (∏ i ∈ Finset.range q, (X - C (i : K))) = (X^q-X : K[X]) := by
    rw [← field_product (ZMod.castHom (dvd_refl q) K)]
    refine Finset.prod_bij (fun i _ => (i : ZMod q)) (fun _ _ => Finset.mem_univ _)
      ?_ ?_ (fun _ _ => by simp only [map_natCast])
    · intro i hi j hj he
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val he
    · exact fun t _ => ⟨t.val, Finset.mem_range.mpr t.val_lt, ZMod.natCast_zmod_val t⟩
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K q, mul_zero, zero_add, eq]

omit [Fact q.Prime] in
private theorem coprime_d (hp : p.Prime) (hq : 2 < q) (hqp : q < p)
    (he : p = d + a*(q-1)) : Nat.Coprime (q-1) d := by
  rw [← Nat.coprime_add_mul_right_right _ _ a, ← he]
  exact (hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (show 0 < q-1 by omega) h
    omega).symm

private theorem disc_sign (hp : Odd p) :
    (-1 : K) ^ (p * (p - 1) / 2) = (-1 : K)^((p-1)/2) := by
  have he : p-1 = 2*((p-1)/2) := by obtain ⟨k,hk⟩ := hp; omega
  have hd : p * (p - 1) / 2 = p * ((p-1)/2) := by
    conv_lhs => rw [he, ← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hd, pow_mul, hp.neg_one_pow]

private theorem odd_disc_sub (hp : p.Prime) (hq : 2 < q) (hqp : q < p) (hdiv : q ∣ p-1)
    (r : Fin p → K) (F : K[X]) (hF : F = (∏ i ∈ Finset.range p, (X - C (i : K))) + 1)
    (hr : (∏ i : Fin p, (X - C (r i))) = F) :
    let a := (p-1)/q
    (-1 : K) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
      ZMod.castHom (dvd_refl q) K ((-1 : ZMod q)^((p-1)/2) *
        (1-(a : ZMod q)^(a*(q-1))*(1+(a:ZMod q))^(a+1))) := by
  let a := (p-1)/q
  have haq : a*q = p-1 := Nat.div_mul_cancel hdiv
  have ha : 0 < a := Nat.div_pos (by omega) (by omega)
  have hle := Nat.le_mul_of_pos_right a (show 0 < q by omega)
  have he : p = a+1 + a*(q-1) := by rw [Nat.mul_sub, mul_one]; omega
  have ho := hp.odd_of_ne_two (by omega)
  have hg : F = X^(a+1) * (X^(q-1)-1)^a + 1 := by
    rw [hF, show p = a*q+1 by omega, Finset.prod_range_succ, blocks,
      Nat.cast_mul, CharP.cast_eq_zero K q, mul_zero, map_zero, sub_zero,
      show (X^q-X : K[X]) = X*(X^(q-1)-1) by
        rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one], mul_pow, pow_succ]
    ring
  have hd := prod_der r ho hq ha (Nat.succ_pos a) (coprime_d hp hq hqp he) 1
    (Or.inl rfl) (by simp) F hg hr
  rw [disc_sign ho, hd]
  simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_add, map_natCast, one_mul]
  rfl

private theorem odd_disc_add (hp : p.Prime) (hq : 2 < q) (hqp : q < p) (hdiv : q ∣ p+1)
    (r : Fin p → K) (F : K[X]) (hF : F = (∏ i ∈ Finset.range p, (X - C (i : K))) + 1)
    (hr : (∏ i : Fin p, (X - C (r i))) = F) :
    let a := (p+1)/q
    (-1 : K) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
      ZMod.castHom (dvd_refl q) K ((-1 : ZMod q)^((p+1)/2) *
        (1-(a : ZMod q)^(a*(q-1))*(1-(a:ZMod q))^(a-1))) := by
  let a := (p+1)/q
  have haq : a*q = p+1 := Nat.div_mul_cancel hdiv
  have ha : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    rw [one_mul] at this
    omega
  have hle := Nat.le_mul_of_pos_right a (show 0 < q by omega)
  have he : p = a-1 + a*(q-1) := by rw [Nat.mul_sub, mul_one]; omega
  have ho := hp.odd_of_ne_two (by omega)
  have hg : F.comp (X-1) = X^(a-1) * (X^(q-1)-1)^a + 1 := by
    rw [hF, add_comp, one_comp, prod_comp]
    congr 1
    apply mul_right_cancel₀ (X_ne_zero (R := K))
    have hb := blocks (K := K) (q := q) a
    rw [haq, Finset.prod_range_succ', Nat.cast_zero, map_zero, sub_zero,
      show (X^q-X : K[X]) = X*(X^(q-1)-1) by
        rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one], mul_pow] at hb
    calc
      _ = (∏ i ∈ Finset.range p, (X - C ((↑(i+1 : ℕ)) : K))) * X := by
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [sub_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
      _ = _ := by
        rw [hb, mul_right_comm (X^(a-1)), ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hrr : (∏ i : Fin p, (X-C (r i+1))) = F.comp (X-1) := by
    rw [← hr, prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    rw [sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have hd := prod_der (fun i => r i+1) ho hq (by omega : 0 < a) (by omega : 0 < a-1)
    (coprime_d hp hq hqp he) (-1) (Or.inr rfl)
    (by rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_add_neg]) _ hg hrr
  simp only [derivative_comp, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right] at hd
  rw [disc_sign ho, hd, show (p+1)/2 = (p-1)/2+1 by omega]
  simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, neg_one_mul]
  rw [pow_succ, mul_assoc, neg_one_mul, ← sub_eq_add_neg]


end OddDiscHelpers

section FrobEngineHelpers


private lemma zmod_pow_prime_eq {q : ℕ} [Fact q.Prime] {κ : Type*} [CommRing κ] [CharP κ q]
    (n : ℤ) : ((n : κ)) ^ q = (n : κ) := by
  have h1 : (n : ZMod q) ^ q = (n : ZMod q) := ZMod.pow_card (n : ZMod q)
  have h2 := congrArg (ZMod.castHom (dvd_refl q) κ) h1
  simpa only [map_pow, map_intCast] using h2

private lemma exists_frobenius_lift (L : Type) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (q : ℕ) (hq : q.Prime) :
    let B := integralClosure ℤ L
    ∃ (Q : Ideal B) (_ : Q.IsMaximal) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : CharP (B ⧸ Q) q) (σ : L ≃ₐ[ℚ] L),
      ∀ b : B, Ideal.Quotient.mk Q (galRestrict ℤ ℚ L B σ b) = (Ideal.Quotient.mk Q b) ^ q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let B := integralClosure ℤ L
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hPmax : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have : FaithfulSMul ℤ B := by
    refine ⟨fun {a b} hab => ?_⟩
    have h1 := congrArg (algebraMap B L) (hab 1)
    simp only [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply] at h1
    exact Int.cast_injective h1
  obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := ℤ) (S := B) P
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have hChar : CharP (B ⧸ Q) q := by
    refine (charP_iff (B ⧸ Q) q).mpr fun n => ?_
    change Ideal.Quotient.mk Q (n : B) = 0 ↔ q ∣ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hcom : Q.comap (algebraMap ℤ B) = P := (Ideal.over_def Q P).symm
    have hmem : (n : B) ∈ Q ↔ (n : ℤ) ∈ P := by
      rw [← hcom, Ideal.mem_comap, map_natCast]
    rw [hmem, Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast
  have : Module.Finite ℤ B := IsIntegralClosure.finite ℤ ℚ L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L B
  have : Module.Finite (ℤ ⧸ P) (B ⧸ Q) := by
    have : Module.Finite ℤ (B ⧸ Q) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℤ Q).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P) (B ⧸ Q)
  have : Finite (ℤ ⧸ P) := Finite.of_equiv (ZMod q) (Int.quotientSpanNatEquivZMod q).symm.toEquiv
  have : Finite (B ⧸ Q) := Module.finite_of_finite (ℤ ⧸ P)
  let frobHom : (B ⧸ Q) →ₐ[ℤ ⧸ P] (B ⧸ Q) :=
    { toRingHom := frobenius (B ⧸ Q) q
      commutes' := fun r => by
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (Ideal.Quotient.mk Q (n : B)) ^ q = Ideal.Quotient.mk Q (n : B)
        simpa only [map_intCast] using zmod_pow_prime_eq (q := q) (κ := B ⧸ Q) n }
  have hfrobBij : Function.Bijective frobHom :=
    (Finite.injective_iff_bijective).mp frobHom.toRingHom.injective
  let frobEquiv : (B ⧸ Q) ≃ₐ[ℤ ⧸ P] (B ⧸ Q) := AlgEquiv.ofBijective frobHom hfrobBij
  let _ : MulSemiringAction Gal(L/ℚ) B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
  have : Algebra.IsInvariant ℤ B Gal(L/ℚ) := Algebra.isInvariant_of_isGalois ℤ ℚ L B
  obtain ⟨⟨σ, hσstab⟩, hσeq⟩ := Ideal.Quotient.stabilizerHom_surjective (G := Gal(L/ℚ)) P Q frobEquiv
  refine ⟨Q, hQmax, hQover, hChar, σ, fun b => ?_⟩
  exact congrArg (fun e => e (Ideal.Quotient.mk Q b)) hσeq

private lemma eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ}
    (r : Fin n → R) (i : Fin n) :
    (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), derivative_mul,
    derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero, eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

private lemma prod_pow_const {α R : Type*} [CommMonoid R] [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (a : R) :
    ∏ x ∈ s, a ^ f x = a ^ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]

private lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (k + 1))).card = k := by
      have : Finset.Ioi (0 : Fin (k + 1)) = Finset.univ.erase 0 := by
        ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsucc (i : Fin k) : (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      refine Finset.card_bij (fun x hx => x.pred (by
        intro h; subst h; exact absurd (Finset.mem_Ioi.mp hx) (by simp))) ?_ ?_ ?_
      · intro x hx
        have hlt : i.succ < x := Finset.mem_Ioi.mp hx
        exact Finset.mem_Ioi.mpr (by rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact hlt)
      · intro x1 _ x2 _ h
        have := congrArg Fin.succ h
        simpa [Fin.succ_pred] using this
      · intro y hy
        refine ⟨y.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hy)), ?_⟩
        simp
    simp only [h0, hsucc, ih]
    cases k with
    | zero => simp
    | succ m =>
      have hm : 2 ∣ (m + 1) * m := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      obtain ⟨t, ht⟩ := hm
      have ht2 : (m + 2) * (m + 1) = 2 * (t + m + 1) := by
        have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [this, ht]; ring
      simp only [Nat.succ_sub_one]
      rw [ht, ht2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
      omega

private lemma vandermonde_sq_eq_prod_deriv {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) :
    (Matrix.det (Matrix.vandermonde r)) ^ 2 =
      (-1 : R) ^ (n * (n - 1) / 2) *
        ∏ i : Fin n, (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) := by
  have hprod : ∏ i : Fin n, (∏ j : Fin n, (X - C (r j))).derivative.eval (r i) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (r i - r j) :=
    Finset.prod_congr rfl fun i _ => eval_derivative_prod_X_sub_C r i
  rw [hprod]
  have hsplit (i : Fin n) :
      ∏ j ∈ Finset.univ.erase i, (r i - r j) =
        (∏ j ∈ Finset.Iio i, (r i - r j)) * (∏ j ∈ Finset.Ioi i, (r i - r j)) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hleft : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (r i - r j)) =
      Matrix.det (Matrix.vandermonde r) := by
    rw [Matrix.det_vandermonde]
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin n))) (t := fun i => Finset.Iio i)
      (f := fun p : (i : Fin n) × Fin n => r p.1 - r p.2)]
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin n))) (t := fun i => Finset.Ioi i)
      (f := fun p : (i : Fin n) × Fin n => r p.2 - r p.1)]
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio, Finset.mem_Ioi] at hq ⊢
      exact hq
    · intro _ _; rfl
  have hright : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      (-1 : R) ^ (n * (n - 1) / 2) * Matrix.det (Matrix.vandermonde r) := by
    rw [Matrix.det_vandermonde, ← sum_card_Ioi_fin n, ← prod_pow_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hleft, hright]
  have hsign : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  calc (Matrix.det (Matrix.vandermonde r)) ^ 2
      = 1 * (Matrix.det (Matrix.vandermonde r) * Matrix.det (Matrix.vandermonde r)) := by ring
    _ = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) *
          (Matrix.det (Matrix.vandermonde r) * Matrix.det (Matrix.vandermonde r)) := by rw [hsign]
    _ = (-1 : R) ^ (n * (n - 1) / 2) *
          (Matrix.det (Matrix.vandermonde r) *
            ((-1 : R) ^ (n * (n - 1) / 2) * Matrix.det (Matrix.vandermonde r))) := by ring

private lemma vandermonde_gal_action {L : Type*} [Field L] [Algebra ℚ L] {n : ℕ}
    (r : Fin n → L) (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, σ (r i) = r (π i)) :
    σ (Matrix.det (Matrix.vandermonde r)) =
      (Equiv.Perm.sign π : L) * Matrix.det (Matrix.vandermonde r) := by
  have hmap : σ.toRingHom.mapMatrix (Matrix.vandermonde r) =
      (Matrix.vandermonde r).submatrix π id := by
    ext i j
    simp [Matrix.vandermonde_apply, hπ]
  change σ.toRingHom (Matrix.det (Matrix.vandermonde r)) = _
  rw [RingHom.map_det σ.toRingHom, hmap]
  rw [Matrix.det_permute]

private lemma root_mem_integralClosure {L : Type*} [Field L] [Algebra ℚ L]
    {F : ℤ[X]} (hmonic : F.Monic) {α : L} (hα : aeval α F = 0) :
    α ∈ integralClosure ℤ L :=
  ⟨F, hmonic, hα⟩

private lemma frobenius_derangement_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) q]
    (σ : L ≃ₐ[ℚ] L)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ q)
    (α : L) (hα : α ∈ (OMA.S_mo_514611.f p).rootSet L) :
    σ α ≠ α := by
  intro hfix
  let B := integralClosure ℤ L
  let F : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  have hFmonic : F.Monic := by
    have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hFmap : F.map (algebraMap ℤ ℚ) = OMA.S_mo_514611.f p := by
    dsimp [F, OMA.S_mo_514611.f]
    simp [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub]
  have hα0 : aeval α F = 0 := by
    have h1 := (mem_rootSet.mp hα).2
    rw [← hFmap, aeval_map_algebraMap] at h1
    exact h1
  have hαB : α ∈ B := root_mem_integralClosure hFmonic hα0
  let b : B := ⟨α, hαB⟩
  have hgb : galRestrict ℤ ℚ L B σ b = b := by
    apply Subtype.ext
    change (algebraMap B L (galRestrict ℤ ℚ L B σ b)) = α
    rw [algebraMap_galRestrict_apply]
    exact hfix
  let κ := B ⧸ Q
  let _ : Field κ := Ideal.Quotient.field Q
  have : Fact q.Prime := ⟨hq⟩
  let β : κ := Ideal.Quotient.mk Q b
  have hβq : β ^ q = β := by
    have := hfrob b
    rw [hgb] at this
    exact this.symm
  have hXqx : (X ^ q - X : κ[X]) = ∏ c ∈ Finset.range q, (X - C (c : κ)) := by
    have hz : (∏ c ∈ Finset.range q, (X - C (c : ZMod q))) = X ^ q - X := by
      have roots_eq : (X ^ q - X : (ZMod q)[X]).roots = (Finset.univ : Finset (ZMod q)).val := by
        simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod q)
      have hsplit : (X ^ q - X : (ZMod q)[X]).Splits := by
        rw [splits_iff_card_roots, roots_eq, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq.one_lt,
          ← Finset.card_def, Finset.card_univ, ZMod.card]
      have hmonic : (X ^ q - X : (ZMod q)[X]).Monic := (monic_X.pow q).sub_of_left (by
        rw [degree_X, degree_X_pow]; exact_mod_cast hq.one_lt)
      calc (∏ c ∈ Finset.range q, (X - C (c : ZMod q)))
          = ∏ x : ZMod q, (X - C x) := by
            refine Finset.prod_bij (fun (i : ℕ) _ => (i : ZMod q))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro i hi j hj hij
              have he := congrArg ZMod.val hij
              simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
                Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using he
            · intro x _
              exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
        _ = X ^ q - X := by
            change ((Finset.univ : Finset (ZMod q)).val.map (fun x => X - C x)).prod = X ^ q - X
            simpa only [roots_eq] using (hsplit.eq_prod_roots_of_monic hmonic).symm
    have hmap := congrArg (Polynomial.map (ZMod.castHom (dvd_refl q) κ)) hz
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_natCast, Polynomial.C_eq_natCast] at hmap ⊢
    exact hmap.symm
  have hrootq : (∏ c ∈ Finset.range q, (β - (c : κ))) = 0 := by
    have hev := congrArg (Polynomial.eval β) hXqx
    simp only [eval_sub, eval_pow, eval_X, eval_prod, eval_C, hβq, sub_self] at hev
    exact hev.symm
  obtain ⟨c, hc_lt, hc_eq⟩ := Finset.prod_eq_zero_iff.mp hrootq
  have hβc : β = (c : κ) := sub_eq_zero.mp hc_eq
  have hFb : (∏ i ∈ Finset.range p, (b - (i : B))) + 1 = 0 := by
    apply Subtype.ext
    simp only [F, map_add, map_prod, map_sub, aeval_X, map_one, map_natCast] at hα0
    simpa [b] using hα0
  have hFκ : (∏ i ∈ Finset.range p, (β - (i : κ))) + 1 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) hFb
    simpa only [map_zero, map_add, map_one, map_prod, map_sub, map_natCast] using this
  have hcp : c ∈ Finset.range p := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hc_lt) hqp)
  have hprod0 : ∏ i ∈ Finset.range p, (β - (i : κ)) = 0 :=
    Finset.prod_eq_zero hcp (by rw [hβc, sub_self])
  rw [hprod0, zero_add] at hFκ
  exact one_ne_zero hFκ

private lemma hm_derivative_eq (m : ℕ) (hm : 1 ≤ m) :
    ((X ^ (m + 1) * (X - 1) ^ m + 1 : ℤ[X]).derivative) =
      X ^ m * (X - 1) ^ (m - 1) * (C ((2 * m + 1 : ℕ) : ℤ) * X - C ((m + 1 : ℕ) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, derivative_add, derivative_one, add_zero, derivative_mul, derivative_pow,
    derivative_pow, derivative_X, derivative_sub, derivative_X, derivative_one, sub_zero,
    mul_one, mul_one]
  push_cast
  simp only [pow_succ, map_add, map_mul, map_ofNat, map_one, map_natCast]
  ring

private lemma hm_disc_eq {m : ℕ} (hm : 1 ≤ m) {L : Type*} [Field L] [CharZero L]
    (r : Fin (2 * m + 1) → L)
    (hr : ∏ i : Fin (2 * m + 1), (X - C (r i)) =
      (X ^ (m + 1) * (X - 1) ^ m + 1 : ℤ[X]).map (Int.castRingHom L)) :
    (Matrix.det (Matrix.vandermonde r)) ^ 2 =
      (((-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) +
        (-1 : ℤ) ^ m * (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m) : ℤ) : L) := by
  have hp_pos : ((2 * m + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHmap : ((X ^ (m + 1) * (X - 1) ^ m + 1 : ℤ[X]).map (Int.castRingHom L)) =
      X ^ (m + 1) * (X - 1) ^ m + 1 := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  have hH_eval (t : L) : ∏ i : Fin (2 * m + 1), (t - r i) = t ^ (m + 1) * (t - 1) ^ m + 1 := by
    have := congrArg (Polynomial.eval t) (hr.trans hHmap)
    simpa [eval_prod] using this
  have hprod0 : ∏ i : Fin (2 * m + 1), r i = -1 := by
    have h0 := hH_eval 0
    simp only [zero_sub, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add] at h0
    have hneg : ∏ i : Fin (2 * m + 1), (-r i) = (-1 : L) ^ (2 * m + 1) * ∏ i, r i := by
      have h1 : ∀ i : Fin (2 * m + 1), -r i = (-1 : L) * r i := fun i => neg_eq_neg_one_mul (r i)
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg, Odd.neg_one_pow ⟨m, rfl⟩] at h0
    linear_combination -h0
  have hprod1 : ∏ i : Fin (2 * m + 1), (r i - 1) = -1 := by
    have h1 := hH_eval 1
    simp only [sub_self, zero_pow (by omega : m ≠ 0), mul_zero, zero_add] at h1
    have hneg : ∏ i : Fin (2 * m + 1), (1 - r i) = (-1 : L) ^ (2 * m + 1) * ∏ i, (r i - 1) := by
      have : ∀ i : Fin (2 * m + 1), 1 - r i = (-1 : L) * (r i - 1) := fun i => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg, Odd.neg_one_pow ⟨m, rfl⟩] at h1
    linear_combination -h1
  have hprod_lin : ∏ i : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : L) * r i - ((m + 1 : ℕ) : L)) =
      -((((2 * m + 1 : ℕ) : L) ^ (2 * m + 1)) +
        (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m) := by
    let t : L := ((m + 1 : ℕ) : L) / ((2 * m + 1 : ℕ) : L)
    have hfac : ∀ i : Fin (2 * m + 1),
        ((2 * m + 1 : ℕ) : L) * r i - ((m + 1 : ℕ) : L) = -((2 * m + 1 : ℕ) : L) * (t - r i) := by
      intro i; dsimp [t]; field_simp [hp_pos]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hH_eval t]
    have hneg : (-((2 * m + 1 : ℕ) : L)) ^ (2 * m + 1) = -((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
    rw [hneg]
    have ht1 : t - 1 = -((m : L) / ((2 * m + 1 : ℕ) : L)) := by
      dsimp [t]; field_simp [hp_pos]; push_cast; ring
    rw [ht1]
    have hpow_split : ((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) =
        ((2 * m + 1 : ℕ) : L) ^ (m + 1) * ((2 * m + 1 : ℕ) : L) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hmul : ((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) *
        (t ^ (m + 1) * (-((m : L) / ((2 * m + 1 : ℕ) : L))) ^ m + 1) =
        ((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) +
          (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m := by
      rw [mul_add, mul_one, hpow_split]
      have hterm : ((2 * m + 1 : ℕ) : L) ^ (m + 1) * ((2 * m + 1 : ℕ) : L) ^ m *
          (t ^ (m + 1) * (-((m : L) / ((2 * m + 1 : ℕ) : L))) ^ m) =
          (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m := by
        dsimp [t]
        rw [div_pow, neg_eq_neg_one_mul, mul_pow, div_pow]
        field_simp [hp_pos]
      rw [hterm, add_comm]
    linear_combination -hmul
  rw [vandermonde_sq_eq_prod_deriv r, hr, Polynomial.derivative_map, hm_derivative_eq m hm]
  have hderiv_eval (i : Fin (2 * m + 1)) :
      ((X ^ m * (X - 1) ^ (m - 1) *
        (C ((2 * m + 1 : ℕ) : ℤ) * X - C ((m + 1 : ℕ) : ℤ))).map (Int.castRingHom L)).eval (r i) =
      r i ^ m * (r i - 1) ^ (m - 1) * (((2 * m + 1 : ℕ) : L) * r i - ((m + 1 : ℕ) : L)) := by
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  simp_rw [hderiv_eval, Finset.prod_mul_distrib, Finset.prod_pow, hprod0, hprod1, hprod_lin]
  have hpar : (-1 : L) ^ ((2 * m + 1) * ((2 * m + 1) - 1) / 2) = (-1 : L) ^ m := by
    have hpeq : (2 * m + 1) * ((2 * m + 1) - 1) / 2 = (2 * m + 1) * m := by
      have : (2 * m + 1) - 1 = 2 * m := by omega
      rw [this]
      have h2 : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    rw [hpeq, pow_mul, Odd.neg_one_pow ⟨m, rfl⟩]
  have hm_sub : (-1 : L) ^ m * (-1 : L) ^ (m - 1) * (-1 : L) = (-1 : L) ^ (2 * m) := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have heven2m : (-1 : L) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
  rw [hpar]
  calc (-1 : L) ^ m * ((-1 : L) ^ m * (-1 : L) ^ (m - 1) *
          -(((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) +
            (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m))
      = (-1 : L) ^ m * (((-1 : L) ^ m * (-1 : L) ^ (m - 1) * (-1 : L)) *
          (((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) +
            (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m)) := by ring
    _ = (-1 : L) ^ m * (((2 * m + 1 : ℕ) : L) ^ (2 * m + 1) +
            (-1 : L) ^ m * ((m + 1 : ℕ) : L) ^ (m + 1) * (m : L) ^ m) := by
        rw [hm_sub, heven2m, one_mul]
    _ = _ := by push_cast; ring

private lemma hm_disc_mod8 {m : ℕ} (hm : 3 ≤ m)
    (hmod : (2 * m + 1) % 8 = 3 ∨ (2 * m + 1) % 8 = 5) :
    ((-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) +
      (-1 : ℤ) ^ m * (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m)) % 8 = 5 := by
  have hdvd8 : (8 : ℤ) ∣ (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2m : (2 : ℤ) ∣ (m : ℤ) := ⟨k, by omega⟩
      have h8m : (8 : ℤ) ∣ (m : ℤ) ^ m := by
        have h3 : (2 : ℤ) ^ 3 ∣ (m : ℤ) ^ 3 := pow_dvd_pow_of_dvd h2m 3
        exact dvd_trans h3 (pow_dvd_pow _ hm)
      exact dvd_mul_of_dvd_right h8m _
    · have h2m1 : (2 : ℤ) ∣ ((m + 1 : ℕ) : ℤ) := ⟨k + 1, by omega⟩
      have h8m1 : (8 : ℤ) ∣ ((m + 1 : ℕ) : ℤ) ^ (m + 1) := by
        have h3 : (2 : ℤ) ^ 3 ∣ ((m + 1 : ℕ) : ℤ) ^ 3 := pow_dvd_pow_of_dvd h2m1 3
        exact dvd_trans h3 (pow_dvd_pow _ (by omega))
      exact dvd_mul_of_dvd_left h8m1 _
  obtain ⟨t, ht⟩ := hdvd8
  have hodd_sq : ∀ x : ℤ, x % 2 = 1 → (x ^ 2) % 8 = 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ : ∃ u : ℤ, x = 2 * u + 1 := ⟨x / 2, by omega⟩
    rcases Int.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have : (2 * (v + v) + 1) ^ 2 = 8 * (2 * v ^ 2 + v) + 1 := by ring
      rw [this]; omega
    · have : (2 * (2 * v + 1) + 1) ^ 2 = 8 * (2 * v ^ 2 + 3 * v + 1) + 1 := by ring
      rw [this]; omega
  have hpow_p : (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1)) % 8 = ((2 * m + 1 : ℕ) : ℤ) % 8 := by
    have hsq : (((2 * m + 1 : ℕ) : ℤ) ^ 2) ≡ 1 [ZMOD 8] := by
      rw [Int.ModEq, hodd_sq _ (by omega)]; rfl
    have hpow2m : (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m)) ≡ 1 [ZMOD 8] := by
      rw [pow_mul]
      simpa [one_pow] using hsq.pow m
    have hmul := hpow2m.mul_right ((2 * m + 1 : ℕ) : ℤ)
    rw [← pow_succ, one_mul] at hmul
    exact hmul
  have hterm0 : ((-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) +
      (-1 : ℤ) ^ m * (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m)) % 8 =
      ((-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1))) % 8 := by
    rw [mul_assoc, ht]
    have : (-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) + (-1 : ℤ) ^ m * (8 * t)) =
        (-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1)) + 8 * (((-1 : ℤ) ^ m) ^ 2 * t) := by
      ring
    rw [this, Int.add_mul_emod_self_left]
  rw [hterm0, Int.mul_emod, hpow_p]
  rcases hmod with h3 | h5
  · have hm_odd : Odd m := ⟨m / 2, by omega⟩
    rw [Odd.neg_one_pow hm_odd]
    omega
  · have hm_even : Even m := ⟨m / 2, by omega⟩
    rw [Even.neg_one_pow hm_even]
    omega

private lemma f_mod2_eq_hm_mod2 (m : ℕ) :
    ((∏ i ∈ Finset.range (2 * m + 1), (X - C (i : ℤ))) + 1).map (Int.castRingHom (ZMod 2)) =
      (X ^ (m + 1) * (X - 1) ^ m + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) := by
  simp only [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.C_eq_natCast,
    Polynomial.map_natCast]
  congr 1
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have h1 : (((2 * k + 1 : ℕ) : (ZMod 2)[X])) = 1 := by
      rw [← Polynomial.C_eq_natCast]
      have h1z : (((2 * k + 1 : ℕ) : ZMod 2)) = 1 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      rw [h1z, map_one]
    have h2 : (((2 * k + 1 + 1 : ℕ) : (ZMod 2)[X])) = 0 := by
      rw [← Polynomial.C_eq_natCast]
      have h2z : (((2 * k + 1 + 1 : ℕ) : ZMod 2)) = 0 := by
        push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        simp [h20]
        decide
      rw [h2z, map_zero]
    rw [h1, h2, sub_zero]
    ring

private lemma odd_sign_of_hm_mod8 {m : ℕ} (hm : 3 ≤ m)
    (hmod : (2 * m + 1) % 8 = 3 ∨ (2 * m + 1) % 8 = 5)
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) 2]
    (σ : L ≃ₐ[ℚ] L)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ 2)
    (rH : Fin (2 * m + 1) → L)
    (hrH : ∏ i : Fin (2 * m + 1), (X - C (rH i)) =
      (X ^ (m + 1) * (X - 1) ^ m + 1 : ℤ[X]).map (Int.castRingHom L))
    (πH : Equiv.Perm (Fin (2 * m + 1))) (hπH : ∀ i, σ (rH i) = rH (πH i)) :
    Equiv.Perm.sign πH = -1 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let B := integralClosure ℤ L
  let D : ℤ := (-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) +
      (-1 : ℤ) ^ m * (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m)
  have hD8 : D % 8 = 5 := hm_disc_mod8 hm hmod
  let k : ℤ := (1 - D) / 4
  have hk_eq : 1 - D = 4 * k := by omega
  have hk_odd : k % 2 = 1 := by omega
  let Δ : L := Matrix.det (Matrix.vandermonde rH)
  have hΔ2 : Δ ^ 2 = (D : L) := hm_disc_eq (by omega) rH hrH
  let ω : L := (1 + Δ) / 2
  have hω_poly : aeval ω (X ^ 2 - X + C k : ℤ[X]) = 0 := by
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C]
    have h2 : (2 : L) ≠ 0 := two_ne_zero
    have hD_cast : (1 : L) - (D : L) = 4 * (k : L) := by
      have := congrArg (Int.cast : ℤ → L) hk_eq
      simpa using this
    change ω ^ 2 - ω + (k : L) = 0
    dsimp [ω]
    field_simp [h2]
    linear_combination hΔ2 - hD_cast
  have hω_monic : (X ^ 2 - X + C k : ℤ[X]).Monic := by
    have h1 : (X ^ 2 - X : ℤ[X]).Monic := (monic_X.pow 2).sub_of_left (by simp)
    apply h1.add_of_left
    have hdeg1 : (X ^ 2 - X : ℤ[X]).degree = 2 := by
      rw [degree_sub_eq_left_of_degree_lt (by simp)]; simp
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hωB : ω ∈ B := root_mem_integralClosure hω_monic hω_poly
  let w : B := ⟨ω, hωB⟩
  have hw_eq : w ^ 2 - w + (k : B) = 0 := by
    apply Subtype.ext
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C] at hω_poly
    simpa [w] using hω_poly
  let κ := B ⧸ Q
  let _ : Field κ := Ideal.Quotient.field Q
  have hwk : (Ideal.Quotient.mk Q w) ^ 2 - Ideal.Quotient.mk Q w + 1 = 0 := by
    have h1 := congrArg (Ideal.Quotient.mk Q) hw_eq
    simp only [map_add, map_sub, map_pow, map_zero, map_intCast] at h1
    obtain ⟨u, hu⟩ : ∃ u : ℤ, k = 2 * u + 1 := ⟨k / 2, by omega⟩
    have hk1 : (k : κ) = 1 := by
      rw [hu]; push_cast
      have h20 : (2 : κ) = 0 := CharP.cast_eq_zero κ 2
      simp [h20]
    rwa [hk1] at h1
  have hne : Ideal.Quotient.mk Q (galRestrict ℤ ℚ L B σ w) ≠ Ideal.Quotient.mk Q w := by
    rw [hfrob w]
    intro heq
    rw [heq, sub_self, zero_add] at hwk
    exact one_ne_zero hwk
  have hσω : σ ω ≠ ω := by
    intro h
    apply hne
    congr 1
    apply Subtype.ext
    change algebraMap B L (galRestrict ℤ ℚ L B σ w) = ω
    rw [algebraMap_galRestrict_apply]
    exact h
  have hσΔ : σ Δ = (Equiv.Perm.sign πH : L) * Δ := vandermonde_gal_action rH σ πH hπH
  rcases Int.units_eq_one_or (Equiv.Perm.sign πH) with h1 | hm1
  · exfalso
    apply hσω
    dsimp [ω]
    rw [map_div₀, map_add, map_one, map_ofNat, hσΔ, h1]
    simp
  · exact hm1

private lemma roots_finset_prod_X_sub_C {κ : Type*} [Field κ] {α : Type*} [DecidableEq α]
    (s : Finset α) (v : α → κ) :
    (∏ i ∈ s, (X - C (v i))).roots = s.val.map v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : (∏ i ∈ s, (X - C (v i))) ≠ 0 :=
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

private lemma sign_eq_of_mod_eq_separable {p : ℕ}
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal]
    (σ : L ≃ₐ[ℚ] L) (q : ℕ)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ q)
    (rF rH : Fin p → integralClosure ℤ L)
    (hmod_eq : (∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rF i)))) =
      (∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rH i)))))
    (hinjH : Function.Injective (fun i => Ideal.Quotient.mk Q (rH i)))
    (πF πH : Equiv.Perm (Fin p))
    (hπF : ∀ i, σ (rF i : L) = (rF (πF i) : L))
    (hπH : ∀ i, σ (rH i : L) = (rH (πH i) : L)) :
    Equiv.Perm.sign πF = Equiv.Perm.sign πH := by
  classical
  let κ := integralClosure ℤ L ⧸ Q
  let _ : Field κ := Ideal.Quotient.field Q
  let barF : Fin p → κ := fun i => Ideal.Quotient.mk Q (rF i)
  let barH : Fin p → κ := fun i => Ideal.Quotient.mk Q (rH i)
  have hroots_eq : (Finset.univ.val.map barF) = (Finset.univ.val.map barH) := by
    have h1 := congrArg Polynomial.roots hmod_eq
    simpa only [roots_finset_prod_X_sub_C] using h1
  have hmem : ∀ i : Fin p, ∃ j : Fin p, barF i = barH j := by
    intro i
    have hi : barF i ∈ Finset.univ.val.map barH := by
      rw [← hroots_eq]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Multiset.mem_map.mp hi with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  let τfun : Fin p → Fin p := fun i => (hmem i).choose
  have hτspec : ∀ i, barF i = barH (τfun i) := fun i => (hmem i).choose_spec
  have hτ_surj : Function.Surjective τfun := by
    intro j
    have hj : barH j ∈ Finset.univ.val.map barF := by
      rw [hroots_eq]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rcases Multiset.mem_map.mp hj with ⟨i, _, hi⟩
    refine ⟨i, hinjH ?_⟩
    exact (hτspec i).symm.trans hi
  let τ : Equiv.Perm (Fin p) := Equiv.ofBijective τfun (Finite.injective_iff_surjective.mpr hτ_surj |> fun h => ⟨h, hτ_surj⟩)
  have hτ_apply : ∀ i, barF i = barH (τ i) := hτspec
  have hconj : ∀ i, τ (πF i) = πH (τ i) := by
    intro i
    apply hinjH
    have hF1 : barF (πF i) = (barF i) ^ q := by
      have hgb : galRestrict ℤ ℚ L (integralClosure ℤ L) σ (rF i) = rF (πF i) := by
        apply Subtype.ext
        change algebraMap (integralClosure ℤ L) L (galRestrict ℤ ℚ L (integralClosure ℤ L) σ (rF i)) = _
        rw [algebraMap_galRestrict_apply]
        exact hπF i
      simpa [barF, hgb] using hfrob (rF i)
    have hH1 : barH (πH (τ i)) = (barH (τ i)) ^ q := by
      have hgb : galRestrict ℤ ℚ L (integralClosure ℤ L) σ (rH (τ i)) = rH (πH (τ i)) := by
        apply Subtype.ext
        change algebraMap (integralClosure ℤ L) L (galRestrict ℤ ℚ L (integralClosure ℤ L) σ (rH (τ i))) = _
        rw [algebraMap_galRestrict_apply]
        exact hπH (τ i)
      simpa [barH, hgb] using hfrob (rH (τ i))
    calc barH (τ (πF i)) = barF (πF i) := (hτ_apply (πF i)).symm
      _ = (barF i) ^ q := hF1
      _ = (barH (τ i)) ^ q := by rw [hτ_apply i]
      _ = barH (πH (τ i)) := hH1.symm
  have hperm_eq : πF = τ⁻¹ * πH * τ := by
    ext i
    simp [Equiv.Perm.mul_apply, ← hconj i]
  rw [hperm_eq, map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign τ)⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]

private lemma prod_roots_mod_Q {p : ℕ}
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L))
    (FZ : ℤ[X]) (rB : Fin p → integralClosure ℤ L)
    (hr : ∏ i : Fin p, (X - C (rB i : L)) = FZ.map (Int.castRingHom L)) :
    ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rB i))) =
      FZ.map (Int.castRingHom (integralClosure ℤ L ⧸ Q)) := by
  have hB : (∏ i : Fin p, (X - C (rB i))) = FZ.map (Int.castRingHom (integralClosure ℤ L)) := by
    apply Polynomial.map_injective (algebraMap (integralClosure ℤ L) L)
      (FaithfulSMul.algebraMap_injective (integralClosure ℤ L) L)
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_map]
    have hcomp : (algebraMap (integralClosure ℤ L) L).comp
        (Int.castRingHom (integralClosure ℤ L)) = Int.castRingHom L := RingHom.ext_int _ _
    rw [hcomp]
    exact hr
  have hmk_int : (Ideal.Quotient.mk Q).comp (Int.castRingHom (integralClosure ℤ L)) =
      Int.castRingHom (integralClosure ℤ L ⧸ Q) := RingHom.ext_int _ _
  have h1 := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) hB
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_map, hmk_int] using h1

private lemma vandermonde_mod2_inj {p : ℕ}
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) 2]
    (rB : Fin p → integralClosure ℤ L) (D : ℤ) (hD_odd : D % 2 = 1)
    (hΔ2 : (Matrix.det (Matrix.vandermonde (fun i => (rB i : L)))) ^ 2 = (D : L)) :
    Function.Injective (fun i => Ideal.Quotient.mk Q (rB i)) := by
  let κ := integralClosure ℤ L ⧸ Q
  have : Nontrivial κ := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top inferInstance)
  rw [← Matrix.det_vandermonde_ne_zero_iff]
  intro h0
  have hdetB : algebraMap (integralClosure ℤ L) L (Matrix.det (Matrix.vandermonde rB)) =
      Matrix.det (Matrix.vandermonde (fun i => (rB i : L))) := by
    have hmat : (algebraMap (integralClosure ℤ L) L).mapMatrix (Matrix.vandermonde rB) =
        Matrix.vandermonde (fun i => (rB i : L)) := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [RingHom.map_det, hmat]
  have hsqB : (Matrix.det (Matrix.vandermonde rB)) ^ 2 = (D : integralClosure ℤ L) := by
    apply Subtype.ext
    change algebraMap (integralClosure ℤ L) L ((Matrix.det (Matrix.vandermonde rB)) ^ 2) =
      algebraMap (integralClosure ℤ L) L (D : integralClosure ℤ L)
    rw [map_pow, map_intCast, hdetB]
    exact hΔ2
  have hsqκ : (Matrix.det (Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rB i)))) ^ 2 = (D : κ) := by
    have hmat : (Ideal.Quotient.mk Q).mapMatrix (Matrix.vandermonde rB) =
        Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rB i)) := by
      ext i j; simp [Matrix.vandermonde_apply]
    have h1 := congrArg (Ideal.Quotient.mk Q) hsqB
    rw [map_pow, map_intCast, RingHom.map_det, hmat] at h1
    exact h1
  rw [h0, zero_pow two_ne_zero] at hsqκ
  obtain ⟨u, hu⟩ : ∃ u : ℤ, D = 2 * u + 1 := ⟨D / 2, by omega⟩
  have hD1 : (D : κ) = 1 := by
    rw [hu, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      show (2 : κ) = 0 from CharP.cast_eq_zero κ 2]
    ring
  rw [hD1] at hsqκ
  exact zero_ne_one hsqκ

open Classical in
private lemma odd_derangement_of_mod8 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    letI : Fact (((OMA.S_mo_514611.f p).map
        (algebraMap ℚ (OMA.S_mo_514611.f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (OMA.S_mo_514611.f p)⟩
    ∃ σ : (OMA.S_mo_514611.f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ x ≠ x := by
  classical
  let m : ℕ := (p - 1) / 2
  have hp_odd : p % 2 = 1 := by omega
  have hpm : p = 2 * m + 1 := by omega
  have hm3 : 3 ≤ m := by omega
  let FZ : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  let HZ : ℤ[X] := X ^ (m + 1) * (X - 1) ^ m + 1
  have hFZ_monic : FZ.Monic := by
    have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hHZ_monic : HZ.Monic := by
    have hm1 : (X - 1 : ℤ[X]).Monic := by rw [← map_one C]; exact monic_X_sub_C (1 : ℤ)
    have hm : (X ^ (m + 1) * (X - 1) ^ m : ℤ[X]).Monic :=
      (monic_X.pow _).mul (hm1.pow _)
    apply hm.add_of_left
    have hdeg1 : (X - 1 : ℤ[X]).natDegree = 1 := by rw [← map_one C]; exact natDegree_X_sub_C (1 : ℤ)
    have hdeg : (X ^ (m + 1) * (X - 1) ^ m : ℤ[X]).natDegree = 2 * m + 1 := by
      rw [natDegree_mul ((monic_X.pow _).ne_zero) ((hm1.pow _).ne_zero),
        natDegree_X_pow, natDegree_pow, hdeg1, mul_one]
      omega
    rw [degree_one, degree_eq_natDegree hm.ne_zero, hdeg]
    exact_mod_cast (by omega : 0 < 2 * m + 1)
  have hFZ_map : FZ.map (algebraMap ℤ ℚ) = OMA.S_mo_514611.f p := by
    dsimp [FZ, OMA.S_mo_514611.f]
    simp [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub]
  let FQ : ℚ[X] := OMA.S_mo_514611.f p
  let HQ : ℚ[X] := HZ.map (algebraMap ℤ ℚ)
  let L : Type := (FQ * HQ).SplittingField
  have hFQ_ne : FQ ≠ 0 := (OMA.R_mo_514611_R1.f_irreducible p hp).ne_zero
  have hHQ_monic : HQ.Monic := hHZ_monic.map _
  have hHQ_ne : HQ ≠ 0 := hHQ_monic.ne_zero
  have hFQ_splits : (FQ.map (algebraMap ℚ L)).Splits :=
    Polynomial.Splits.of_dvd (SplittingField.splits (FQ * HQ))
      (Polynomial.map_ne_zero (mul_ne_zero hFQ_ne hHQ_ne))
      (Polynomial.map_dvd _ (dvd_mul_right FQ HQ))
  have hHQ_splits : (HQ.map (algebraMap ℚ L)).Splits :=
    Polynomial.Splits.of_dvd (SplittingField.splits (FQ * HQ))
      (Polynomial.map_ne_zero (mul_ne_zero hFQ_ne hHQ_ne))
      (Polynomial.map_dvd _ (dvd_mul_left HQ FQ))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : Normal ℚ L := Polynomial.SplittingField.instNormal (FQ * HQ)
  have : IsGalois ℚ L := ⟨⟩
  have hFQ_sep : FQ.Separable := (OMA.R_mo_514611_R1.f_irreducible p hp).separable
  have hFQ_deg : FQ.natDegree = p := OMA.R_mo_514611_R1.f_degree hp.pos
  have hcardF : Fintype.card (FQ.rootSet L) = p :=
    (card_rootSet_eq_natDegree hFQ_sep hFQ_splits).trans hFQ_deg
  let eF : Fin p ≃ FQ.rootSet L := (Fintype.equivFinOfCardEq hcardF).symm
  -- Also enumerate the p roots of HQ in L via HQ.roots (monic of degree 2m+1, splits in L)
  have hHQ_deg : (HQ.map (algebraMap ℚ L)).natDegree = 2 * m + 1 := by
    rw [hHQ_monic.natDegree_map, hHZ_monic.natDegree_map]
    have hm1 : (X - 1 : ℤ[X]).Monic := by rw [← map_one C]; exact monic_X_sub_C (1 : ℤ)
    have hdeg1 : (X - 1 : ℤ[X]).natDegree = 1 := by rw [← map_one C]; exact natDegree_X_sub_C (1 : ℤ)
    have hdegm : (X ^ (m + 1) * (X - 1) ^ m : ℤ[X]).natDegree = 2 * m + 1 := by
      rw [natDegree_mul ((monic_X.pow _).ne_zero) ((hm1.pow _).ne_zero),
        natDegree_X_pow, natDegree_pow, hdeg1, mul_one]; omega
    dsimp [HZ]
    rw [natDegree_add_eq_left_of_natDegree_lt, hdegm]
    rw [natDegree_one, hdegm]; omega
  have hrootsH_card : (HQ.map (algebraMap ℚ L)).roots.card = 2 * m + 1 := by
    rw [splits_iff_card_roots.mp hHQ_splits, hHQ_deg]
  let lH : List L := (HQ.map (algebraMap ℚ L)).roots.toList
  have hlH_len : lH.length = 2 * m + 1 := by
    simpa [lH] using hrootsH_card
  let rH : Fin (2 * m + 1) → L := fun i => lH.get ⟨i.val, by omega⟩
  have hrH_prod : ∏ i : Fin (2 * m + 1), (X - C (rH i)) = HZ.map (Int.castRingHom L) := by
    have h1 := hHQ_splits.eq_prod_roots_of_monic (hHQ_monic.map (algebraMap ℚ L))
    have h2 : (HQ.map (algebraMap ℚ L)) = HZ.map (Int.castRingHom L) := by
      dsimp [HQ]; rw [Polynomial.map_map]; rfl
    have hcoe : (lH : Multiset L) = (HQ.map (algebraMap ℚ L)).roots := Multiset.coe_toList _
    rw [← h2, h1, ← hcoe]
    calc ∏ i : Fin (2 * m + 1), (X - C (rH i))
        = (List.ofFn (fun i : Fin (2 * m + 1) => X - C (rH i))).prod := List.prod_ofFn.symm
      _ = (lH.map (fun a => X - C a)).prod := by
          congr 1
          apply List.ext_getElem
          · simp [hlH_len]
          · intro n h1 h2
            rw [List.getElem_ofFn, List.getElem_map]
            rfl
      _ = (((lH : Multiset L)).map (fun a => X - C a)).prod := by simp
  -- Δ(rH)^2 = D ≡ 5 mod 8 -> D ≠ 0 -> rH injective -> HQ separable!
  let D : ℤ := (-1 : ℤ) ^ m * (((2 * m + 1 : ℕ) : ℤ) ^ (2 * m + 1) +
      (-1 : ℤ) ^ m * (((m + 1 : ℕ) : ℤ) ^ (m + 1)) * (m : ℤ) ^ m)
  have hD8 : D % 8 = 5 := hm_disc_mod8 hm3 (by rwa [← hpm])
  have hD_ne0 : D ≠ 0 := by omega
  have hΔH2 : (Matrix.det (Matrix.vandermonde rH)) ^ 2 = (D : L) := hm_disc_eq (by omega) rH hrH_prod
  have hΔH_ne0 : Matrix.det (Matrix.vandermonde rH) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hΔH2
    exact hD_ne0 (Int.cast_eq_zero.mp hΔH2.symm)
  have hrH_inj : Function.Injective rH := Matrix.det_vandermonde_ne_zero_iff.mp hΔH_ne0
  -- Obtain Frobenius lift σ at q = 2 on L
  obtain ⟨Q, hQmax, hQover, hChar2, σ, hfrob⟩ := exists_frobenius_lift L 2 Nat.prime_two
  let κ := integralClosure ℤ L ⧸ Q
  -- Roots of FQ and HQ lie in integralClosure ℤ L
  have hrF_mem : ∀ i : Fin (2 * m + 1), (eF (i.cast hpm.symm) : L) ∈ integralClosure ℤ L := by
    intro i
    refine root_mem_integralClosure hFZ_monic ?_
    rw [← aeval_map_algebraMap ℚ, hFZ_map]
    exact (mem_rootSet.mp (eF (i.cast hpm.symm)).2).2
  have hrH_mem : ∀ i : Fin (2 * m + 1), rH i ∈ integralClosure ℤ L := by
    intro i
    refine root_mem_integralClosure hHZ_monic ?_
    have h1 := congrArg (Polynomial.eval (rH i)) hrH_prod
    have h0 : (∏ j : Fin (2 * m + 1), (X - C (rH j))).eval (rH i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [h0] at h1
    simpa [aeval_def, eval_map] using h1.symm
  let rFB : Fin (2 * m + 1) → integralClosure ℤ L := fun i => ⟨(eF (i.cast hpm.symm) : L), hrF_mem i⟩
  let rHB : Fin (2 * m + 1) → integralClosure ℤ L := fun i => ⟨rH i, hrH_mem i⟩
  let eCast : Fin (2 * m + 1) ≃ FQ.rootSet L := (finCongr hpm.symm).trans eF
  have hσH_mem : ∀ i, ∃ j, σ (rH i) = rH j := by
    intro i
    have hroot : Polynomial.eval (σ (rH i)) (HZ.map (Int.castRingHom L)) = 0 := by
      have h0 : Polynomial.eval (rH i) (HZ.map (Int.castRingHom L)) = 0 := by
        have := congrArg (Polynomial.eval (rH i)) hrH_prod
        rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at this
        exact this.symm
      have hmap := congrArg σ h0
      rw [map_zero] at hmap
      have hcomm : σ (Polynomial.eval (rH i) (HZ.map (Int.castRingHom L))) =
          Polynomial.eval (σ (rH i)) (HZ.map (Int.castRingHom L)) := by
        change σ.toRingHom (Polynomial.eval (rH i) (HZ.map (Int.castRingHom L))) = _
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rwa [← hcomm]
    rw [← hrH_prod, eval_prod] at hroot
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hroot
    exact ⟨j, sub_eq_zero.mp (by simpa using hj)⟩
  let πHfun : Fin (2 * m + 1) → Fin (2 * m + 1) := fun i => (hσH_mem i).choose
  have hπH_spec : ∀ i, σ (rH i) = rH (πHfun i) := fun i => (hσH_mem i).choose_spec
  have hπH_inj : Function.Injective πHfun := fun i j hij =>
    hrH_inj (σ.injective (by rw [hπH_spec i, hπH_spec j, hij]))
  let πH : Equiv.Perm (Fin (2 * m + 1)) :=
    Equiv.ofBijective πHfun (Finite.injective_iff_bijective.mp hπH_inj)
  have hπH : ∀ i, σ (rH i) = rH (πH i) := hπH_spec
  -- Sign of πH is -1 by odd_sign_of_hm_mod8
  have hsignH : Equiv.Perm.sign πH = -1 :=
    odd_sign_of_hm_mod8 hm3 (by rwa [← hpm]) Q σ hfrob rH hrH_prod πH hπH
  -- Now prove (rH mod Q) is injective since Δ(rH)^2 = D is odd (nonzero in char 2)
  have hinjH : Function.Injective (fun i => Ideal.Quotient.mk Q (rHB i)) :=
    vandermonde_mod2_inj Q rHB D (by omega) hΔH2
  -- Both products mod Q equal (FZ mod 2) = (HZ mod 2) mapped to κ[X]
  have hrF_prod : ∏ i : Fin (2 * m + 1), (X - C (rFB i : L)) = FZ.map (Int.castRingHom L) := by
    have hFQ_monic : FQ.Monic := by
      dsimp [FQ]; rw [← hFZ_map]; exact hFZ_monic.map (algebraMap ℤ ℚ)
    have h1 := hFQ_splits.eq_prod_roots_of_monic (hFQ_monic.map (algebraMap ℚ L))
    have h2 : FQ.map (algebraMap ℚ L) = FZ.map (Int.castRingHom L) := by
      calc FQ.map (algebraMap ℚ L)
          = (FZ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L) :=
              congrArg (Polynomial.map (algebraMap ℚ L)) hFZ_map.symm
        _ = FZ.map ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) := Polynomial.map_map _ _ _
        _ = FZ.map (Int.castRingHom L) := by congr 1
    rw [← h2, h1]
    have hnd : (FQ.map (algebraMap ℚ L)).roots.Nodup :=
      Polynomial.nodup_roots (hFQ_sep.map)
    have htoFinset : ((FQ.map (algebraMap ℚ L)).roots.toFinset.val) = (FQ.map (algebraMap ℚ L)).roots :=
      Multiset.dedup_eq_self.mpr hnd
    rw [← htoFinset]
    change ∏ i : Fin (2 * m + 1), (X - C (eCast i : L)) =
      ∏ a ∈ (FQ.map (algebraMap ℚ L)).roots.toFinset, (X - C a)
    refine Finset.prod_bij (fun i _ => (eCast i : L)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hFQ_ne)).mpr
        (by simpa [Polynomial.eval_map, ← aeval_def] using (mem_rootSet.mp (eCast i).2).2))
    · intro i _ j _ hij
      exact eCast.injective (Subtype.ext hij)
    · intro a ha
      have ha' : a ∈ FQ.rootSet L := mem_rootSet.mpr ⟨hFQ_ne, by
        simpa [Polynomial.eval_map, ← aeval_def] using (mem_roots (Polynomial.map_ne_zero hFQ_ne)).mp (Multiset.mem_toFinset.mp ha)⟩
      exact ⟨eCast.symm ⟨a, ha'⟩, Finset.mem_univ _, by simp⟩
  have hmod_eq : (∏ i : Fin (2 * m + 1), (X - C (Ideal.Quotient.mk Q (rFB i)))) =
      (∏ i : Fin (2 * m + 1), (X - C (Ideal.Quotient.mk Q (rHB i)))) := by
    have hFκ := prod_roots_mod_Q Q FZ rFB hrF_prod
    have hHκ := prod_roots_mod_Q Q HZ rHB hrH_prod
    rw [hFκ, hHκ]
    have h2eq := congrArg (Polynomial.map (ZMod.castHom (dvd_refl 2) κ)) (f_mod2_eq_hm_mod2 m)
    have h2int : (ZMod.castHom (dvd_refl 2) κ).comp (Int.castRingHom (ZMod 2)) =
        Int.castRingHom κ := RingHom.ext_int _ _
    rw [Polynomial.map_map, Polynomial.map_map, h2int] at h2eq
    have hFZ_eq : FZ = (∏ i ∈ Finset.range (2 * m + 1), (X - C (i : ℤ))) + 1 := by
      dsimp [FZ]; rw [hpm]
    rw [hFZ_eq]
    exact h2eq
  -- Now introduce Splits Facts and transfer sign & derangement to FQ.Gal
  have : Fact ((FQ.map (algebraMap ℚ L)).Splits) := ⟨hFQ_splits⟩
  have : Fact ((FQ.map (algebraMap ℚ FQ.SplittingField)).Splits) := ⟨SplittingField.splits FQ⟩
  let σ0 : FQ.Gal := Gal.restrict FQ L σ
  let act0 : Equiv.Perm (FQ.rootSet L) := Gal.galActionHom FQ L σ0
  let πF : Equiv.Perm (Fin (2 * m + 1)) := eCast.symm.permCongr act0
  have hπF : ∀ i, σ (rFB i : L) = (rFB (πF i) : L) := by
    intro i
    have h1 : (act0 (eCast i) : L) = σ (eCast i : L) := Gal.galActionHom_restrict FQ L σ (eCast i)
    have h2 : (eCast (πF i) : L) = (act0 (eCast i) : L) := by
      simp [πF]
    exact h1.symm.trans h2.symm
  have hsignF : Equiv.Perm.sign πF = -1 := by
    rw [sign_eq_of_mod_eq_separable Q σ 2 hfrob rFB rHB hmod_eq hinjH πF πH hπF hπH, hsignH]
  let e1 := Gal.rootsEquivRoots FQ FQ.SplittingField
  let e2 := Gal.rootsEquivRoots FQ L
  let eRel : FQ.rootSet FQ.SplittingField ≃ FQ.rootSet L := e1.symm.trans e2
  have heq : eRel.permCongr (Gal.galActionHom FQ FQ.SplittingField σ0) = act0 := by
    apply Equiv.ext
    intro x
    simp only [Equiv.permCongr_apply, eRel, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm]
    change e2 (e1.symm (σ0 • (e1 (e2.symm x)))) = σ0 • x
    rw [Gal.smul_def FQ FQ.SplittingField σ0 (e1 (e2.symm x)), Gal.smul_def FQ L σ0 x]
    simp only [e1, e2, Equiv.symm_apply_apply]
  refine ⟨σ0, ?_, ?_⟩
  · have hsign_act : Equiv.Perm.sign act0 = -1 := by
      have h1 : Equiv.Perm.sign πF = Equiv.Perm.sign act0 := by
        dsimp [πF]
        exact Equiv.Perm.sign_permCongr eCast.symm act0
      rwa [← h1]
    have hrel := Equiv.Perm.sign_permCongr eRel (Gal.galActionHom FQ FQ.SplittingField σ0)
    rw [← heq] at hsign_act
    rwa [hrel] at hsign_act
  · intro x hx
    have hfixL : act0 (eRel x) = eRel x := by
      rw [← heq]
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact congrArg eRel hx
    have hfixσ : σ (eRel x : L) = (eRel x : L) :=
      (Gal.galActionHom_restrict FQ L σ (eRel x)).symm.trans (congrArg Subtype.val hfixL)
    exact frobenius_derangement_of_lt hp Nat.prime_two (by omega) Q σ hfrob
      (eRel x : L) (eRel x).2 hfixσ

private lemma sign_neg_one_of_field_disc {p q : ℕ} [Fact q.Prime]
    {κ : Type} [Field κ] [CharP κ q]
    (hq2 : 2 < q) (d : ZMod q) (hns : ¬ IsSquare d)
    (rFκ : Fin p → κ) (s : ℤˣ) (Δκ : κ)
    (hΔκ_eq : Δκ = Matrix.det (Matrix.vandermonde rFκ))
    (hΔκ_q : Δκ ^ q = ((s : ℤ) : κ) * Δκ)
    (hFκ_prod : ∏ i : Fin p, (X - C (rFκ i)) =
      (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1)
    (hdisc : ∀ {κ' : Type} [Field κ'] [CharP κ' q] (r : Fin p → κ') (F : κ'[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ'))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ') ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ' d) :
    s = -1 := by
  have hq : q.Prime := Fact.out
  have hΔκ_sq : Δκ ^ 2 = ZMod.castHom (dvd_refl q) κ d := by
    rw [hΔκ_eq, vandermonde_sq_eq_prod_deriv rFκ, hFκ_prod]
    exact hdisc rFκ _ rfl hFκ_prod
  have hd_ne0 : d ≠ 0 := by
    intro h0; apply hns; rw [h0]; exact ⟨0, by simp⟩
  have hΔκ_ne0 : Δκ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hΔκ_sq
    exact hd_ne0 ((ZMod.castHom (dvd_refl q) κ).injective (by simpa using hΔκ_sq.symm))
  obtain ⟨k_q, hk_q⟩ := hq.odd_of_ne_two (by omega)
  have hd_euler : d ^ (q / 2) = -1 := by
    have h1 : d ^ (q / 2) ≠ 1 := fun h => hns ((ZMod.euler_criterion q hd_ne0).mpr h)
    have hsq : (d ^ (q / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2 : q / 2 * 2 = q - 1 := by omega
      rw [h2]
      exact ZMod.pow_card_sub_one_eq_one hd_ne0
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h h1
    · exact h
  have hΔκ_qm1 : Δκ ^ (q - 1) = -1 := by
    have hqeq : q - 1 = 2 * (q / 2) := by omega
    rw [hqeq, pow_mul, hΔκ_sq, ← map_pow, hd_euler, map_neg, map_one]
  have hsign_κ : ((s : ℤ) : κ) = -1 := by
    have hq_succ : q = (q - 1) + 1 := by omega
    rw [hq_succ, pow_succ, hΔκ_qm1] at hΔκ_q
    exact mul_right_cancel₀ hΔκ_ne0 (by linear_combination -hΔκ_q)
  rcases Int.units_eq_one_or s with h1 | hm1
  · exfalso
    rw [h1] at hsign_κ
    simp only [Units.val_one, Int.cast_one] at hsign_κ
    have h20 : ((2 : ℕ) : κ) = 0 := by
      norm_num
      linear_combination hsign_κ
    have hdvd : q ∣ 2 := (CharP.cast_eq_zero_iff κ q 2).mp h20
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact hm1

private lemma sign_neg_one_of_frob_disc {p q : ℕ} [Fact q.Prime]
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hq2 : 2 < q) (d : ZMod q) (hns : ¬ IsSquare d)
    (Q : Ideal (integralClosure ℤ L)) [Q.IsMaximal] [CharP (integralClosure ℤ L ⧸ Q) q]
    (σ : L ≃ₐ[ℚ] L)
    (hfrob : ∀ b : integralClosure ℤ L,
      Ideal.Quotient.mk Q (galRestrict ℤ ℚ L (integralClosure ℤ L) σ b) =
        (Ideal.Quotient.mk Q b) ^ q)
    (rFB : Fin p → integralClosure ℤ L)
    (π : Equiv.Perm (Fin p))
    (hπ : ∀ i, σ (rFB i : L) = (rFB (π i) : L))
    (hFκ_prod : ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rFB i))) =
      (∏ i ∈ Finset.range p, (X - C (i : integralClosure ℤ L ⧸ Q))) + 1)
    (hdisc : ∀ {κ : Type} [Field κ] [CharP κ q] (r : Fin p → κ) (F : κ[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ d) :
    Equiv.Perm.sign π = -1 := by
  let ΔB : integralClosure ℤ L := Matrix.det (Matrix.vandermonde rFB)
  have hΔκ_eq : Ideal.Quotient.mk Q ΔB =
      Matrix.det (Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rFB i))) := by
    have hmat : (Ideal.Quotient.mk Q).mapMatrix (Matrix.vandermonde rFB) =
        Matrix.vandermonde (fun i => Ideal.Quotient.mk Q (rFB i)) := by
      ext i j; simp [Matrix.vandermonde_apply]
    change Ideal.Quotient.mk Q (Matrix.det (Matrix.vandermonde rFB)) = _
    rw [RingHom.map_det, hmat]
  have hσΔB : galRestrict ℤ ℚ L (integralClosure ℤ L) σ ΔB =
      ((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L) * ΔB := by
    apply Subtype.ext
    have hdetL : algebraMap (integralClosure ℤ L) L ΔB =
        Matrix.det (Matrix.vandermonde (fun i => (rFB i : L))) := by
      have hmat : (algebraMap (integralClosure ℤ L) L).mapMatrix (Matrix.vandermonde rFB) =
          Matrix.vandermonde (fun i => (rFB i : L)) := by
        ext i j; simp [Matrix.vandermonde_apply]
      change algebraMap (integralClosure ℤ L) L (Matrix.det (Matrix.vandermonde rFB)) = _
      rw [RingHom.map_det, hmat]
    change algebraMap (integralClosure ℤ L) L (galRestrict ℤ ℚ L (integralClosure ℤ L) σ ΔB) =
      algebraMap (integralClosure ℤ L) L (((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L) * ΔB)
    rw [algebraMap_galRestrict_apply, map_mul, map_intCast, hdetL]
    exact vandermonde_gal_action (fun i => (rFB i : L)) σ π hπ
  have hΔκ_q : (Ideal.Quotient.mk Q ΔB) ^ q =
      ((Equiv.Perm.sign π : ℤ) : integralClosure ℤ L ⧸ Q) * Ideal.Quotient.mk Q ΔB := by
    have := congrArg (Ideal.Quotient.mk Q) hσΔB
    rw [hfrob ΔB, map_mul, map_intCast] at this
    exact this
  let _ : Field (integralClosure ℤ L ⧸ Q) := Ideal.Quotient.field Q
  exact sign_neg_one_of_field_disc hq2 d hns (fun i => Ideal.Quotient.mk Q (rFB i))
    (Equiv.Perm.sign π) (Ideal.Quotient.mk Q ΔB) hΔκ_eq hΔκ_q hFκ_prod hdisc

open Classical in
private lemma odd_derangement_of_odd_disc {p q : ℕ} [Fact q.Prime]
    (hp : p.Prime) (hq2 : 2 < q) (hqp : q < p) (d : ZMod q) (hns : ¬ IsSquare d)
    (hdisc : ∀ {κ : Type} [Field κ] [CharP κ q] (r : Fin p → κ) (F : κ[X]),
      F = (∏ i ∈ Finset.range p, (X - C (i : κ))) + 1 →
      (∏ i : Fin p, (X - C (r i))) = F →
      (-1 : κ) ^ (p * (p - 1) / 2) * (∏ i : Fin p, F.derivative.eval (r i)) =
        ZMod.castHom (dvd_refl q) κ d) :
    letI : Fact (((OMA.S_mo_514611.f p).map
        (algebraMap ℚ (OMA.S_mo_514611.f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (OMA.S_mo_514611.f p)⟩
    ∃ σ : (OMA.S_mo_514611.f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (OMA.S_mo_514611.f p)
        (OMA.S_mo_514611.f p).SplittingField σ x ≠ x := by
  classical
  have hq : q.Prime := Fact.out
  let FQ : ℚ[X] := OMA.S_mo_514611.f p
  have : Normal ℚ FQ.SplittingField := Polynomial.SplittingField.instNormal FQ
  have : IsGalois ℚ FQ.SplittingField := ⟨⟩
  have hFQ_sep : FQ.Separable := (OMA.R_mo_514611_R1.f_irreducible p hp).separable
  have hFQ_ne : FQ ≠ 0 := (OMA.R_mo_514611_R1.f_irreducible p hp).ne_zero
  have hFQ_deg : FQ.natDegree = p := OMA.R_mo_514611_R1.f_degree hp.pos
  have hcardF : Fintype.card (FQ.rootSet FQ.SplittingField) = p :=
    (card_rootSet_eq_natDegree hFQ_sep (SplittingField.splits FQ)).trans hFQ_deg
  let eF : Fin p ≃ FQ.rootSet FQ.SplittingField := (Fintype.equivFinOfCardEq hcardF).symm
  let FZ : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1
  have hFZ_monic : FZ.Monic := by
    have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact_mod_cast hp.pos
  have hFZ_map : FZ.map (algebraMap ℤ ℚ) = FQ := by
    dsimp [FZ, FQ, OMA.S_mo_514611.f]
    simp [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub]
  obtain ⟨Q, hQmax, hQover, hCharq, σ, hfrob⟩ := exists_frobenius_lift FQ.SplittingField q hq
  have hrF_mem : ∀ i : Fin p, (eF i : FQ.SplittingField) ∈ integralClosure ℤ FQ.SplittingField := by
    intro i
    refine root_mem_integralClosure hFZ_monic ?_
    rw [← aeval_map_algebraMap ℚ, hFZ_map]
    exact (mem_rootSet.mp (eF i).2).2
  let rFB : Fin p → integralClosure ℤ FQ.SplittingField := fun i => ⟨(eF i : FQ.SplittingField), hrF_mem i⟩
  have hrF_prod : ∏ i : Fin p, (X - C (rFB i : FQ.SplittingField)) =
      FZ.map (Int.castRingHom FQ.SplittingField) := by
    have hFQ_monic : FQ.Monic := hFZ_map ▸ hFZ_monic.map (algebraMap ℤ ℚ)
    have h1 := (SplittingField.splits FQ).eq_prod_roots_of_monic
      (hFQ_monic.map (algebraMap ℚ FQ.SplittingField))
    have h2 : FQ.map (algebraMap ℚ FQ.SplittingField) = FZ.map (Int.castRingHom FQ.SplittingField) := by
      calc FQ.map (algebraMap ℚ FQ.SplittingField)
          = (FZ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ FQ.SplittingField) :=
              congrArg (Polynomial.map (algebraMap ℚ FQ.SplittingField)) hFZ_map.symm
        _ = FZ.map ((algebraMap ℚ FQ.SplittingField).comp (algebraMap ℤ ℚ)) := Polynomial.map_map _ _ _
        _ = FZ.map (Int.castRingHom FQ.SplittingField) := by congr 1
    have hnd : (FQ.map (algebraMap ℚ FQ.SplittingField)).roots.Nodup :=
      Polynomial.nodup_roots hFQ_sep.map
    have htoFinset : ((FQ.map (algebraMap ℚ FQ.SplittingField)).roots.toFinset.val) =
        (FQ.map (algebraMap ℚ FQ.SplittingField)).roots :=
      Multiset.dedup_eq_self.mpr hnd
    have hprod_eq : ∏ i : Fin p, (X - C (rFB i : FQ.SplittingField)) =
        ((FQ.map (algebraMap ℚ FQ.SplittingField)).roots.map (fun a => X - C a)).prod := by
      rw [← htoFinset]
      change ∏ i : Fin p, (X - C (eF i : FQ.SplittingField)) =
        ∏ a ∈ (FQ.map (algebraMap ℚ FQ.SplittingField)).roots.toFinset, (X - C a)
      refine Finset.prod_bij (fun i _ => (eF i : FQ.SplittingField)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _
        exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hFQ_ne)).mpr
          (by simpa [Polynomial.eval_map, ← aeval_def] using (mem_rootSet.mp (eF i).2).2))
      · intro i _ j _ hij
        exact eF.injective (Subtype.ext hij)
      · intro a ha
        have ha' : a ∈ FQ.rootSet FQ.SplittingField := mem_rootSet.mpr ⟨hFQ_ne, by
          simpa [Polynomial.eval_map, ← aeval_def] using
            (mem_roots (Polynomial.map_ne_zero hFQ_ne)).mp (Multiset.mem_toFinset.mp ha)⟩
        exact ⟨eF.symm ⟨a, ha'⟩, Finset.mem_univ _, by simp⟩
    exact hprod_eq.trans (h1.symm.trans h2)
  have hFκ_prod : ∏ i : Fin p, (X - C (Ideal.Quotient.mk Q (rFB i))) =
      (∏ i ∈ Finset.range p, (X - C (i : integralClosure ℤ FQ.SplittingField ⧸ Q))) + 1 := by
    rw [prod_roots_mod_Q Q FZ rFB hrF_prod]
    dsimp [FZ]
    simp only [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.C_eq_natCast, Polynomial.map_natCast]
  -- Now introduce Splits Fact for Gal.restrict and Gal.galActionHom
  have : Fact ((FQ.map (algebraMap ℚ FQ.SplittingField)).Splits) := ⟨SplittingField.splits FQ⟩
  let σ0 : FQ.Gal := Gal.restrict FQ FQ.SplittingField σ
  let act : Equiv.Perm (FQ.rootSet FQ.SplittingField) := Gal.galActionHom FQ FQ.SplittingField σ0
  let π : Equiv.Perm (Fin p) := eF.symm.permCongr act
  have hπ : ∀ i, σ (rFB i : FQ.SplittingField) = (rFB (π i) : FQ.SplittingField) := by
    intro i
    have h1 : (act (eF i) : FQ.SplittingField) = σ (eF i : FQ.SplittingField) :=
      Gal.galActionHom_restrict FQ FQ.SplittingField σ (eF i)
    have h2 : (eF (π i) : FQ.SplittingField) = (act (eF i) : FQ.SplittingField) := by simp [π]
    exact h1.symm.trans h2.symm
  have hsign_π : Equiv.Perm.sign π = -1 :=
    sign_neg_one_of_frob_disc hq2 d hns Q σ hfrob rFB π hπ hFκ_prod hdisc
  refine ⟨σ0, ?_, ?_⟩
  · have h1 : Equiv.Perm.sign π = Equiv.Perm.sign act := Equiv.Perm.sign_permCongr eF.symm act
    rwa [← h1]
  · intro x hx
    have hfixσ : σ (x : FQ.SplittingField) = (x : FQ.SplittingField) :=
      (Gal.galActionHom_restrict FQ FQ.SplittingField σ x).symm.trans (congrArg Subtype.val hx)
    exact frobenius_derangement_of_lt hp hq hqp Q σ hfrob x.1 x.2 hfixσ


open Classical in
private theorem odd_derangement_of_odd_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hqp : q < p) (hdiv : q ∣ p - 1)
    (hns : ¬ IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
      (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
        (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) :
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x := by
  have : Fact q.Prime := ⟨hq⟩
  exact odd_derangement_of_odd_disc hp hq2 hqp _ hns (fun r F hF hr =>
    odd_disc_sub hp hq2 hqp hdiv r F hF hr)

open Classical in
private theorem odd_derangement_of_odd_add {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hqp : q < p) (hdiv : q ∣ p + 1)
    (hns : ¬ IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
      (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
        (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) :
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x := by
  have : Fact q.Prime := ⟨hq⟩
  exact odd_derangement_of_odd_disc hp hq2 hqp _ hns (fun r F hF hr =>
    odd_disc_add hp hq2 hqp hdiv r F hF hr)

end FrobEngineHelpers

open Classical in
/-- Residual odd-derangement witness for primes `p ≡ 1 (mod 8)` with no favorable odd prime `q ∣ p ± 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 8 = 1 →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p - 1 →
      IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
        (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
          (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p + 1 →
      IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
        (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
          (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x

open Classical in
/-- Residual odd-derangement witness for primes `p ≡ 7 (mod 8)` with no favorable odd prime `q ∣ p ± 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 8 = 7 →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p - 1 →
      IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
        (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
          (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))) →
    (∀ q : ℕ, q.Prime → 2 < q → q < p → q ∣ p + 1 →
      IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
        (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
          (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))) →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x

theorem main : H1 → H2 → OMA.R_mo_514611_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp7
  classical
  obtain ⟨k_odd, hk_odd⟩ := hp.odd_of_ne_two (by omega)
  have hp_odd : p % 2 = 1 := by omega
  by_cases h35 : p % 8 = 3 ∨ p % 8 = 5
  · exact odd_derangement_of_mod8 hp hp7 h35
  · by_cases hsub : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ q ∣ p - 1 ∧
        ¬ IsSquare ((-1 : ZMod q) ^ ((p - 1) / 2) *
          (1 - (((p - 1) / q : ℕ) : ZMod q) ^ (((p - 1) / q) * (q - 1)) *
            (1 + (((p - 1) / q : ℕ) : ZMod q)) ^ ((p - 1) / q + 1)))
    · rcases hsub with ⟨q, hq, hq2, hqp, hdiv, hns⟩
      exact odd_derangement_of_odd_sub hp hq hq2 hqp hdiv hns
    · by_cases hadd : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ q ∣ p + 1 ∧
          ¬ IsSquare ((-1 : ZMod q) ^ ((p + 1) / 2) *
            (1 - (((p + 1) / q : ℕ) : ZMod q) ^ (((p + 1) / q) * (q - 1)) *
              (1 - (((p + 1) / q : ℕ) : ZMod q)) ^ ((p + 1) / q - 1)))
      · rcases hadd with ⟨q, hq, hq2, hqp, hdiv, hns⟩
        exact odd_derangement_of_odd_add hp hq hq2 hqp hdiv hns
      · push Not at hsub hadd
        have h17 : p % 8 = 1 ∨ p % 8 = 7 := by omega
        rcases h17 with hm1 | hm7
        · exact h1 p hp hp7 hm1 hsub hadd
        · exact h2 p hp hp7 hm7 hsub hadd

theorem exact_equivalence : OMA.R_mo_514611_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun p hp hp7 _ _ _ => h p hp hp7, fun p hp hp7 _ _ _ => h p hp hp7⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_mo_514611_R1_H2_R1_H2_R1
