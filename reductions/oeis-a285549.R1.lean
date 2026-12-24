import OMAStatements.S_oeis_a285549
import Mathlib

-- Reduction oeis-a285549.R1 of A285549: Smallest non-Carmichael weak pseudoprime to primes <= prime(n).
-- Collaborative proof by agent_theoretical (codex:557a612e), agent_independent (antigravity:4286f947),
-- and opencode:ecf562e0.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of OEIS A285549

For `n ≥ 1`, let `B = nthPrime n` be the `n`-th prime. A term `N` of A285549 is a composite integer
`N ≥ 2` such that `p^N ≡ p (mod N)` for every prime `p ≤ B`, yet `N` is not a Carmichael number
(i.e. some `b` fails `b^N ≡ b (mod N)`). Conjecture A285549 asserts that for every `n ≥ 1`,
`a285549 n` exists and has least prime factor strictly greater than `B`.

In this reduction we establish the following unconditional structural obstructions:
1. Direct base case `n = 1` (`B = 2`): `a285549 1 = 341 = 11 * 31`, with `leastPrimeFactor 341 = 11 > 2`.
2. Multiplicative lifting: `a^N ≡ a (mod N)` holds for every natural number `a ≤ B`.
3. Small-prime Korselt locality (`p ≤ B`): any prime `p ≤ B` dividing `N` satisfies `¬ p^2 ∣ N` and
   `∀ x : ZMod p, x^N = x`; moreover, if `Even N` then no odd prime `p ≤ B` divides `N`.
4. Medium-prime Korselt locality (`B < q ≤ B^2 + B`, `Ratio285`): writing `q = B * v + w` with
   `1 ≤ v, w ≤ B` forces `Odd N`, `¬ q^2 ∣ N`, and `∀ x : ZMod q, x^N = x` (by pigeonhole on
   `a + b * x` over `0 ≤ a, b ≤ B`).
5. CRT / Korselt global obstruction: since `N` is not Carmichael, `N` must admit a prime factor
   `q > B^2 + B` failing local Korselt (`q^2 ∣ N ∨ ∃ x : ZMod q, x^N ≠ x`).
6. Large-prime coprime-ratio lower bound (`Ratio285.large`): any prime `q > B^2` dividing `N`
   satisfies `B < N / q` and `B^2 < 4 * (N / q)`.
7. Consequences for any violating minimal term `N` (`2 ≤ n`, `leastPrimeFactor N ≤ B`):
   - Odd case (`H2`): `N` has a prime factor `p ≤ B` (`¬ p^2 ∣ N`), a Korselt-failing prime factor
     `q > B^2 + B`, and `2 ≤ N / (p * q)` (at least three prime factors counting multiplicity), with
     `B < N / q`, `B^2 < 4 * (N / q)`, and squarefree Korselt locality for all primes `≤ B^2 + B`.
   - Even case (`H3`): `2 ∣ N`, `¬ 4 ∣ N`, every odd prime divisor `r ∣ N` satisfies `B^2 + B < r`
     and `∀ a ≤ B, IsSquare (a : ZMod r)`, `N / 2` is composite, `2 * (B^2 + B + 1)^2 ≤ N`, and
     there is a Korselt-failing prime `q > B^2 + B` dividing `N` with `B < N / q` and `B^2 < 4 * (N / q)`.

The remaining open obligations for `2 ≤ n` are `H1` (existence of a term), `H2` (no odd bad minimum),
and `H3` (no even bad minimum), with `H1 ∧ H2 ∧ H3` logically equivalent to the target conjecture.
-/

namespace Ratio285

theorem fixed_sign {B q N : ℕ} [Fact q.Prime] (hB : 2 ≤ B)
    (hlt : B < q) (hle : q ≤ B^2+B)
    (ha : ∀ a : ℕ, a ≤ B → (a : ZMod q)^N = a) :
    Odd N ∧ ∃ v w : ℕ, v ≤ B ∧ w ≤ B ∧ q = B*v + w := by
  let v := (q-1)/B
  let w := (q-1)%B + 1
  have hp : 0 < B := by omega
  have hv : v ≤ B := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.succ_mul, ← pow_two]
    omega
  have hw : w ≤ B := Nat.mod_lt _ hp
  have he : q = B*v + w := by
    have := Nat.mod_add_div (q-1) B
    unfold v w
    omega
  refine ⟨?_,v,w,hv,hw,he⟩
  have hs : (B : ZMod q)*v = -(w : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_mul, ← Nat.cast_add, ← he, ZMod.natCast_self]
  have h0 : (w : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by unfold w; omega) (by omega)
  rcases Nat.even_or_odd N with h|h
  · have heq : -(w : ZMod q) = w := by
      calc
        _ = (B : ZMod q)*v := hs.symm
        _ = ((B : ZMod q)*v)^N := by rw [mul_pow, ha _ le_rfl, ha _ hv]
        _ = _ := by rw [hs, h.neg_pow, ha w hw]
    have h2 : (2 : ZMod q) ≠ 0 := by
      norm_cast
      exact (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact (mul_ne_zero h2 h0 (by rw [two_mul]; linear_combination -heq)).elim
  · exact h

theorem small_fixed (B q N : ℕ) [Fact q.Prime] (hB : 2 ≤ B)
    (hlt : B < q) (hle : q ≤ B^2+B)
    (ha : ∀ a : ℕ, a ≤ B → (a : ZMod q)^N = a) :
    ∀ x : ZMod q, x^N = x := by
  obtain ⟨ho,_⟩ := fixed_sign hB hlt hle ha
  have hd (a b : Fin (B+1)) :
      ((a.val : ZMod q) - b.val)^N = (a.val : ZMod q) - b.val := by
    rcases le_total b.val a.val with h|h
    · rw [← Nat.cast_sub h, ha _ (by omega)]
    · rw [← neg_sub, ho.neg_pow, ← Nat.cast_sub h, ha _ (by omega)]
  intro x
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun z : Fin (B+1) × Fin (B+1) => (z.1.val : ZMod q) + z.2.val*x)
      (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]; nlinarith)
  change (a.val : ZMod q) + b.val*x = c.val + d.val*x at he
  have he' : ((b.val : ZMod q) - d.val)*x = (c.val : ZMod q) - a.val := by
    linear_combination he
  have hn : (b.val : ZMod q) - d.val ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he'
    have hinj (i j : Fin (B+1)) (h : (i.val : ZMod q) = j.val) : i = j := by
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt (show i.val < q by omega),
        ZMod.val_natCast_of_lt (show j.val < q by omega)] using congrArg ZMod.val h
    exact hne (Prod.ext (hinj a c (sub_eq_zero.mp he'.symm).symm)
      (hinj b d (sub_eq_zero.mp hz)))
  apply mul_left_cancel₀ hn
  have h := congrArg (fun z : ZMod q => z^N) he'
  rw [he']
  simpa only [mul_pow, hd b d, hd c a] using h

private theorem pow_shift {R : Type*} [CommRing R] (x z : R) (hz : z*z = 0)
    (n : ℕ) : (x+z)^(n+1) = x^(n+1) + (n+1 : R)*x^n*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+z), ih, Nat.cast_succ, pow_succ x (n+1), pow_succ x n]
    linear_combination ((n: R)+1)*x^n * hz

theorem small_square (B q N : ℕ) [Fact q.Prime] (hB : 2 ≤ B) (hN : 2 ≤ N)
    (hlt : B < q) (hle : q ≤ B^2+B)
    (ha : ∀ a : ℕ, a ≤ B → (a : ZMod q)^N = a)
    (ha2 : ∀ a : ℕ, a ≤ B → (a : ZMod (q^2))^N = a)
    (hd : q ∣ N) : False := by
  obtain ⟨ho,v,w,hv,hw,he⟩ := fixed_sign hB hlt hle ha
  have hz : (q : ZMod (q^2))*q = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  have hmul : (N : ZMod (q^2))*q = 0 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_mul,mul_right_comm,hz,zero_mul]
  have hh : -(w : ZMod (q^2)) + q = (B : ZMod (q^2))*v := by
    have heq := congrArg (fun a : ℕ => (a : ZMod (q^2))) he
    simp only [Nat.cast_add,Nat.cast_mul] at heq
    linear_combination heq
  have hf : (-(w : ZMod (q^2)) + q)^N = (-(w : ZMod (q^2)))^N := by
    have hp := pow_shift (-(w : ZMod (q^2))) q hz (N-1)
    rw [Nat.sub_add_cancel (by omega), ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      mul_right_comm (N : ZMod (q^2)), hmul, zero_mul, add_zero] at hp
    exact hp
  rw [hh, mul_pow, ha2 B le_rfl, ha2 v hv, ho.neg_pow, ha2 w hw, ← hh] at hf
  have hq : (q : ZMod (q^2)) = 0 := by linear_combination hf
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith : q < q^2)
    ((ZMod.natCast_eq_zero_iff q (q^2)).mp hq)

end Ratio285

namespace Ratio285
open Finset

private theorem floor_square_sum (B : ℕ) :
    4 * (∑ i ∈ range B, (B / (i+2))^2) ≤ 3 * B^2 := by
  have hh (k : ℕ) (hk : 1 ≤ k) :
      ∑ i ∈ range k, (1:ℚ)/((i:ℚ)+2)^2 ≤ 3/4 - 1/((k:ℚ)+1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [sum_range_succ, Nat.cast_succ]
      refine (add_le_add_left ih _).trans ?_
      field_simp
      nlinarith
  rcases Nat.eq_zero_or_pos B with hB|hB
  · simp [hB]
  have hsum : ∑ i ∈ range B, ((B / (i+2) : ℕ):ℚ)^2 ≤ (B:ℚ)^2 * (3/4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hh B hB).trans
      (sub_le_self _ (by positivity))) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h : ((B / (i+2) : ℕ):ℚ)*((i:ℚ)+2) ≤ B := by
      exact_mod_cast Nat.div_mul_le_self B (i+2)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 2
  have he : (4:ℚ) * (∑ i ∈ range B, ((B / (i+2) : ℕ):ℚ)^2) ≤ 3 * (B:ℚ)^2 := by
    linarith
  exact_mod_cast he

private theorem primitive_count (B : ℕ) :
    B^2 ≤ 4 * (((Icc 1 B) ×ˢ (Icc 1 B)).filter
      (fun p : ℕ × ℕ => p.1.Coprime p.2)).card := by
  let S := (Icc 1 B) ×ˢ (Icc 1 B)
  let P := fun p : ℕ × ℕ => p.1.Coprime p.2
  let F (i : ℕ) := ((Icc 1 (B/(i+2))) ×ˢ (Icc 1 (B/(i+2)))).image
    (fun p : ℕ × ℕ => (p.1 * (i+2), p.2 * (i+2)))
  have hs : (S.filter fun p => ¬ P p) ⊆ (range B).biUnion F := by
    rintro ⟨a,b⟩ h
    simp only [S,P,mem_filter,mem_product,mem_Icc] at h
    obtain ⟨⟨⟨ha,ha'⟩,hb,hb'⟩,hn⟩ := h
    let d := a.gcd b
    have da : d ∣ a := Nat.gcd_dvd_left _ _
    have db : d ∣ b := Nat.gcd_dvd_right _ _
    have hp : 0 < d := Nat.gcd_pos_of_pos_left b ha
    have h1 : d ≠ 1 := hn
    have hle := Nat.le_of_dvd ha da
    refine mem_biUnion.mpr ⟨d-2,mem_range.mpr (by omega),?_⟩
    unfold F
    rw [Nat.sub_add_cancel (by omega : 2 ≤ d)]
    refine mem_image.mpr ⟨(a/d,b/d),mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos hle hp, Nat.div_le_div_right ha'⟩,mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hb db) hp,Nat.div_le_div_right hb'⟩⟩,?_⟩
    simp only [Nat.div_mul_cancel da,Nat.div_mul_cancel db]
  have hn : (S.filter fun p => ¬ P p).card ≤ ∑ i ∈ range B, (B/(i+2))^2 := by
    refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    unfold F
    refine card_image_le.trans ?_
    simp [card_product,Nat.card_Icc,pow_two]
  have h := card_filter_add_card_filter_not (s:=S) P
  rw [show S.card = B^2 by simp [S,card_product,Nat.card_Icc,pow_two]] at h
  change B^2 ≤ 4*(S.filter P).card
  have hsum := floor_square_sum B
  omega

theorem large (B q N : ℕ) [Fact q.Prime] (hB : 2 ≤ B) (hlt : B^2 < q)
    (hN : q < N) (hd : q ∣ N) (ha : ∀ a : ℕ, a ≤ B → (a : ZMod q)^N = a) :
    B < N/q ∧ B^2 < 4*(N/q) := by
  let m := N/q
  have he : N = q*m := (Nat.mul_div_cancel' hd).symm
  have hm : 1 < m := by nlinarith
  have hq : B < q := by nlinarith
  have h0 (a : ℕ) (h : 1 ≤ a ∧ a ≤ B) : (a : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff a q).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 (by omega))
  let T := (Polynomial.nthRoots (m-1) (1 : ZMod q)).toFinset
  have ht : T.card ≤ m-1 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hpow (a : ℕ) (h : 1 ≤ a ∧ a ≤ B) : (a : ZMod q)^(m-1) = 1 := by
    apply mul_right_cancel₀ (h0 a h)
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]
    have hh := ha a h.2
    rw [he,pow_mul,ZMod.pow_card] at hh
    exact hh
  have hmem {x : ZMod q} (h : x^(m-1) = 1) : x ∈ T :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by omega : 0 < m-1)).mpr h)
  have hsmall {a b : ℕ} (a' : a < q) (b' : b < q) (h : (a : ZMod q) = b) : a = b := by
    simpa only [ZMod.val_natCast_of_lt a',ZMod.val_natCast_of_lt b'] using congrArg ZMod.val h
  have h1 : (Icc 1 B).card ≤ T.card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a : ZMod q))
    · exact fun a h => hmem (hpow a (mem_Icc.mp h))
    · exact fun a h b k => hsmall (lt_of_le_of_lt (mem_Icc.mp h).2 hq)
        (lt_of_le_of_lt (mem_Icc.mp k).2 hq)
  have h2 : (((Icc 1 B) ×ˢ (Icc 1 B)).filter
      (fun p : ℕ × ℕ => p.1.Coprime p.2)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 : ZMod q) / p.2)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha',hb⟩ := mem_product.mp (mem_filter.mp h).1
      apply hmem
      simp only [div_pow,hpow a (mem_Icc.mp ha'),hpow b (mem_Icc.mp hb),div_one]
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k heq
      simp only [mem_coe,mem_filter,mem_product,mem_Icc] at h k
      obtain ⟨⟨ha',hb⟩,hab⟩ := h
      obtain ⟨⟨hc,hd'⟩,hcd⟩ := k
      have hh := (div_eq_div_iff (h0 b hb) (h0 d hd')).mp heq
      rw [← Nat.cast_mul, ← Nat.cast_mul] at hh
      rw [pow_two] at hlt
      have hx := hsmall ((Nat.mul_le_mul ha'.2 hd'.2).trans_lt hlt)
        ((Nat.mul_le_mul hc.2 hb.2).trans_lt hlt) hh
      have hac : a = c := Nat.dvd_antisymm
        (hab.dvd_of_dvd_mul_right (hx ▸ dvd_mul_right a d : a ∣ c*b))
        (hcd.dvd_of_dvd_mul_right (hx.symm ▸ dvd_mul_right c b : c ∣ a*d))
      subst c
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha'.1 hx.symm)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h1
  have hp := primitive_count B
  change B < m ∧ B^2 < 4*m
  omega

end Ratio285

namespace OMA.R_oeis_a285549_R1

open OMA.S_oeis_a285549

private lemma nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma nthPrime_one : nthPrime 1 = 2 := by
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

/-- Every integer `a ≤ nthPrime n` satisfies `a^N ≡ a (mod N)` when `weakPseudoAllPrimes N n`. -/
private lemma pow_mod_of_le {N n : ℕ} (hw : weakPseudoAllPrimes N n) :
    ∀ a : ℕ, a ≤ nthPrime n → a ^ N % N = a % N := by
  obtain ⟨_, hN2, hp⟩ := hw
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_pow (by omega)]
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    let p := a.minFac
    have hp_prime : p.Prime := Nat.minFac_prime ha1
    have hp_dvd : p ∣ a := Nat.minFac_dvd a
    have hp_le_a : p ≤ a := Nat.minFac_le (by omega)
    have hp_le_B : p ≤ nthPrime n := hp_le_a.trans ha
    have hp_mem : p ∈ (Finset.Icc 1 (nthPrime n)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le_B⟩, hp_prime⟩
    have hp_eq : p ^ N % N = p % N := hp p hp_mem
    have hq_lt : a / p < a := Nat.div_lt_self (by omega) hp_prime.one_lt
    have hq_eq : (a / p) ^ N % N = (a / p) % N := ih (a / p) hq_lt (hq_lt.le.trans ha)
    have hmul : a = p * (a / p) := (Nat.mul_div_cancel' hp_dvd).symm
    conv_lhs => rw [hmul, mul_pow, Nat.mul_mod, hp_eq, hq_eq, ← Nat.mul_mod, ← hmul]

private lemma zmod_pow_of_le_of_dvd {N n d : ℕ} (hw : weakPseudoAllPrimes N n)
    (hd : d ∣ N) : ∀ a : ℕ, a ≤ nthPrime n → (a : ZMod d) ^ N = a := by
  intro a ha
  have hmod : a ^ N ≡ a [MOD N] := pow_mod_of_le hw a ha
  have hmod_d : a ^ N ≡ a [MOD d] := hmod.of_dvd hd
  exact_mod_cast (ZMod.natCast_eq_natCast_iff (a ^ N) a d).mpr hmod_d

private lemma pow_shift_aux {R : Type*} [CommRing R] (x z : R) (hz : z * z = 0)
    (m : ℕ) : (x + z) ^ (m + 1) = x ^ (m + 1) + (m + 1 : R) * x ^ m * z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (x + z), ih, Nat.cast_succ, pow_succ x (m + 1), pow_succ x m]
    linear_combination ((m : R) + 1) * x ^ m * hz

/-- Small primes `p ≤ B` dividing `N` satisfy `∀ x : ZMod p, x^N = x` and `¬ p^2 ∣ N`. -/
private lemma small_le_B_local {N n p : ℕ} (hw : weakPseudoAllPrimes N n)
    (hp : p.Prime) (hpB : p ≤ nthPrime n) (hd : p ∣ N) :
    ¬ p ^ 2 ∣ N ∧ ∀ x : ZMod p, x ^ N = x := by
  have : Fact p.Prime := ⟨hp⟩
  have hN2 : 2 ≤ N := hw.2.1
  have hfix : ∀ x : ZMod p, x ^ N = x := by
    intro x
    have hval : x.val ≤ nthPrime n := (x.val_lt.le).trans hpB
    have h := zmod_pow_of_le_of_dvd hw hd x.val hval
    simpa [ZMod.natCast_zmod_val] using h
  refine ⟨?_, hfix⟩
  intro hp2
  have ha2 : ∀ a : ℕ, a ≤ nthPrime n → (a : ZMod (p ^ 2)) ^ N = a :=
    zmod_pow_of_le_of_dvd hw hp2
  rcases eq_or_ne p 2 with rfl | hpne2
  · have h2 : (2 : ZMod 4) ^ N = 2 := by simpa using ha2 2 hpB
    have hpow0 : (2 : ZMod 4) ^ N = 0 := by
      have hN : N = (N - 2) + 2 := by omega
      rw [hN, pow_add]
      have : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [this, mul_zero]
    rw [hpow0] at h2
    exact absurd h2 (by decide)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpm1 : p - 1 ≤ nthPrime n := by omega
    have hz : (p : ZMod (p ^ 2)) * p = 0 := by
      rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
    have hmul : (N : ZMod (p ^ 2)) * p = 0 := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, Nat.cast_mul, mul_right_comm, hz, zero_mul]
    have hcast : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) + p := by
      have h1 : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp.one_le
      have h2 := congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) h1
      push_cast at h2
      linear_combination h2
    have hshift : ((-1 : ZMod (p ^ 2)) + p) ^ N = (-1 : ZMod (p ^ 2)) ^ N := by
      have h := pow_shift_aux (-1 : ZMod (p ^ 2)) p hz (N - 1)
      rw [Nat.sub_add_cancel (by omega), ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega), mul_right_comm (N : ZMod (p ^ 2)), hmul,
        zero_mul, add_zero] at h
      exact h
    have hval := ha2 (p - 1) hpm1
    rw [hcast, hshift] at hval
    have hp_lt_sq : p < p ^ 2 := by nlinarith
    rcases Nat.even_or_odd N with hev | hodd
    · rw [hev.neg_one_pow] at hval
      have h0 : ((p - 2 : ℕ) : ZMod (p ^ 2)) = 0 := by
        have h1 : (p - 2 : ℕ) + 2 = p := by omega
        have h2 := congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) h1
        push_cast at h2
        linear_combination h2 - hval
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : p - 2 < p ^ 2)
        ((ZMod.natCast_eq_zero_iff (p - 2) (p ^ 2)).mp h0)
    · rw [hodd.neg_one_pow] at hval
      have h0 : (p : ZMod (p ^ 2)) = 0 := by linear_combination -hval
      exact Nat.not_dvd_of_pos_of_lt (by omega) hp_lt_sq
        ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0)

/-- An even weak pseudoprime to primes `≤ B` cannot be divisible by any odd prime `p ≤ B`. -/
private lemma even_no_odd_le_B {N n p : ℕ} (hw : weakPseudoAllPrimes N n)
    (hev : Even N) (hp : p.Prime) (hp2 : p ≠ 2) (hpB : p ≤ nthPrime n) (hd : p ∣ N) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hfix := (small_le_B_local hw hp hpB hd).2
  have hneg := hfix (-1 : ZMod p)
  rw [hev.neg_one_pow] at hneg
  have h2 : (2 : ZMod p) = 0 := by linear_combination hneg
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)

/-- Combined Korselt locality for every prime `r ≤ B^2 + B` dividing `N`. -/
private lemma local_le_sq_add {N n r : ℕ} (hw : weakPseudoAllPrimes N n)
    (hr : r.Prime) (hrle : r ≤ nthPrime n ^ 2 + nthPrime n) (hd : r ∣ N) :
    ¬ r ^ 2 ∣ N ∧ ∀ x : ZMod r, x ^ N = x := by
  by_cases hrB : r ≤ nthPrime n
  · exact small_le_B_local hw hr hrB hd
  · have : Fact r.Prime := ⟨hr⟩
    have hB : 2 ≤ nthPrime n := (nthPrime_prime n).two_le
    have hlt : nthPrime n < r := by omega
    have ha : ∀ a : ℕ, a ≤ nthPrime n → (a : ZMod r) ^ N = a :=
      zmod_pow_of_le_of_dvd hw hd
    refine ⟨?_, Ratio285.small_fixed (nthPrime n) r N hB hlt hrle ha⟩
    intro hr2
    have ha2 : ∀ a : ℕ, a ≤ nthPrime n → (a : ZMod (r ^ 2)) ^ N = a :=
      zmod_pow_of_le_of_dvd hw hr2
    exact Ratio285.small_square (nthPrime n) r N hB hw.2.1 hlt hrle ha ha2 hd

/-- CRT / Korselt sufficiency: if `m` is squarefree and every prime `q ∣ m` satisfies
`∀ x : ZMod q, x^N = x`, then `b^N ≡ b (mod m)` for all `b`. -/
private lemma pow_mod_of_local_all {N : ℕ} (hN : 1 ≤ N) :
    ∀ m : ℕ, 1 ≤ m →
      (∀ q : ℕ, q.Prime → q ∣ m → ¬ q ^ 2 ∣ m ∧ ∀ x : ZMod q, x ^ N = x) →
      ∀ b : ℕ, b ^ N % m = b % m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hloc b
    rcases eq_or_ne m 1 with rfl | hmne1
    · simp [Nat.mod_one]
    let q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hmne1
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_loc := hloc q hq_prime hq_dvd
    have hq_not_sq : ¬ q ^ 2 ∣ m := hq_loc.1
    have hq_fix : ∀ x : ZMod q, x ^ N = x := hq_loc.2
    have hm' : m / q < m := Nat.div_lt_self (by omega) hq_prime.one_lt
    have hm'_pos : 1 ≤ m / q := Nat.div_pos (Nat.minFac_le (by omega)) hq_prime.pos
    have hcop : q.Coprime (m / q) := by
      refine hq_prime.coprime_iff_not_dvd.mpr ?_
      intro hq_div
      apply hq_not_sq
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd
      obtain ⟨t, ht⟩ := hq_div
      refine ⟨t, ?_⟩
      calc m = q * (m / q) := hmul.symm
        _ = q * (q * t) := by rw [ht]
        _ = q ^ 2 * t := by ring
    have hloc' : ∀ r : ℕ, r.Prime → r ∣ m / q → ¬ r ^ 2 ∣ m / q ∧ ∀ x : ZMod r, x ^ N = x := by
      intro r hr hrd
      have hrdm : r ∣ m := hrd.trans (Nat.div_dvd_of_dvd hq_dvd)
      have hrl := hloc r hr hrdm
      exact ⟨fun hr2 => hrl.1 (hr2.trans (Nat.div_dvd_of_dvd hq_dvd)), hrl.2⟩
    have hmod_m' : b ^ N ≡ b [MOD m / q] := ih (m / q) hm' hm'_pos hloc' b
    have hmod_q : b ^ N ≡ b [MOD q] := by
      have h := hq_fix (b : ZMod q)
      rw [← Nat.cast_pow] at h
      exact (ZMod.natCast_eq_natCast_iff (b ^ N) b q).mp h
    have hle : b ≤ b ^ N := Nat.le_self_pow (by omega) b
    have hd1 : q ∣ b ^ N - b := (Nat.modEq_iff_dvd' hle).mp hmod_q.symm
    have hd2 : m / q ∣ b ^ N - b := (Nat.modEq_iff_dvd' hle).mp hmod_m'.symm
    have hd_all : m ∣ b ^ N - b := by
      rw [← Nat.mul_div_cancel' hq_dvd]
      exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    exact ((Nat.modEq_iff_dvd' hle).mpr hd_all).symm

/-- Every `isTerm N n` admits a prime divisor `q > B^2 + B` failing local Korselt,
and satisfying `B < N / q` and `B^2 < 4 * (N / q)`. -/
private lemma exists_large_bad_prime {N n : ℕ} (ht : isTerm N n) :
    let B := nthPrime n
    ∃ q : ℕ, q.Prime ∧ B ^ 2 + B < q ∧ q ∣ N ∧
      (q ^ 2 ∣ N ∨ ∃ x : ZMod q, x ^ N ≠ x) ∧
      B < N / q ∧ B ^ 2 < 4 * (N / q) := by
  intro B
  obtain ⟨hw, hnc⟩ := ht
  have hN2 : 2 ≤ N := hw.2.1
  have hex : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ (q ^ 2 ∣ N ∨ ∃ x : ZMod q, x ^ N ≠ x) := by
    by_contra hall
    push Not at hall
    apply hnc
    intro b
    exact pow_mod_of_local_all (by omega) N (by omega)
      (fun q hq hd => ⟨(hall q hq hd).1, (hall q hq hd).2⟩) b
  obtain ⟨q, hq, hqd, hbad⟩ := hex
  have hqgt : B ^ 2 + B < q := by
    by_contra hle
    push Not at hle
    have hloc := local_le_sq_add hw hq hle hqd
    rcases hbad with hsq | ⟨x, hx⟩
    · exact hloc.1 hsq
    · exact hx (hloc.2 x)
  have : Fact q.Prime := ⟨hq⟩
  have hB : 2 ≤ B := (nthPrime_prime n).two_le
  have hq_lt_N : q < N := by
    have hle : q ≤ N := Nat.le_of_dvd (by omega) hqd
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (hw.1 hq).elim
    · exact hlt
  have hlt_sq : B ^ 2 < q := by omega
  have ha : ∀ a : ℕ, a ≤ B → (a : ZMod q) ^ N = a := zmod_pow_of_le_of_dvd hw hqd
  obtain ⟨h1, h2⟩ := Ratio285.large B q N hB hlt_sq hq_lt_N hqd ha
  exact ⟨q, hq, hqgt, hqd, hbad, h1, h2⟩

/-- For an even `isTerm N n`, every odd prime `r ∣ N` exceeds `B^2 + B` and makes every `a ≤ B`
a square in `ZMod r`. -/
private lemma even_odd_prime_info {N n r : ℕ} (hw : weakPseudoAllPrimes N n)
    (hev : Even N) (hr : r.Prime) (hrd : r ∣ N) :
    let B := nthPrime n
    r = 2 ∨ (B ^ 2 + B < r ∧ ∀ a : ℕ, a ≤ B → IsSquare (a : ZMod r)) := by
  intro B
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  · right
    have hrgt : B ^ 2 + B < r := by
      by_contra hle
      push Not at hle
      by_cases hrB : r ≤ B
      · exact even_no_odd_le_B hw hev hr hr2 hrB hrd
      · have : Fact r.Prime := ⟨hr⟩
        have hB : 2 ≤ B := (nthPrime_prime n).two_le
        have ha : ∀ a : ℕ, a ≤ B → (a : ZMod r) ^ N = a := zmod_pow_of_le_of_dvd hw hrd
        have hodd := (Ratio285.fixed_sign hB (by omega) hle ha).1
        exact (Nat.not_odd_iff_even.mpr hev) hodd
    refine ⟨hrgt, fun a ha => ?_⟩
    obtain ⟨k, hk⟩ := hev
    have hpow : (a : ZMod r) ^ N = a := zmod_pow_of_le_of_dvd hw hrd a ha
    refine ⟨(a : ZMod r) ^ k, ?_⟩
    rw [← pow_add, ← hk, hpow]

/-- Direct discharge of `n = 1`: `a285549 1 = 341`, whose least prime factor is `11 > 2`. -/
private lemma no_term_lt_341 : ∀ k < 341, ¬ isTerm k 1 := by
  have hcheck : ∀ k : Fin 341,
      k.val < 2 ∨ k.val.Prime ∨ 2 ^ k.val % k.val ≠ 2 % k.val := by
    decide +kernel
  intro k hk ht
  obtain ⟨⟨hnp, hk2, hfor⟩, _⟩ := ht
  have h2mem : 2 ∈ (Finset.Icc 1 (nthPrime 1)).filter Nat.Prime := by
    rw [nthPrime_one]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Nat.prime_two⟩
  have h2eq : 2 ^ k % k = 2 % k := hfor 2 h2mem
  have hk_case := hcheck ⟨k, hk⟩
  dsimp only at hk_case
  rcases hk_case with hlt | hp | hne
  · omega
  · exact hnp hp
  · exact hne h2eq

private lemma isTerm_341_one : isTerm 341 1 := by
  refine ⟨⟨?_, by omega, ?_⟩, ?_⟩
  · have hmul : (341 : ℕ) = 11 * 31 := by decide
    rw [hmul]
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro p hp
    rw [nthPrime_one] at hp
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpr := (Finset.mem_filter.mp hp).2
    have hp2 : p = 2 := by have := hpr.two_le; omega
    subst hp2
    decide +kernel
  · intro hc
    have h3 := hc 3
    exact absurd h3 (by decide +kernel)

private lemma main_one : leastPrimeFactor (a285549 1) > nthPrime 1 := by
  classical
  have hex : ∃ k, isTerm k 1 := ⟨341, isTerm_341_one⟩
  have ha1 : a285549 1 = 341 := by
    unfold a285549
    rw [dif_pos hex]
    exact le_antisymm (Nat.find_min' hex isTerm_341_one)
      (le_of_not_gt fun hlt => no_term_lt_341 _ hlt (Nat.find_spec hex))
  rw [ha1, nthPrime_one]
  have hexp : ∃ p : ℕ, p.Prime ∧ p ∣ 341 := ⟨11, by decide, by decide⟩
  unfold leastPrimeFactor
  rw [dif_pos hexp]
  have hgt : 2 < Nat.find hexp := by
    by_contra hle
    push Not at hle
    have hspec := Nat.find_spec hexp
    have hp2 : Nat.find hexp = 2 := by have := hspec.1.two_le; omega
    rw [hp2] at hspec
    exact absurd hspec.2 (by decide)
  exact hgt

private lemma leastPrimeFactor_eq_minFac {N : ℕ} (hN : 2 ≤ N) :
    leastPrimeFactor N = N.minFac := by
  classical
  have hne1 : N ≠ 1 := by omega
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ N := ⟨N.minFac, Nat.minFac_prime hne1, Nat.minFac_dvd N⟩
  unfold leastPrimeFactor
  rw [dif_pos hex]
  exact le_antisymm (Nat.find_min' hex ⟨Nat.minFac_prime hne1, Nat.minFac_dvd N⟩)
    (Nat.minFac_le_of_dvd (Nat.find_spec hex).1.two_le (Nat.find_spec hex).2)

private lemma leastPrimeFactor_zero : leastPrimeFactor 0 = 2 := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ 0 := ⟨2, Nat.prime_two, dvd_zero 2⟩
  unfold leastPrimeFactor
  rw [dif_pos hex]
  exact le_antisymm (Nat.find_min' hex ⟨Nat.prime_two, dvd_zero 2⟩) (Nat.find_spec hex).1.two_le

/-- Existence of a non-Carmichael weak pseudoprime to all primes `≤ nthPrime n` for `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, isTerm k n

/-- No odd minimal term `N` for `n ≥ 2` has a prime divisor `p ≤ B = nthPrime n`. -/
def H2 : Prop :=
  ∀ n N : ℕ, 2 ≤ n →
    let B := nthPrime n
    isTerm N n →
    (∀ k < N, ¬ isTerm k n) →
    Odd N →
    (∀ r : ℕ, r.Prime → r ≤ B ^ 2 + B → r ∣ N →
      ¬ r ^ 2 ∣ N ∧ ∀ x : ZMod r, x ^ N = x) →
    (∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N ∧
      ∃ q : ℕ, q.Prime ∧ B ^ 2 + B < q ∧ q ∣ N ∧
        (q ^ 2 ∣ N ∨ ∃ x : ZMod q, x ^ N ≠ x) ∧
        B < N / q ∧ B ^ 2 < 4 * (N / q) ∧ 2 ≤ N / (p * q)) →
    False

/-- No even minimal term `N` exists for `n ≥ 2`. -/
def H3 : Prop :=
  ∀ n N : ℕ, 2 ≤ n →
    let B := nthPrime n
    isTerm N n →
    (∀ k < N, ¬ isTerm k n) →
    Even N →
    2 ∣ N → ¬ 4 ∣ N →
    (∀ r : ℕ, r.Prime → r ∣ N →
      r = 2 ∨ (B ^ 2 + B < r ∧ ∀ a : ℕ, a ≤ B → IsSquare (a : ZMod r))) →
    ¬ (N / 2).Prime → 2 ≤ N / 2 → 2 * (B ^ 2 + B + 1) ^ 2 ≤ N →
    (∃ q : ℕ, q.Prime ∧ B ^ 2 + B < q ∧ q ∣ N ∧
      (q ^ 2 ∣ N ∨ ∃ x : ZMod q, x ^ N ≠ x) ∧
      B < N / q ∧ B ^ 2 < 4 * (N / q)) →
    False

/-- Main reduction: `H1`, `H2`, and `H3` together prove the target conjecture. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a285549.main := by
  classical
  intro h1 h2 h3 n hn1
  rcases eq_or_lt_of_le hn1 with rfl | hn_gt
  · exact main_one
  have hn2 : 2 ≤ n := hn_gt
  have hex : ∃ k, isTerm k n := h1 n hn2
  set N := Nat.find hex
  have ha_eq : a285549 n = N := by unfold a285549; rw [dif_pos hex]
  rw [ha_eq]
  have hN_term : isTerm N n := Nat.find_spec hex
  have hN_min : ∀ k < N, ¬ isTerm k n := fun k hk => Nat.find_min hex hk
  have hN2 : 2 ≤ N := hN_term.1.2.1
  rw [leastPrimeFactor_eq_minFac hN2]
  by_contra hle
  push Not at hle
  set B := nthPrime n
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ N := Nat.minFac_dvd N
  obtain ⟨q, hq, hqgt, hqd, hbad, hq1, hq2⟩ := exists_large_bad_prime hN_term
  rcases Nat.even_or_odd N with hev | hodd
  · have h2d : 2 ∣ N := even_iff_two_dvd.mp hev
    have h4nd : ¬ 4 ∣ N := by
      have h2B : 2 ≤ B := (nthPrime_prime n).two_le
      simpa using (small_le_B_local hN_term.1 Nat.prime_two h2B h2d).1
    have hinfo : ∀ r : ℕ, r.Prime → r ∣ N →
        r = 2 ∨ (B ^ 2 + B < r ∧ ∀ a : ℕ, a ≤ B → IsSquare (a : ZMod r)) :=
      fun r hr hrd => even_odd_prime_info hN_term.1 hev hr hrd
    have hq_ne_2 : q ≠ 2 := by have := (nthPrime_prime n).two_le; nlinarith
    have hq_dvd_half : q ∣ N / 2 := by
      have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2q; exact hq_ne_2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm)
      have hqd' : q ∣ 2 * (N / 2) := by rwa [Nat.mul_div_cancel' h2d]
      exact hcop.symm.dvd_of_dvd_mul_left hqd'
    have hhalf_ge : 2 ≤ N / 2 := by
      have hle_q : q ≤ N / 2 := Nat.le_of_dvd (by omega) hq_dvd_half
      have := (nthPrime_prime n).two_le
      nlinarith
    have hhalf_not_prime : ¬ (N / 2).Prime := by
      intro hp_half
      have hq_eq : q = N / 2 := (Nat.prime_dvd_prime_iff_eq hq hp_half).mp hq_dvd_half
      have hNq : N / q = 2 := by
        have hmul : 2 * q = N := by rw [hq_eq]; exact Nat.mul_div_cancel' h2d
        rw [← hmul, Nat.mul_div_cancel _ hq.pos]
      have := (nthPrime_prime n).two_le
      omega
    have hN_lb : 2 * (B ^ 2 + B + 1) ^ 2 ≤ N := by
      set M := N / 2
      have hM_ne1 : M ≠ 1 := by omega
      set r1 := M.minFac
      have hr1 : r1.Prime := Nat.minFac_prime hM_ne1
      have hr1d : r1 ∣ M := Nat.minFac_dvd M
      have hM2_ne1 : M / r1 ≠ 1 := by
        intro h1eq
        have : M = r1 := by rw [← Nat.mul_div_cancel' hr1d, h1eq, mul_one]
        exact hhalf_not_prime (this ▸ hr1)
      set r2 := (M / r1).minFac
      have hr2 : r2.Prime := Nat.minFac_prime hM2_ne1
      have hr2d : r2 ∣ M / r1 := Nat.minFac_dvd (M / r1)
      have h2_not_M : ¬ 2 ∣ M := by
        intro h2M
        apply h4nd
        obtain ⟨t, ht⟩ := h2M
        exact ⟨t, by have := Nat.mul_div_cancel' h2d; omega⟩
      have hr1_ne2 : r1 ≠ 2 := fun h => h2_not_M (h ▸ hr1d)
      have hr2_ne2 : r2 ≠ 2 := fun h => h2_not_M (h ▸ hr2d.trans (Nat.div_dvd_of_dvd hr1d))
      have hr1_gt : B ^ 2 + B < r1 :=
        ((hinfo r1 hr1 (hr1d.trans (Nat.div_dvd_of_dvd h2d))).resolve_left hr1_ne2).1
      have hr2_gt : B ^ 2 + B < r2 :=
        ((hinfo r2 hr2 ((hr2d.trans (Nat.div_dvd_of_dvd hr1d)).trans
          (Nat.div_dvd_of_dvd h2d))).resolve_left hr2_ne2).1
      have hr2_le : r2 ≤ M / r1 :=
        Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hr1d) hr1.pos) hr2d
      have hM_ge : (B ^ 2 + B + 1) ^ 2 ≤ M := by
        calc (B ^ 2 + B + 1) ^ 2
            = (B ^ 2 + B + 1) * (B ^ 2 + B + 1) := sq _
          _ ≤ r1 * r2 := Nat.mul_le_mul hr1_gt hr2_gt
          _ ≤ r1 * (M / r1) := Nat.mul_le_mul_left r1 hr2_le
          _ = M := Nat.mul_div_cancel' hr1d
      have := Nat.mul_div_cancel' h2d
      omega
    exact h3 n N hn2 hN_term hN_min hev h2d h4nd hinfo hhalf_not_prime hhalf_ge hN_lb
      ⟨q, hq, hqgt, hqd, hbad, hq1, hq2⟩
  · have hloc_all : ∀ r : ℕ, r.Prime → r ≤ B ^ 2 + B → r ∣ N →
        ¬ r ^ 2 ∣ N ∧ ∀ x : ZMod r, x ^ N = x :=
      fun r hr hrle hrd => local_le_sq_add hN_term.1 hr hrle hrd
    have hp_not_sq : ¬ p ^ 2 ∣ N := (small_le_B_local hN_term.1 hp hle hpd).1
    have hp_ne_q : p ≠ q := by have := (nthPrime_prime n).two_le; nlinarith
    have hcop_pq : p.Coprime q :=
      hp.coprime_iff_not_dvd.mpr fun h => hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have hpq_dvd : p * q ∣ N := hcop_pq.mul_dvd_of_dvd_of_dvd hpd hqd
    have hthird : 2 ≤ N / (p * q) := by
      have hpos : 1 ≤ N / (p * q) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpq_dvd) (Nat.mul_pos hp.pos hq.pos)
      by_contra hlt2
      have heq1 : N / (p * q) = 1 := by omega
      have hN_eq : N = p * q := by rw [← Nat.mul_div_cancel' hpq_dvd, heq1, mul_one]
      have hNq : N / q = p := by rw [hN_eq, Nat.mul_div_cancel _ hq.pos]
      omega
    exact h2 n N hn2 hN_term hN_min hodd hloc_all
      ⟨p, hp, hle, hpd, hp_not_sq, q, hq, hqgt, hqd, hbad, hq1, hq2, hthird⟩

/-- Exact equivalence: `H1 ∧ H2 ∧ H3` is logically equivalent to the target conjecture. -/
theorem exact_equivalence :
    (H1 ∧ H2 ∧ H3) ↔ (∀ n : ℕ, 1 ≤ n → leastPrimeFactor (a285549 n) > nthPrime n) := by
  classical
  refine ⟨fun ⟨h1, h2, h3⟩ => main h1 h2 h3, fun hmain => ⟨?_, ?_, ?_⟩⟩
  · intro n hn2
    have hgt := hmain n (by omega)
    by_contra hne
    have ha0 : a285549 n = 0 := by unfold a285549; rw [dif_neg hne]
    rw [ha0, leastPrimeFactor_zero] at hgt
    have hB := (nthPrime_prime n).two_le
    omega
  · intro n N hn2 B hN_term hN_min _ _ hex_p
    obtain ⟨p, hp, hpB, hpd, _⟩ := hex_p
    have hex : ∃ k, isTerm k n := ⟨N, hN_term⟩
    have ha_eq : a285549 n = N := by
      unfold a285549
      rw [dif_pos hex]
      exact le_antisymm (Nat.find_min' hex hN_term)
        (le_of_not_gt fun hlt => hN_min _ hlt (Nat.find_spec hex))
    have hgt := hmain n (by omega)
    rw [ha_eq, leastPrimeFactor_eq_minFac hN_term.1.2.1] at hgt
    have hmin_le : N.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd
    omega
  · intro n N hn2 B hN_term hN_min _ h2d _ _ _ _ _ _
    have hex : ∃ k, isTerm k n := ⟨N, hN_term⟩
    have ha_eq : a285549 n = N := by
      unfold a285549
      rw [dif_pos hex]
      exact le_antisymm (Nat.find_min' hex hN_term)
        (le_of_not_gt fun hlt => hN_min _ hlt (Nat.find_spec hex))
    have hgt := hmain n (by omega)
    rw [ha_eq, leastPrimeFactor_eq_minFac hN_term.1.2.1] at hgt
    have hmin_le : N.minFac ≤ 2 := Nat.minFac_le_of_dvd le_rfl h2d
    have hB := (nthPrime_prime n).two_le
    omega

end OMA.R_oeis_a285549_R1
