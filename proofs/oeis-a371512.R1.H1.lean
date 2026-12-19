import OMAReductions.R_oeis_a371512_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-!
# Digit sums of the least qualifying primes in bases 4 to 40

An allowed prime needs at least one more digit than the mandatory digits.
A witness beginning with 11 or 122 then forces the repeated digit in the
least qualifying prime, even if the witness itself is not least. In bases
congruent to 3 modulo 4, parity excludes repeating 1. Bases 4 and 6 are
checked separately.

The Lucas certificate verifier is adapted from our A399052 proof
(https://github.com/lefttosolve2/open-math-agents/pull/217787).
Every candidate prime and every bound used here is checked in Lean.
-/

namespace OMA.OeisA371512Proof

open OMA.S_oeis_a371512
open Finset

private def mandatory (b : ℕ) : Multiset ℕ := (Finset.Icc 1 (b - 2)).val

private theorem mandatory_card (b : ℕ) : (mandatory b).card = b - 2 := by
  simp [mandatory, Nat.card_Icc]

private theorem mandatory_sum_twice {b : ℕ} (hb : 3 < b) :
    (mandatory b).sum * 2 = (b - 1) * (b - 2) := by
  have hsum : (∑ i ∈ Finset.Icc 1 (b - 2), i) = (mandatory b).sum := by
    simp only [Finset.sum_eq_multiset_sum, Multiset.map_id', mandatory]
  rw [← hsum]
  rw [← show (∑ i ∈ Finset.range (b - 1), i) * 2 = (b - 1) * (b - 2) by
    rw [Finset.sum_range_id_mul_two]; congr 1]
  have he : Finset.range (b - 1) = insert 0 (Finset.Icc 1 (b - 2)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]
  simp

private theorem mandatory_sum {b : ℕ} (hb : 3 < b) :
    (mandatory b).sum = (b - 2) * (b - 1) / 2 := by
  have hs := mandatory_sum_twice hb
  rw [Nat.mul_comm (b - 2) (b - 1), ← hs]
  simp

private theorem decomposition {b p : ℕ} (hp : Good b p) :
    ∃ r : Multiset ℕ, (Nat.digits b p : Multiset ℕ) = mandatory b + r := by
  apply Multiset.le_iff_exists_add.mp
  apply (Multiset.le_iff_subset (Finset.Icc 1 (b - 2)).nodup).mpr
  intro d hd
  exact hp.2.1 d hd

private theorem positive_digit {b p d : ℕ} (hp : Good b p) (hd : d ∈ Nat.digits b p) :
    0 < d := by
  by_contra! h
  have h0 : d = 0 := by omega
  exact hp.2.2.1 (h0 ▸ hd)

private theorem full_length {b p : ℕ} (hb : 3 < b) (hp : Good b p)
    (hu : p < b ^ (b - 1)) :
    (Nat.digits b p).length = b - 1 ∧
      ∃ e : ℕ, (Nat.digits b p : Multiset ℕ) = mandatory b + {e} := by
  obtain ⟨r, hr⟩ := decomposition hp
  have hsize : (Nat.digits b p).length = b - 2 + r.card := by
    calc
      _ = (Nat.digits b p : Multiset ℕ).card := by simp
      _ = _ := by rw [hr, Multiset.card_add, mandatory_card]
  have hlen := (Nat.digits_length_le_iff (by omega : 1 < b) p).2 hu
  have hp_big : b ≤ p := by
    simpa using (Nat.lt_digits_length_iff (k := 1) (by omega : 1 < b) p).mp (by omega)
  have hrpos : 0 < r.card := by
    by_contra! h
    have hz : r = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hz, add_zero] at hr
    have hsum : (Nat.digits b p).sum = (mandatory b).sum :=
      congrArg Multiset.sum hr
    have hm1 : b % (b - 1) = 1 := by
      calc
        _ = (1 + (b - 1)) % (b - 1) := congrArg (· % (b - 1)) (by omega)
        _ = 1 % (b - 1) := Nat.add_mod_right _ _
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod : p ≡ (Nat.digits b p).sum [MOD b - 1] :=
      Nat.modEq_digits_sum _ _ hm1 _
    have hd : b - 1 ∣ 2 * p := by
      apply ((hmod.mul_left 2).dvd_iff (dvd_refl _)).2
      rw [hsum, mul_comm 2, mandatory_sum_twice hb]
      exact dvd_mul_right _ _
    have hcop : (b - 1).Coprime p :=
      (hp.1.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by omega : 0 < b - 1) h
        omega)).symm
    have := Nat.le_of_dvd (by decide : 0 < 2) (hcop.dvd_of_dvd_mul_right hd)
    omega
  obtain ⟨e, he⟩ := Multiset.card_eq_one.mp (by omega : r.card = 1)
  exact ⟨by omega, e, hr.trans (congrArg (mandatory b + ·) he)⟩

private theorem repeated_digit {b e d : ℕ} {l : List ℕ}
    (h : (l : Multiset ℕ) = mandatory b + {e}) (hd : 2 ≤ l.count d) : e = d := by
  have hbound := (Multiset.nodup_iff_count_le_one.mp (Finset.Icc 1 (b - 2)).nodup) d
  change Multiset.count d (mandatory b) ≤ 1 at hbound
  rw [← Multiset.coe_count] at hd
  by_contra hne
  rw [h, Multiset.count_add] at hd
  simp [Ne.symm hne] at hd
  omega

private theorem drop_value_lt {b p k t : ℕ}
    (hk : k ≤ (Nat.digits b p).length) (hp : p < t * b ^ k) :
    Nat.ofDigits b ((Nat.digits b p).drop k) < t := by
  have h := congrArg (Nat.ofDigits b) (List.take_append_drop k (Nat.digits b p))
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hk, Nat.ofDigits_digits] at h
  apply Nat.lt_of_mul_lt_mul_left (a := b ^ k)
  rw [mul_comm (b ^ k) t]
  exact (Nat.le_add_left _ _).trans_lt (h.trans_lt hp)

private theorem list_length_two (l : List ℕ) (h : l.length = 2) :
    ∃ x y, l = [y, x] := by
  rcases l with _ | ⟨y, _ | ⟨x, l⟩⟩ <;> simp_all

private theorem list_length_three (l : List ℕ) (h : l.length = 3) :
    ∃ x y z, l = [z, y, x] := by
  rcases l with _ | ⟨z, _ | ⟨y, _ | ⟨x, l⟩⟩⟩ <;> simp_all

private theorem exclude_extra_one {b p e : ℕ} (hb : 3 < b) (hb4 : b % 4 = 3)
    (hp : Good b p) (hp_big : b ≤ p)
    (he : (Nat.digits b p : Multiset ℕ) = mandatory b + {e}) : e ≠ 1 := by
  rintro rfl
  have hsum := congrArg Multiset.sum he
  simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_singleton] at hsum
  rw [mandatory_sum hb] at hsum
  let k := b / 4
  have hkb : b = 4 * k + 3 := by dsimp [k]; omega
  have hside : (b - 2) * (b - 1) / 2 = (4 * k + 1) * (2 * k + 1) := by
    rw [show b - 2 = 4 * k + 1 by omega, show b - 1 = (2 * k + 1) * 2 by omega,
      ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hd : 2 ∣ p := by
    apply (Nat.dvd_iff_dvd_digits_sum 2 b (by omega) p).2
    rw [hsum, hside]
    exact ⟨4*k^2 + 3*k + 1, by ring⟩
  have hh := ((Nat.dvd_prime hp.1).mp hd).resolve_left (by decide)
  omega

private def prefixBound (b : ℕ) : ℕ :=
  if b % 4 = 3 then (b^2 + 2*b + 3) * b^(b-4) else (b+2) * b^(b-3)

/-- The first two or three high digits force the uniquely repeated digit. -/
private theorem repeated_of_prefix {b p e : ℕ} (hb : 3 < b) (hp : Good b p)
    (hlen : (Nat.digits b p).length = b - 1) (hu : p < prefixBound b)
    (he : (Nat.digits b p : Multiset ℕ) = mandatory b + {e}) :
    e = if b % 4 = 3 then 2 else 1 := by
  have hp_big : b ≤ p := by
    simpa using (Nat.lt_digits_length_iff (k := 1) (by omega : 1 < b) p).mp (by omega)
  by_cases hb4 : b % 4 = 3
  · have hn1 := exclude_extra_one hb hb4 hp hp_big he
    simp only [prefixBound, if_pos hb4] at hu ⊢
    let l := Nat.digits b p
    have htail : (l.drop (b-4)).length = 3 := by
      rw [List.length_drop, show l.length = b - 1 from hlen]
      omega
    obtain ⟨x,y,z,hd⟩ := list_length_three _ htail
    have hs : List.Sublist [z,y,x] l := hd ▸ List.drop_sublist (b-4) l
    have hx : 0 < x := positive_digit hp (hs.subset (by simp))
    have hy : 0 < y := positive_digit hp (hs.subset (by simp))
    have hz : 0 < z := positive_digit hp (hs.subset (by simp))
    have hv := drop_value_lt (k := b-4) (by omega : b-4 ≤ (Nat.digits b p).length) hu
    change Nat.ofDigits b (l.drop (b-4)) < _ at hv
    rw [hd] at hv
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero] at hv
    rw [show z + b * (y + b * x) = z + b*y + b^2*x by ring] at hv
    have hx1 : x = 1 := by
      have hyb : b ≤ b*y := by
        simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ y)
      have hb2 : b+2 ≤ b^2 := by nlinarith
      by_contra hne
      have hxb := Nat.mul_le_mul_left (b^2) (by omega : 2 ≤ x)
      omega
    subst x
    have hy2 : 2 ≤ y := by
      by_contra! h
      have hy1 : y = 1 := by omega
      subst y
      apply hn1 (repeated_digit he ?_)
      have hsub : List.Sublist [1,1] [z,1,1] := List.Sublist.cons z (List.Sublist.refl _)
      exact (by decide : 2 ≤ ([1,1] : List ℕ).count 1).trans ((hsub.trans hs).count_le 1)
    have hz2 : 2 ≤ z := by
      by_contra! h
      have hz1 : z = 1 := by omega
      subst z
      apply hn1 (repeated_digit he ?_)
      have hsub : List.Sublist [1,1] [1,y,1] :=
        List.Sublist.cons_cons 1 (List.Sublist.cons y (List.Sublist.refl _))
      exact (by decide : 2 ≤ ([1,1] : List ℕ).count 1).trans ((hsub.trans hs).count_le 1)
    have hy_eq : y = 2 := by
      by_contra hne
      have hyb := Nat.mul_le_mul_left b (by omega : 3 ≤ y)
      omega
    have hz_eq : z = 2 := by
      have hyb := Nat.mul_le_mul_left b hy2
      omega
    subst y z
    apply repeated_digit he
    exact (by decide : 2 ≤ ([2, 2, 1] : List ℕ).count 2).trans (hs.count_le 2)
  · simp only [prefixBound, if_neg hb4] at hu ⊢
    let l := Nat.digits b p
    have htail : (l.drop (b-3)).length = 2 := by
      rw [List.length_drop, show l.length = b - 1 from hlen]
      omega
    obtain ⟨x,y,hd⟩ := list_length_two _ htail
    have hs : List.Sublist [y,x] l := hd ▸ List.drop_sublist (b-3) l
    have hx : 0 < x := positive_digit hp (hs.subset (by simp))
    have hy : 0 < y := positive_digit hp (hs.subset (by simp))
    have hv := drop_value_lt (k := b-3) (by omega : b-3 ≤ (Nat.digits b p).length) hu
    change Nat.ofDigits b (l.drop (b-3)) < _ at hv
    rw [hd] at hv
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero] at hv
    have hx1 : x = 1 := by
      by_contra hne
      have hxb := Nat.mul_le_mul_left b (by omega : 2 ≤ x)
      omega
    subst x
    have hy1 : y = 1 := by simp at hv; omega
    subst y
    apply repeated_digit he
    exact (by decide : 2 ≤ ([1,1] : List ℕ).count 1).trans (hs.count_le 1)

private theorem sum_of_witness {b w : ℕ} (hb : 3 < b) (hw : Good b w)
    (hwlen : w < b ^ (b-1)) (hwpref : w < prefixBound b) :
    (Nat.digits b (a b)).sum =
      (if b % 4 = 3 then 2 else 1) + (b - 2) * (b - 1) / 2 := by
  have hgood : Good b (a b) := Nat.sInf_mem (s := {v | Good b v}) ⟨w, hw⟩
  have hle : a b ≤ w := Nat.sInf_le (s := {v | Good b v}) hw
  obtain ⟨hlen, e, he⟩ := full_length hb hgood (hle.trans_lt hwlen)
  have hs := congrArg Multiset.sum he
  simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_singleton] at hs
  rw [hs, mandatory_sum hb, repeated_of_prefix hb hgood hlen (hle.trans_lt hwpref) he, add_comm]

/-- Repeated squaring. The fuel bounds the number of bits in the exponent. -/
private def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let t := modPow m a f (e / 2)
      ((t * t) % m * (if e % 2 = 1 then a else 1)) % m

private theorem modPow_correct (m a f e : ℕ) (h : e < 2 ^ f) :
    modPow m a f e = a ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [modPow, he]
  | succ f ih =>
    have h' : e / 2 < 2 ^ f := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using h)
    by_cases hz : e = 0
    · simp [modPow, hz]
    rw [modPow, if_neg hz, ih _ h']
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    by_cases he : e % 2 = 1
    · simp only [if_pos he, ← pow_add, ← pow_succ]
      rw [show e / 2 + e / 2 + 1 = e by omega]
    · simp only [if_neg he, mul_one, ← pow_add]
      rw [show e / 2 + e / 2 = e by omega]

private structure Row where
  p : ℕ
  a : ℕ
  factors : List ℕ

private def rowValid (known : List ℕ) (r : Row) : Bool :=
  decide (1 < r.p) && decide (r.p < 2 ^ 256) && decide (r.factors.prod = r.p - 1) &&
  decide (modPow r.p r.a 256 (r.p - 1) = 1) &&
  r.factors.all (fun q => known.contains q && decide (modPow r.p r.a 256 ((r.p - 1) / q) ≠ 1))

private theorem row_sound {known : List ℕ} (hknown : ∀ q ∈ known, q.Prime)
    {r : Row} (hr : rowValid known r = true) : r.p.Prime := by
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hr
  rcases hr with ⟨⟨⟨⟨hp, hbound⟩, hprod⟩, hfull⟩, htests⟩
  have hpw (e : ℕ) (he : e ≤ r.p) :
      ((r.a : ZMod r.p) ^ e = 1) ↔ modPow r.p r.a 256 e = 1 := by
    rw [modPow_correct _ _ _ _ (he.trans_lt hbound), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality r.p (r.a : ZMod r.p) ((hpw _ (by omega)).2 hfull)
  intro q hq hqd
  have hmem : q ∈ r.factors := by
    apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    · exact fun b hb => Nat.prime_iff.mp (hknown b (htests b hb).1)
    · rwa [hprod]
  intro htest
  exact (htests q hmem).2 ((hpw _ ((Nat.div_le_self _ _).trans (by omega))).1 htest)

private def valid (known : List ℕ) : List Row → Bool
  | [] => true
  | r :: rs => rowValid known r && valid (r.p :: known) rs

private theorem valid_sound {known : List ℕ} {rows : List Row}
    (hknown : ∀ p ∈ known, p.Prime) (h : valid known rows = true) :
    ∀ p ∈ rows.map Row.p ++ known, p.Prime := by
  induction rows generalizing known with
  | nil => simpa using hknown
  | cons r rs ih =>
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨hr, hrs⟩ := h
    have hp := row_sound hknown hr
    have hnext : ∀ p ∈ r.p :: known, p.Prime := by
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hmem
      · exact hp
      · exact hknown _ hmem
    intro p hmem
    apply ih hnext hrs p
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hmem ⊢
    tauto

/-- Check the digit restrictions on a list, without searching through all naturals. -/
private def digitTest (b : ℕ) (l : List ℕ) : Bool :=
  ((List.range (b - 2)).all fun i => decide (i + 1 ∈ l)) &&
  decide (0 ∉ l) && decide (b - 1 ∉ l)

private theorem digitTest_iff {b : ℕ} {l : List ℕ} :
    digitTest b l = true ↔
      (∀ d ∈ Finset.Icc 1 (b - 2), d ∈ l) ∧ 0 ∉ l ∧ b - 1 ∉ l := by
  simp only [digitTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hc, h0⟩, hb⟩
    refine ⟨fun d hd => ?_, h0, hb⟩
    simpa only [Nat.sub_add_cancel hd.1] using hc (d - 1) (by omega)
  · rintro ⟨hc, h0, hb⟩
    exact ⟨⟨fun i hi => hc (i + 1) ⟨by omega, by omega⟩, h0⟩, hb⟩

private theorem good_iff {b p : ℕ} :
    Good b p ↔ p.Prime ∧ digitTest b (Nat.digits b p) = true := by
  rw [digitTest_iff]
  rfl

private def small : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 227, 229, 241, 257, 263, 269, 271, 277, 281,
   293, 307, 311, 313, 337, 347, 353, 367, 379, 383, 389, 401, 443, 461,
   463, 479, 503, 521, 523, 557, 563, 569, 587, 601, 607, 619, 641, 643,
   647, 659, 701, 709, 769, 839, 853, 857, 877, 881, 929, 967, 971, 997]

private def block1 : List Row := [
  ⟨22481, 3, [2, 2, 2, 2, 5, 281]⟩,
  ⟨10891, 2, [2, 3, 3, 5, 11, 11]⟩,
  ⟨304949, 2, [2, 2, 7, 10891]⟩,
  ⟨5455573, 5, [2, 2, 3, 17, 47, 569]⟩,
  ⟨112345687, 3, [2, 3, 3, 73, 193, 443]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2831681057, 3, [2, 2, 2, 2, 2, 79, 557, 2011]⟩,
  ⟨1993, 5, [2, 2, 2, 3, 83]⟩,
  ⟨23917, 2, [2, 2, 3, 1993]⟩,
  ⟨8623, 3, [2, 3, 3, 479]⟩,
  ⟨68057976031, 6, [2, 3, 5, 11, 8623, 23917]⟩,
  ⟨70951, 6, [2, 3, 5, 5, 11, 43]⟩
]

private def known1 : List ℕ := (block1.map Row.p).reverse ++ small

private def block2 : List Row := [
  ⟨2393, 3, [2, 2, 2, 13, 23]⟩,
  ⟨33503, 5, [2, 7, 2393]⟩,
  ⟨1953952652167, 3, [2, 3, 137, 33503, 70951]⟩,
  ⟨10993, 7, [2, 2, 2, 2, 3, 229]⟩,
  ⟨45181231, 7, [2, 3, 5, 137, 10993]⟩,
  ⟨451812311, 11, [2, 5, 45181231]⟩,
  ⟨61390449569437, 5, [2, 2, 3, 13, 13, 67, 451812311]⟩,
  ⟨3163, 3, [2, 3, 17, 31]⟩,
  ⟨303649, 13, [2, 2, 2, 2, 2, 3, 3163]⟩,
  ⟨33757, 2, [2, 2, 3, 29, 97]⟩,
  ⟨8034167, 7, [2, 7, 17, 33757]⟩,
  ⟨305298347, 2, [2, 19, 8034167]⟩
]

private def known2 : List ℕ := (block2.map Row.p).reverse ++ known1

private def block3 : List Row := [
  ⟨2224884906436873, 5, [2, 2, 2, 3, 303649, 305298347]⟩,
  ⟨4877, 2, [2, 2, 23, 53]⟩,
  ⟨15808210261, 2, [2, 2, 3, 5, 89, 607, 4877]⟩,
  ⟨6781, 2, [2, 2, 3, 5, 113]⟩,
  ⟨81373, 2, [2, 2, 3, 6781]⟩,
  ⟨77181689614101181, 2, [2, 2, 3, 5, 81373, 15808210261]⟩,
  ⟨2591, 7, [2, 5, 7, 37]⟩,
  ⟨300557, 2, [2, 2, 29, 2591]⟩,
  ⟨94513, 5, [2, 2, 2, 2, 3, 11, 179]⟩,
  ⟨3579224511367, 3, [2, 3, 3, 7, 94513, 300557]⟩,
  ⟨3052505832274232281, 7, [2, 2, 2, 3, 3, 5, 23, 103, 3579224511367]⟩,
  ⟨1033, 5, [2, 2, 2, 3, 43]⟩
]

private def known3 : List ℕ := (block3.map Row.p).reverse ++ known2

private def block4 : List Row := [
  ⟨10331, 2, [2, 5, 1033]⟩,
  ⟨6073160999, 11, [2, 41, 67, 107, 10331]⟩,
  ⟨556819, 2, [2, 3, 17, 53, 103]⟩,
  ⟨129003238915759600789, 2, [2, 2, 3, 11, 17, 17, 556819, 6073160999]⟩,
  ⟨8329, 7, [2, 2, 2, 3, 347]⟩,
  ⟨15427, 2, [2, 3, 3, 857]⟩,
  ⟨10089259, 2, [2, 3, 109, 15427]⟩,
  ⟨1344535011377, 3, [2, 2, 2, 2, 8329, 10089259]⟩,
  ⟨72469, 6, [2, 2, 3, 3, 3, 11, 61]⟩,
  ⟨6090208982148446231753, 3, [2, 2, 2, 13, 601, 72469, 1344535011377]⟩,
  ⟨82721, 6, [2, 2, 2, 2, 2, 5, 11, 47]⟩,
  ⟨3989, 2, [2, 2, 997]⟩
]

private def known4 : List ℕ := (block4.map Row.p).reverse ++ known3

private def block5 : List Row := [
  ⟨191473, 5, [2, 2, 2, 2, 3, 3989]⟩,
  ⟨765893, 2, [2, 2, 191473]⟩,
  ⟨7001, 3, [2, 2, 2, 5, 5, 5, 7]⟩,
  ⟨2683, 2, [2, 3, 3, 149]⟩,
  ⟨276667213296398892309917, 2, [2, 2, 7, 19, 19, 23, 2683, 7001, 82721, 765893]⟩,
  ⟨4021, 2, [2, 2, 3, 5, 67]⟩,
  ⟨1231, 3, [2, 3, 5, 41]⟩,
  ⟨79197617, 3, [2, 2, 2, 2, 1231, 4021]⟩,
  ⟨466315568897, 3, [2, 2, 2, 2, 2, 2, 2, 2, 23, 79197617]⟩,
  ⟨10567, 6, [2, 3, 3, 587]⟩,
  ⟨317011, 2, [2, 3, 5, 10567]⟩,
  ⟨4159, 3, [2, 3, 3, 3, 7, 11]⟩
]

private def known5 : List ℕ := (block5.map Row.p).reverse ++ known4

private def block6 : List Row := [
  ⟨174679, 6, [2, 3, 7, 4159]⟩,
  ⟨1394404271394840499717423, 5, [2, 3, 3, 3, 174679, 317011, 466315568897]⟩,
  ⟨13944042713948404997174231, 47, [2, 5, 1394404271394840499717423]⟩,
  ⟨18191, 29, [2, 5, 17, 107]⟩,
  ⟨872990813, 2, [2, 2, 131, 643, 2591]⟩,
  ⟨431257461623, 5, [2, 13, 19, 872990813]⟩,
  ⟨1627, 3, [2, 3, 271]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨16447, 3, [2, 3, 2741]⟩,
  ⟨740620992951938939837380777, 5, [2, 2, 2, 3, 3, 7, 7, 1627, 16447, 18191, 431257461623]⟩,
  ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨51817, 10, [2, 2, 2, 3, 17, 127]⟩
]

private def known6 : List ℕ := (block6.map Row.p).reverse ++ known5

private def block7 : List Row := [
  ⟨7150747, 2, [2, 3, 23, 51817]⟩,
  ⟨941359, 3, [2, 3, 11, 17, 839]⟩,
  ⟨32006207, 5, [2, 17, 941359]⟩,
  ⟨457736577373259, 2, [2, 7150747, 32006207]⟩,
  ⟨33176747128013812321, 35, [2, 2, 2, 2, 2, 3, 5, 151, 457736577373259]⟩,
  ⟨729888436816303871063, 5, [2, 11, 33176747128013812321]⟩,
  ⟨43063455726360642840518295277, 2, [2, 2, 3, 37, 83, 1601, 729888436816303871063]⟩,
  ⟨33601, 29, [2, 2, 2, 2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨4003, 2, [2, 3, 23, 29]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨17489, 3, [2, 2, 2, 2, 1093]⟩,
  ⟨559649, 3, [2, 2, 2, 2, 2, 17489]⟩
]

private def known7 : List ℕ := (block7.map Row.p).reverse ++ known6

private def block8 : List Row := [
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨4421, 3, [2, 2, 5, 13, 17]⟩,
  ⟨24147503, 5, [2, 2731, 4421]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨854713, 5, [2, 2, 2, 3, 3, 3, 3, 1319]⟩,
  ⟨2429868728014633993666567283213, 2, [2, 2, 17, 23, 4003, 33601, 559649, 854713, 24147503]⟩,
  ⟨6230118857, 3, [2, 2, 2, 13, 31, 61, 79, 401]⟩,
  ⟨34033, 7, [2, 2, 2, 2, 3, 709]⟩,
  ⟨25645351, 3, [2, 3, 5, 5, 17, 89, 113]⟩,
  ⟨4564872479, 13, [2, 89, 25645351]⟩,
  ⟨950780587076178841, 7, [2, 2, 2, 3, 3, 5, 17, 34033, 4564872479]⟩,
  ⟨283332614948701294619, 2, [2, 149, 950780587076178841]⟩
]

private def known8 : List ℕ := (block8.map Row.p).reverse ++ known7

private def block9 : List Row := [
  ⟨148276452844382017954356140560573, 2, [2, 2, 3, 7, 6230118857, 283332614948701294619]⟩,
  ⟨33479, 17, [2, 19, 881]⟩,
  ⟨66959, 7, [2, 33479]⟩,
  ⟨191770577, 3, [2, 2, 2, 2, 179, 66959]⟩,
  ⟨4986035003, 2, [2, 13, 191770577]⟩,
  ⟨2539, 2, [2, 3, 3, 3, 47]⟩,
  ⟨3389, 3, [2, 2, 7, 11, 11]⟩,
  ⟨4951, 6, [2, 3, 3, 5, 5, 11]⟩,
  ⟨89119, 6, [2, 3, 3, 4951]⟩,
  ⟨243855016601983, 3, [2, 3, 53, 2539, 3389, 89119]⟩,
  ⟨42284459878783852201, 7, [2, 2, 2, 3, 5, 5, 17, 17, 243855016601983]⟩,
  ⟨9550680405847013713785015999615901, 13, [2, 2, 3, 5, 5, 151, 4986035003, 42284459878783852201]⟩
]

private def known9 : List ℕ := (block9.map Row.p).reverse ++ known8

private def block10 : List Row := [
  ⟨6037, 5, [2, 2, 3, 503]⟩,
  ⟨362221, 6, [2, 2, 3, 5, 6037]⟩,
  ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩,
  ⟨5275663, 3, [2, 3, 7, 59, 2129]⟩,
  ⟨139439, 11, [2, 13, 31, 173]⟩,
  ⟨278879, 17, [2, 139439]⟩,
  ⟨256001262189199, 3, [2, 3, 29, 278879, 5275663]⟩,
  ⟨94219, 3, [2, 3, 41, 383]⟩,
  ⟨5464703, 5, [2, 29, 94219]⟩,
  ⟨142082279, 11, [2, 13, 5464703]⟩,
  ⟨436478913104615077254253, 2, [2, 2, 3, 142082279, 256001262189199]⟩,
  ⟨93406487404387626532410143, 5, [2, 107, 436478913104615077254253]⟩
]

private def known10 : List ℕ := (block10.map Row.p).reverse ++ known9

private def block11 : List Row := [
  ⟨655089866649215016883937554400009287, 3, [2, 3, 7, 461, 362221, 93406487404387626532410143]⟩,
  ⟨19433, 3, [2, 2, 2, 7, 347]⟩,
  ⟨5233, 10, [2, 2, 2, 2, 3, 109]⟩,
  ⟨1597, 11, [2, 2, 3, 7, 19]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨641851029814273, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 1087, 1597, 5233]⟩,
  ⟨3499, 2, [2, 3, 11, 53]⟩,
  ⟨167953, 5, [2, 2, 2, 2, 3, 3499]⟩,
  ⟨257639903, 5, [2, 13, 59, 167953]⟩,
  ⟨581046726972548070510263226149, 3, [2, 2, 7, 7, 7, 13, 197, 257639903, 641851029814273]⟩,
  ⟨43901278303961263631630475224353674097, 10, [2, 2, 2, 2, 3, 3, 3, 3, 3, 19433, 581046726972548070510263226149]⟩,
  ⟨6067, 2, [2, 3, 3, 337]⟩
]

private def known11 : List ℕ := (block11.map Row.p).reverse ++ known10

private def block12 : List Row := [
  ⟨42330854411, 2, [2, 5, 13, 191, 281, 6067]⟩,
  ⟨99083, 2, [2, 107, 463]⟩,
  ⟨268433155046727233, 3, [2, 2, 2, 2, 2, 2, 99083, 42330854411]⟩,
  ⟨1433, 3, [2, 2, 2, 179]⟩,
  ⟨152442541, 6, [2, 2, 3, 3, 3, 5, 197, 1433]⟩,
  ⟨6133, 5, [2, 2, 3, 7, 73]⟩,
  ⟨197666591, 11, [2, 5, 11, 293, 6133]⟩,
  ⟨3204833152744904158551653129502546989123, 7, [2, 7, 7, 13, 311, 152442541, 197666591, 268433155046727233]⟩,
  ⟨152819, 2, [2, 109, 701]⟩,
  ⟨305639, 11, [2, 152819]⟩,
  ⟨611279, 7, [2, 305639]⟩,
  ⟨6277, 2, [2, 2, 3, 523]⟩
]

private def known12 : List ℕ := (block12.map Row.p).reverse ++ known11

private def block13 : List Row := [
  ⟨37330693, 2, [2, 2, 3, 7, 521, 853]⟩,
  ⟨597291089, 3, [2, 2, 2, 2, 37330693]⟩,
  ⟨914783, 5, [2, 11, 43, 967]⟩,
  ⟨3278350405612123, 3, [2, 3, 914783, 597291089]⟩,
  ⟨509881838584853490191, 7, [2, 5, 103, 151, 3278350405612123]⟩,
  ⟨11633248262454383279746411874531, 2, [2, 5, 43, 79, 107, 6277, 509881838584853490191]⟩,
  ⟨139598979149452599356956942494373, 2, [2, 2, 3, 11633248262454383279746411874531]⟩,
  ⟨237569645461387087582782451457233647258529, 13, [2, 2, 2, 2, 2, 3, 29, 611279, 139598979149452599356956942494373]⟩,
  ⟨4368131, 2, [2, 5, 13, 33601]⟩,
  ⟨6823, 3, [2, 3, 3, 379]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨26017, 5, [2, 2, 2, 2, 2, 3, 271]⟩
]

private def known13 : List ℕ := (block13.map Row.p).reverse ++ known12

private def block14 : List Row := [
  ⟨632510077, 2, [2, 2, 3, 11, 11, 19, 101, 227]⟩,
  ⟨3645731314783569097, 10, [2, 2, 2, 3, 3, 17, 181, 26017, 632510077]⟩,
  ⟨131246327332208487493, 2, [2, 2, 3, 3, 3645731314783569097]⟩,
  ⟨787477963993250924959, 3, [2, 3, 131246327332208487493]⟩,
  ⟨207482306319754926171392844313, 5, [2, 2, 2, 3, 1609, 6823, 787477963993250924959]⟩,
  ⟨4051, 10, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨18952083650532815710729972718343892350451787, 2, [2, 29, 89, 4051, 4368131, 207482306319754926171392844313]⟩,
  ⟨4201, 11, [2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨196556389, 2, [2, 2, 3, 7, 557, 4201]⟩,
  ⟨3011, 2, [2, 5, 7, 43]⟩,
  ⟨1360973, 2, [2, 2, 113, 3011]⟩,
  ⟨5827, 2, [2, 3, 971]⟩
]

private def known14 : List ℕ := (block14.map Row.p).reverse ++ known13

private def block15 : List Row := [
  ⟨590822839, 3, [2, 3, 3, 43, 131, 5827]⟩,
  ⟨1190771213939498970750686839417, 5, [2, 2, 2, 3, 3, 269, 389, 1360973, 196556389, 590822839]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨3023, 5, [2, 1511]⟩,
  ⟨42323, 2, [2, 7, 3023]⟩,
  ⟨4655531, 2, [2, 5, 11, 42323]⟩,
  ⟨9311063, 5, [2, 4655531]⟩,
  ⟨7151, 7, [2, 5, 5, 11, 13]⟩,
  ⟨14303, 5, [2, 7151]⟩,
  ⟨28607, 5, [2, 14303]⟩,
  ⟨1514196796858757732520932044036579796882680679, 11, [2, 7, 11, 31, 28607, 9311063, 1190771213939498970750686839417]⟩,
  ⟨2521, 17, [2, 2, 2, 3, 3, 5, 7]⟩
]

private def known15 : List ℕ := (block15.map Row.p).reverse ++ known14

private def block16 : List Row := [
  ⟨18749, 2, [2, 2, 43, 109]⟩,
  ⟨149993, 3, [2, 2, 2, 18749]⟩,
  ⟨40498111, 6, [2, 3, 3, 3, 5, 149993]⟩,
  ⟨9188616404791, 3, [2, 3, 3, 5, 2521, 40498111]⟩,
  ⟨1102633968574921, 7, [2, 2, 2, 3, 5, 9188616404791]⟩,
  ⟨17501293034052975591461, 3, [2, 2, 5, 37, 89, 241, 1102633968574921]⟩,
  ⟨1699829, 2, [2, 2, 13, 97, 337]⟩,
  ⟨3399659, 2, [2, 1699829]⟩,
  ⟨5527, 5, [2, 3, 3, 307]⟩,
  ⟨718511, 17, [2, 5, 13, 5527]⟩,
  ⟨18681287, 5, [2, 13, 718511]⟩,
  ⟨896701777, 7, [2, 2, 2, 2, 3, 18681287]⟩
]

private def known16 : List ℕ := (block16.map Row.p).reverse ++ known15

private def block17 : List Row := [
  ⟨2389, 2, [2, 2, 3, 199]⟩,
  ⟨272347, 5, [2, 3, 19, 2389]⟩,
  ⟨143799217, 10, [2, 2, 2, 2, 3, 11, 272347]⟩,
  ⟨122752410319577948780694709903178647544044441457, 3, [2, 2, 2, 2, 3399659, 143799217, 896701777, 17501293034052975591461]⟩,
  ⟨19104361, 14, [2, 2, 2, 3, 5, 11, 41, 353]⟩,
  ⟨135719, 31, [2, 11, 31, 199]⟩,
  ⟨2442943, 3, [2, 3, 3, 135719]⟩,
  ⟨14657659, 2, [2, 3, 2442943]⟩,
  ⟨87732458014734558499, 2, [2, 3, 11, 47, 101, 14657659, 19104361]⟩,
  ⟨31541, 3, [2, 2, 5, 19, 83]⟩,
  ⟨178909, 7, [2, 2, 3, 17, 877]⟩,
  ⟨5787386075869537500033519452275391, 7, [2, 5, 7, 167, 31541, 178909, 87732458014734558499]⟩
]

private def known17 : List ℕ := (block17.map Row.p).reverse ++ known16

private def block18 : List Row := [
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨16217, 3, [2, 2, 2, 2027]⟩,
  ⟨18390079, 7, [2, 3, 3, 3, 3, 7, 16217]⟩,
  ⟨73560317, 2, [2, 2, 18390079]⟩,
  ⟨441361903, 11, [2, 3, 73560317]⟩,
  ⟨10601, 3, [2, 2, 2, 5, 5, 53]⟩,
  ⟨63607, 3, [2, 3, 10601]⟩,
  ⟨10723242978837913302076015034121379403802061856527, 3, [2, 3, 11, 63607, 441361903, 5787386075869537500033519452275391]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨524893, 5, [2, 2, 3, 17, 31, 83]⟩,
  ⟨6298717, 2, [2, 2, 3, 524893]⟩
]

private def known18 : List ℕ := (block18.map Row.p).reverse ++ known17

private def block19 : List Row := [
  ⟨29059, 2, [2, 3, 29, 167]⟩,
  ⟨5521211, 2, [2, 5, 19, 29059]⟩,
  ⟨33127267, 5, [2, 3, 5521211]⟩,
  ⟨213557, 2, [2, 2, 7, 29, 263]⟩,
  ⟨1708457, 3, [2, 2, 2, 213557]⟩,
  ⟨28477, 2, [2, 2, 3, 3, 7, 113]⟩,
  ⟨3588103, 3, [2, 3, 3, 7, 28477]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨3398761, 13, [2, 2, 2, 3, 3, 3, 3, 5, 1049]⟩,
  ⟨4170725752810987, 3, [2, 3, 3, 19, 3398761, 3588103]⟩,
  ⟨1549, 2, [2, 2, 3, 3, 43]⟩,
  ⟨415133, 2, [2, 2, 67, 1549]⟩
]

private def known19 : List ℕ := (block19.map Row.p).reverse ++ known18

private def block20 : List Row := [
  ⟨78197243384318033221705409627152426903, 3, [2, 3, 7, 19, 415133, 1708457, 33127267, 4170725752810987]⟩,
  ⟨4066256655984537727528681300611926198957, 2, [2, 2, 13, 78197243384318033221705409627152426903]⟩,
  ⟨952978734824765397876949561904933909818326106592153, 3, [2, 2, 2, 4651, 6298717, 4066256655984537727528681300611926198957]⟩,
  ⟨14629, 2, [2, 2, 3, 23, 53]⟩,
  ⟨2633221, 2, [2, 2, 3, 3, 5, 14629]⟩,
  ⟨2377, 5, [2, 2, 2, 3, 3, 3, 11]⟩,
  ⟨8053, 2, [2, 2, 3, 11, 61]⟩,
  ⟨2303159, 11, [2, 11, 13, 8053]⟩,
  ⟨4606319, 7, [2, 2303159]⟩,
  ⟨9212639, 7, [2, 4606319]⟩,
  ⟨31451949547, 5, [2, 3, 569, 9212639]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩
]

private def known20 : List ℕ := (block20.map Row.p).reverse ++ known19

private def block21 : List Row := [
  ⟨87613, 2, [2, 2, 3, 7, 7, 149]⟩,
  ⟨21426321717811755601481509, 6, [2, 2, 3, 13, 13, 1613, 2377, 87613, 31451949547]⟩,
  ⟨26954312721007188546663738323, 2, [2, 17, 37, 21426321717811755601481509]⟩,
  ⟨16744066501071047755831046617387483037973479, 11, [2, 13, 13, 13, 53, 1013, 2633221, 26954312721007188546663738323]⟩,
  ⟨6833, 3, [2, 2, 2, 2, 7, 61]⟩,
  ⟨3517, 2, [2, 2, 3, 293]⟩,
  ⟨84501423282191066882417921972693066582484042606909991, 3, [2, 3, 5, 7, 3517, 6833, 16744066501071047755831046617387483037973479]⟩,
  ⟨14797, 2, [2, 2, 3, 3, 3, 137]⟩,
  ⟨7516877, 2, [2, 2, 127, 14797]⟩,
  ⟨360810097, 13, [2, 2, 2, 2, 3, 7516877]⟩,
  ⟨2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩
]

private def known21 : List ℕ := (block21.map Row.p).reverse ++ known20

private def block22 : List Row := [
  ⟨502564889, 3, [2, 2, 2, 7, 2593, 3461]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨16699, 3, [2, 3, 11, 11, 23]⟩,
  ⟨1387532768231, 7, [2, 5, 7, 7, 151, 1123, 16699]⟩,
  ⟨4025631867013454333962227229169, 3, [2, 2, 2, 2, 360810097, 502564889, 1387532768231]⟩,
  ⟨1543, 5, [2, 3, 257]⟩,
  ⟨2024417, 3, [2, 2, 2, 2, 2, 41, 1543]⟩,
  ⟨48897345523942657094380860963555716839, 7, [2, 3, 2024417, 4025631867013454333962227229169]⟩,
  ⟨75641, 3, [2, 2, 2, 5, 31, 61]⟩,
  ⟨453847, 3, [2, 3, 75641]⟩,
  ⟨1479312958843160174266935950577753248872507335781, 18, [2, 2, 3, 5, 11, 101, 453847, 48897345523942657094380860963555716839]⟩,
  ⟨7477, 2, [2, 2, 3, 7, 89]⟩
]

private def known22 : List ℕ := (block22.map Row.p).reverse ++ known21

private def block23 : List Row := [
  ⟨74771, 2, [2, 5, 7477]⟩,
  ⟨149543, 5, [2, 74771]⟩,
  ⟨299087, 5, [2, 149543]⟩,
  ⟨7963978948587436446737551307708072747019568827661175047, 3, [2, 3, 3, 299087, 1479312958843160174266935950577753248872507335781]⟩,
  ⟨2857, 11, [2, 2, 2, 3, 7, 17]⟩,
  ⟨240466261801, 7, [2, 2, 2, 3, 5, 5, 151, 929, 2857]⟩,
  ⟨7691, 2, [2, 5, 769]⟩,
  ⟨8689, 13, [2, 2, 2, 2, 3, 181]⟩,
  ⟨20957869, 2, [2, 2, 3, 3, 67, 8689]⟩,
  ⟨20333, 3, [2, 2, 13, 17, 23]⟩,
  ⟨9857, 5, [2, 2, 2, 2, 2, 2, 2, 7, 11]⟩,
  ⟨1123699, 2, [2, 3, 19, 9857]⟩
]

private def known23 : List ℕ := (block23.map Row.p).reverse ++ known22

private def block24 : List Row := [
  ⟨4663, 3, [2, 3, 3, 7, 37]⟩,
  ⟨2200924493407204819, 2, [2, 3, 11, 313, 4663, 20333, 1123699]⟩,
  ⟨385988118587669296931185309649, 3, [2, 2, 2, 2, 523, 20957869, 2200924493407204819]⟩,
  ⟨4987, 2, [2, 3, 3, 277]⟩,
  ⟨3073875121932854563234677105060190145021791, 3, [2, 3, 3, 3, 5, 769, 4987, 7691, 385988118587669296931185309649]⟩,
  ⟨765773137167600920237705079616400226025573556908318192277, 2, [2, 2, 7, 37, 240466261801, 3073875121932854563234677105060190145021791]⟩,
  ⟨4733, 5, [2, 2, 7, 13, 13]⟩,
  ⟨87701, 2, [2, 2, 5, 5, 877]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨182242679, 11, [2, 1039, 87701]⟩,
  ⟨767970649307, 2, [2, 7, 7, 43, 182242679]⟩,
  ⟨148986305965559, 29, [2, 97, 767970649307]⟩
]

private def known24 : List ℕ := (block24.map Row.p).reverse ++ known23

private def block25 : List Row := [
  ⟨3259, 3, [2, 3, 3, 181]⟩,
  ⟨642055591, 3, [2, 3, 3, 5, 11, 199, 3259]⟩,
  ⟨191314981455247618780739, 2, [2, 642055591, 148986305965559]⟩,
  ⟨16070458442240799977582077, 2, [2, 2, 3, 7, 191314981455247618780739]⟩,
  ⟨4252404008401338082067993394971, 2, [2, 5, 47, 563, 16070458442240799977582077]⟩,
  ⟨2849389, 2, [2, 2, 3, 367, 647]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨19032147761838367213262168797244888875414871, 7, [2, 5, 7, 19, 1181, 2849389, 4252404008401338082067993394971]⟩,
  ⟨26893, 5, [2, 2, 3, 3, 3, 3, 83]⟩,
  ⟨430289, 3, [2, 2, 2, 2, 26893]⟩,
  ⟨532697783, 5, [2, 619, 430289]⟩,
  ⟨1065395567, 5, [2, 532697783]⟩
]

private def known25 : List ℕ := (block25.map Row.p).reverse ++ known24

private def block26 : List Row := [
  ⟨77927585430529643098151898058051505260536930063065419714973, 2, [2, 2, 7, 29, 4733, 1065395567, 19032147761838367213262168797244888875414871]⟩,
  ⟨8837, 2, [2, 2, 47, 47]⟩,
  ⟨123719, 7, [2, 7, 8837]⟩,
  ⟨29581, 10, [2, 2, 3, 5, 17, 29]⟩,
  ⟨1300380761, 6, [2, 2, 2, 5, 7, 157, 29581]⟩,
  ⟨34981, 2, [2, 2, 3, 5, 11, 53]⟩,
  ⟨2477, 2, [2, 2, 619]⟩,
  ⟨569711, 7, [2, 5, 23, 2477]⟩,
  ⟨1139423, 5, [2, 569711]⟩,
  ⟨61528843, 2, [2, 3, 3, 3, 1139423]⟩,
  ⟨6522057359, 11, [2, 53, 61528843]⟩,
  ⟨185681, 3, [2, 2, 2, 2, 5, 11, 211]⟩
]

private def known26 : List ℕ := (block26.map Row.p).reverse ++ known25

private def block27 : List Row := [
  ⟨98620517423219809300873, 11, [2, 2, 2, 3, 97, 34981, 185681, 6522057359]⟩,
  ⟨1538930681964244016267329316452237, 2, [2, 2, 3, 1300380761, 98620517423219809300873]⟩,
  ⟨2274305630479494090952640095660305545977, 5, [2, 2, 2, 3, 139, 443, 1538930681964244016267329316452237]⟩,
  ⟨552057393499287942758473712150184784695433244407, 5, [2, 3, 3, 109, 123719, 2274305630479494090952640095660305545977]⟩,
  ⟨2365258987233663230623886145179586299679640791400104709, 6, [2, 2, 3, 557, 641, 552057393499287942758473712150184784695433244407]⟩,
  ⟨335866776187180178748591832615501254554508992378814868679, 29, [2, 71, 2365258987233663230623886145179586299679640791400104709]⟩,
  ⟨7754492128609615966947488231426692965154503616042077688060753, 5, [2, 2, 2, 2, 3, 13, 37, 335866776187180178748591832615501254554508992378814868679]⟩
]

private def known27 : List ℕ := (block27.map Row.p).reverse ++ known26

private def certified : List ℕ := known27

private def witnesses : Array (ℕ × List ℕ) := #[
  (163, [3, 2, 1, 1]),
  (0, []),
  (22481, [4, 5, 3, 2, 2, 1]),
  (304949, [5, 6, 4, 3, 2, 1, 1]),
  (5455573, [7, 6, 5, 4, 3, 2, 1, 1]),
  (112345687, [7, 8, 6, 5, 4, 3, 2, 1, 1]),
  (2831681057, [7, 8, 9, 6, 5, 4, 3, 2, 2, 1]),
  (68057976031, [7, 6, 9, 10, 8, 5, 4, 3, 2, 1, 1]),
  (1953952652167, [9, 10, 11, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (61390449569437, [9, 12, 11, 8, 10, 7, 6, 5, 4, 3, 2, 1, 1]),
  (2224884906436873, [13, 9, 11, 12, 10, 8, 7, 6, 5, 4, 3, 2, 2, 1]),
  (77181689614101181, [13, 11, 10, 14, 12, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (3052505832274232281, [13, 15, 11, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (129003238915759600789, [13, 16, 14, 12, 15, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (6090208982148446231753, [16, 13, 14, 15, 17, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 2, 1]),
  (276667213296398892309917, [17, 15, 14, 18, 16, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (13944042713948404997174231, [17, 19, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (740620992951938939837380777, [19, 17, 20, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (43063455726360642840518295277, [19, 17, 21, 20, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 2, 1]),
  (2429868728014633993666567283213, [5, 3, 15, 8, 21, 2, 20, 13, 9, 18, 7, 14, 19, 11, 16, 22, 12, 6, 17, 10, 4, 1, 1]),
  (148276452844382017954356140560573, [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (9550680405847013713785015999615901, [7, 17, 11, 4, 13, 9, 15, 18, 3, 5, 21, 19, 12, 22, 8, 10, 14, 16, 2, 20, 23, 24, 6, 1, 1]),
  (655089866649215016883937554400009287, [25, 23, 24, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 2, 1]),
  (43901278303961263631630475224353674097, [25, 22, 23, 26, 21, 24, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (3204833152744904158551653129502546989123, [17, 3, 4, 19, 15, 13, 25, 24, 5, 14, 9, 8, 26, 16, 6, 20, 11, 27, 18, 7, 10, 21, 2, 23, 22, 12, 1, 1]),
  (237569645461387087582782451457233647258529, [19, 17, 20, 10, 7, 11, 26, 16, 5, 8, 28, 2, 23, 3, 25, 12, 14, 27, 13, 22, 15, 21, 6, 9, 24, 18, 4, 1, 1]),
  (18952083650532815710729972718343892350451787, [18, 16, 23, 19, 25, 11, 26, 4, 13, 14, 22, 28, 9, 15, 21, 27, 3, 6, 24, 10, 5, 8, 17, 29, 20, 7, 12, 2, 2, 1]),
  (1514196796858757732520932044036579796882680679, [7, 27, 26, 11, 13, 9, 10, 5, 14, 22, 16, 17, 28, 23, 24, 29, 2, 15, 25, 4, 20, 6, 18, 21, 19, 3, 8, 12, 30, 1, 1]),
  (122752410319577948780694709903178647544044441457, [2, 3, 24, 31, 11, 20, 19, 15, 6, 25, 26, 4, 16, 14, 29, 22, 7, 10, 27, 12, 21, 8, 30, 23, 13, 28, 18, 9, 17, 5, 1, 1]),
  (10723242978837913302076015034121379403802061856527, [19, 2, 8, 11, 6, 17, 25, 4, 31, 15, 12, 14, 22, 10, 24, 13, 5, 21, 16, 9, 30, 32, 27, 7, 18, 20, 3, 26, 23, 29, 28, 1, 1]),
  (952978734824765397876949561904933909818326106592153, [33, 17, 4, 21, 8, 9, 12, 22, 29, 5, 15, 32, 28, 26, 10, 24, 16, 25, 23, 6, 27, 13, 11, 31, 14, 7, 19, 20, 30, 18, 3, 2, 2, 1]),
  (84501423282191066882417921972693066582484042606909991, [31, 34, 32, 33, 29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (7963978948587436446737551307708072747019568827661175047, [16, 12, 33, 14, 23, 27, 35, 26, 6, 31, 5, 29, 19, 18, 15, 13, 7, 11, 9, 34, 17, 10, 21, 20, 28, 30, 24, 22, 25, 4, 3, 32, 2, 8, 1, 1]),
  (765773137167600920237705079616400226025573556908318192277, [33, 34, 32, 35, 36, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1]),
  (77927585430529643098151898058051505260536930063065419714973, [17, 19, 33, 12, 32, 7, 37, 14, 3, 13, 30, 23, 10, 35, 4, 16, 25, 20, 31, 34, 24, 28, 29, 9, 22, 11, 15, 36, 8, 27, 6, 18, 26, 21, 5, 2, 2, 1]),
  (7754492128609615966947488231426692965154503616042077688060753, [33, 38, 37, 35, 36, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 1])
]

private def entry (i : Fin 36) : ℕ × List ℕ := witnesses[i.val]?.getD (0, [])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_check : small.all (fun p => decide p.Prime) = true := by
  decide +kernel

private theorem known0_sound : ∀ p ∈ small, p.Prime := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp small_check p hp)

private theorem known_extend {known : List ℕ} {block : List Row}
    (hknown : ∀ p ∈ known, p.Prime) (hblock : valid known block = true) :
    ∀ p ∈ (block.map Row.p).reverse ++ known, p.Prime := by
  intro p hp
  exact valid_sound hknown hblock p (by simpa using hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block1_check : valid small block1 = true := by
  decide +kernel

private theorem known1_sound : ∀ p ∈ known1, p.Prime :=
  known_extend known0_sound block1_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block2_check : valid known1 block2 = true := by
  decide +kernel

private theorem known2_sound : ∀ p ∈ known2, p.Prime :=
  known_extend known1_sound block2_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block3_check : valid known2 block3 = true := by
  decide +kernel

private theorem known3_sound : ∀ p ∈ known3, p.Prime :=
  known_extend known2_sound block3_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block4_check : valid known3 block4 = true := by
  decide +kernel

private theorem known4_sound : ∀ p ∈ known4, p.Prime :=
  known_extend known3_sound block4_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block5_check : valid known4 block5 = true := by
  decide +kernel

private theorem known5_sound : ∀ p ∈ known5, p.Prime :=
  known_extend known4_sound block5_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block6_check : valid known5 block6 = true := by
  decide +kernel

private theorem known6_sound : ∀ p ∈ known6, p.Prime :=
  known_extend known5_sound block6_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block7_check : valid known6 block7 = true := by
  decide +kernel

private theorem known7_sound : ∀ p ∈ known7, p.Prime :=
  known_extend known6_sound block7_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block8_check : valid known7 block8 = true := by
  decide +kernel

private theorem known8_sound : ∀ p ∈ known8, p.Prime :=
  known_extend known7_sound block8_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block9_check : valid known8 block9 = true := by
  decide +kernel

private theorem known9_sound : ∀ p ∈ known9, p.Prime :=
  known_extend known8_sound block9_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block10_check : valid known9 block10 = true := by
  decide +kernel

private theorem known10_sound : ∀ p ∈ known10, p.Prime :=
  known_extend known9_sound block10_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block11_check : valid known10 block11 = true := by
  decide +kernel

private theorem known11_sound : ∀ p ∈ known11, p.Prime :=
  known_extend known10_sound block11_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block12_check : valid known11 block12 = true := by
  decide +kernel

private theorem known12_sound : ∀ p ∈ known12, p.Prime :=
  known_extend known11_sound block12_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block13_check : valid known12 block13 = true := by
  decide +kernel

private theorem known13_sound : ∀ p ∈ known13, p.Prime :=
  known_extend known12_sound block13_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block14_check : valid known13 block14 = true := by
  decide +kernel

private theorem known14_sound : ∀ p ∈ known14, p.Prime :=
  known_extend known13_sound block14_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block15_check : valid known14 block15 = true := by
  decide +kernel

private theorem known15_sound : ∀ p ∈ known15, p.Prime :=
  known_extend known14_sound block15_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block16_check : valid known15 block16 = true := by
  decide +kernel

private theorem known16_sound : ∀ p ∈ known16, p.Prime :=
  known_extend known15_sound block16_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block17_check : valid known16 block17 = true := by
  decide +kernel

private theorem known17_sound : ∀ p ∈ known17, p.Prime :=
  known_extend known16_sound block17_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block18_check : valid known17 block18 = true := by
  decide +kernel

private theorem known18_sound : ∀ p ∈ known18, p.Prime :=
  known_extend known17_sound block18_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block19_check : valid known18 block19 = true := by
  decide +kernel

private theorem known19_sound : ∀ p ∈ known19, p.Prime :=
  known_extend known18_sound block19_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block20_check : valid known19 block20 = true := by
  decide +kernel

private theorem known20_sound : ∀ p ∈ known20, p.Prime :=
  known_extend known19_sound block20_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block21_check : valid known20 block21 = true := by
  decide +kernel

private theorem known21_sound : ∀ p ∈ known21, p.Prime :=
  known_extend known20_sound block21_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block22_check : valid known21 block22 = true := by
  decide +kernel

private theorem known22_sound : ∀ p ∈ known22, p.Prime :=
  known_extend known21_sound block22_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block23_check : valid known22 block23 = true := by
  decide +kernel

private theorem known23_sound : ∀ p ∈ known23, p.Prime :=
  known_extend known22_sound block23_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block24_check : valid known23 block24 = true := by
  decide +kernel

private theorem known24_sound : ∀ p ∈ known24, p.Prime :=
  known_extend known23_sound block24_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block25_check : valid known24 block25 = true := by
  decide +kernel

private theorem known25_sound : ∀ p ∈ known25, p.Prime :=
  known_extend known24_sound block25_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block26_check : valid known25 block26 = true := by
  decide +kernel

private theorem known26_sound : ∀ p ∈ known26, p.Prime :=
  known_extend known25_sound block26_check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block27_check : valid known26 block27 = true := by
  decide +kernel

private theorem known27_sound : ∀ p ∈ known27, p.Prime :=
  known_extend known26_sound block27_check

private theorem certified_sound : ∀ p ∈ certified, p.Prime := known27_sound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem witness_check : ∀ i : Fin 36, let b := i.val + 5
    b ≠ 6 →
    digitTest b (entry i).2 = true ∧
    (entry i).2.all (fun d => decide (d < b)) = true ∧
    Nat.ofDigits b (entry i).2 = (entry i).1 ∧
    (entry i).1 ∈ certified ∧
    (entry i).1 < b ^ (b - 1) ∧
    (entry i).1 < prefixBound b := by
  decide +kernel

private theorem witnessed (i : Fin 36) (h6 : i.val + 5 ≠ 6) :
    Good (i.val + 5) (entry i).1 ∧
    (entry i).1 < (i.val + 5) ^ (i.val + 5 - 1) ∧
    (entry i).1 < prefixBound (i.val + 5) := by
  obtain ⟨ht, htlt, hval, hcert, hlen, hpref⟩ := witness_check i h6
  have hnz := (digitTest_iff.mp ht).2.1
  have hd : Nat.digits (i.val + 5) (entry i).1 = (entry i).2 := by
    rw [← hval]
    apply Nat.digits_ofDigits _ (by omega)
    · intro d hd
      exact of_decide_eq_true (List.all_eq_true.mp htlt d hd)
    · intro hne hzero
      apply hnz
      rw [← hzero]
      exact List.getLast_mem hne
  refine ⟨good_iff.mpr ⟨certified_sound _ hcert, ?_⟩, hlen, hpref⟩
  rwa [hd]

/-- Bases four and six do not have a witness with the general leading prefix. -/
private theorem small_base {b w s : ℕ} (hb : 3 < b) (hw : Good b w) (hwu : w < b^(b-1))
    (h : (List.range (w + 1 - b^(b-2))).all (fun j =>
      let p := b^(b-2) + j
      !(digitTest b (Nat.digits b p) && decide p.Prime) || decide ((Nat.digits b p).sum = s))
      = true) :
    (Nat.digits b (a b)).sum = s := by
  have hgood : Good b (a b) := Nat.sInf_mem (s := {v | Good b v}) ⟨w, hw⟩
  have hle : a b ≤ w := Nat.sInf_le (s := {v | Good b v}) hw
  have hlen := (full_length hb hgood (hle.trans_lt hwu)).1
  have hlo : b^(b-2) ≤ a b :=
    (Nat.lt_digits_length_iff (by omega : 1 < b) _).1 (by omega)
  have hc := List.all_eq_true.mp h (a b - b^(b-2)) (List.mem_range.mpr (by omega))
  dsimp only at hc
  rw [Nat.add_sub_of_le hlo] at hc
  have hvalid : (digitTest b (Nat.digits b (a b)) && decide (a b).Prime) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨(good_iff.mp hgood).2, decide_eq_true hgood.1⟩
  rw [hvalid] at hc
  exact of_decide_eq_true (by simpa using hc)

private theorem base_four : (Nat.digits 4 (a 4)).sum = 4 := by
  apply small_base (w := 37) (by decide) (good_iff.mpr ⟨by decide, by decide⟩) (by decide)
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem base_six : (Nat.digits 6 (a 6)).sum = 11 := by
  apply small_base (w := 1861) (by decide) (good_iff.mpr ⟨by decide, by decide⟩) (by decide)
  decide +kernel

private theorem finite_digit_sum : OMA.R_oeis_a371512_R1.H1 := by
  intro b hb hle
  by_cases h4 : b = 4
  · subst b
    simpa using base_four
  by_cases h6 : b = 6
  · subst b
    simpa using base_six
  let i : Fin 36 := ⟨b-5, by omega⟩
  have hi : i.val + 5 = b := by dsimp [i]; omega
  obtain ⟨hw, hlen, hpref⟩ := witnessed i (by rwa [hi])
  have hg := sum_of_witness (by omega : 3 < i.val + 5) hw hlen hpref
  simpa only [hi] using hg

end OMA.OeisA371512Proof

theorem OMA.solution : OMA.R_oeis_a371512_R1.H1 := by
  exact OMA.OeisA371512Proof.finite_digit_sum
