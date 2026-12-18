import OMAReductions.R_oeis_a399358_R1_H2_R1
import Mathlib

/-!
# The cubic character of 7 on the primes 7056 t^2 + 1092 t + 43

Write a = 84 t + 7, so that p = a^2 - a + 1 and 7 divides a. The claim is that
7^((p-1)/3) is congruent to a - 1 modulo p. No cubic reciprocity law is used.

1. Let J be the Jacobi sum of a cubic character with itself, written A + B w in terms of
   the class counts. Mathlib's norm identity gives A^2 - AB + B^2 = p. Mathlib's
   congruence for Jacobi sums gives A = -1, B = 0 modulo 3. Power sums modulo p give
   A + B (a - 1) = 0 modulo p. Together these force A = -a and B = 1 - a.
2. With values in characteristic 7, the Frobenius map sends the Gauss sum G to
   G^7 = (inverse character at 7) G, while G^3 = p J. Since A = 0 and B = 1 modulo 7,
   this pins the character value at 7.

The cubic character setup, power sums and grouping lemma follow the companion proof of
oeis-a399358.R1.H2.R1.H1, which adapts the merged proof of oeis-a006077.R2.H2 by xor2k.
The reduction is by sturdy4days; the binomial point-count reduction is by SantaDemolisher.
-/

open Finset

namespace OMA.CubicSeven

variable {p : ℕ} [Fact p.Prime]

private theorem power_sum (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) {m : ℕ} (hm : 0 < m) :
    (∑ a : ZMod p, a ^ m) = if (p - 1) ∣ m then -1 else 0 := by
  classical
  by_cases hd : (p - 1) ∣ m
  · rw [if_pos hd, sum_eq_sum_sdiff_singleton_add (mem_univ (0 : ZMod p))]
    have h (a : ZMod p) (ha : a ∈ (univ : Finset (ZMod p)) \ {0}) : a ^ m = 1 := by
      have h0 : a ≠ 0 := by simpa using ha
      obtain ⟨k, rfl⟩ := hd
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow]
    rw [sum_congr rfl h, zero_pow hm.ne', add_zero, sum_const, nsmul_eq_mul, mul_one,
      card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  · rw [if_neg hd]
    have hg' : (g : ZMod p) ^ m ≠ 1 := by
      intro he
      apply hd
      rw [← hg, orderOf_dvd_iff_pow_eq_one]
      apply Units.ext
      simpa using he
    have hs := Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (fun a : ZMod p => a ^ m)
    simp only [Equiv.mulLeft₀_apply, mul_pow, ← mul_sum] at hs
    have he : ((g : ZMod p) ^ m - 1) * (∑ a : ZMod p, a ^ m) = 0 := by
      rw [sub_mul, one_mul, hs, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hg')

private theorem binomial_sum (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) {e n : ℕ} (he : 0 < e) :
    (∑ a : ZMod p, a ^ e * (1 - a) ^ n) =
      ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * (n.choose j : ZMod p) *
        (if (p - 1) ∣ e + j then -1 else 0) := by
  have expand (t : ZMod p) : (1 - t) ^ n =
      ∑ j ∈ range (n + 1), (-1 : ZMod p) ^ j * t ^ j * (n.choose j : ZMod p) := by
    rw [show 1 - t = (-1 : ZMod p) * t + 1 by ring, add_pow]
    simp only [mul_pow, one_pow, mul_one]
  calc
    _ = ∑ a : ZMod p, ∑ j ∈ range (n + 1),
        ((-1 : ZMod p) ^ j * (n.choose j : ZMod p)) * a ^ (e + j) := by
      apply sum_congr rfl
      intro a _
      rw [expand, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, power_sum g hg (by omega)]

private theorem cubic_relation {R : Type*} [CommRing R] {w : R} (h₃ : w ^ 3 = 1)
    (hw : IsUnit (w - 1)) : 1 + w + w ^ 2 = 0 := by
  apply hw.mul_right_inj.mp
  linear_combination h₃

/-- Grouping a weighted sum of cube roots of unity by the exponent class. -/
private theorem sum_weighted {α R : Type*} [CommRing R] (s : Finset α)
    (i : α → ℕ) (hi : ∀ a ∈ s, i a < 3) (t : α → ℤ) (z : R) (hz : 1 + z + z ^ 2 = 0) :
    (∑ a ∈ s, (t a : R) * z ^ (i a)) =
      (((∑ a ∈ s.filter (fun a => i a = 0), t a) - (∑ a ∈ s.filter (fun a => i a = 2), t a) : ℤ) : R) +
      (((∑ a ∈ s.filter (fun a => i a = 1), t a) - (∑ a ∈ s.filter (fun a => i a = 2), t a) : ℤ) : R) * z := by
  rw [← sum_fiberwise_of_maps_to (t := range 3) (g := i) (fun a ha => mem_range.mpr (hi a ha))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have hk (k : ℕ) : (∑ a ∈ s.filter (fun a => i a = k), (t a : R) * z ^ (i a)) =
      ((∑ a ∈ s.filter (fun a => i a = k), t a : ℤ) : R) * z ^ k := by
    rw [Int.cast_sum, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [hk 0, hk 1, hk 2]
  push_cast
  linear_combination (∑ a ∈ s.filter (fun a => i a = 2), (t a : R)) * hz


private theorem cube_class {u : ℕ} (hpu : p = 3 * u + 1) (g : (ZMod p)ˣ)
    (hgen : ∀ a, a ∈ Subgroup.zpowers g) (x : ZMod p) (hx : x ≠ 0) :
    ∃ j < 3, x ^ u = ((g : ZMod p) ^ u) ^ j := by
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hgen (Units.mk0 x hx)))
  have hna : (g : ZMod p) ^ n = x := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hn
  have hw3 : ((g : ZMod p) ^ u) ^ 3 = 1 := by
    rw [← pow_mul, show u * 3 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one g.ne_zero
  refine ⟨n % 3, Nat.mod_lt _ (by decide), ?_⟩
  have hwn : x ^ u = ((g : ZMod p) ^ u) ^ n := by
    rw [← hna]
    exact pow_right_comm _ _ _
  exact hwn.trans (pow_eq_pow_mod n hw3)

/-- A generator whose power of exponent (p-1)/3 is the chosen cube root of unity. -/
private theorem good_generator {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u) {ω : ZMod p}
    (hωp : IsPrimitiveRoot ω 3) :
    ∃ g : (ZMod p)ˣ, (∀ a, a ∈ Subgroup.zpowers g) ∧ orderOf g = p - 1 ∧
      (g : ZMod p) ^ u = ω := by
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgp : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    refine ⟨ZMod.pow_card_sub_one_eq_one g.ne_zero, fun n hn => ?_⟩
    rw [← hg, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    simpa using hn
  have hw : IsPrimitiveRoot ((g : ZMod p) ^ u) 3 := by
    have h : p - 1 = u * 3 := by omega
    have hr := hgp.pow_of_dvd hu.ne' (show u ∣ p - 1 from ⟨3, h⟩)
    rwa [h, Nat.mul_div_cancel_left _ hu] at hr
  have hwrel := cubic_relation hw.pow_eq_one
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hw.ne_one (by decide))))
  have hωrel := cubic_relation hωp.pow_eq_one
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hωp.ne_one (by decide))))
  have hω3 := hωp.pow_eq_one
  have hfac : ((g : ZMod p) ^ u - ω) * ((g : ZMod p) ^ u - ω ^ 2) = 0 := by
    linear_combination hwrel - (g : ZMod p) ^ u * hωrel + hω3
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨g, hgen, hg, sub_eq_zero.mp h⟩
  · refine ⟨g⁻¹, fun a => by rw [Subgroup.zpowers_inv]; exact hgen a, by rw [orderOf_inv, hg], ?_⟩
    rw [Units.val_inv_eq_inv_val, inv_pow, sub_eq_zero.mp h]
    exact inv_eq_of_mul_eq_one_left (by linear_combination hω3)

/-- A cubic character with values in any field, normalized by the class index. -/
private theorem char_exists {K : Type*} [Field K] {u : ℕ} (hpu : p = 3 * u + 1)
    (g : (ZMod p)ˣ) (hgen : ∀ a, a ∈ Subgroup.zpowers g) {ω : ZMod p}
    (hgω : (g : ZMod p) ^ u = ω) (hωp : IsPrimitiveRoot ω 3) (i : ZMod p → ℕ)
    (hi : ∀ x : ZMod p, x ≠ 0 → i x < 3 ∧ x ^ u = ω ^ i x) (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    ∃ χ : MulChar (ZMod p) K, ∀ x : ZMod p, x ≠ 0 → χ x = ζ ^ i x := by
  let e : Kˣ := Units.mk0 ζ (hζ.ne_zero (by decide))
  have he : e ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) K := by
    apply (mem_rootsOfUnity _ e).mpr
    rw [ZMod.card_units, show p - 1 = 3 * u by omega, pow_mul]
    have he₃ : e ^ 3 = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, e] using hζ.pow_eq_one
    rw [he₃, one_pow]
  let χ := MulChar.ofRootOfUnity he hgen
  have hχg : χ g = ζ := by
    simpa only [χ, e, Units.val_mk0] using MulChar.ofRootOfUnity_spec he hgen
  refine ⟨χ, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hgen (Units.mk0 x hx)))
  have hna : (g : ZMod p) ^ n = x := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hn
  have h1 : x ^ u = ω ^ (n % 3) := by
    calc
      x ^ u = ((g : ZMod p) ^ u) ^ n := by
        rw [← hna]
        exact pow_right_comm _ _ _
      _ = ω ^ n := by rw [hgω]
      _ = ω ^ (n % 3) := pow_eq_pow_mod n hωp.pow_eq_one
  have h2 : i x = n % 3 :=
    hωp.pow_inj (hi x hx).1 (Nat.mod_lt _ (by decide)) ((hi x hx).2.symm.trans h1)
  rw [h2, ← hna, map_pow, hχg]
  exact pow_eq_pow_mod n hζ.pow_eq_one

private theorem char_cube {K : Type*} [Field K] (ζ : K) (hζ3 : ζ ^ 3 = 1) (i : ZMod p → ℕ)
    (χ : MulChar (ZMod p) K) (hχ : ∀ x : ZMod p, x ≠ 0 → χ x = ζ ^ i x) : χ ^ 3 = 1 := by
  ext a
  rw [MulChar.pow_apply' χ (by norm_num), hχ _ a.ne_zero, MulChar.one_apply_coe, ← pow_mul,
    mul_comm, pow_mul, hζ3, one_pow]

/-- The Jacobi sum of the cubic character with itself, grouped by the class of a(1-a). -/
private theorem jacobi_eval {K : Type*} [Field K] (ζ : K) (hz : 1 + ζ + ζ ^ 2 = 0)
    (i : ZMod p → ℕ) (hi3 : ∀ x : ZMod p, x ≠ 0 → i x < 3)
    (χ : MulChar (ZMod p) K) (hχ : ∀ x : ZMod p, x ≠ 0 → χ x = ζ ^ i x) :
    jacobiSum χ χ =
      ((((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 0)).card -
        ((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 2)).card : ℤ) : K) +
      ((((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 1)).card -
        ((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 2)).card : ℤ) : K) *
        ζ := by
  have hS (a : ZMod p) (ha : a ∈ (univ \ {0, 1} : Finset (ZMod p))) : a * (1 - a) ≠ 0 := by
    have h : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
    exact mul_ne_zero h.1 (sub_ne_zero.mpr (Ne.symm h.2))
  rw [jacobiSum_eq_sum_sdiff]
  have hw := sum_weighted (univ \ {0, 1} : Finset (ZMod p)) (fun a => i (a * (1 - a)))
    (fun a ha => hi3 _ (hS a ha)) (fun _ => (1 : ℤ)) ζ hz
  simp only [sum_const, nsmul_eq_mul, mul_one, Int.cast_one, one_mul] at hw
  rw [← hw]
  apply sum_congr rfl
  intro a ha
  rw [← map_mul, hχ _ (hS a ha)]

/-- Elements of the ring generated by a complex cube root of unity have two integer coordinates. -/
private theorem adjoin_coords (ζ : ℂ) (hz : 1 + ζ + ζ ^ 2 = 0) (z : ℂ)
    (hm : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) : ∃ c d : ℤ, z = c + d * ζ := by
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c + c', d + d', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c * c' - d * d', c * d' + d * c' - d * d', by
      push_cast
      linear_combination ((d : ℂ) * d') * hz⟩

private theorem coords_zero (ζ : ℂ) (hz : 1 + ζ + ζ ^ 2 = 0) (x y : ℤ)
    (h : (x : ℂ) + y * ζ = 0) : x = 0 ∧ y = 0 := by
  have hc : ((x ^ 2 - x * y + y ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination ((x : ℂ) - y * ζ - y) * h + (y : ℂ) ^ 2 * hz
  have hi : x ^ 2 - x * y + y ^ 2 = 0 := by exact_mod_cast hc
  have hy : y = 0 := by
    have : y ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * x - y)]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg y))
  subst hy
  refine ⟨?_, rfl⟩
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by simpa using hi)

/-- The Jacobi sum is primary: it is congruent to -1 modulo 3 (Mathlib's
exists_jacobiSum_eq_neg_one_add). -/
private theorem primary (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (hz : 1 + ζ + ζ ^ 2 = 0)
    (χ : MulChar (ZMod p) ℂ) (hχ3 : χ ^ 3 = 1) (h3 : 3 ∣ p - 1) (A B : ℤ)
    (hJ : jacobiSum χ χ = A + B * ζ) : A % 3 = 2 ∧ B % 3 = 0 := by
  obtain ⟨z, hzm, hJz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hχ3 hχ3
    (by rwa [ZMod.card]) hζ
  obtain ⟨c, d, rfl⟩ := adjoin_coords ζ hz z hzm
  have e := hJ.symm.trans hJz
  have h0 := coords_zero ζ hz (A + 1 - 3 * d) (B - 3 * d + 3 * c) (by
    push_cast
    linear_combination e + ((c : ℂ) - 3 * d + d * ζ) * hz)
  omega

/-- Integer uniqueness: the primary element of norm p divisible by the prime above p. -/
private theorem pin (t : ℕ) (A B : ℤ)
    (hn : A ^ 2 - A * B + B ^ 2 = 7056 * (t : ℤ) ^ 2 + 1092 * t + 43)
    (hd : (7056 * (t : ℤ) ^ 2 + 1092 * t + 43) ∣ A + B * (84 * t + 6))
    (hA : A % 3 = 2) (hB : B % 3 = 0) : A = -(84 * (t : ℤ) + 7) ∧ B = -(84 * (t : ℤ) + 6) := by
  obtain ⟨m, hm⟩ := hd
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, B = (84 * (t : ℤ) + 6) * m - n := ⟨(84 * t + 6) * m - B, by ring⟩
  have hA' : A = (84 * (t : ℤ) + 7) * m + (84 * t + 6) * n := by linear_combination hm
  subst hA'
  have hpos : (0 : ℤ) < 7056 * (t : ℤ) ^ 2 + 1092 * t + 43 := by positivity
  have hq : (7056 * (t : ℤ) ^ 2 + 1092 * t + 43) * (m ^ 2 + m * n + n ^ 2 - 1) = 0 := by
    linear_combination hn
  have hq' : m ^ 2 + m * n + n ^ 2 = 1 := by
    have := (mul_eq_zero.mp hq).resolve_left hpos.ne'
    linarith
  have hn1 : n ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * m + n)]
  have hm1 : m ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * n + m)]
  have hnb : -1 ≤ n ∧ n ≤ 1 := by constructor <;> nlinarith
  have hmb : -1 ≤ m ∧ m ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hn0, hn2⟩ := hnb
  obtain ⟨hm0, hm2⟩ := hmb
  interval_cases m <;> interval_cases n <;> omega

/-- Frobenius in characteristic 7 applied to the cubic Gauss sum. -/
private theorem frob7 (hp7 : p ≠ 7) (χ : MulChar (ZMod p) (ZMod 7)) (hχ3 : χ ^ 3 = 1)
    (hχ1 : χ ≠ 1) (hneg : χ (-1) = 1) :
    χ 7 * ((p : ZMod 7) * jacobiSum χ χ) ^ 2 = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : ringChar (ZMod 7) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    exact Ne.symm hp7
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) (ZMod 7) h
  let FF := CyclotomicField ψ.n (ZMod 7)
  let f := algebraMap (ZMod 7) FF
  have hinj : Function.Injective f := f.injective
  have : CharP FF 7 := charP_of_injective_algebraMap hinj 7
  let χ' := χ.ringHomComp f
  have hχ'3 : χ' ^ 3 = 1 := by
    show χ.ringHomComp f ^ 3 = 1
    rw [MulChar.ringHomComp_pow, hχ3, MulChar.ringHomComp_one]
  have hχ'1 : χ' ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ1
  have hord : orderOf χ' = 3 := orderOf_eq_prime hχ'3 hχ'1
  have hcard : ((Fintype.card (ZMod p) : ℕ) : FF) ≠ 0 := by
    rw [ZMod.card, ← map_natCast f]
    intro h0
    have h1 : ((p : ℕ) : ZMod 7) = 0 := by
      rw [← map_zero f] at h0
      exact hinj h0
    have h2 : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp h1
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).mp h2).symm
  have hG : gaussSum χ' ψ.char ≠ 0 := gaussSum_ne_zero_of_nontrivial hcard hχ'1 ψ.prim
  have h3 : gaussSum χ' ψ.char ^ 3 =
      χ' (-1) * Fintype.card (ZMod p) * jacobiSum χ' χ' := by
    have e := gaussSum_pow_eq_prod_jacobiSum (by omega : 2 ≤ orderOf χ') ψ.prim
    rw [hord] at e
    simpa using e
  have hu7 : IsUnit ((7 : ℕ) : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h2 : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h2)
  have hχ'7 : χ' ^ 7 = χ' := by
    have e : χ' ^ 7 = (χ' ^ 3) ^ 2 * χ' := by rw [← pow_mul, ← pow_succ]
    rw [e, hχ'3, one_pow, one_mul]
  have hfrob : gaussSum χ' ψ.char ^ 7 = gaussSum χ' (AddChar.mulShift ψ.char ((7 : ℕ) : ZMod p)) := by
    rw [gaussSum_frob 7, AddChar.pow_mulShift, hχ'7]
  have hshift := gaussSum_mulShift χ' ψ.char hu7.unit
  rw [hu7.unit_spec, ← hfrob] at hshift
  have hsix : χ' ((7 : ℕ) : ZMod p) * gaussSum χ' ψ.char ^ 6 = 1 := by
    apply mul_right_cancel₀ hG
    rw [one_mul, mul_assoc, ← pow_succ]
    exact hshift
  rw [show gaussSum χ' ψ.char ^ 6 = (gaussSum χ' ψ.char ^ 3) ^ 2 by ring, h3] at hsix
  apply hinj
  rw [map_one, ← hsix, ZMod.card]
  simp only [χ', MulChar.ringHomComp_apply, map_mul, map_pow, map_natCast, ← jacobiSum_ringHomComp,
    hneg, map_one, one_mul]
  norm_num

private theorem cubic_seven (t : ℕ) (hpdef : p = 7056 * t ^ 2 + 1092 * t + 43) :
    (7 : ZMod p) ^ (2352 * t ^ 2 + 364 * t + 14) = 84 * (t : ZMod p) + 6 := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hudef⟩ : ∃ u, u = 2352 * t ^ 2 + 364 * t + 14 := ⟨_, rfl⟩
  rw [← hudef]
  have hpu : p = 3 * u + 1 := by rw [hpdef, hudef]; ring
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hp43 : 43 ≤ p := by rw [hpdef]; omega
  have hp7 : p ≠ 7 := by omega
  obtain ⟨ω, hωdef⟩ : ∃ ω : ZMod p, ω = 84 * (t : ZMod p) + 6 := ⟨_, rfl⟩
  rw [← hωdef]
  have hω : 1 + ω + ω ^ 2 = 0 := by
    have e : ((1 + (84 * t + 6) + (84 * t + 6) ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [show 1 + (84 * t + 6) + (84 * t + 6) ^ 2 = p by rw [hpdef]; ring]
      exact ZMod.natCast_self p
    rw [hωdef]
    push_cast at e
    exact e
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h] at hω
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hω
    have h3' := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
    omega
  have hωp : IsPrimitiveRoot ω 3 := by
    rw [← orderOf_eq_prime hω3 hω1]
    exact IsPrimitiveRoot.orderOf ω
  obtain ⟨g, hgen, hg, hgω⟩ := good_generator hpu hu0 hωp
  have hω2 : ω ^ 2 ≠ 1 := hωp.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hω21 : ω ^ 2 ≠ ω := by
    intro he
    have h : (2 : ℕ) = 1 := hωp.pow_inj (by decide) (by decide) (by simpa only [pow_one] using he)
    omega
  let i : ZMod p → ℕ := fun x => if x ^ u = 1 then 0 else if x ^ u = ω then 1 else 2
  have hi : ∀ x : ZMod p, x ≠ 0 → i x < 3 ∧ x ^ u = ω ^ i x := by
    intro x hx
    obtain ⟨j, hj, hpow⟩ := cube_class hpu g hgen x hx
    rw [hgω] at hpow
    interval_cases j <;> simp [i, hpow, hω1, hω2, hω21]
  have hi3 : ∀ x : ZMod p, x ≠ 0 → i x < 3 := fun x hx => (hi x hx).1
  have hig : i g = 1 :=
    hωp.pow_inj (hi g g.ne_zero).1 (by decide)
      ((hi g g.ne_zero).2.symm.trans (by rw [hgω, pow_one]))
  obtain ⟨A, hAdef⟩ : ∃ A : ℤ, A =
      (((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 0)).card -
        ((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 2)).card : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B =
      (((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 1)).card -
        ((univ \ {0, 1} : Finset (ZMod p)).filter (fun a => i (a * (1 - a)) = 2)).card : ℤ) :=
    ⟨_, rfl⟩
  -- complex values: norm and congruence modulo 3
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hζrel : 1 + ζ + ζ ^ 2 = 0 := cubic_relation hζ.pow_eq_one
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hζ.ne_one (by decide))))
  obtain ⟨χ, hχ⟩ := char_exists hpu g hgen hgω hωp i hi ζ hζ
  have hJ : jacobiSum χ χ = (A : ℂ) + (B : ℂ) * ζ := by
    rw [jacobi_eval ζ hζrel i hi3 χ hχ, hAdef, hBdef]
  have hζmul : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ.pow_eq_one]
  have hζinv : ζ⁻¹ = ζ ^ 2 := (eq_inv_of_mul_eq_one_left hζmul).symm
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) 3 := hζ.pow_of_coprime 2 (by decide)
  have hζrel2 : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := cubic_relation hζ2.pow_eq_one
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hζ2.ne_one (by decide))))
  have hχinv : ∀ x : ZMod p, x ≠ 0 → χ⁻¹ x = (ζ ^ 2) ^ i x := by
    intro x hx
    rw [MulChar.inv_apply_eq_inv', hχ x hx, ← inv_pow, hζinv]
  have hJ' : jacobiSum χ⁻¹ χ⁻¹ = (A : ℂ) + (B : ℂ) * ζ ^ 2 := by
    rw [jacobi_eval (ζ ^ 2) hζrel2 i hi3 χ⁻¹ hχinv, hAdef, hBdef]
  have hχ1 : χ ≠ 1 := by
    intro h
    have h1 := MulChar.eq_one_iff.mp h g
    rw [hχ _ g.ne_zero, hig, pow_one] at h1
    exact hζ.ne_one (by decide) h1
  have hχχ : χ * χ ≠ 1 := by
    intro h
    have h1 := MulChar.eq_one_iff.mp h g
    rw [MulChar.mul_apply, hχ _ g.ne_zero, hig, pow_one, ← pow_two] at h1
    exact hζ.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide) h1
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv hchar hχ1 hχ1 hχχ
  rw [hJ, hJ', ZMod.card] at hn
  have hnC : (A : ℂ) ^ 2 - (A : ℂ) * (B : ℂ) + (B : ℂ) ^ 2 = (p : ℂ) := by
    linear_combination hn - (A : ℂ) * (B : ℂ) * hζrel - (B : ℂ) ^ 2 * hζmul
  have hnZ : A ^ 2 - A * B + B ^ 2 = (p : ℤ) := by exact_mod_cast hnC
  have hχ3 : χ ^ 3 = 1 := char_cube ζ hζ.pow_eq_one i χ hχ
  obtain ⟨hA3, hB3⟩ := primary ζ hζ hζrel χ hχ3 ⟨u, by omega⟩ A B hJ
  -- reduction modulo p
  have hS (a : ZMod p) (ha : a ∈ (univ \ {0, 1} : Finset (ZMod p))) : a * (1 - a) ≠ 0 := by
    have h : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
    exact mul_ne_zero h.1 (sub_ne_zero.mpr (Ne.symm h.2))
  have hsum : (∑ a : ZMod p, a ^ u * (1 - a) ^ u) = 0 := by
    rw [binomial_sum g hg hu0]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [if_neg, mul_zero]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hsumS : (∑ a : ZMod p, a ^ u * (1 - a) ^ u) = (A : ZMod p) + (B : ZMod p) * ω := by
    have hw := sum_weighted (univ \ {0, 1} : Finset (ZMod p)) (fun a => i (a * (1 - a)))
      (fun a ha => hi3 _ (hS a ha)) (fun _ => (1 : ℤ)) ω hω
    simp only [sum_const, nsmul_eq_mul, mul_one, Int.cast_one, one_mul] at hw
    rw [hAdef, hBdef, ← hw, ← sum_sdiff (subset_univ ({0, 1} : Finset (ZMod p))),
      sum_pair zero_ne_one]
    have hu' : u ≠ 0 := hu0.ne'
    simp only [zero_pow hu', zero_mul, sub_self, mul_zero, add_zero]
    apply sum_congr rfl
    intro a ha
    rw [← mul_pow, (hi _ (hS a ha)).2]
  have hmodp : (A : ZMod p) + (B : ZMod p) * ω = 0 := hsumS.symm.trans hsum
  have hd : ((p : ℕ) : ℤ) ∣ A + B * (84 * t + 6) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [hωdef] at hmodp
    push_cast
    exact hmodp
  have hAB := pin t A B (by rw [hnZ, hpdef]; push_cast; ring)
    (by rw [hpdef] at hd; push_cast at hd; exact hd) hA3 hB3
  -- values in characteristic 7 (numerical facts first, before the field instance)
  have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h21 : (2 : ZMod 7) ≠ 1 := by decide
  have h2rel : (1 : ZMod 7) + 2 + 2 ^ 2 = 0 := by decide
  have hnum : ∀ j < 3, (2 : ZMod 7) ^ j * (1 * 2) ^ 2 = 1 → j = 1 := by decide
  have hη : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    rw [← orderOf_eq_prime h23 h21]
    exact IsPrimitiveRoot.orderOf _
  have hA7 : (A : ZMod 7) = 0 := by
    rw [hAB.1]
    push_cast
    rw [show (84 : ZMod 7) = 0 by decide, show (7 : ZMod 7) = 0 by decide]
    ring
  have hB7 : (B : ZMod 7) = 1 := by
    rw [hAB.2]
    push_cast
    rw [show (84 : ZMod 7) = 0 by decide, show (6 : ZMod 7) = -1 by decide]
    ring
  have hp71 : ((p : ℕ) : ZMod 7) = 1 := by
    rw [hpdef]
    push_cast
    rw [show (7056 : ZMod 7) = 0 by decide, show (1092 : ZMod 7) = 0 by decide,
      show (43 : ZMod 7) = 1 by decide]
    ring
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨χ7, hχ7⟩ := char_exists hpu g hgen hgω hωp i hi (2 : ZMod 7) hη
  have hJ7 : jacobiSum χ7 χ7 = 2 := by
    rw [jacobi_eval (2 : ZMod 7) h2rel i hi3 χ7 hχ7, ← hAdef, ← hBdef, hA7, hB7]
    ring
  have hχ73 := char_cube (2 : ZMod 7) h23 i χ7 hχ7
  have hχ71 : χ7 ≠ 1 := by
    intro h
    have h1 := MulChar.eq_one_iff.mp h g
    rw [hχ7 _ g.ne_zero, hig, pow_one] at h1
    exact h21 h1
  have hneg : χ7 (-1) = 1 := by
    have hu2 : Even u := ⟨1176 * t ^ 2 + 182 * t + 7, by rw [hudef]; ring⟩
    have hi1 : i (-1) = 0 := by simp [i, hu2.neg_one_pow]
    rw [hχ7 _ (neg_ne_zero.mpr one_ne_zero), hi1, pow_zero]
  have hF := frob7 hp7 χ7 hχ73 hχ71 hneg
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have h7 : ((7 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have h2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 7 p).mp h7)
    omega
  rw [hJ7, hp71, hχ7 7 h7ne] at hF
  have hi7 : i 7 = 1 := by
    have hlt := (hi 7 h7ne).1
    exact hnum _ hlt hF
  rw [(hi 7 h7ne).2, hi7, pow_one]

end OMA.CubicSeven

theorem OMA.solution : OMA.R_oeis_a399358_R1_H2_R1.H2 := by
  intro t
  show (7056 * t ^ 2 + 1092 * t + 43).Prime →
    Nat.ModEq (7056 * t ^ 2 + 1092 * t + 43) (7 ^ ((7056 * t ^ 2 + 1092 * t + 43 - 1) / 3))
      (84 * t + 6)
  intro hp
  have : Fact (7056 * t ^ 2 + 1092 * t + 43).Prime := ⟨hp⟩
  rw [show (7056 * t ^ 2 + 1092 * t + 43 - 1) / 3 = 2352 * t ^ 2 + 364 * t + 14 by omega]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact OMA.CubicSeven.cubic_seven t rfl
