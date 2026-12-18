import OMAReductions.R_oeis_a399358_R1_H2_R1
import Mathlib

/-!
# Jacobi's binomial congruence

For a prime p = x^2 + 3 y^2 with x congruent to 1 modulo 3, the central-type binomial
coefficient C((p-1)/2, (p-1)/6) is congruent to 2x modulo p (Jacobi 1837; see Berndt, Evans
and Williams, Gauss and Jacobi Sums, Theorem 9.4.4). The proof reduces the Jacobi sum of the
cubic and quadratic characters modulo p, and uses Mathlib's norm identity for Jacobi sums.
The setup of the cubic character follows the merged proof of oeis-a006077.R2.H2.
-/

open Finset

namespace OMA.JacobiBinomial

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

/-- The norm identities bound both cross products in absolute value by the prime. -/
private theorem rep_unique {x y X Y : ℤ} (h : (p : ℤ) = x ^ 2 + 3 * y ^ 2)
    (h' : (p : ℤ) = X ^ 2 + 3 * Y ^ 2) : x = X ∨ x = -X := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have vanish (t : ℤ) (ht : t ^ 2 < (p : ℤ) ^ 2) (hz : (t : ZMod p) = 0) : t = 0 := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp hz
    by_contra ht0
    have hk0 : k ≠ 0 := by
      intro e
      simp [e] at hk
      exact ht0 hk
    have hk2 : 1 ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hk0 with hn | hp'
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have hmul := mul_le_mul_of_nonneg_left hk2 (sq_nonneg (p : ℤ))
    rw [hk, mul_pow] at ht
    linarith
  have hnorm (s : ℤ) (hs : s ^ 2 = 1) : (x * Y + s * X * y) ^ 2 < (p : ℤ) ^ 2 := by
    have he : (x * X - 3 * s * y * Y) ^ 2 + 3 * (x * Y + s * X * y) ^ 2 = (p : ℤ) ^ 2 := by
      calc
        _ = (x ^ 2 + 3 * y ^ 2) * (X ^ 2 + 3 * Y ^ 2) := by
          linear_combination (3 * X ^ 2 * y ^ 2 + 9 * y ^ 2 * Y ^ 2) * hs
        _ = _ := by rw [← h, ← h']; ring
    nlinarith [sq_nonneg (x * X - 3 * s * y * Y), sq_nonneg (x * Y + s * X * y)]
  have h1 : (x : ZMod p) ^ 2 + 3 * (y : ZMod p) ^ 2 = 0 := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) h
    push_cast [ZMod.natCast_self] at e
    exact e.symm
  have h2 : (X : ZMod p) ^ 2 + 3 * (Y : ZMod p) ^ 2 = 0 := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) h'
    push_cast [ZMod.natCast_self] at e
    exact e.symm
  have hz : ((x * Y - X * y : ℤ) : ZMod p) * ((x * Y + X * y : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (Y : ZMod p) ^ 2 * h1 - (y : ZMod p) ^ 2 * h2
  have hsq : (x * Y) ^ 2 = (X * y) ^ 2 := by
    rcases mul_eq_zero.mp hz with hz | hz
    · have ht := vanish _ (by simpa [sub_eq_add_neg] using hnorm (-1) (by norm_num)) hz
      rw [sub_eq_zero.mp ht]
    · have ht := vanish _ (by simpa using hnorm 1 (by norm_num)) hz
      rw [eq_neg_of_add_eq_zero_left ht, neg_sq]
  have he : (p : ℤ) * x ^ 2 = (p : ℤ) * X ^ 2 := by
    linear_combination x ^ 2 * h' - X ^ 2 * h + 3 * hsq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hp.ne' he)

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

private theorem cubic_char {u : ℕ} (hpu : p = 3 * u + 1) (hu : 0 < u)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1)
    (hgen : ∀ a, a ∈ Subgroup.zpowers g) :
    ∃ (ζ : ℂ) (χ : MulChar (ZMod p) ℂ),
      IsPrimitiveRoot ζ 3 ∧ IsPrimitiveRoot ((g : ZMod p) ^ u) 3 ∧ χ g = ζ ∧
      ∀ a : ZMod p, a ≠ 0 → ∃ j < 3, a ^ u = ((g : ZMod p) ^ u) ^ j ∧ χ a = ζ ^ j := by
  have hgp : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    refine ⟨ZMod.pow_card_sub_one_eq_one g.ne_zero, fun n hn => ?_⟩
    rw [← hg, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    simpa using hn
  have hw : IsPrimitiveRoot ((g : ZMod p) ^ u) 3 := by
    have h : p - 1 = u * 3 := by omega
    have hr := hgp.pow_of_dvd hu.ne' (show u ∣ p - 1 from ⟨3, h⟩)
    rwa [h, Nat.mul_div_cancel_left _ hu] at hr
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let e : ℂˣ := Units.mk0 ζ (hζ.isUnit (by decide)).ne_zero
  have he : e ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    apply (mem_rootsOfUnity _ e).mpr
    rw [ZMod.card_units, show p - 1 = 3 * u by omega, pow_mul]
    have he₃ : e ^ 3 = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, e] using hζ.pow_eq_one
    rw [he₃, one_pow]
  let χ := MulChar.ofRootOfUnity he hgen
  have hχg : χ g = ζ := by
    simpa only [χ, e, Units.val_mk0] using MulChar.ofRootOfUnity_spec he hgen
  refine ⟨ζ, χ, hζ, hw, hχg, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hgen (Units.mk0 a ha)))
  have hna : (g : ZMod p) ^ n = a := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hn
  refine ⟨n % 3, Nat.mod_lt _ (by decide), ?_, ?_⟩
  · have hwn : a ^ u = ((g : ZMod p) ^ u) ^ n := by
      rw [← hna]
      exact pow_right_comm _ _ _
    exact hwn.trans (pow_eq_pow_mod n hw.pow_eq_one)
  · have hχn : χ a = ζ ^ n := by rw [← hna, map_pow, hχg]
    exact hχn.trans (pow_eq_pow_mod n hζ.pow_eq_one)

private theorem jacobi_congruence (p x y : ℕ) (hp : p.Prime) (h6 : p % 6 = 1)
    (hrep : p = x ^ 2 + 3 * y ^ 2) (hx : x % 3 = 1) :
    Nat.ModEq p (((p - 1) / 2).choose ((p - 1) / 6)) (2 * x) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
  have hk0 : 0 < k := by have := hp.two_le; omega
  rw [show (p - 1) / 2 = 3 * k by omega, show (p - 1) / 6 = k by omega]
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨ζ, χ, hζ, hw₀, hχg, hvalues⟩ :=
    cubic_char (u := 2 * k) (by omega) (by omega) g hg hgen
  let w₀ : ZMod p := (g : ZMod p) ^ (2 * k)
  let S : Finset (ZMod p) := univ \ {0, 1}
  let i (a : ZMod p) : ℕ := if a ^ (2 * k) = 1 then 0 else if a ^ (2 * k) = w₀ then 1 else 2
  let s (a : ZMod p) : ℤ := quadraticChar (ZMod p) (1 - a)
  let T (j : ℕ) : ℤ := ∑ a ∈ S.filter (fun a => i a = j), s a
  let N (j : ℕ) : ℤ := ∑ a ∈ S.filter (fun a => i a = j), (1 : ℤ)
  let A : ℤ := T 0 - T 2
  let B : ℤ := T 1 - T 2
  have hw₁ : w₀ ≠ 1 := hw₀.ne_one (by decide)
  have hw₂ : w₀ ^ 2 ≠ 1 := hw₀.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hw₂₁ : w₀ ^ 2 ≠ w₀ := by
    intro he
    have h : (2 : ℕ) = 1 := hw₀.pow_inj (by decide) (by decide) (by simpa only [pow_one] using he)
    omega
  have hmemS (a : ZMod p) (ha : a ∈ S) : a ≠ 0 ∧ a ≠ 1 := by simpa [S] using ha
  have hvals (a : ZMod p) (ha : a ∈ S) :
      i a < 3 ∧ a ^ (2 * k) = w₀ ^ (i a) ∧ χ a = ζ ^ (i a) := by
    obtain ⟨j, hj, hpow, hval⟩ := hvalues a (hmemS a ha).1
    change a ^ (2 * k) = w₀ ^ j at hpow
    have he : i a = j := by
      interval_cases j <;> simp [i, hpow, hw₁, hw₂, hw₂₁]
    rw [he]
    exact ⟨hj, hpow, hval⟩
  have hi (a : ZMod p) (ha : a ∈ S) : i a < 3 := (hvals a ha).1
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hs (a : ZMod p) (ha : a ∈ S) : s a = 1 ∨ s a = -1 :=
    quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm (hmemS a ha).2))
  have hq (a : ZMod p) : (1 - a) ^ (3 * k) = ((s a : ℤ) : ZMod p) := by
    have h := quadraticChar_eq_pow_of_char_ne_two' hF (1 - a)
    rw [ZMod.card, show p / 2 = 3 * k by omega] at h
    exact h.symm
  have hζrel : 1 + ζ + ζ ^ 2 = 0 :=
    cubic_relation hζ.pow_eq_one (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hζ.ne_one (by decide))))
  have hζmul : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ.pow_eq_one]
  have hζinv : ζ⁻¹ = ζ ^ 2 := (eq_inv_of_mul_eq_one_left hζmul).symm
  have hζalt : (ζ ^ 2) ^ 2 = ζ := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, hζ.pow_eq_one, one_mul, pow_one]
  have hζrel' : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := by
    rw [hζalt, add_right_comm, hζrel]
  -- the quadratic character with complex values
  let ψ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hψ (a : ZMod p) : ψ a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
    simp [ψ, MulChar.ringHomComp_apply]
  have hψinv : ψ⁻¹ = ψ := ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv
  have hJ : jacobiSum χ ψ = (A : ℂ) + (B : ℂ) * ζ := by
    rw [jacobiSum_eq_sum_sdiff]
    calc
      _ = ∑ a ∈ S, ((s a : ℤ) : ℂ) * ζ ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        rw [(hvals a ha).2.2, hψ, mul_comm]
      _ = _ := by
        rw [sum_weighted S i hi s ζ hζrel]
  have hJ' : jacobiSum χ⁻¹ ψ⁻¹ = (A : ℂ) + (B : ℂ) * ζ ^ 2 := by
    rw [hψinv, jacobiSum_eq_sum_sdiff]
    calc
      _ = ∑ a ∈ S, ((s a : ℤ) : ℂ) * (ζ ^ 2) ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        rw [MulChar.inv_apply_eq_inv', (hvals a ha).2.2, ← inv_pow, hζinv, hψ, mul_comm]
      _ = _ := by
        rw [sum_weighted S i hi s (ζ ^ 2) hζrel']
  have hχ : χ ≠ 1 := by
    intro h
    exact hζ.ne_one (by decide) (hχg.symm.trans (MulChar.eq_one_iff.mp h g))
  have hψ1 : ψ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one hF)
  have hχψ : χ * ψ ≠ 1 := by
    intro h
    have he := MulChar.eq_one_iff.mp h g
    rw [MulChar.mul_apply, hχg, hψ] at he
    have hsq : ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, quadraticChar_sq_one g.ne_zero, Int.cast_one]
    have h2 : ζ ^ 2 = 1 := by linear_combination (ζ * ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) + 1) * he - ζ ^ 2 * hsq
    exact hζ.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide) h2
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv hchar hχ hψ1 hχψ
  rw [hJ, hJ', ZMod.card] at hn
  have hnC : (A : ℂ) ^ 2 - (A : ℂ) * (B : ℂ) + (B : ℂ) ^ 2 = (p : ℂ) := by
    linear_combination hn - (A : ℂ) * (B : ℂ) * hζrel - (B : ℂ) ^ 2 * hζmul
  have hnZ : A ^ 2 - A * B + B ^ 2 = (p : ℤ) := by exact_mod_cast hnC
  -- reductions modulo p
  have hwrel : 1 + w₀ + w₀ ^ 2 = 0 :=
    cubic_relation hw₀.pow_eq_one (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hw₁))
  have hwalt : (w₀ ^ 2) ^ 2 = w₀ := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add, hw₀.pow_eq_one, one_mul, pow_one]
  have hwrel' : 1 + w₀ ^ 2 + (w₀ ^ 2) ^ 2 = 0 := by
    rw [hwalt, add_right_comm, hwrel]
  have hpow2 (a : ZMod p) (ha : a ∈ S) : a ^ (4 * k) = (w₀ ^ 2) ^ (i a) := by
    rw [show 4 * k = 2 * k * 2 by ring, pow_mul, (hvals a ha).2.1]
    exact pow_right_comm w₀ (i a) 2
  have restrict (f : ZMod p → ZMod p) (h0 : f 0 = 0) (h1 : f 1 = 0) :
      (∑ a : ZMod p, f a) = ∑ a ∈ S, f a := by
    dsimp only [S]
    rw [sum_sdiff_eq_sub (subset_univ _), sum_pair zero_ne_one, h0, h1, add_zero, sub_zero]
  have hsum1 : (∑ a : ZMod p, a ^ (2 * k) * (1 - a) ^ (3 * k)) = (A : ZMod p) + (B : ZMod p) * w₀ := by
    rw [restrict _ (by simp; omega) (by simp; omega)]
    calc
      _ = ∑ a ∈ S, ((s a : ℤ) : ZMod p) * w₀ ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        rw [(hvals a ha).2.1, hq, mul_comm]
      _ = _ := by
        rw [sum_weighted S i hi s w₀ hwrel]
  have hsum2 : (∑ a : ZMod p, a ^ (4 * k) * (1 - a) ^ (3 * k)) =
      (A : ZMod p) + (B : ZMod p) * w₀ ^ 2 := by
    rw [restrict _ (by simp; omega) (by simp; omega)]
    calc
      _ = ∑ a ∈ S, ((s a : ℤ) : ZMod p) * (w₀ ^ 2) ^ (i a) := by
        apply sum_congr rfl
        intro a ha
        rw [hpow2 a ha, hq, mul_comm]
      _ = _ := by
        rw [sum_weighted S i hi s (w₀ ^ 2) hwrel']
  have hbin1 : (∑ a : ZMod p, a ^ (2 * k) * (1 - a) ^ (3 * k)) = 0 := by
    rw [binomial_sum g hg (by omega)]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [if_neg, mul_zero]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hbin2 : (∑ a : ZMod p, a ^ (4 * k) * (1 - a) ^ (3 * k)) =
      -(((3 * k).choose (2 * k) : ℕ) : ZMod p) := by
    rw [binomial_sum g hg (by omega), sum_eq_single_of_mem (2 * k) (mem_range.mpr (by omega))]
    · rw [if_pos ⟨1, by omega⟩, show (-1 : ZMod p) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]
      ring
    · intro j hj hne
      have hj' := mem_range.mp hj
      rw [if_neg, mul_zero]
      intro hd
      by_cases hle : 2 * k ≤ j
      · have hd' : (p - 1) ∣ j - 2 * k := by
          have e : 4 * k + j = (j - 2 * k) + (p - 1) := by omega
          rw [e] at hd
          exact (Nat.dvd_add_left (dvd_refl _)).mp hd
        have := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
        omega
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  -- counting the classes: the two nontrivial classes have equal size
  have hpw1 : (∑ a : ZMod p, a ^ (2 * k)) = 0 := by
    rw [power_sum g hg (by omega), if_neg]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpw2 : (∑ a : ZMod p, a ^ (4 * k)) = 0 := by
    rw [power_sum g hg (by omega), if_neg]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hcount (w : ZMod p) (hw : 1 + w + w ^ 2 = 0) (e : ℕ)
      (hpe : ∀ a ∈ S, a ^ e = w ^ (i a)) (he0 : e ≠ 0) (hpw : (∑ a : ZMod p, a ^ e) = 0) :
      ((N 0 - N 2 : ℤ) : ZMod p) + ((N 1 - N 2 : ℤ) : ZMod p) * w = -1 := by
    have e3 : (∑ a ∈ S, a ^ e) = -1 := by
      have e4 := sum_sdiff (s₁ := ({0, 1} : Finset (ZMod p))) (s₂ := univ)
        (f := fun a : ZMod p => a ^ e) (subset_univ _)
      rw [sum_pair zero_ne_one, hpw, zero_pow he0, one_pow, zero_add] at e4
      change (∑ a ∈ S, a ^ e) + 1 = 0 at e4
      linear_combination e4
    have e5 : (∑ a ∈ S, ((1 : ℤ) : ZMod p) * w ^ (i a)) = -1 := by
      rw [← e3]
      apply sum_congr rfl
      intro a ha
      rw [hpe a ha, Int.cast_one, one_mul]
    rw [sum_weighted S i hi (fun _ => (1 : ℤ)) w hw] at e5
    exact e5
  have hc1 := hcount w₀ hwrel (2 * k) (fun a ha => (hvals a ha).2.1) (by omega) hpw1
  have hc2 := hcount (w₀ ^ 2) hwrel' (4 * k) hpow2 (by omega) hpw2
  have hcardS : S.card = p - 2 := by
    dsimp only [S]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair zero_ne_one]
  have hNc (j : ℕ) : N j = ((S.filter (fun a => i a = j)).card : ℤ) := by
    simp [N]
  have hNb (j : ℕ) : 0 ≤ N j ∧ N j < p := by
    rw [hNc]
    have := card_filter_le S (fun a => i a = j)
    have := hp.two_le
    omega
  have hN : N 1 = N 2 := by
    have hz : ((N 1 - N 2 : ℤ) : ZMod p) * (w₀ * (1 - w₀)) = 0 := by
      linear_combination hc1 - hc2
    have hne : w₀ * (1 - w₀) ≠ 0 :=
      mul_ne_zero (hw₀.ne_zero (by decide)) (sub_ne_zero.mpr (Ne.symm hw₁))
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp hz).resolve_right hne)
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.mpr
      ⟨by have := hNb 1; have := hNb 2; omega, by have := hNb 1; have := hNb 2; omega⟩)
    omega
  have hpar (j : ℕ) : 2 ∣ T j - N j := by
    have e : T j - N j = ∑ a ∈ S.filter (fun a => i a = j), (s a - 1) := by
      simp only [T, N, sum_sub_distrib]
    rw [e]
    apply dvd_sum
    intro a ha
    rcases hs a (mem_filter.mp ha).1 with h | h <;> rw [h] <;> norm_num
  have hsum3 : T 0 + T 1 + T 2 = -1 := by
    have h := sum_fiberwise_of_maps_to (s := S) (t := range 3) (g := i)
      (fun a ha => mem_range.mpr (hi a ha)) s
    simp only [sum_range_succ, sum_range_zero, zero_add] at h
    have e1 : (∑ a : ZMod p, s a) = 0 := by
      have e := (Equiv.subLeft (1 : ZMod p)).sum_comp (fun b => quadraticChar (ZMod p) b)
      simp only [Equiv.subLeft_apply] at e
      exact e.trans (quadraticChar_sum_zero hF)
    have e2 := sum_sdiff (s₁ := ({0, 1} : Finset (ZMod p))) (s₂ := univ) (f := s) (subset_univ _)
    have hs0 : s 0 = 1 := by simp [s]
    have hs1 : s 1 = 0 := by simp [s]
    rw [sum_pair zero_ne_one, e1, hs0, hs1] at e2
    change (∑ a ∈ S, s a) + (1 + 0) = 0 at e2
    have h' : T 0 + T 1 + T 2 = ∑ a ∈ S, s a := h
    linarith
  have hA : A = T 0 - T 2 := rfl
  have hB : B = T 1 - T 2 := rfl
  obtain ⟨Y, hY⟩ : ∃ Y, B = 2 * Y :=
    ⟨B / 2, by have := hpar 1; have := hpar 2; omega⟩
  have hX3 : (A - Y) % 3 = 2 := by omega
  rw [hY] at hnZ
  have hrepX : (p : ℤ) = (A - Y) ^ 2 + 3 * Y ^ 2 := by linear_combination -hnZ
  have hrepx : (p : ℤ) = (x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2 := by exact_mod_cast hrep
  have hxX : (x : ℤ) = -(A - Y) := by
    rcases rep_unique hrepx hrepX with h | h
    · exfalso
      omega
    · exact h
  have a1 : (A : ZMod p) + (B : ZMod p) * w₀ = 0 := hsum1.symm.trans hbin1
  have a2 : (A : ZMod p) + (B : ZMod p) * w₀ ^ 2 = -(((3 * k).choose (2 * k) : ℕ) : ZMod p) :=
    hsum2.symm.trans hbin2
  have hxz : (x : ZMod p) = -((A : ZMod p) - (Y : ZMod p)) := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) hxX
    push_cast at e
    exact e
  have hBz : (B : ZMod p) = 2 * (Y : ZMod p) := by
    rw [hY]
    push_cast
    ring
  have hsym : (3 * k).choose k = (3 * k).choose (2 * k) := by
    rw [← Nat.choose_symm (show 2 * k ≤ 3 * k by omega)]
    congr 1
    omega
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [hsym]
  push_cast
  linear_combination a2 - (B : ZMod p) * hwrel + a1 - 2 * hxz + hBz

end OMA.JacobiBinomial

theorem OMA.solution : OMA.R_oeis_a399358_R1_H2_R1.H1 := by
  intro p x y hp h6 hrep hx
  exact OMA.JacobiBinomial.jacobi_congruence p x y hp h6 hrep hx
