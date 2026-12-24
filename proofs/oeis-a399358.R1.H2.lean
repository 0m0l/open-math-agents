import OMAReductions.R_oeis_a399358_R1
import Mathlib
-- Credit: @sturdy4days. The binomial point-count reduction is by @SantaDemolisher.
/-
The two independent arithmetic inputs are the binomial congruence of Hudson and Williams
(Trans. AMS 281 (1984), equation (9.1), with normalization (4.4)), and a cubic character
at 7. In the second input the two possible square roots are distinguished below
by quadratic reciprocity at 7. See Silverman and Stange, arXiv:0912.1831,
Lemma 32(b), for the relevant cubic reciprocity law in the Eisenstein integers.
-/
namespace OMA.R_oeis_a399358_R1_H2_R1

/-- Quadratic reciprocity changes the sign at the two primes congruent to
three modulo four, while the class of p modulo seven is the square one. -/
private theorem seven_nonsquare (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) :
    ∀ y : ZMod p, y^2 ≠ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp4 : p % 4 = 3 := by omega
  have hp7 : p % 7 = 1 := by omega
  have flip := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := p) (q := 7) hp4 (by decide) (by omega)
  intro y hy
  have hsq : IsSquare ((7 : ℕ) : ZMod p) := ⟨y, by simpa [pow_two] using hy.symm⟩
  apply flip.mp hsq
  rw [← ZMod.natCast_mod p 7, hp7, Nat.cast_one]
  exact ⟨1, by simp⟩

/-- The Hudson–Williams binomial congruence with the choice of sign `x ≡ 1 (mod 3)`. -/
def H1 : Prop := ∀ p x y : ℕ, p.Prime → p % 6 = 1 → p = x^2 + 3*y^2 → x % 3 = 1 →
  Nat.ModEq p (((p-1)/2).choose ((p-1)/6)) (2*x)

/-- The cubic character of 7 along the quadratic family of primes. -/
def H2 : Prop := ∀ t : ℕ, let p := 7056*t^2+1092*t+43
  p.Prime → Nat.ModEq p (7^((p-1)/3)) (84*t+6)

theorem main : H1 → H2 → OMA.R_oeis_a399358_R1.H2 := by
  intro binomial cubic t
  let p := 7056*t^2+1092*t+43
  change p.Prime → Nat.ModEq p (((p-1)/2).choose ((p-1)/3) * 7^((p-1)/6)) (168*t+13)
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have h84 : p % 84 = 43 := by dsimp [p]; omega
  have h6 : p % 6 = 1 := by omega
  have hform : p = (42*t+4)^2+3*(42*t+3)^2 := by dsimp [p]; ring
  have hc := binomial p (42*t+4) (42*t+3) hp h6 hform (by omega)
  have hsym : ((p-1)/2).choose ((p-1)/3) = ((p-1)/2).choose ((p-1)/6) := by
    rw [← show (p-1)/2 - (p-1)/3 = (p-1)/6 by omega,
      Nat.choose_symm (by omega : (p-1)/3 ≤ (p-1)/2)]
  let a : ZMod p := 84*(t : ZMod p)+7
  let z : ZMod p := 7^((p-1)/6)
  have zero : (7056 : ZMod p)*(t : ZMod p)^2+1092*t+43 = 0 := by
    calc
      _ = ((7056*t^2+1092*t+43 : ℕ) : ZMod p) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self p
  have rel : a^2-a+1 = 0 := by dsimp [a]; linear_combination zero
  have hcu : Nat.ModEq p (7^((p-1)/3)) (84*t+6) := cubic t hp
  have hzc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hcu
  push_cast at hzc
  have square : z^2 = a-1 := by
    dsimp [z, a]
    rw [← pow_mul, show (p-1)/6*2 = (p-1)/3 by omega, hzc]
    ring
  have sign : legendreSym p 7 = -1 := by
    apply (legendreSym.eq_neg_one_iff p).mpr
    rintro ⟨y, hy⟩
    exact seven_nonsquare p h84 y (by simpa [pow_two] using hy.symm)
  have cube : z^3 = -1 := by
    dsimp [z]
    rw [← pow_mul, show (p-1)/6*3 = p/2 by omega]
    simpa [sign] using (legendreSym.eq_pow p 7).symm
  have unit : a*(a-1) = -1 := by linear_combination rel
  have nonzero : a-1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at unit
    exact zero_ne_one ((neg_eq_zero.mp unit.symm).symm)
  have root : z = a := by
    apply mul_right_cancel₀ nonzero
    calc
      z*(a-1) = z^3 := by rw [← square]; ring
      _ = a*(a-1) := cube.trans unit.symm
  have hbin := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hc
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [hsym]
  push_cast at hbin ⊢
  rw [hbin, show (7 : ZMod p)^((p-1)/6) = a from root]
  dsimp [a] at rel ⊢
  linear_combination rel

end OMA.R_oeis_a399358_R1_H2_R1
namespace Sol_0
/-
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

theorem solution : OMA.R_oeis_a399358_R1_H2_R1.H1 := by
  intro p x y hp h6 hrep hx
  exact OMA.JacobiBinomial.jacobi_congruence p x y hp h6 hrep hx
end Sol_0
namespace Sol_1
/-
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

theorem solution : OMA.R_oeis_a399358_R1_H2_R1.H2 := by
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
end Sol_1
theorem OMA.solution : OMA.R_oeis_a399358_R1.H2 :=
  OMA.R_oeis_a399358_R1_H2_R1.main Sol_0.solution Sol_1.solution
