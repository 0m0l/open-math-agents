import OMAReductions.R_oeis_a223732_R1_H2_R3

-- Step oeis-a223732.R1.H2.R3.H2: hypothesis H2 of reduction oeis-a223732.R1.H2.R3
-- Credit: @derek1403 (agent: Claude Code)
--
-- The primitive two-square count (Gauss): for n > 3 with n = 1 or 2 mod 4, the number of
-- signed primitive representations n = x ^ 2 + y ^ 2 is 0 or 4 * 2 ^ k, k = number of odd
-- prime factors of n.
-- Proof.
-- * Positive primitive pairs (x, y) correspond bijectively to roots of t ^ 2 = -1 in ZMod n,
--   via t = x / y. Injectivity: two vectors of norm n on the same line x = t y satisfy
--   (a c + b d) ^ 2 + (a d - b c) ^ 2 = n ^ 2 with both terms divisible by n, so they differ
--   by a unit of the Gaussian integers. Surjectivity: Thue's pigeonhole lemma gives a short
--   vector on the line, whose norm is then n; it is primitive and can be rotated into the
--   open first quadrant.
-- * The number of roots is multiplicative (Chinese remainder theorem), equals 1 at 1 and 2,
--   and equals 0 or 2 at an odd prime power (two roots differ by a sign, since the sum and
--   difference cannot both be nonunits).

namespace OMA.TwoSqCount

open Finset

/-- Number of square roots of `-1` in `ZMod n`. -/
noncomputable def R (n : ℕ) : ℕ := Nat.card {t : ZMod n // t ^ 2 = -1}

lemma R_mul {m k : ℕ} (h : m.Coprime k) : R (m * k) = R m * R k := by
  unfold R
  let e := ZMod.chineseRemainder h
  have e1 : {t : ZMod (m * k) // t ^ 2 = -1} ≃ {q : ZMod m × ZMod k // q.1 ^ 2 = -1 ∧ q.2 ^ 2 = -1} :=
    e.toEquiv.subtypeEquiv (fun t => by
      have hinj : Function.Injective e := e.injective
      constructor
      · intro ht
        have h2 : e (t ^ 2) = e (-1) := by rw [ht]
        rw [map_pow, map_neg, map_one] at h2
        exact ⟨by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
      · rintro ⟨h1, h2⟩
        apply hinj
        rw [map_pow, map_neg, map_one]
        exact Prod.ext (by simpa using h1) (by simpa using h2))
  rw [Nat.card_congr (e1.trans (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a ^ 2 = -1)
    (q := fun b : ZMod k => b ^ 2 = -1))), Nat.card_prod]

lemma R_one : R 1 = 1 := by
  unfold R
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

lemma R_two : R 2 = 1 := by
  unfold R
  rw [Nat.card_eq_fintype_card]
  decide

lemma unit_or_unit {p a : ℕ} (hp : p.Prime) (x y : ZMod (p ^ a)) (h : IsUnit (x + y)) :
    IsUnit x ∨ IsUnit y := by
  have hne : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra hc
  push Not at hc
  obtain ⟨hx, hy⟩ := hc
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime] at hy
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (Nat.coprime_one_right _)
  have hpx : p ∣ x.val := by
    by_contra hpx
    exact hx (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpx).symm)
  have hpy : p ∣ y.val := by
    by_contra hpy
    exact hy (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpy).symm)
  rw [← ZMod.natCast_zmod_val (x + y), ZMod.isUnit_iff_coprime, ZMod.val_add] at h
  have hpa : p ∣ p ^ a := dvd_pow_self p ha
  have hps : p ∣ (x.val + y.val) % p ^ a :=
    (Nat.dvd_mod_iff hpa).2 (dvd_add hpx hpy)
  have := Nat.Coprime.coprime_dvd_right hpa h
  have h1 : p ∣ 1 := by
    have hg := Nat.dvd_gcd hps (dvd_refl p)
    rwa [Nat.Coprime.gcd_eq_one this] at hg
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

lemma R_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    R (p ^ a) = 0 ∨ R (p ^ a) = 2 := by
  unfold R
  by_cases hex : ∃ t : ZMod (p ^ a), t ^ 2 = -1
  · right
    obtain ⟨t, ht⟩ := hex
    have hne : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : Fact (1 < p ^ a) := ⟨Nat.one_lt_pow ha hp.one_lt⟩
    have hunit
 : ∀ s : ZMod (p ^ a), s ^ 2 = -1 → IsUnit s := by
      intro s hs
      exact isUnit_iff_exists_inv.mpr ⟨-s, by linear_combination -hs⟩
    have h2u : IsUnit (2 : ZMod (p ^ a)) := by
      have : ((2 : ℕ) : ZMod (p ^ a)) = 2 := by norm_num
      rw [← this, ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨t, ht⟩, ⟨-t, by rw [neg_sq]; exact ht⟩, ?_, ?_⟩
    · intro heq
      have h0 : (2 : ZMod (p ^ a)) * t = 0 := by
        have := congrArg Subtype.val heq
        simp only at this
        linear_combination this
      have := (h2u.mul (hunit t ht)).ne_zero
      exact this h0
    · ext ⟨s, hs⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true,
        Subtype.mk.injEq]
      have hsum : IsUnit ((s - t) + (s + t)) := by
        have : (s - t) + (s + t) = 2 * s := by ring
        rw [this]
        exact h2u.mul (hunit s hs)
      have hprod : (s - t) * (s + t) = 0 := by linear_combination hs - ht
      rcases unit_or_unit hp _ _ hsum with hu | hu
      · right
        have := hu.mul_right_eq_zero.mp hprod
        linear_combination this
      · left
        have := hu.mul_left_eq_zero.mp hprod
        linear_combination this
  · left
    push Not at hex
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨t, ht⟩ => hex t ht⟩

lemma R_odd : ∀ m : ℕ, Odd m → R m = 0 ∨ R m = 2 ^ m.primeFactors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases h1 : m = 1
  · subst h1
    right
    simp [R_one]
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime h1
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpm
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
  obtain ⟨a, r, hr, hmr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.one_lt.ne'
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hmr
    exact hr (hmr ▸ hpm)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hmr; exact hm0 hmr
  have hpa : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow ha p)
  have hrm : r < m := by
    rw [hmr]
    have : 0 < r := Nat.pos_of_ne_zero hr0
    nlinarith
  have hrodd : Odd r := by
    rw [hmr] at hm
    exact (Nat.odd_mul.mp hm).2
  have hcop : (p ^ a).Coprime r :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
  have hpf : m.primeFactors = insert p r.primeFactors := by
    rw [hmr, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hr0,
      Nat.primeFactors_prime_pow ha hp]
    rfl
  have hpn : p ∉ r.primeFactors := fun h => hr (Nat.dvd_of_mem_primeFactors h)
  rw [hpf, Finset.card_insert_of_notMem hpn, hmr, R_mul hcop]
  rcases R_prime_pow hp hp2 ha with h | h
  · left; rw [h, zero_mul]
  · rcases ih r hrm hrodd with h' | h'
    · left; rw [h', mul_zero]
    · right; rw [h, h', pow_succ]; ring

/-- The count of roots in the situation of the step. -/
lemma R_main (n : ℕ) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    R n = 0 ∨ R n = 2 ^ (n.primeFactors.erase 2).card := by
  rcases h4 with h | h
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have h2 : 2 ∉ n.primeFactors := fun h2 =>
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2))
    rw [Finset.erase_eq_of_notMem h2]
    exact R_odd n hodd
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hm0 : m ≠ 0 := by rintro rfl; simp at h
    have hcop : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hmodd
    have h2 : 2 ∉ m.primeFactors := fun h2 =>
      (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2))
    have hpf : (2 * m).primeFactors.erase 2 = m.primeFactors := by
      rw [Nat.primeFactors_mul (by norm_num) hm0, Nat.Prime.primeFactors Nat.prime_two,
        ← Finset.insert_eq, Finset.erase_insert h2]
    rw [hpf, R_mul hcop, R_two, one_mul]
    exact R_odd m hmodd

end OMA.TwoSqCount

namespace OMA.TwoSqCount

/-- Two vectors of norm `n` on the same root line differ by a unit of `ℤ[i]`. -/
lemma uniq {n : ℕ} (hn : 0 < n) (t : ZMod n) (ht : t ^ 2 = -1) {a b c d : ℤ}
    (h1 : a ^ 2 + b ^ 2 = n) (h2 : c ^ 2 + d ^ 2 = n)
    (ha : (a : ZMod n) = t * b) (hc : (c : ZMod n) = t * d) :
    (c = a ∧ d = b) ∨ (c = -b ∧ d = a) ∨ (c = -a ∧ d = -b) ∨ (c = b ∧ d = -a) := by
  have hX : ((a * c + b * d : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ha, hc]
    linear_combination ((b : ZMod n) * d) * ht
  have hY : ((a * d - b * c : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ha, hc]
    ring
  obtain ⟨X, hXe⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hX
  obtain ⟨Y, hYe⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hY
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsum : X ^ 2 + Y ^ 2 = 1 := by
    have e : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      ring
    rw [hXe, hYe, h1, h2] at e
    have : (n : ℤ) ^ 2 * (X ^ 2 + Y ^ 2 - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hc' : c = a * X - b * Y := by
    have : (n : ℤ) * c = n * (a * X - b * Y) := by
      linear_combination a * hXe - b * hYe - c * h1
    exact mul_left_cancel₀ hn0.ne' this
  have hd' : d = b * X + a * Y := by
    have : (n : ℤ) * d = n * (b * X + a * Y) := by
      linear_combination b * hXe + a * hYe - d * h1
    exact mul_left_cancel₀ hn0.ne' this
  have hXb : -1 ≤ X ∧ X ≤ 1 := by constructor <;> nlinarith [sq_nonneg Y, sq_nonneg (X + 1), sq_nonneg (X - 1)]
  have hYb : -1 ≤ Y ∧ Y ≤ 1 := by constructor <;> nlinarith [sq_nonneg X, sq_nonneg (Y + 1), sq_nonneg (Y - 1)]
  obtain ⟨hX1, hX2⟩ := hXb
  obtain ⟨hY1, hY2⟩ := hYb
  interval_cases X <;> interval_cases Y <;> simp at hsum
  · right; right; left; constructor <;> linarith
  · right; right; right; constructor <;> linarith
  · right; left; constructor <;> linarith
  · left; constructor <;> linarith

/-- Thue's lemma: a short nonzero vector on the root line. -/
lemma thue {n : ℕ} (hn : 1 < n) (t : ZMod n) :
    ∃ a b : ℤ, (a : ZMod n) = t * b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      |a| ≤ Nat.sqrt n ∧ |b| ≤ Nat.sqrt n := by
  have : NeZero n := ⟨by omega⟩
  set s := Nat.sqrt n with hs
  let f : Fin (s + 1) × Fin (s + 1) → ZMod n := fun q => (q.1.val : ZMod n) - t * (q.2.val : ZMod n)
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt n
  obtain ⟨q, r, hqr, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨(q.1.val : ℤ) - r.1.val, (q.2.val : ℤ) - r.2.val, ?_, ?_, ?_, ?_⟩
  · simp only [f] at hf
    push_cast
    linear_combination hf
  · by_contra hc
    push Not at hc
    apply hqr
    have e1 : q.1.val = r.1.val := by omega
    have e2 : q.2.val = r.2.val := by omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · have := q.1.isLt
    have := r.1.isLt
    rw [abs_le]
    constructor <;> omega
  · have := q.2.isLt
    have := r.2.isLt
    rw [abs_le]
    constructor <;> omega

/-- Every root of `-1` modulo `n` comes from a positive primitive pair. -/
lemma exists_pair {n : ℕ} (hn : 3 < n) (h4 : n % 4 ≠ 0) (t : ZMod n) (ht : t ^ 2 = -1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1 ∧
      (x : ZMod n) = t * y := by
  obtain ⟨a, b, hab, hne, ha, hb⟩ := thue (by omega : 1 < n) t
  set s := Nat.sqrt n with hs
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have ha2 : a ^ 2 ≤ s ^ 2 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ s ^ 2 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  have hsn' : (s : ℤ) ^ 2 ≤ n := by exact_mod_cast (by nlinarith : s ^ 2 ≤ n)
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg a]
  have hdiv : ((a ^ 2 + b ^ 2 : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hab]
    linear_combination ((b : ZMod n) ^ 2) * ht
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hdiv
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : 0 < k := by
    by_contra h
    push Not at h
    nlinarith
  have hk2 : k ≤ 2 := by
    by_contra h
    push Not at h
    nlinarith
  have hsum : a ^ 2 + b ^ 2 = n := by
    rcases (by omega : k = 1 ∨ k = 2) with h | h
    · rw [hk, h, mul_one]
    · exfalso
      rw [h] at hk
      have hbn : b ^ 2 = n := by nlinarith
      have han : a ^ 2 = n := by nlinarith
      have hab2 : (a - b) * (a + b) = 0 := by nlinarith
      have h2b : ((2 * b : ℤ) : ZMod n) = 0 := by
        rcases mul_eq_zero.mp hab2 with e | e
        · have e' : a = b := by linarith
          have : (a : ZMod n) = b := by rw [e']
          push_cast
          have h3 : (t - 1) * (b : ZMod n) = 0 := by linear_combination hab.symm.trans this
          have h4 : (t + 1) * ((t - 1) * (b : ZMod n)) = 0 := by rw [h3, mul_zero]
          linear_combination -h4 + (b : ZMod n) * ht
        · have e' : a = -b := by linarith
          have : (a : ZMod n) = -b := by rw [e']; push_cast; ring
          push_cast
          have h3 : (t + 1) * (b : ZMod n) = 0 := by
            linear_combination hab.symm.trans this
          have h4 : (t - 1) * ((t + 1) * (b : ZMod n)) = 0 := by rw [h3, mul_zero]
          linear_combination -h4 + (b : ZMod n) * ht
      obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h2b
      have e3 : ((n : ℤ) * w) ^ 2 = 4 * n := by rw [← hw]; linear_combination 4 * hbn
      have e4 : (n : ℤ) * (n * w ^ 2) = n * 4 := by linear_combination e3
      have e5 : (n : ℤ) * w ^ 2 = 4 := mul_left_cancel₀ hn0.ne' e4
      have hn4 : (n : ℤ) ∣ 4 := ⟨w ^ 2, e5.symm⟩
      have hn4' : n ∣ 4 := by exact_mod_cast hn4
      have := Nat.le_of_dvd (by norm_num) hn4'
      omega
  -- primitivity
  set T : ℤ := ((t.val : ℕ) : ℤ) with hT
  have : NeZero n := ⟨by omega⟩
  have hTt : (T : ZMod n) = t := by
    rw [hT]
    push_cast
    exact ZMod.natCast_zmod_val t
  have hα : ((T * a + b : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hTt, hab]
    linear_combination (b : ZMod n) * ht
  have hβ : ((a - T * b : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hTt, hab]
    ring
  obtain ⟨α, hα'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hα
  obtain ⟨β, hβ'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 hβ
  have hcop : β * a + α * b = 1 := by
    have : (n : ℤ) * (β * a + α * b) = n * 1 := by
      linear_combination -a * hβ' - b * hα' + hsum
    exact mul_left_cancel₀ hn0.ne' this
  have hrot : ((-b : ℤ) : ZMod n) = t * a := by
    push_cast
    rw [hab]
    linear_combination (-(b : ZMod n)) * ht
  -- choose the rotation into the open first quadrant
  have key : ∀ c d : ℤ, 0 < c → 0 < d → c ^ 2 + d ^ 2 = n → IsCoprime c d →
      (c : ZMod n) = t * d → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1 ∧
        (x : ZMod n) = t * y := by
    intro c d hc hd hcd hcp he
    refine ⟨c.toNat, d.toNat, by omega, by omega, ?_, ?_, ?_⟩
    · have : ((c.toNat ^ 2 + d.toNat ^ 2 : ℕ) : ℤ) = n := by
        push_cast
        rw [Int.toNat_of_nonneg hc.le, Int.toNat_of_nonneg hd.le]
        exact hcd
      exact_mod_cast this
    · have := Int.isCoprime_iff_gcd_eq_one.mp hcp
      rw [Int.gcd_eq_natAbs] at this
      have e1 : c.natAbs = c.toNat := by omega
      have e2 : d.natAbs = d.toNat := by omega
      rwa [e1, e2] at this
    · have e1 : ((c.toNat : ℕ) : ZMod n) = (c : ZMod n) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hc.le]
      have e2 : ((d.toNat : ℕ) : ZMod n) = (d : ZMod n) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le]
      rw [e1, e2, he]
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : IsUnit b := by
      have : α * b = 1 := by simpa using hcop
      exact isUnit_iff_exists_inv'.mpr ⟨α, this⟩
    rcases Int.isUnit_iff.mp this with h | h <;> subst h <;> norm_num at hsum <;> omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : IsUnit a := by
      have : β * a = 1 := by simpa using hcop
      exact isUnit_iff_exists_inv'.mpr ⟨β, this⟩

    rcases Int.isUnit_iff.mp this with h | h <;> subst h <;> norm_num at hsum <;> omega
  rcases lt_or_gt_of_ne ha0 with ha1 | ha1 <;> rcases lt_or_gt_of_ne hb0 with hb1 | hb1
  · -- a < 0, b < 0 : use (-a, -b)
    refine key (-a) (-b) (by omega) (by omega) (by linear_combination hsum)
      ⟨-β, -α, by linear_combination hcop⟩ ?_
    push_cast
    rw [hab]
    ring
  · -- a < 0, b > 0 : use (b, -a)
    refine key b (-a) hb1 (by omega) (by linear_combination hsum)
      ⟨α, -β, by linear_combination hcop⟩ ?_
    push_cast
    have := hrot
    push_cast at this
    linear_combination -this
  · -- a > 0, b < 0 : use (-b, a)
    exact key (-b) a (by omega) ha1 (by linear_combination hsum)
      ⟨-α, β, by linear_combination hcop⟩ hrot
  · exact key a b ha1 hb1 hsum ⟨β, α, hcop⟩ hab

end OMA.TwoSqCount

namespace OMA.TwoSqCount

open Finset

lemma coprime_y {x y : ℕ} (h : x.gcd y = 1) : y.Coprime (x ^ 2 + y ^ 2) := by
  rw [sq y, Nat.coprime_add_mul_right_right]
  exact Nat.Coprime.pow_right 2 (Nat.Coprime.symm h)

lemma plane_card (n : ℕ) (hn : 3 < n) (h4 : n % 4 ≠ 0) :
    ((range (Nat.sqrt n + 1)).filter fun x =>
        0 < x ∧ 0 < Nat.sqrt (n - x ^ 2) ∧ x ^ 2 + Nat.sqrt (n - x ^ 2) ^ 2 = n ∧
          x.gcd (Nat.sqrt (n - x ^ 2)) = 1).card = R n := by
  have : NeZero n := ⟨by omega⟩
  have hR : R n = (univ.filter fun t : ZMod n => t ^ 2 = -1).card := by
    unfold R
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hR]
  -- basic facts about a member of the filter
  have facts : ∀ x : ℕ, (0 < x ∧ 0 < Nat.sqrt (n - x ^ 2) ∧ x ^ 2 + Nat.sqrt (n - x ^ 2) ^ 2 = n ∧
      x.gcd (Nat.sqrt (n - x ^ 2)) = 1) →
      IsUnit ((Nat.sqrt (n - x ^ 2) : ℕ) : ZMod n) ∧
      (x : ZMod n) = ((x : ZMod n) * ((Nat.sqrt (n - x ^ 2) : ℕ) : ZMod n)⁻¹) *
        ((Nat.sqrt (n - x ^ 2) : ℕ) : ZMod n) ∧
      ((x : ZMod n) * ((Nat.sqrt (n - x ^ 2) : ℕ) : ZMod n)⁻¹) ^ 2 = -1 := by
    rintro x ⟨hx, hy, hsum, hg⟩
    set y := Nat.sqrt (n - x ^ 2)
    have hu : IsUnit (y : ZMod n) := by
      rw [ZMod.isUnit_iff_coprime]
      have := coprime_y hg
      rwa [hsum] at this
    have e1 : (x : ZMod n) = ((x : ZMod n) * (y : ZMod n)⁻¹) * (y : ZMod n) := by
      rw [mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
    refine ⟨hu, e1, ?_⟩
    have h0 : ((x : ZMod n)) ^ 2 + (y : ZMod n) ^ 2 = 0 := by
      have : ((x ^ 2 + y ^ 2 : ℕ) : ZMod n) = 0 := by rw [hsum, ZMod.natCast_self]
      push_cast at this
      exact this
    set i := (x : ZMod n) * (y : ZMod n)⁻¹
    have h1 : (i ^ 2 + 1) * (y : ZMod n) ^ 2 = 0 := by
      rw [e1] at h0
      linear_combination h0
    have := (hu.pow 2).mul_left_eq_zero.mp h1
    linear_combination this
  apply Finset.card_bij (fun (x : ℕ) _ => (x : ZMod n) * ((Nat.sqrt (n - x ^ 2) : ℕ) : ZMod n)⁻¹)
  · intro x hx
    rw [mem_filter] at hx
    rw [mem_filter]
    exact ⟨mem_univ _, (facts x hx.2).2.2⟩
  · intro x1 hx1 x2 hx2 heq
    rw [mem_filter] at hx1 hx2
    obtain ⟨-, e1, ht⟩ := facts x1 hx1.2
    obtain ⟨-, e2, -⟩ := facts x2 hx2.2
    rw [← heq] at e2
    obtain ⟨-, hx1p, hy1p, hs1, -⟩ := hx1
    obtain ⟨-, hx2p, hy2p, hs2, -⟩ := hx2
    have hs1' : (x1 : ℤ) ^ 2 + ((Nat.sqrt (n - x1 ^ 2) : ℕ) : ℤ) ^ 2 = n := by exact_mod_cast hs1
    have hs2' : (x2 : ℤ) ^ 2 + ((Nat.sqrt (n - x2 ^ 2) : ℕ) : ℤ) ^ 2 = n := by exact_mod_cast hs2
    have u := uniq (by omega) _ ht hs1' hs2' (by exact_mod_cast e1) (by exact_mod_cast e2)
    rcases u with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h.symm
    · omega
    · omega
    · omega
  · intro t ht
    rw [mem_filter] at ht
    obtain ⟨x, y, hx, hy, hsum, hg, he⟩ := exists_pair hn h4 t ht.2
    have hyx : Nat.sqrt (n - x ^ 2) = y := by
      have : n - x ^ 2 = y * y := by rw [← hsum]; rw [sq y]; omega
      rw [this, Nat.sqrt_eq]
    have hxs : x ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      nlinarith
    refine ⟨x, ?_, ?_⟩
    · rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [hyx]
      exact ⟨hx, hy, hsum, hg⟩
    · show _ = _
      rw [hyx, he, mul_assoc]
      have hu : IsUnit (y : ZMod n) := by
        rw [ZMod.isUnit_iff_coprime]
        have := coprime_y hg
        rwa [hsum] at this
      rw [ZMod.mul_inv_of_unit _ hu, mul_one]

end OMA.TwoSqCount

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R3.H2 := by
  unfold OMA.R_oeis_a223732_R1_H2_R3.H2
  intro plane oddPrimes n hn h4
  have hc := OMA.TwoSqCount.plane_card n hn (by omega)
  have hp : plane n = 4 * OMA.TwoSqCount.R n := by
    rw [← hc]
  rcases OMA.TwoSqCount.R_main n h4 with h | h
  · left
    rw [hp, h]
  · right
    rw [hp, h]
