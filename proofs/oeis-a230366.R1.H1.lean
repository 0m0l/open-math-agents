import OMAReductions.R_oeis_a230366_R1
import Mathlib

/-!
# H1 for oeis-a230366: the doubling lemma

`a(2m) = m²` for odd squarefree `m` whose prime factors are all `≡ 1 (mod 4)`.

Paper proof. Write `S(m) = Σ_{k=0}^{m-1} k² % m`; for odd `m`, `2·a(m) = S(m)`
(`sym`, pairing `k ↔ m-k`).

**Part A** (`a_two_mul`): `a(2m) = 2·a(m) + m(m+1)/2`. For `k < m` write
`k² = m·q + r`; then `k² % 2m = r + m·(q % 2)` and, since `m` is odd,
`q ≡ k + r (mod 2)`. Pairing `k ↔ m-k` (same `r`, opposite parity) shows
exactly `(m-1)/2` indices contribute the extra `m`; the `k = m` term is `m`.

**Part B** (`four_mul_a`): every prime `p | m` is `≡ 1 (mod 4)`, so `-1` is a
square mod `p` (`ZMod.exists_sq_eq_neg_one_iff`); by CRT along the squarefree
factorisation there is `i : ZMod m` with `i² = -1` (`exists_sq_neg_one`).
Multiplication by the unit `i` reindexes the square-residue sum onto the
negated squares, whose residues are `m − r` for `r ≠ 0`; since `m` is
squarefree the only nilpotent is `0`, hence `2·S(m) = m·(m−1)`, i.e.
`4·a(m) = m·(m−1)`.

Combining: `a(2m) = m(m−1)/2 + m(m+1)/2 = m²`.
-/

namespace OMA.A230366H1

/-- Icc-range bridge (reused from the H2 chain). -/
theorem sum_Icc_one_eq_range (q : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 q, f k = ∑ i ∈ Finset.range q, f (i + 1) := by
  induction q with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.range_zero, Finset.sum_empty,
      Finset.sum_empty]
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le q)) f, ih, Finset.sum_range_succ]

/-- Squares are symmetric around `n/2` (reused from the H2 chain). -/
theorem sq_mod_self_sub (n k : ℕ) (hk : k ≤ n) : (n - k) ^ 2 % n = k ^ 2 % n := by
  have h2 : ((n : ℤ) - (k : ℤ)) ^ 2 ≡ ((k : ℤ)) ^ 2 [ZMOD ((n : ℤ))] := by
    have hm : ((n : ℤ) - (k : ℤ)) ≡ -((k : ℤ)) [ZMOD ((n : ℤ))] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    simpa [neg_sq] using hm.pow 2
  have h4 : (((n - k) ^ 2 : ℕ) : ℤ) ≡ ((k ^ 2 : ℕ) : ℤ) [ZMOD ((n : ℤ))] := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hk]
    exact h2
  rwa [Int.natCast_modEq_iff] at h4

/-- SYM: for odd `n` the full residue sum is twice the half sum
(reused from the H2 chain). -/
theorem sym {n : ℕ} (hn : Odd n) :
    2 * OMA.S_oeis_a230366.a n = ∑ x ∈ Finset.range n, x ^ 2 % n := by
  obtain ⟨q, rfl⟩ := hn
  set f : ℕ → ℕ := fun x => x ^ 2 % (2 * q + 1) with hf
  have hq2 : (2 * q + 1) / 2 = q := by omega
  have haIcc : OMA.S_oeis_a230366.a (2 * q + 1) = ∑ k ∈ Finset.Icc 1 q, f k := by
    show ∑ k ∈ Finset.Icc 1 ((2 * q + 1) / 2), k ^ 2 % (2 * q + 1) = _
    rw [hq2]
  have hf0 : f 0 = 0 := by simp [hf]
  have hsplit : ∑ x ∈ Finset.range (2 * q + 1), f x
      = (∑ i ∈ Finset.range q, f (i + 1) + ∑ i ∈ Finset.range q, f (q + i + 1)) + f 0 := by
    have h3 : 2 * q = q + q := by ring
    rw [Finset.sum_range_succ', h3, Finset.sum_range_add]
  have hsecond : ∑ i ∈ Finset.range q, f (q + i + 1) = ∑ i ∈ Finset.range q, f (i + 1) := by
    have hstep : ∑ i ∈ Finset.range q, f (q + i + 1) = ∑ i ∈ Finset.range q, f (q - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsymm : ((2 * q + 1) - (q + i + 1)) = q - i := by omega
      have hle : q + i + 1 ≤ 2 * q + 1 := by omega
      have := sq_mod_self_sub (2 * q + 1) (q + i + 1) hle
      rw [hsymm] at this
      exact this.symm
    rw [hstep]
    have hform : ∀ i ∈ Finset.range q, q - i = (q - 1 - i) + 1 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      omega
    rw [Finset.sum_congr rfl (fun i hi => by rw [hform i hi])]
    exact Finset.sum_range_reflect (fun j => f (j + 1)) q
  have hfirst : ∑ i ∈ Finset.range q, f (i + 1) = OMA.S_oeis_a230366.a (2 * q + 1) := by
    rw [haIcc, sum_Icc_one_eq_range]
  rw [hsplit, hf0, hsecond, hfirst]
  ring

/-- Key div-mod identity: reduction mod `2m` splits into reduction mod `m`
plus an extra `m` when the quotient by `m` is odd. -/
theorem mod_two_mul {m x : ℕ} (hm : 0 < m) :
    x % (2 * m) = x % m + m * ((x / m) % 2) := by
  have h1 : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have hlt : x % m < m := Nat.mod_lt _ hm
  have h2 : 2 * (x / m / 2) + (x / m) % 2 = x / m := Nat.div_add_mod (x / m) 2
  rcases Nat.mod_two_eq_zero_or_one (x / m) with hb | hb
  · -- even quotient: `x = (2m)·(x/m/2) + x % m`
    have hq : x / m = 2 * (x / m / 2) := by omega
    have hx : x = x % m + (x / m / 2) * (2 * m) := by
      calc x = m * (x / m) + x % m := h1.symm
        _ = m * (2 * (x / m / 2)) + x % m := by conv_lhs => rw [hq]
        _ = x % m + (x / m / 2) * (2 * m) := by ring
    conv_lhs => rw [hx]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : x % m < 2 * m),
      hb, Nat.mul_zero, Nat.add_zero]
  · -- odd quotient: `x = (2m)·(x/m/2) + (x % m + m)`
    have hq : x / m = 2 * (x / m / 2) + 1 := by omega
    have hx : x = (x % m + m) + (x / m / 2) * (2 * m) := by
      calc x = m * (x / m) + x % m := h1.symm
        _ = m * (2 * (x / m / 2) + 1) + x % m := by conv_lhs => rw [hq]
        _ = (x % m + m) + (x / m / 2) * (2 * m) := by ring
    conv_lhs => rw [hx]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : x % m + m < 2 * m),
      hb, Nat.mul_one]

/-- For odd `m`, the parity of `k² / m` equals the parity of `k + (k² % m)`. -/
theorem quot_parity {m k : ℕ} (hm : Odd m) :
    (k ^ 2 / m) % 2 = (k + k ^ 2 % m) % 2 := by
  obtain ⟨t, rfl⟩ := hm
  show k ^ 2 / (2 * t + 1) ≡ k + k ^ 2 % (2 * t + 1) [MOD 2]
  set q := k ^ 2 / (2 * t + 1) with hq_def
  set r := k ^ 2 % (2 * t + 1) with hr_def
  have h1 : (2 * t + 1) * q + r = k ^ 2 := Nat.div_add_mod _ _
  have hm1 : (2 * t + 1 : ℕ) ≡ 1 [MOD 2] := by
    show (2 * t + 1) % 2 = 1 % 2
    omega
  have hq1 : (2 * t + 1) * q ≡ q [MOD 2] := by
    simpa using hm1.mul_right q
  have hk2 : k ^ 2 ≡ k [MOD 2] := by
    show k ^ 2 % 2 = k % 2
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  have hsum : q + r ≡ k [MOD 2] := by
    have hmod : (2 * t + 1) * q + r ≡ k ^ 2 [MOD 2] := h1 ▸ Nat.ModEq.refl _
    exact ((hq1.add_right r).symm.trans hmod).trans hk2
  have hcancel : q + r + r ≡ k + r [MOD 2] := hsum.add_right r
  have hqq : q + r + r ≡ q [MOD 2] := by
    have h2r : (2 * r : ℕ) ≡ 0 [MOD 2] := by
      show (2 * r) % 2 = 0 % 2
      omega
    have := Nat.ModEq.add_left q h2r
    simpa [two_mul, add_assoc] using this
  exact hqq.symm.trans hcancel

/-- Exactly half of the paired indices contribute the extra `m`:
`∑_{k=1}^{m-1} (k + k² % m) % 2 = (m-1)/2`. -/
theorem count_parity (m : ℕ) (hm : Odd m) :
    ∑ k ∈ Finset.Icc 1 (m - 1), (k + k ^ 2 % m) % 2 = (m - 1) / 2 := by
  obtain ⟨t, rfl⟩ := hm
  have hm1 : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hm1]
  set f : ℕ → ℕ := fun k => (k + k ^ 2 % (2 * t + 1)) % 2 with hf
  have hpair : ∀ k ∈ Finset.Icc 1 (2 * t), f k + f (2 * t + 1 - k) = 1 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hkm : k ≤ 2 * t + 1 := by omega
    have hsq := sq_mod_self_sub (2 * t + 1) k hkm
    have hrew : f (2 * t + 1 - k) = (2 * t + 1 - k + k ^ 2 % (2 * t + 1)) % 2 := by
      simp only [hf]
      rw [hsq]
    rw [hrew]
    simp only [hf]
    omega
  have hrefl : ∑ k ∈ Finset.Icc 1 (2 * t), f (2 * t + 1 - k)
      = ∑ k ∈ Finset.Icc 1 (2 * t), f k := by
    rw [sum_Icc_one_eq_range]
    have h1 : ∀ i ∈ Finset.range (2 * t), f (2 * t + 1 - (i + 1)) = f ((2 * t - 1 - i) + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have : 2 * t + 1 - (i + 1) = (2 * t - 1 - i) + 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_range_reflect (fun j => f (j + 1)) (2 * t)]
    rw [← sum_Icc_one_eq_range]
  have h2S : 2 * ∑ k ∈ Finset.Icc 1 (2 * t), f k = 2 * t := by
    calc 2 * ∑ k ∈ Finset.Icc 1 (2 * t), f k
        = ∑ k ∈ Finset.Icc 1 (2 * t), f k + ∑ k ∈ Finset.Icc 1 (2 * t),
            f (2 * t + 1 - k) := by rw [hrefl]; ring
      _ = ∑ k ∈ Finset.Icc 1 (2 * t), (f k + f (2 * t + 1 - k)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ k ∈ Finset.Icc 1 (2 * t), 1 := Finset.sum_congr rfl hpair
      _ = 2 * t := by simp [Nat.card_Icc]
  have ht2 : (2 * t) / 2 = t := by omega
  rw [ht2]
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2S

/-- PART A: the doubling identity for odd `m`. -/
theorem a_two_mul {m : ℕ} (hm : Odd m) :
    OMA.S_oeis_a230366.a (2 * m) = 2 * OMA.S_oeis_a230366.a m + m * (m + 1) / 2 := by
  obtain ⟨t, rfl⟩ := hm
  have hm2 : (2 * (2 * t + 1)) / 2 = 2 * t + 1 := by omega
  have ha2 : OMA.S_oeis_a230366.a (2 * (2 * t + 1))
      = ∑ k ∈ Finset.Icc 1 (2 * t + 1), k ^ 2 % (2 * (2 * t + 1)) := by
    simp only [OMA.S_oeis_a230366.a]
    rw [hm2]
  rw [ha2]
  rw [Finset.sum_Icc_succ_top (show (1 : ℕ) ≤ 2 * t + 1 by omega)
    (fun k => k ^ 2 % (2 * (2 * t + 1)))]
  have htop : (2 * t + 1) ^ 2 % (2 * (2 * t + 1)) = 2 * t + 1 := by
    have h1 : (2 * t + 1) ^ 2 = (2 * t + 1) + t * (2 * (2 * t + 1)) := by ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 * t + 1 < 2 * (2 * t + 1))]
  have hpt : ∀ k ∈ Finset.Icc 1 (2 * t),
      k ^ 2 % (2 * (2 * t + 1))
        = k ^ 2 % (2 * t + 1) + (2 * t + 1) * ((k + k ^ 2 % (2 * t + 1)) % 2) := by
    intro k hk
    rw [mod_two_mul (m := 2 * t + 1) (by omega)]
    rw [quot_parity (m := 2 * t + 1) ⟨t, rfl⟩]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ Finset.Icc 1 (2 * t), k ^ 2 % (2 * t + 1)
      = 2 * OMA.S_oeis_a230366.a (2 * t + 1) := by
    rw [sym (n := 2 * t + 1) ⟨t, rfl⟩]
    rw [sum_Icc_one_eq_range]
    rw [Finset.sum_range_succ']
    simp
  have hsecond : ∑ x ∈ Finset.Icc 1 (2 * t), (2 * t + 1) * ((x + x ^ 2 % (2 * t + 1)) % 2)
      = (2 * t + 1) * t := by
    rw [← Finset.mul_sum]
    have hc := count_parity (2 * t + 1) ⟨t, rfl⟩
    rw [show 2 * t + 1 - 1 = 2 * t by omega, show (2 * t) / 2 = t by omega] at hc
    rw [hc]
  rw [hfirst, hsecond, htop]
  have hfin : (2 * t + 1) * (2 * t + 1 + 1) / 2 = (2 * t + 1) * t + (2 * t + 1) := by
    have h1 : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
    have hX : (2 * t + 1) * (t + 1) = (2 * t + 1) * t + (2 * t + 1) := by ring
    omega
  rw [hfin]
  ring

/-- Prime case: `-1` is a square mod `p` when `p % 4 = 1`. -/
theorem exists_sq_neg_one_prime {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    ∃ i : ZMod p, i ^ 2 = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  exact ⟨i, by rw [pow_two]; exact hi.symm⟩

/-- CRT step: square roots of `-1` mod coprime factors glue. -/
theorem crt_step {m₁ m₂ : ℕ} (h : m₁.Coprime m₂)
    (h1 : ∃ i : ZMod m₁, i ^ 2 = -1) (h2 : ∃ j : ZMod m₂, j ^ 2 = -1) :
    ∃ t : ZMod (m₁ * m₂), t ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  refine ⟨(ZMod.chineseRemainder h).symm (i, j), ?_⟩
  apply (ZMod.chineseRemainder h).injective
  rw [map_pow, RingEquiv.apply_symm_apply]
  have hneg : ZMod.chineseRemainder h (-1 : ZMod (m₁ * m₂)) = (-1, -1) := by
    have h1' := map_neg (ZMod.chineseRemainder h) (1 : ZMod (m₁ * m₂))
    rw [map_one] at h1'
    rw [h1']
    rfl
  have hpow : (i, j) ^ 2 = (i ^ 2, j ^ 2) := Prod.ext (Prod.pow_fst _ _) (Prod.pow_snd _ _)
  rw [hpow, hi, hj, hneg]

/-- Existence of a square root of `-1` mod `m` for odd squarefree `m`
with all prime factors `≡ 1 (mod 4)`. -/
theorem exists_sq_neg_one : ∀ m : ℕ, Odd m → Squarefree m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) → ∃ i : ZMod m, i ^ 2 = -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro hodd hsf h14
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      obtain ⟨k, hk⟩ := hodd
      omega
    rcases eq_or_ne m 1 with rfl | hm1
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hpm' : p * (m / p) = m := Nat.mul_div_cancel' hpm
    have hpp : ¬ p * p ∣ m := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsf p h))
    have hndvd : ¬ p ∣ m / p := by
      intro hd
      obtain ⟨c, hc⟩ := hd
      exact hpp ⟨c, by
        calc m = p * (m / p) := hpm'.symm
          _ = p * (p * c) := by rw [hc]
          _ = p * p * c := by ring⟩
    have hcop : Nat.Coprime p (m / p) := (hp.coprime_iff_not_dvd).mpr hndvd
    have hlt : m / p < m := Nat.div_lt_self hmpos hp.two_le
    have hdvd : m / p ∣ m := ⟨p, by rw [Nat.mul_comm]; exact hpm'.symm⟩
    have hsf2 : Squarefree (m / p) := hsf.squarefree_of_dvd hdvd
    have hodd2 : Odd (m / p) := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := h
      obtain ⟨c, hc⟩ : 2 ∣ m := ⟨p * b, by rw [hpm'.symm, hb]; ring⟩
      omega
    have h142 : ∀ q : ℕ, q.Prime → q ∣ m / p → q % 4 = 1 :=
      fun q hq hqd => h14 q hq (dvd_trans hqd hdvd)
    obtain ⟨j, hj⟩ := IH (m / p) hlt hodd2 hsf2 h142
    obtain ⟨i, hi⟩ := exists_sq_neg_one_prime hp (h14 p hp hpm)
    obtain ⟨t, ht⟩ := crt_step hcop ⟨i, hi⟩ ⟨j, hj⟩
    exact hpm' ▸ ⟨t, ht⟩

/-- For `a ≠ 0` in `ZMod m`, the residues of `a` and `-a` sum to `m`. -/
theorem val_add_val_neg {m : ℕ} [NeZero m] (a : ZMod m) :
    (-a).val + a.val = if a = 0 then 0 else m := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [if_neg ha]
    haveI : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero]
    have h1 : 0 < a.val := ZMod.val_pos.mpr ha
    have h2 : a.val < m := ZMod.val_lt a
    omega

/-- A squarefree modulus has no nonzero square-zero elements. -/
theorem sq_eq_zero_iff {m : ℕ} [NeZero m] (hsf : Squarefree m) (x : ZMod m) :
    x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h0 : ((x.val ^ 2 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_pow, ZMod.natCast_rightInverse x]
      exact hx
    have hdvd2 : m ∣ x.val ^ 2 := (CharP.cast_eq_zero_iff (ZMod m) m _).mp h0
    have hdvd1 : m ∣ x.val := by
      by_cases hv0 : x.val = 0
      · rw [hv0]; exact dvd_zero m
      · have hm0 : m ≠ 0 := NeZero.ne m
        rw [← Nat.factorization_le_iff_dvd hm0 hv0]
        intro p
        have hle : m.factorization p ≤ (x.val ^ 2).factorization p :=
          (Nat.factorization_le_iff_dvd hm0 (pow_ne_zero 2 hv0)).mpr hdvd2 p
        rw [Nat.factorization_pow] at hle
        have hsf1 : m.factorization p ≤ 1 :=
          (Nat.squarefree_iff_factorization_le_one hm0).mp hsf p
        have hsmul : (2 • x.val.factorization) p = 2 * x.val.factorization p := by simp
        rw [hsmul] at hle
        omega
    have hvx : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd1 (ZMod.val_lt x)
    apply ZMod.val_injective m
    rw [hvx, ZMod.val_zero]
  · intro h
    rw [h]
    simp

/-- Sums over `ZMod m` as sums over `Finset.range m` via the Nat cast. -/
theorem sum_zmod_eq_sum_range {m : ℕ} [NeZero m] (g : ZMod m → ℕ) :
    ∑ x : ZMod m, g x = ∑ k ∈ Finset.range m, g (k : ZMod m) := by
  have himg : (Finset.univ : Finset (ZMod m))
      = (Finset.range m).image (Nat.cast : ℕ → ZMod m) := by
    ext x
    constructor
    · intro _
      rw [Finset.mem_image]
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_rightInverse x⟩
    · intro _
      exact Finset.mem_univ x
  rw [himg, Finset.sum_image]
  intro a ha b hb hab
  have ha' : a < m := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb' : b < m := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  have h := (ZMod.natCast_eq_natCast_iff a b m).mp hab
  have h2 : a % m = b % m := h
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2

/-- The Nat residue sum equals the ZMod val sum. -/
theorem sum_range_sq_mod (m : ℕ) [NeZero m] :
    ∑ k ∈ Finset.range m, k ^ 2 % m = ∑ x : ZMod m, (x ^ 2).val := by
  rw [sum_zmod_eq_sum_range (fun x => (x ^ 2).val)]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.cast_pow, ZMod.val_natCast]

/-- The unit-reindexing relation: twice the square-val sum is `m * (m - 1)`. -/
theorem sum_zmod_sq_val {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (i : ZMod m) (hi : i ^ 2 = -1) :
    2 * ∑ x : ZMod m, (x ^ 2).val = m * (m - 1) := by
  have hui : i * -i = 1 := by rw [mul_neg, ← pow_two, hi, neg_neg]
  have hvi : -i * i = 1 := by rw [neg_mul, ← pow_two, hi, neg_neg]
  let u : (ZMod m)ˣ := ⟨i, -i, hui, hvi⟩
  have hu2 : (u : ZMod m) ^ 2 = -1 := hi
  have hT : ∀ x : ZMod m, (((u : ZMod m) * x) ^ 2).val = (-(x ^ 2)).val := by
    intro x
    rw [mul_pow, hu2, neg_one_mul]
  have h1 : ∑ x : ZMod m, (((u : ZMod m) * x) ^ 2).val = ∑ x : ZMod m, (x ^ 2).val :=
    Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => rfl)
  have hTsum : ∑ x : ZMod m, (((u : ZMod m) * x) ^ 2).val
      = ∑ x : ZMod m, (-(x ^ 2)).val :=
    Finset.sum_congr rfl (fun x _ => hT x)
  have hSneg : ∑ x : ZMod m, (-(x ^ 2)).val = ∑ x : ZMod m, (x ^ 2).val := hTsum ▸ h1
  have hsum : ∑ x : ZMod m, ((x ^ 2).val + (-(x ^ 2)).val) = m * (m - 1) := by
    have hpt : ∀ x : ZMod m, (x ^ 2).val + (-(x ^ 2)).val = if x ^ 2 = 0 then 0 else m := by
      intro x
      rw [add_comm, val_add_val_neg]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_ite, Finset.sum_const_zero,
      zero_add, Finset.sum_const, smul_eq_mul]
    have hz1 : (Finset.univ.filter (fun x : ZMod m => x ^ 2 = 0)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact sq_eq_zero_iff hsf x
    have hcard : (Finset.univ.filter (fun x : ZMod m => ¬ x ^ 2 = 0)).card = m - 1 := by
      have htot := Finset.card_filter_add_card_filter_not
        (p := fun x : ZMod m => x ^ 2 = 0) (s := (Finset.univ : Finset (ZMod m)))
      rw [Finset.card_univ, ZMod.card, hz1] at htot
      omega
    rw [hcard, Nat.mul_comm (m - 1) m]
  have h2S : 2 * ∑ x : ZMod m, (x ^ 2).val
      = ∑ x : ZMod m, ((x ^ 2).val + (-(x ^ 2)).val) := by
    calc 2 * ∑ x : ZMod m, (x ^ 2).val
        = ∑ x : ZMod m, (x ^ 2).val + ∑ x : ZMod m, (-(x ^ 2)).val := by
          rw [two_mul, hSneg]
      _ = ∑ x : ZMod m, ((x ^ 2).val + (-(x ^ 2)).val) := Finset.sum_add_distrib.symm
  rw [h2S, hsum]

/-- PART B2 conclusion: `4 * a(m) = m * (m - 1)`. -/
theorem four_mul_a (m : ℕ) (hm : Odd m) (hsf : Squarefree m)
    (i : ZMod m) (hi : i ^ 2 = -1) :
    4 * OMA.S_oeis_a230366.a m = m * (m - 1) := by
  have hmpos : 0 < m := hm.pos
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hs : 2 * OMA.S_oeis_a230366.a m = ∑ k ∈ Finset.range m, k ^ 2 % m := sym hm
  have hb := sum_zmod_sq_val hsf i hi
  rw [sum_range_sq_mod m] at hs
  omega

/-- PART B2 in divided form: `a(m) = m * (m - 1) / 4`. -/
theorem a_eq_quarter (m : ℕ) (hm : Odd m) (hsf : Squarefree m)
    (i : ZMod m) (hi : i ^ 2 = -1) :
    OMA.S_oeis_a230366.a m = m * (m - 1) / 4 := by
  have h4 := four_mul_a m hm hsf i hi
  omega

/-- H1 assembly: `a(2m) = m²`. -/
theorem h1_final : OMA.R_oeis_a230366_R1.H1 := by
  intro m hodd hsf h14
  obtain ⟨i, hi⟩ := exists_sq_neg_one m hodd hsf h14
  have hA := a_two_mul hodd
  have h4 := four_mul_a m hodd hsf i hi
  have h3 : m ≤ m * m := Nat.le_mul_of_pos_left m hodd.pos
  have hP : m * (m - 1) = m * m - m := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hQ : m * (m + 1) = m * m + m := by ring
  rw [hA, pow_two]
  omega

end OMA.A230366H1

/-- H1 (doubling lemma), proved in the `OMA.A230366H1` namespace above. -/
theorem OMA.solution : OMA.R_oeis_a230366_R1.H1 :=
  OMA.A230366H1.h1_final
