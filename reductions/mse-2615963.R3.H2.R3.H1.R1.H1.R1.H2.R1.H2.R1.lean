import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
A finite prefix search for each fixed prime-factor count.
The last two primes are recovered from a divisor pair.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1

open Finset

-- Extend an increasing prefix with primes inside the reciprocal gap bound.
private def prefixes (m : ℕ) : ℕ → ℕ → ℕ → Finset ℕ → Finset (Finset ℕ)
  | 0, _, _, U => {U}
  | i + 1, left, last, U =>
    let a := ∏ t ∈ U, t
    let g := a * m - ∑ t ∈ U, a / t
    ((Ioc last ((left * a - 1) / g)).filter fun p =>
      p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
      (fun p => prefixes m i (left - 1) p (insert p U))

private def cofactorSum (a : ℕ) : ℕ :=
  ∑ q ∈ a.primeFactors, a / q

private def multiplierLimit (r : ℕ) : ℕ :=
  (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1

theorem prefixes_zero (m left last : ℕ) (U : Finset ℕ) :
    prefixes m 0 left last U = {U} := rfl

theorem prefixes_succ (m i left last : ℕ) (U : Finset ℕ) :
    prefixes m (i + 1) left last U =
      let a := ∏ t ∈ U, t
      let g := a * m - ∑ t ∈ U, a / t
      ((Ioc last ((left * a - 1) / g)).filter fun p =>
        p.Prime ∧ p % 12 = 11 ∧ a < p * g ∧ ∀ t ∈ U, ¬ t ∣ p - 1).biUnion
        (fun p => prefixes m i (left - 1) p (insert p U)) := rfl

theorem multiplierLimit_eq (r : ℕ) :
    multiplierLimit r = (5 * Nat.log 2 ((Nat.log 2 (r - 2) + 4) / 76) + 4) / 12 + 1 := rfl

-- Bound the least remaining prime by the reciprocal gap.
def H1 : Prop :=
  ∀ (P Q : Finset ℕ) (m p : ℕ), 0 < m → (∀ t ∈ P, 2 ≤ t) →
    Q ⊆ P → p ∈ P \ Q → (∀ t ∈ P \ Q, p ≤ t) →
    (∑ t ∈ P, (∏ u ∈ P, u) / t) = (∏ t ∈ P, t) * m + 1 →
    let a := ∏ t ∈ Q, t
    let g := a * m - ∑ t ∈ Q, a / t
    0 < g ∧ p * g < (P \ Q).card * a

-- Factor the equation for the last two primes.
def H2 : Prop :=
  ∀ a g p q : ℕ, 1 < a → 1 < p → p ≤ q → p * q * g + 1 = a * (p + q) →
    ∃ d e : ℕ, 0 < g ∧ 0 < d ∧ d < a ∧
      d * e = a * a - g ∧ p * g = a + d ∧ q * g = a + e ∧
      q * d + 1 = a * p ∧ p * e + 1 = a * q

-- Fix the factor count and test the remaining divisor pairs.
def H3 : Prop :=
  ∀ r : ℕ, ∀ k : Fin (multiplierLimit r + 1), 0 < k.val →
    2 ^ (76 * 2 ^ (12 * (k.val - 1) / 5) - 4) < r - 1 →
    (r - 1) % 16 = (12 * k.val) % 16 →
    ∀ T ∈ prefixes (4 * k.val) (r - 3) (r - 1) 3 {3},
    let a := ∏ t ∈ T, t
    ∀ j : Fin (a / 12 + 1),
    let d := 12 * j.val + 4
    let g := a * (4 * k.val) - ∑ t ∈ T, a / t
    let e := (a * a - g) / d
    let p := (a + d) / g
    let q := (a + e) / g
    0 < g → d < a → d ∣ a * a - g → e % 12 = 4 →
    g ∣ a + d → g ∣ a + e →
    3 ∈ T → T.card + 2 = r →
    p.Prime → q.Prime → (∀ t ∈ T, t < p) → p < q →
    p % 12 = 11 → q % 12 = 11 → (q - 1) ∣ d → (p - 1) ∣ e →
    (q * (p * a)) % 27 = (9 * (k.val + (r - 1)) + 3) % 27 →
    (∀ t ∈ T, t * (t - 1) ∣ p * q * (a / t) - 1) →
    (∀ t ∈ T, ¬ t ∣ p - 1 ∧ ¬ t ∣ q - 1) → ¬ p ∣ q - 1 → False

theorem prefix_complete (hbound : H1) (P T : Finset ℕ) (m : ℕ)
    (hm : 0 < m) (hP : ∀ t ∈ P, t.Prime ∧ 2 ≤ t)
    (hres : ∀ t ∈ P, t ≠ 3 → t % 12 = 11)
    (hforbid : ∀ t ∈ P, ∀ u ∈ P, ¬ t ∣ u - 1)
    (hs : (∑ t ∈ P, (∏ u ∈ P, u) / t) = (∏ u ∈ P, u) * m + 1)
    (hTP : T ⊆ P) (hproper : (P \ T).Nonempty)
    (hinit : ∀ t ∈ T, ∀ u ∈ P \ T, t ≤ u)
    (U : Finset ℕ) (hUT : U ⊆ T) (last : ℕ)
    (hlast : ∀ t ∈ P \ U, last < t) (hthree : ∀ t ∈ P \ U, t ≠ 3) :
    T ∈ prefixes m (T \ U).card (P \ U).card last U := by
  generalize hi : (T \ U).card = i
  induction i generalizing U last with
  | zero =>
    have he : T = U := by
      apply subset_antisymm _ hUT
      intro t ht
      by_contra h
      have hmem : t ∈ T \ U := mem_sdiff.mpr ⟨ht, h⟩
      have hh := card_pos.mpr (show (T \ U).Nonempty from ⟨t, hmem⟩)
      omega
    rw [he, prefixes_zero]
    exact mem_singleton_self _
  | succ i ih =>
    have hdiff : (T \ U).Nonempty := card_pos.mp (by omega)
    let p := (T \ U).min' hdiff
    have hp : p ∈ T \ U := min'_mem _ _
    obtain ⟨hpT, hpU⟩ := mem_sdiff.mp hp
    have hpP : p ∈ P \ U := mem_sdiff.mpr ⟨hTP hpT, hpU⟩
    have hmin : ∀ t ∈ P \ U, p ≤ t := by
      intro t ht
      obtain ⟨htP, htU⟩ := mem_sdiff.mp ht
      by_cases htT : t ∈ T
      · exact min'_le _ _ (mem_sdiff.mpr ⟨htT, htU⟩)
      · exact hinit p hpT t (mem_sdiff.mpr ⟨htP, htT⟩)
    obtain ⟨hg, hpGap⟩ := hbound P U m p hm (fun t ht => (hP t ht).2) (hUT.trans hTP)
      hpP hmin hs
    have hupper := (Nat.le_div_iff_mul_le hg).mpr (Nat.le_sub_one_of_lt hpGap)
    have hUT' : insert p U ⊆ T := insert_subset hpT hUT
    have hleft' : (P \ insert p U).Nonempty := by
      obtain ⟨q, hq⟩ := hproper
      obtain ⟨hqP, hqT⟩ := mem_sdiff.mp hq
      exact ⟨q, mem_sdiff.mpr ⟨hqP, fun h => hqT (hUT' h)⟩⟩
    have hnext := (hbound P (insert p U) m ((P \ insert p U).min' hleft') hm
      (fun t ht => (hP t ht).2) (hUT'.trans hTP) (min'_mem _ _)
      (fun t ht => min'_le _ _ ht) hs).1
    let a := ∏ t ∈ U, t
    let c := ∑ t ∈ U, a / t
    have hsplit : (∑ t ∈ insert p U, (∏ v ∈ insert p U, v) / t) = a + p * c := by
      rw [prod_insert hpU, sum_insert hpU]
      change p * a / p + (∑ t ∈ U, p * a / t) = a + p * c
      rw [Nat.mul_div_cancel_left _ (hP p (hTP hpT)).1.pos]
      congr 1
      rw [show c = ∑ t ∈ U, a / t from rfl, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hdiv : t ∣ a := dvd_prod_of_mem id ht
      rw [Nat.mul_div_assoc _ hdiv]
    rw [hsplit, prod_insert hpU] at hnext
    change 0 < p * a * m - (a + p * c) at hnext
    have hlower : a < p * (a * m - c) := by
      rw [Nat.mul_sub_left_distrib]
      rw [mul_assoc] at hnext
      omega
    rw [prefixes_succ]
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlast p hpP, hupper⟩,
      (hP p (hTP hpT)).1, hres p (hTP hpT) (hthree p hpP), hlower,
      fun t ht => hforbid t (hTP (hUT ht)) p (hTP hpT)⟩, ?_⟩
    have hsize : (T \ insert p U).card = i := by
      rw [sdiff_insert, card_erase_of_mem hp, hi]
      simp
    have hleft : (P \ insert p U).card = (P \ U).card - 1 := by
      rw [sdiff_insert, card_erase_of_mem hpP]
    rw [← hleft]
    apply ih (insert p U) hUT' p _ _ hsize
    · intro t ht
      have hs : t ∈ (P \ U).erase p := sdiff_insert P U p ▸ ht
      obtain ⟨htp, htU⟩ := mem_erase.mp hs
      exact lt_of_le_of_ne (hmin t htU) htp.symm
    · intro t ht
      have hs : t ∈ (P \ U).erase p := sdiff_insert P U p ▸ ht
      exact hthree t (mem_of_mem_erase hs)

private theorem prefix_mod_twelve {T : Finset ℕ} {a : ℕ} (h3 : 3 ∈ T)
    (ha : a = ∏ t ∈ T, t) (hres : ∀ t ∈ T.erase 3, t % 12 = 11)
    (hc : (T.erase 3).card % 4 = 2) :
    a % 12 = 3 ∧ (∑ t ∈ T, a / t) % 12 = 7 := by
  let U := T.erase 3
  let b := ∏ t ∈ U, t
  have hba : 3 * b = a := (mul_prod_erase T id h3).trans ha.symm
  have hEven : Even U.card := by
    apply Nat.even_iff.mpr
    change U.card % 4 = 2 at hc
    omega
  have hb : b % 12 = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' b 1 12).mp
    change ((∏ t ∈ U, t : ℕ) : ZMod 12) = 1
    rw [Nat.cast_prod]
    calc
      _ = ∏ _ ∈ U, (-1 : ZMod 12) := by
        refine prod_congr rfl fun t ht => ?_
        rw [← ZMod.natCast_mod t 12, hres t ht]
        decide
      _ = _ := by rw [prod_const, hEven.neg_one_pow]
  have ha12 : a % 12 = 3 := by
    simpa [← hba, hb] using Nat.mul_mod 3 b 12
  have ha3 : a / 3 % 12 = 1 := by
    simpa [← hba] using hb
  have hterm (t : ℕ) (ht : t ∈ U) : a / t % 12 = 9 := by
    have hd : t ∣ a := by rw [ha]; exact dvd_prod_of_mem id (mem_of_mem_erase ht)
    have hh := Nat.mul_mod t (a / t) 12
    rw [Nat.mul_div_cancel' hd, ha12, hres t ht] at hh
    omega
  refine ⟨ha12, ?_⟩
  have hcast : ((∑ t ∈ T, a / t : ℕ) : ZMod 12) = (1 + 9 * U.card : ℕ) := by
    rw [← add_sum_erase _ (fun t => a / t) h3, Nat.cast_add, Nat.cast_sum,
      ← ZMod.natCast_mod (a / 3) 12, ha3, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    congr 1
    calc
      _ = ∑ _ ∈ U, (9 : ZMod 12) := by
        refine sum_congr rfl fun t ht => ?_
        rw [← ZMod.natCast_mod _ 12, hterm t ht]
        norm_num
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have h := (ZMod.natCast_eq_natCast_iff' _ _ 12).mp hcast
  change U.card % 4 = 2 at hc
  omega

private theorem pair_equation {n a p q k : ℕ} {T : Finset ℕ}
    (hpq : p ≠ q) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hT : T = (n.primeFactors.erase q).erase p)
    (ha : a = ∏ t ∈ T, t) (haPos : 0 < a) (hn : q * (p * a) = n)
    (hsum : cofactorSum n = n * (4 * k) + 1) :
    p * q * (a * (4 * k) - cofactorSum a) + 1 = a * (p + q) := by
  have hfac : a.primeFactors = T := by
    rw [ha]
    exact Nat.primeFactors_prod fun t ht => by
      rw [hT] at ht
      exact Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase ht))
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors hq
  have hnp : n / p = q * a := by
    rw [← hn, mul_left_comm q p a, Nat.mul_div_cancel_left _ hpp.pos]
  have hnq : n / q = p * a := by
    rw [← hn, Nat.mul_div_cancel_left _ hqq.pos]
  have hterm (t : ℕ) (ht : t ∈ T) : n / t = (p * q) * (a / t) := by
    have hd : t ∣ a := ha ▸ dvd_prod_of_mem id ht
    rw [← hn, show q * (p * a) = (p * q) * a by ac_rfl, Nat.mul_div_assoc _ hd]
  have hsplit : cofactorSum n = a * (p + q) + (p * q) * cofactorSum a := by
    unfold cofactorSum
    rw [hfac, ← add_sum_erase _ (fun t => n / t) hq,
      ← add_sum_erase _ (fun t => n / t) (mem_erase.mpr ⟨hpq, hp⟩), ← hT, hnp, hnq, mul_sum]
    rw [show p * a + (q * a + ∑ t ∈ T, n / t) =
      a * (p + q) + ∑ t ∈ T, n / t by ring]
    congr 1
    exact sum_congr rfl hterm
  rw [hsplit, ← hn, show q * (p * a) * (4 * k) = (p * q) * (a * (4 * k)) by ac_rfl] at hsum
  have hpos : 0 < a * (p + q) := Nat.mul_pos haPos (Nat.add_pos_left hpp.pos _)
  rw [Nat.mul_sub_left_distrib]
  omega

theorem main : H1 → H2 → H3 → OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1.H2 := by
  intro hbound hpair hsearch n k hn hsq hthree hk hsize hfour hmod27 hmod16 hres hstrong hforbid hsum
  let P := n.primeFactors
  let q := P.max' ⟨3, hthree⟩
  let R := P.erase q
  have hq : q ∈ P := max'_mem _ _
  have hthreeCard : (P.erase 3).card = P.card - 1 := card_erase_of_mem hthree
  have hPcard : 5 ≤ P.card := by
    have hc : 0 < (P.erase 3).card := Nat.zero_lt_of_lt hsize
    change 4 ∣ (P.erase 3).card at hfour
    omega
  have hRcard : R.card = P.card - 1 := card_erase_of_mem hq
  have hR : R.Nonempty := card_pos.mp (by omega)
  let p := R.max' hR
  let T := R.erase p
  let a := ∏ t ∈ T, t
  have hpR : p ∈ R := max'_mem _ _
  obtain ⟨hpq, hp⟩ := mem_erase.mp hpR
  have hpq' : p < q := lt_of_le_of_ne (le_max' _ _ hp) hpq
  have hTR : T ⊆ R := erase_subset _ _
  have hTP : T ⊆ P := hTR.trans (erase_subset _ _)
  have hP (t : ℕ) (ht : t ∈ P) : 2 ≤ t := (Nat.prime_of_mem_primeFactors ht).two_le
  have hP3 (t : ℕ) (ht : t ∈ P) : 3 ≤ t := by
    by_cases he : t = 3
    · simp [he]
    · have hh := hres t (mem_erase.mpr ⟨he, ht⟩)
      omega
  have hTcard : T.card = P.card - 2 := by
    have hc : T.card = R.card - 1 := card_erase_of_mem hpR
    omega
  have hT : T.Nonempty := card_pos.mp (by omega)
  have hp3 : p ≠ 3 := by
    obtain ⟨t, ht⟩ := hT
    have htlt : t < p :=
      lt_of_le_of_ne (le_max' _ _ (hTR ht)) (ne_of_mem_erase ht)
    have := hP3 t (hTP ht)
    omega
  have hq3 : q ≠ 3 := by have := hP3 p hp; omega
  have hthreeT : 3 ∈ T :=
    mem_erase.mpr ⟨hp3.symm, mem_erase.mpr ⟨hq3.symm, hthree⟩⟩
  have haPos : 0 < a := prod_pos fun t ht => by have := hP t (hTP ht); omega
  have ha : 1 < a := by
    have hd : 3 ∣ a := dvd_prod_of_mem id hthreeT
    exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd haPos hd)
  have hprod : ∏ t ∈ P, t = n := Nat.prod_primeFactors_of_squarefree hsq
  have hnpq : q * (p * a) = n := by
    change q * (p * (∏ t ∈ T, t)) = n
    calc
      _ = q * ∏ t ∈ R, t := congrArg (q * ·) (mul_prod_erase R id hpR)
      _ = ∏ t ∈ P, t := mul_prod_erase P id hq
      _ = n := hprod
  have hinit : ∀ t ∈ T, ∀ u ∈ P \ T, t ≤ u := by
    intro t ht u hu
    obtain ⟨huP, huT⟩ := mem_sdiff.mp hu
    by_cases hqu : u = q
    · exact hqu ▸ le_max' _ _ (hTP ht)
    · have hpu : u = p := by
        by_contra h
        exact huT (mem_erase.mpr ⟨h, mem_erase.mpr ⟨hqu, huP⟩⟩)
      exact hpu ▸ le_max' _ _ (hTR ht)
  have hsumP : (∑ t ∈ P, (∏ u ∈ P, u) / t) = (∏ t ∈ P, t) * (4 * k) + 1 := by
    simpa only [hprod] using hsum
  have h3Sub : ({3} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr hthreeT
  have hlast : ∀ t ∈ P \ ({3} : Finset ℕ), 3 < t := by
    intro t ht
    have h := hres t (mem_erase.mpr ⟨by simpa using (mem_sdiff.mp ht).2, (mem_sdiff.mp ht).1⟩)
    omega
  have hprefix := prefix_complete hbound P T (4 * k) (by omega)
    (fun t ht => ⟨Nat.prime_of_mem_primeFactors ht, hP t ht⟩)
    (fun t ht ht3 => hres t (mem_erase.mpr ⟨ht3, ht⟩))
    hforbid hsumP hTP ⟨q, mem_sdiff.mpr ⟨hq, fun h => (ne_of_mem_erase (hTR h)) rfl⟩⟩ hinit ({3} : Finset ℕ) h3Sub 3 hlast (fun _ ht => by simpa using (mem_sdiff.mp ht).2)
  have hprefix' : T ∈ prefixes (4 * k) (P.card - 3) (P.card - 1) 3 {3} := by
    rw [card_sdiff_of_subset h3Sub, card_sdiff_of_subset (h3Sub.trans hTP),
      card_singleton, hTcard] at hprefix
    simpa only [show P.card - 2 - 1 = P.card - 3 by omega] using hprefix
  have hkLt : k < multiplierLimit P.card + 1 := by
    let e := 12 * (k - 1) / 5
    have hh : 2 ^ (76 * 2 ^ e - 4) ≤ P.card - 2 := by
      change 2 ^ (76 * 2 ^ e - 4) < (P.erase 3).card at hsize
      rw [hthreeCard] at hsize
      omega
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
    have hp : 2 ^ e * 76 ≤ Nat.log 2 (P.card - 2) + 4 := by
      rw [mul_comm]
      omega
    have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 76)).mpr hp
    have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hd
    rw [multiplierLimit_eq]
    dsimp [e] at hh
    omega
  let g := a * (4 * k) - cofactorSum a
  have heq : p * q * g + 1 = a * (p + q) := pair_equation hpq hp hq rfl rfl haPos hnpq hsum
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨d, e, hg, hd, hdLt, hde, hpg, hqg, hqd, hpe⟩ :=
    hpair a g p q ha hpp.one_lt hpq'.le heq
  have he' : (a * a - g) / d = e := by rw [← hde, Nat.mul_div_cancel_left _ hd]
  have hp' : (a + d) / g = p := by rw [← hpg, Nat.mul_div_cancel _ hg]
  have hq' : (a + e) / g = q := by rw [← hqg, Nat.mul_div_cancel _ hg]
  have hqdvd : (q - 1) ∣ d := by
    have hnq : n / q = p * a := by rw [← hnpq, Nat.mul_div_cancel_left _ hqq.pos]
    have hh := hstrong q hq
    rw [hnq, mul_comm p a, ← hqd, Nat.add_sub_cancel] at hh
    exact (Nat.dvd_of_mul_dvd_mul_left hqq.pos) hh
  have hpdvd : (p - 1) ∣ e := by
    have hnp : n / p = q * a := by
      rw [← hnpq, mul_left_comm q p a, Nat.mul_div_cancel_left _ hpp.pos]
    have hh := hstrong p hp
    rw [hnp, mul_comm q a, ← hpe, Nat.add_sub_cancel] at hh
    exact (Nat.dvd_of_mul_dvd_mul_left hpp.pos) hh
  have hfac : a.primeFactors = T :=
    Nat.primeFactors_prod fun t ht => Nat.prime_of_mem_primeFactors (hTP ht)
  have hcard : T.card + 2 = P.card := by rw [hTcard]; omega
  have hmodT : (T.erase 3).card % 4 = 2 := by
    have hce : (T.erase 3).card = T.card - 1 := card_erase_of_mem hthreeT
    change 4 ∣ (P.erase 3).card at hfour
    rw [hce, hTcard]
    omega
  have hresT : ∀ t ∈ T.erase 3, t % 12 = 11 := fun t ht =>
    hres t (mem_erase.mpr ⟨ne_of_mem_erase ht, hTP (mem_of_mem_erase ht)⟩)
  have hsumT : cofactorSum a = ∑ t ∈ T, a / t := by rw [cofactorSum, hfac]
  have ⟨ha12, hsum12⟩ := prefix_mod_twelve hthreeT rfl hresT hmodT
  rw [← hsumT] at hsum12
  have hg12 : g % 12 = 5 := by
    have h := Nat.mul_mod a (4 * k) 12
    rw [ha12] at h
    change 0 < a * (4 * k) - cofactorSum a at hg
    have he : g + cofactorSum a = a * (4 * k) := by dsimp [g]; omega
    omega
  have hp12 := hres p (mem_erase.mpr ⟨hp3, hp⟩)
  have hq12 := hres q (mem_erase.mpr ⟨hq3, hq⟩)
  have hd12 : d % 12 = 4 := by
    have hm := Nat.mul_mod p g 12
    rw [hpg, hp12, hg12] at hm
    omega
  have he12 : e % 12 = 4 := by
    have hm := Nat.mul_mod q g 12
    rw [hqg, hq12, hg12] at hm
    omega
  have hj : d / 12 < a / 12 + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hdLt.le)
  have hdj : 12 * (d / 12) + 4 = d := by omega
  have hsize' : 2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4) < P.card - 1 :=
    hthreeCard ▸ hsize
  have hmod16' : (P.card - 1) % 16 = (12 * k) % 16 := hthreeCard ▸ hmod16
  have hmod27' : n % 27 = (9 * (k + (P.card - 1)) + 3) % 27 :=
    hthreeCard ▸ hmod27
  have hf := hsearch P.card ⟨k, hkLt⟩ hk hsize' hmod16' T hprefix' ⟨d / 12, hj⟩
  dsimp only at hf
  rw [hdj, ← hsumT] at hf
  rw [show a * (4 * k) - cofactorSum a = g from rfl, he', hp', hq', hnpq] at hf
  refine hf hg hdLt ⟨e, hde.symm⟩ he12 ⟨p, by rw [← hpg, mul_comm]⟩
    ⟨q, by rw [← hqg, mul_comm]⟩ hthreeT hcard hpp hqq
    (fun t ht => lt_of_le_of_ne (le_max' _ _ (hTR ht)) (ne_of_mem_erase ht))
    hpq' hp12 hq12 hqdvd hpdvd hmod27' ?_ (fun t ht => ⟨hforbid t (hTP ht) p hp,
      hforbid t (hTP ht) q hq⟩) (hforbid p hp q hq)
  intro t ht
  have hdiv : t ∣ a := dvd_prod_of_mem id ht
  have he : n / t = p * q * (a / t) := by
    rw [← hnpq, show q * (p * a) = p * q * a by ac_rfl, Nat.mul_div_assoc _ hdiv]
  rw [← he]
  exact hstrong t (hTP ht)

end OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
