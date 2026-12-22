import OMAReductions.R_oeis_a270921_R1
import Mathlib

open Finset
open scoped BigOperators

private def allOn (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | k + 1, start => allOn f k start && allOn f k (start + 2 ^ k)

private lemma allOn_sound {f : ℕ → Bool} {k start n : ℕ}
    (h : allOn f k start = true) (hlo : start ≤ n) (hhi : n < start + 2 ^ k) :
    f n = true := by
  induction k generalizing start with
  | zero =>
    have : n = start := by simp at hhi; omega
    simpa [allOn, this] using h
  | succ k ih =>
    rw [allOn, Bool.and_eq_true] at h
    rw [pow_succ, Nat.mul_two] at hhi
    by_cases hn : n < start + 2 ^ k
    · exact ih h.1 hlo hn
    · exact ih h.2 (by omega) (by omega)

-- The bits record the nonzero and negative symbols on the odd residues modulo 480.
private def character (p : ℕ) : ℤ :=
  let i := p % 480 / 2
  if p % 2 = 0 || !Nat.testBit 0x96d32da65b4cb6996d32da65b4cb6996d32da65b4cb6996d32da65b4cb69 i then 0
  else if Nat.testBit 0x869325844100208869325844100208869325844100208869325844100208 i then -1 else 1

set_option maxHeartbeats 0 in
private lemma character_eq {p : ℕ} (hp : p.Prime) : character p = jacobiSym (-120) p := by
  rcases hp.eq_two_or_odd with rfl | hp
  · norm_num [character, Nat.testBit]
  · rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr hp)]
    let i := p % 480 / 2
    have hi : i < 240 := by
      dsimp [i]
      have := Nat.mod_lt p (by decide : 0 < 480)
      omega
    have hr : p % 480 = 2 * i + 1 := by dsimp [i]; omega
    unfold character
    change (if p % 2 = 0 || !Nat.testBit 0x96d32da65b4cb6996d32da65b4cb6996d32da65b4cb6996d32da65b4cb69 i then _ else _) =
      jacobiSym (-120) (p % 480)
    rw [hr, hp]
    interval_cases i <;> norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow]

-- This common multiple lets us exclude all small divisors at once.
private def smallMultiple : ℕ := 0x1477ed93c39477337a4b29441656c6d1555535f69dc3e8aa8ddcd7a4f86916e6d376658ddf554e083c20645de8017ed81a153c381f47e66bf2dc1d470ba302e0737ec0df36b7a6a3686bccc9980e5785b73f49e421ed95bf8227776e8658844be9ff1defa55dc4ac3444d2edebcbd934ba657f070c3e21d330b8cc9c16528177249c9e5ce1c1e6f5c7e0da2582186e1a5673800d959a9c38cce425e97ca8f47e3f1c4cea556f561c0a6cd8f862f3eb1c7285d58c826cc78b84df09ebc526b9f845745addcdefa3b125b15e37cffb32cc1945c7d6d44f1577157a1ae53f6c81860c0d3a60635e411ed645f41c6a7b51a854e7d64790b300e5fe1c41edc7181c24c3346173875328f1e60f8918bfcd71ea71fc5c0287ae3137d00c3f937d6d75a693a38493e9eb2be69affdd3ab4173c12b77b8ac6aa570e2e8b89326c87026c700e3fc0c5cfb845581c822a038e444303b54ae81d93ea2f103236c225a0f17c45721d671a6f81eb508a136212cda718e3d8c132073a31a7b35569873c0accc37e2fee871858c2d5a93800

private def checksSmall (d : ℕ) : Bool :=
  if d = 0 ∨ 2200 < d then true else smallMultiple % d == 0

private lemma small_dvd_multiple {d : ℕ} (hd : 0 < d) (hd' : d ≤ 2200) :
    d ∣ smallMultiple := by
  have h : allOn checksSmall 12 0 = true := by rfl
  have h' := allOn_sound h (n := d) (by omega) (by omega)
  simpa [checksSmall, hd.ne', not_lt_of_ge hd', Nat.dvd_iff_mod_eq_zero] using h'

private def trialOdd (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if n < d * d then n else if n % d = 0 then d else trialOdd n fuel (d + 2)

private lemma trialOdd_eq (n fuel d : ℕ) (h : n < (d + 2 * fuel) * (d + 2 * fuel)) :
    trialOdd n fuel d = Nat.minFacAux n d := by
  induction fuel generalizing d with
  | zero =>
    simp at h
    rw [trialOdd, Nat.minFacAux, if_pos h]
  | succ fuel ih =>
    rw [trialOdd, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    by_cases hd : n < d * d
    · simp [hd]
    · by_cases hmod : n % d = 0
      · simp [hd, hmod]
      · have he : d + 2 * (fuel + 1) = d + 2 + 2 * fuel := by omega
        rw [he] at h
        simp [hd, hmod, ih _ h]

private def leastFactor (n : ℕ) : ℕ :=
  let g := n.gcd smallMultiple
  if g = 1 then n
  else if g % 2 = 0 then 2 else trialOdd g 1100 3

private lemma leastFactor_eq {n : ℕ} (hn : 2 ≤ n) (hbound : n < 4840000) :
    leastFactor n = n.minFac := by
  let g := n.gcd smallMultiple
  have hg : g ∣ n := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_le : g ≤ n := Nat.le_of_dvd (by omega) hg
  have hmin (hnp : ¬n.Prime) : n.minFac ∣ g := by
    have hs : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hs' : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using hs)
    have ht : n.sqrt < 2200 := Nat.sqrt_lt.mpr hbound
    have hp := Nat.minFac_prime (n := n) (by omega)
    exact Nat.dvd_gcd (Nat.minFac_dvd n) (small_dvd_multiple hp.pos (by omega))
  change (if g = 1 then n else if g % 2 = 0 then 2 else trialOdd g 1100 3) = n.minFac
  split
  · next h1 =>
    have hp : n.Prime := by
      by_contra hnp
      have hd := hmin hnp
      rw [h1, Nat.dvd_one] at hd
      exact (Nat.minFac_prime (n := n) (by omega)).ne_one hd
    exact (Nat.prime_def_minFac.mp hp).2.symm
  · next h1 =>
    have h2 : 2 ≤ g := by omega
    have hfac : g.minFac = n.minFac := by
      by_cases hp : n.Prime
      · rw [(Nat.dvd_prime hp).mp hg |>.resolve_left h1]
      · apply Nat.le_antisymm
        · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n ≠ 1)).two_le (hmin hp)
        · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : g ≠ 1)).two_le
            ((Nat.minFac_dvd g).trans hg)
    rw [← hfac, Nat.minFac_eq]
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [trialOdd_eq]
    omega

private def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then
      let (e, q) := strip p fuel (n / p)
      (e + 1, q)
    else (0, n)

private lemma strip_spec (p fuel n : ℕ) (hp : 2 ≤ p) (hn : 0 < n)
    (hb : n < 2 ^ (fuel + 1)) :
    p ^ (strip p fuel n).1 * (strip p fuel n).2 = n ∧ ¬p ∣ (strip p fuel n).2 := by
  induction fuel generalizing n with
  | zero =>
    have : n = 1 := by simp at hb; omega
    subst n
    simp [strip, show p ≠ 1 by omega]
  | succ fuel ih =>
    by_cases h : n % p = 0
    · have hd := Nat.dvd_iff_mod_eq_zero.mpr h
      have he : p * (n / p) = n := Nat.mul_div_cancel' hd
      have hhalf : n / p < 2 ^ (fuel + 1) := by
        apply Nat.div_lt_of_lt_mul
        calc
          n < 2 ^ (fuel + 1) * 2 := by simpa only [pow_succ] using hb
          _ ≤ p * 2 ^ (fuel + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp
      have hpos : 0 < n / p := by
        by_contra! hzero
        have : n / p = 0 := Nat.eq_zero_of_le_zero hzero
        rw [this, mul_zero] at he
        omega
      obtain ⟨heq, hnd⟩ := ih (n / p) hpos hhalf
      simp only [strip, h, if_pos, pow_succ]
      exact ⟨by rw [mul_right_comm, heq, Nat.mul_comm, he], hnd⟩
    · simp [strip, h, Nat.dvd_iff_mod_eq_zero]

private def chiArithmetic : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else jacobiSym (-120) n
  map_zero' := rfl

private lemma chiArithmetic_mul : chiArithmetic.IsMultiplicative := by
  constructor
  · change (if (1 : ℕ) = 0 then 0 else jacobiSym (-120) 1) = 1
    simp
  · intro a b _
    by_cases ha : a = 0
    · subst a; simp
    by_cases hb : b = 0
    · subst b; simp
    change (if a * b = 0 then 0 else jacobiSym (-120) (a * b)) =
      (if a = 0 then 0 else jacobiSym (-120) a) * (if b = 0 then 0 else jacobiSym (-120) b)
    simpa only [if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)] using
      jacobiSym.mul_right' (-120) ha hb

private def divisorSum (n : ℕ) : ℤ := ∑ d ∈ n.divisors, jacobiSym (-120) d

private lemma divisorSum_eq_convolution (n : ℕ) :
    divisorSum n = ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * chiArithmetic) n := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  have h := Nat.pos_of_mem_divisors hd
  simp [chiArithmetic, h.ne']

private lemma divisorSum_mul {a b : ℕ} (h : a.Coprime b) :
    divisorSum (a * b) = divisorSum a * divisorSum b := by
  simp only [divisorSum_eq_convolution]
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    chiArithmetic_mul).map_mul_of_coprime h

private def geom (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => 1 + x * geom x e

private lemma geom_eq (x : ℤ) (e : ℕ) :
    geom x e = ∑ j ∈ range (e + 1), x ^ j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    exact add_comm _ _

private lemma divisorSum_primePower {p : ℕ} (hp : p.Prime) (e : ℕ) :
    divisorSum (p ^ e) = geom (character p) e := by
  rw [divisorSum, Nat.sum_divisors_prime_pow hp, geom_eq, character_eq hp]
  simp_rw [jacobiSym.pow_right]

private def primeTerm (p e : ℕ) : ℕ :=
  let i := p % 480 / 2
  if p % 2 = 0 || !Nat.testBit 0x96d32da65b4cb6996d32da65b4cb6996d32da65b4cb6996d32da65b4cb69 i then 1
  else if Nat.testBit 0x869325844100208869325844100208869325844100208869325844100208 i then (if e % 2 = 0 then 1 else 0) else e + 1

private lemma geom_zero (e : ℕ) : geom 0 e = 1 := by
  cases e <;> simp [geom]

private lemma geom_one (e : ℕ) : geom 1 e = (e : ℤ) + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [geom, ih]; omega

private lemma geom_neg (e : ℕ) : geom (-1) e = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [geom, ih]
    by_cases h : e % 2 = 0
    · simp [h, show (e + 1) % 2 ≠ 0 by omega]
    · simp [h, show (e + 1) % 2 = 0 by omega]

private lemma primeTerm_eq (p e : ℕ) : (primeTerm p e : ℤ) = geom (character p) e := by
  simp only [primeTerm, character]
  split
  · simp [geom_zero]
  · split
    · rw [geom_neg]
      split <;> rfl
    · simp [geom_one]

private def evalDivisorSum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n ≤ 1 then 1 else
      let p := leastFactor n
      let (e, q) := strip p 22 n
      let t := primeTerm p e
      if t = 0 then 0 else t * evalDivisorSum fuel q

private lemma evalDivisorSum_eq (fuel n : ℕ) (hn : 0 < n)
    (hb : n < 4840000) (hf : n < 2 ^ (fuel + 1)) :
    (evalDivisorSum fuel n : ℤ) = divisorSum n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 1 := by simp at hf; omega
    subst n
    simp [evalDivisorSum, divisorSum]
  | succ fuel ih =>
    by_cases hsmall : n ≤ 1
    · have : n = 1 := by omega
      subst n
      simp [evalDivisorSum, divisorSum]
    · let p := leastFactor n
      let e := (strip p 22 n).1
      let q := (strip p 22 n).2
      have hp' : p = n.minFac := leastFactor_eq (by omega) hb
      have hp : p.Prime := hp' ▸ Nat.minFac_prime (by omega)
      have hd : p ∣ n := hp' ▸ Nat.minFac_dvd n
      obtain ⟨he, hq⟩ : p ^ e * q = n ∧ ¬p ∣ q :=
        strip_spec p 22 n hp.two_le hn (by omega)
      have hq0 : 0 < q := by
        by_contra! ht
        have : q = 0 := by omega
        simp [this] at he
        omega
      have he0 : e ≠ 0 := by
        intro he0
        apply hq
        simpa [he0, ← he] using hd
      have hp2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow he0 p)
      have hq2 : q * 2 ≤ n := by
        rw [← he, Nat.mul_comm q 2]
        exact Nat.mul_le_mul_right q hp2
      have hfb : q < 2 ^ (fuel + 1) := by
        rw [pow_succ, Nat.mul_two] at hf
        omega
      have hcop : (p ^ e).Coprime q := (hp.coprime_pow_of_not_dvd hq).symm
      have hprod : evalDivisorSum (fuel + 1) n = primeTerm p e * evalDivisorSum fuel q := by
        simp only [evalDivisorSum, if_neg hsmall, p, e, q]
        split
        · next heq => simp [heq]
        · rfl
      rw [hprod, Nat.cast_mul, primeTerm_eq, ih q hq0 (by omega) hfb,
        ← divisorSum_primePower hp, ← divisorSum_mul hcop, he]

private def contribution (n z : ℕ) : ℕ :=
  if z ^ 4 ≤ n then evalDivisorSum 22 (120 * (n + z ^ 4) + 43) else 0

private def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => total n k + contribution n k

private lemma total_eq (n k : ℕ) : total n k = ∑ z ∈ range k, contribution n z := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, Finset.sum_range_succ, ih]

private lemma total_eq_target (n : ℕ) (hn : n ≤ 20087) :
    (total n 12 : ℤ) = ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  rw [total_eq, Nat.cast_sum]
  have hrange : (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n) =
      (range 12).filter (fun z ↦ z ^ 4 ≤ n) := by
    ext z
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hz⟩
      refine ⟨?_, hz⟩
      by_contra! h
      have := Nat.pow_le_pow_left h 4
      norm_num at this
      omega
    · rintro ⟨_, hz⟩
      have := Nat.le_self_pow (by decide : 4 ≠ 0) z
      exact ⟨by omega, hz⟩
  rw [hrange, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  unfold contribution
  split
  · have hz' : z ≤ 11 := Nat.le_of_lt_succ (Finset.mem_range.mp hz)
    have hb := Nat.pow_le_pow_left hz' 4
    norm_num at hb
    exact evalDivisorSum_eq _ _ (by omega) (by omega) (by omega)
  · rfl

private def exceptions : List ℕ :=
  [0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528, 550, 551,
    613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132, 12434, 20087]

private def threshold (n : ℕ) : ℕ := if exceptions.contains n then 2 else 4

private def reaches (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, remainder => remainder == 0
  | k + 1, z, remainder =>
    if remainder = 0 then true else reaches n k (z + 1) (remainder - contribution n z)

private lemma reaches_sound (n fuel z remainder : ℕ)
    (h : reaches n fuel z remainder = true) :
    remainder ≤ total n (z + fuel) - total n z := by
  induction fuel generalizing z remainder with
  | zero => simpa [reaches] using h
  | succ fuel ih =>
    by_cases hzero : remainder = 0
    · simp [hzero]
    · simp only [reaches, if_neg hzero] at h
      have ht := ih (z + 1) (remainder - contribution n z) h
      have hle : total n (z + 1) ≤ total n (z + 1 + fuel) := by
        rw [total_eq, total_eq]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [total] at ht hle
      rw [show z + (fuel + 1) = z + 1 + fuel by omega]
      omega

private def checkBound (n : ℕ) : Bool :=
  if n ≤ 20087 then reaches n 12 0 (threshold n) else true

private lemma allOn_combine {f : ℕ → Bool} {k start : ℕ}
    (h₁ : allOn f k start = true) (h₂ : allOn f k (start + 2 ^ k) = true) :
    allOn f (k + 1) start = true := by
  simp [allOn, h₁, h₂]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedAll : allOn checkBound 15 0 = true := by
  iterate 9
    all_goals apply allOn_combine
  all_goals decide +kernel

private lemma checkedBound : ∀ n ≤ 20087, threshold n ≤ total n 12 := by
  intro n hn
  have h' := allOn_sound checkedAll (n := n) (by omega) (by omega)
  simp only [checkBound, if_pos hn] at h'
  simpa [total] using reaches_sound n 12 0 (threshold n) h'

theorem OMA.solution : OMA.R_oeis_a270921_R1.H2 := by
  intro n hn
  have h : (threshold n : ℤ) ≤ (total n 12 : ℤ) := by
    exact_mod_cast checkedBound n hn
  rw [total_eq_target n hn] at h
  simpa [threshold, exceptions, List.contains_iff_mem, or_assoc, apply_ite] using h
