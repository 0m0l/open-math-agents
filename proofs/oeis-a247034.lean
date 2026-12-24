import OMAStatements.S_oeis_a247034
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a247034.R1.

/-!
# Reduction oeis-a247034.R1: the range n ≤ 100 and the tail n > 100

The statement is a claim about every natural number n. I split it at n = 100:

* H1: the claim for n ≤ 100, a finite range that can be settled case by case.
* H2: the claim for every n > 100.
-/

namespace OMA.R_oeis_a247034_R1

open OMA.S_oeis_a247034

/-- The finite range n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → ∃ x : ℕ, 1 ≤ x ∧ count x = n

/-- The tail n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ x : ℕ, 1 ≤ x ∧ count x = n


end OMA.R_oeis_a247034_R1

-- Adapted from proofs/oeis-a247034.R1.H1.lean.
namespace Child0

-- Step oeis-a247034.R1.H1: hypothesis H1 of reduction oeis-a247034.R1
-- Credit: @shanyao114

namespace A247034H1

open OMA.S_oeis_a247034

lemma blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  simp

lemma abundancy_lt_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    abundancy x < abundancy y ↔
      ArithmeticFunction.sigma 1 x * y < ArithmeticFunction.sigma 1 y * x := by
  unfold abundancy
  have hx' : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℚ) < y := Nat.cast_pos.mpr hy
  rw [div_lt_div_iff₀ hx' hy']
  norm_cast

def primes101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def covers (lo hi : ℕ) : List ℕ → Prop
  | [] => ∀ q < hi, lo ≤ q → ¬ q.Prime
  | p :: ps => p.Prime ∧ lo ≤ p ∧ (∀ q < p, lo ≤ q → ¬ q.Prime) ∧ covers (p + 1) hi ps

lemma not_beq_iff (a b : ℕ) : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]
    intro hab
    have ht := (beq_iff a b).mpr hab
    rw [h] at ht
    cases ht
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    intro hne
    exact hne ((beq_iff a b).mp h)

def noDiv (q : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => !Nat.beq (Nat.mod q (d + 2)) 0 && noDiv q (d + 1)

lemma noDiv_iff (q : ℕ) : ∀ m, noDiv q m = true ↔ ∀ d, 2 ≤ d → d ≤ m → ¬ d ∣ q
  | 0 => by simp only [noDiv, true_iff]; intro d _ _; omega
  | 1 => by simp only [noDiv, true_iff]; intro d _ _; omega
  | d + 2 => by
    simp only [noDiv, Bool.and_eq_true, not_beq_iff]
    rw [noDiv_iff q (d + 1)]
    constructor
    · rintro ⟨h1, h2⟩ x hx1 hx2
      rcases Nat.lt_or_eq_of_le hx2 with hlt | rfl
      · exact h2 x hx1 (by omega)
      · exact fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
    · intro h
      refine ⟨fun hm => h (d + 2) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hm),
        fun x hx1 hx2 => h x hx1 (by omega)⟩

def isPrimeB (q : ℕ) : Bool :=
  Nat.blt 1 q && noDiv q (q - 1)

lemma isPrimeB_iff (q : ℕ) : isPrimeB q = true ↔ q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, blt_iff, noDiv_iff]
  constructor
  · rintro ⟨h1, hnd⟩
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : q.minFac ∣ q := Nat.minFac_dvd q
    have hle : q.minFac ≤ q := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ q.minFac := hmp.two_le
    have heq : q.minFac = q := by
      by_contra hne
      exact hnd q.minFac h2 (by omega) hdvd
    rwa [← heq]
  · intro hp
    refine ⟨hp.one_lt, fun d hd2 hdl hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

def noPrimeIn (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if Nat.ble lo k then !isPrimeB k && noPrimeIn lo k else true

lemma noPrimeIn_sound (lo : ℕ) : ∀ hi, noPrimeIn lo hi = true → ∀ q < hi, lo ≤ q → ¬ q.Prime
  | 0, _, q, hq, _ => by omega
  | k + 1, h, q, hq, hlo => by
    unfold noPrimeIn at h
    have hble : Nat.ble lo k = true := by
      have : lo ≤ k := by omega
      simpa using this
    simp only [hble, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · exact noPrimeIn_sound lo k h.2 q hlt hlo
    · intro hp
      have h2 := (isPrimeB_iff q).mpr hp
      have h1 := h.1
      rw [h2] at h1
      cases h1

def coversB (lo hi : ℕ) : List ℕ → Bool
  | [] => noPrimeIn lo hi
  | p :: ps => isPrimeB p && (Nat.ble lo p && (noPrimeIn lo p && coversB (p + 1) hi ps))

lemma coversB_sound : ∀ (lo hi : ℕ) (ps : List ℕ), coversB lo hi ps = true → covers lo hi ps
  | lo, hi, [], h => noPrimeIn_sound lo hi h
  | lo, hi, p :: ps, h => by
    simp only [coversB, Bool.and_eq_true] at h
    rcases h with ⟨hpr, hle, hno, hrest⟩
    exact ⟨(isPrimeB_iff p).mp hpr, by simpa using hle,
      noPrimeIn_sound lo p hno, coversB_sound (p + 1) hi ps hrest⟩

lemma covers_primes101 : covers 2 103 primes101 :=
  coversB_sound 2 103 primes101 (by decide +kernel)

def peel (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, _, s => (r, s)
  | fuel + 1, r, pw, s =>
    if Nat.beq (Nat.mod r p) 0 then
      let pw' := Nat.mul pw p
      peel p fuel (Nat.div r p) pw' (Nat.add s pw')
    else (r, s)

lemma peel_spec {p : ℕ} (hp : p.Prime) :
    ∀ (fuel r k : ℕ), 0 < r → r < 2 ^ fuel →
      0 < (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
      (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ≤ r ∧
      ¬ p ∣ (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
      ∃ a, r = p ^ a * (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
        (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).2 =
          ∑ i ∈ Finset.range (k + a + 1), p ^ i
  | 0, r, k, hr, hlt => by simp at hlt; omega
  | fuel + 1, r, k, hr, hlt => by
    unfold peel
    by_cases h : Nat.beq (Nat.mod r p) 0 = true
    · simp only [h, ↓reduceIte]
      have hmod : r % p = 0 := (beq_iff _ _).mp h
      have hdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod
      have hp2 : 2 ≤ p := hp.two_le
      have hdiv_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hdvd) (by omega)
      have hdiv_lt : r / p < 2 ^ fuel := by
        have h1 : 2 * (r / p) ≤ p * (r / p) := Nat.mul_le_mul_right _ hp2
        have h2 : p * (r / p) = r := Nat.mul_div_cancel' hdvd
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hdiv : Nat.div r p = r / p := rfl
      have hpow : Nat.mul (p ^ k) p = p ^ (k + 1) := by change p ^ k * p = p ^ (k + 1); ring
      have hsum : Nat.add (∑ i ∈ Finset.range (k + 1), p ^ i) (p ^ (k + 1)) =
          ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
        (Finset.sum_range_succ (fun i => p ^ i) (k + 1)).symm
      rw [hdiv, hpow, hsum]
      obtain ⟨hpos, hle, hnd, a, ha, hs⟩ := peel_spec hp fuel (r / p) (k + 1) hdiv_pos hdiv_lt
      refine ⟨hpos, le_trans hle (Nat.div_le_self r p), hnd, a + 1, ?_, ?_⟩
      · calc r = p * (r / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ a * _) := by rw [ha]
          _ = p ^ (a + 1) * _ := by ring
      · rw [hs]; congr 2; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hmod : r % p ≠ 0 := fun hm => h ((beq_iff _ _).mpr hm)
      refine ⟨hr, le_rfl, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), 0, by simp, by simp⟩

lemma peel_sigma {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < 2 ^ 14) :
    0 < (peel p 14 r 1 1).1 ∧ (peel p 14 r 1 1).1 ≤ r ∧ (peel p 14 r 1 1).1 ∣ r ∧
      ¬ p ∣ (peel p 14 r 1 1).1 ∧
      ArithmeticFunction.sigma 1 r = (peel p 14 r 1 1).2 * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 := by
  have hspec := peel_spec hp 14 r 0 hr hlt
  simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton] at hspec
  obtain ⟨hpos, hle, hnd, a, ha, hs⟩ := hspec
  refine ⟨hpos, hle, ⟨p ^ a, ha.trans (mul_comm _ _)⟩, hnd, ?_⟩
  have hcop : Nat.Coprime (p ^ a) (peel p 14 r 1 1).1 :=
    (hp.coprime_iff_not_dvd.mpr hnd).pow_left a
  calc ArithmeticFunction.sigma 1 r
      = ArithmeticFunction.sigma 1 (p ^ a * (peel p 14 r 1 1).1) :=
        congrArg (ArithmeticFunction.sigma 1) ha
    _ = ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 :=
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    _ = (peel p 14 r 1 1).2 * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 := by
        rw [ArithmeticFunction.sigma_apply_prime_pow hp, hs]
        simp

lemma prime_of_no_small_prime {r B : ℕ} (hr1 : 1 < r) (hrB : r < B * B)
    (hnd : ∀ q, q.Prime → q < B → ¬ q ∣ r) : r.Prime := by
  by_contra hnp
  have hmp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : r.minFac * r.minFac ≤ r := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hlt : r.minFac < B := by nlinarith
  exact hnd r.minFac hmp hlt (Nat.minFac_dvd r)

lemma sigma_end {r B acc : ℕ} (hr : 0 < r) (hrB : r < B * B)
    (hnd : ∀ q, q.Prime → q < B → ¬ q ∣ r) :
    (if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc) =
      acc * ArithmeticFunction.sigma 1 r := by
  by_cases h1 : 1 < r
  · have hb : Nat.blt 1 r = true := (blt_iff 1 r).mpr h1
    simp only [hb, ↓reduceIte]
    have hp : r.Prime := prime_of_no_small_prime h1 hrB hnd
    have hsig : ArithmeticFunction.sigma 1 r = r + 1 := by
      have := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
      simp [Finset.sum_range_succ] at this
      omega
    change acc * (r + 1) = acc * ArithmeticFunction.sigma 1 r
    rw [hsig]
  · have hr1 : r = 1 := by omega
    subst hr1
    simp [Nat.blt, ArithmeticFunction.sigma_apply]

def sigmaLoop : List ℕ → ℕ → ℕ → ℕ
  | [], r, acc => if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc
  | p :: ps, r, acc =>
    if Nat.blt r (Nat.mul p p) then
      if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc
    else if Nat.beq (Nat.mod r p) 0 then
      match peel p 14 r 1 1 with
      | (r', s') => sigmaLoop ps r' (Nat.mul acc s')
    else
      sigmaLoop ps r acc

lemma sigmaLoop_eq : ∀ (ps : List ℕ) (lo hi r acc : ℕ),
    covers lo hi ps → 0 < r → r < hi * hi → r < 2 ^ 14 →
    (∀ q, q.Prime → q < lo → ¬ q ∣ r) →
    sigmaLoop ps r acc = acc * ArithmeticFunction.sigma 1 r
  | [], lo, hi, r, acc, hc, hr, hrhi, _, hnd => by
    unfold sigmaLoop
    refine sigma_end hr hrhi (fun q hqp hqhi => ?_)
    by_cases hql : q < lo
    · exact hnd q hqp hql
    · exact False.elim (hc q hqhi (by omega) hqp)
  | p :: ps, lo, hi, r, acc, hc, hr, hrhi, hr2, hnd => by
    obtain ⟨hp, hlo, hgap, hc'⟩ := hc
    have hnd_p : ∀ q, q.Prime → q < p → ¬ q ∣ r := by
      intro q hqp hqp_lt
      by_cases hql : q < lo
      · exact hnd q hqp hql
      · exact False.elim (hgap q hqp_lt (by omega) hqp)
    unfold sigmaLoop
    by_cases hlt : Nat.blt r (Nat.mul p p) = true
    · simp only [hlt, ↓reduceIte]
      have hrp : r < p * p := (blt_iff _ _).mp hlt
      exact sigma_end hr hrp hnd_p
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : Nat.beq (Nat.mod r p) 0 = true
      · simp only [hd, ↓reduceIte]
        have hpeel := peel_sigma hp hr hr2
        rcases hres : peel p 14 r 1 1 with ⟨r', s'⟩
        simp only [hres] at hpeel
        obtain ⟨hpos, hle, hdvd, hndp, hsig⟩ := hpeel
        have hnd' : ∀ q, q.Prime → q < p + 1 → ¬ q ∣ r' := by
          intro q hqp hqlt hq
          by_cases hqp' : q < p
          · exact hnd_p q hqp hqp' (dvd_trans hq hdvd)
          · have : q = p := by omega
            subst this; exact hndp hq
        have hih := sigmaLoop_eq ps (p + 1) hi r' (Nat.mul acc s') hc' hpos
          (by omega) (by omega) hnd'
        rw [hih, hsig]
        change acc * s' * _ = _
        ring
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hndp : ¬ p ∣ r := fun h => hd ((beq_iff _ _).mpr (Nat.mod_eq_zero_of_dvd h))
        have hnd' : ∀ q, q.Prime → q < p + 1 → ¬ q ∣ r := by
          intro q hqp hqlt
          by_cases hqp' : q < p
          · exact hnd_p q hqp hqp'
          · have : q = p := by omega
            subst this; exact hndp
        exact sigmaLoop_eq ps (p + 1) hi r acc hc' hr hrhi hr2 hnd'

def sigmaFast (m : ℕ) : ℕ := sigmaLoop primes101 m 1

lemma sigmaFast_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 10440) :
    sigmaFast m = ArithmeticFunction.sigma 1 m := by
  have h := sigmaLoop_eq primes101 2 103 m 1 covers_primes101 hm (by omega) (by omega)
    (fun q hqp hq2 => by have := hqp.two_le; omega)
  simpa [sigmaFast] using h

def buildSig : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    match sigmaFast (k + 1) with
    | 0 => (k + 1, 0) :: buildSig k
    | s + 1 => (k + 1, s + 1) :: buildSig k

def sigList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => (k + 1, ArithmeticFunction.sigma 1 (k + 1)) :: sigList k

lemma buildSig_eq : ∀ k ≤ 10440, buildSig k = sigList k
  | 0, _ => rfl
  | k + 1, hk => by
    have hsf : sigmaFast (k + 1) = ArithmeticFunction.sigma 1 (k + 1) :=
      sigmaFast_eq (Nat.succ_pos k) hk
    have hih : buildSig k = sigList k := buildSig_eq k (by omega)
    unfold buildSig sigList
    rw [hih]
    cases hs : sigmaFast (k + 1) <;> simp [← hs, hsf]

def countGt (x sx : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (y, sy) :: rest, acc =>
    if Nat.blt (Nat.mul sx y) (Nat.mul sy x) then
      countGt x sx rest (Nat.add acc 1)
    else
      countGt x sx rest acc

lemma countGt_sigList (x : ℕ) (hx : 0 < x) :
    ∀ (m acc : ℕ),
      countGt x (ArithmeticFunction.sigma 1 x) (sigList m) acc =
        acc + ((Finset.Ico 1 (m + 1)).filter (fun y => abundancy x < abundancy y)).card
  | 0, acc => by simp [sigList, countGt]
  | m + 1, acc => by
    simp only [sigList, countGt]
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    have hiff : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
        (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = true ↔
        abundancy x < abundancy (m + 1) := by
      rw [blt_iff, abundancy_lt_iff hx (Nat.succ_pos m)]
      rfl
    rw [hIco]
    by_cases h : abundancy x < abundancy (m + 1)
    · have hb : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
          (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = true := hiff.mpr h
      simp only [hb, ↓reduceIte, Finset.filter_insert, h]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
      rw [countGt_sigList x hx m (Nat.add acc 1)]
      change acc + 1 + _ = _
      omega
    · have hb : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
          (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = false :=
        Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.filter_insert, h]
      rw [countGt_sigList x hx m acc]

def checkDesc : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _, [] => false
  | (x, n) :: ws, (y, sy) :: rest =>
    if Nat.beq x y then
      if Nat.beq (countGt x sy rest 0) n then
        checkDesc ws rest
      else false
    else
      checkDesc ((x, n) :: ws) rest

lemma checkDesc_sound : ∀ (m : ℕ) (ws : List (ℕ × ℕ)),
    checkDesc ws (sigList m) = true →
    ∀ p ∈ ws, 1 ≤ p.1 ∧ count p.1 = p.2
  | 0, [], _, _, hp => by cases hp
  | 0, _ :: _, h, _, _ => by simp [sigList, checkDesc] at h
  | m + 1, [], _, _, hp => by cases hp
  | m + 1, (x, n) :: ws, h, p, hp => by
    simp only [sigList, checkDesc] at h
    by_cases hxy : Nat.beq x (m + 1) = true
    · simp only [hxy, ↓reduceIte] at h
      have hx : x = m + 1 := (beq_iff x (m + 1)).mp hxy
      split at h
      · rename_i hcnt
        have hc : countGt x (ArithmeticFunction.sigma 1 (m + 1)) (sigList m) 0 = n :=
          (beq_iff _ _).mp hcnt
        rcases List.mem_cons.mp hp with rfl | hmem
        · subst hx
          refine ⟨Nat.succ_pos m, ?_⟩
          have hgt := countGt_sigList (m + 1) (Nat.succ_pos m) m 0
          rw [hc, zero_add] at hgt
          exact hgt.symm
        · exact checkDesc_sound m ws h p hmem
      · contradiction
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      exact checkDesc_sound m ((x, n) :: ws) h p hp

def wsDesc : List (ℕ × ℕ) :=
  [(10440, 46), (4896, 90), (1944, 68), (1392, 72), (1170, 40), (1040, 84), (980, 91),
   (804, 98), (800, 75), (744, 52), (728, 96), (616, 74), (558, 83), (520, 50), (368, 86),
   (352, 61), (350, 62), (310, 97), (296, 82), (260, 34), (250, 76), (244, 92), (234, 26),
   (224, 30), (222, 48), (220, 28), (212, 79), (198, 20), (196, 42), (190, 55), (188, 70),
   (182, 58), (178, 100), (171, 94), (165, 63), (154, 47), (148, 53), (146, 80), (142, 78),
   (136, 33), (132, 8), (129, 85), (125, 89), (121, 93), (119, 88), (118, 64), (111, 73),
   (101, 99), (97, 95), (95, 67), (94, 49), (93, 60), (91, 66), (89, 87), (87, 56),
   (83, 81), (82, 43), (79, 77), (77, 54), (76, 25), (74, 38), (73, 71), (71, 69),
   (70, 13), (69, 44), (67, 65), (62, 31), (61, 59), (59, 57), (57, 36), (55, 37),
   (53, 51), (52, 14), (51, 32), (47, 45), (46, 23), (44, 12), (43, 41), (41, 39),
   (39, 24), (38, 18), (37, 35), (35, 22), (33, 19), (32, 7), (31, 29), (29, 27),
   (25, 16), (23, 21), (21, 10), (19, 17), (17, 15), (15, 6), (13, 11), (11, 9),
   (10, 2), (9, 4), (7, 5), (5, 3), (3, 1), (1, 0)]

def hasN (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => Nat.beq p.2 n || hasN n ps

def coversN : ℕ → Bool
  | 0 => true
  | k + 1 => hasN k wsDesc && coversN k

lemma hasN_sound (n : ℕ) : ∀ ws, hasN n ws = true → ∃ p ∈ ws, p.2 = n
  | [], h => by simp [hasN] at h
  | p :: ps, h => by
    simp only [hasN, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), (beq_iff _ _).mp h1⟩
    · obtain ⟨q, hq, hqn⟩ := hasN_sound n ps h2
      exact ⟨q, List.mem_cons.mpr (Or.inr hq), hqn⟩

lemma coversN_sound : ∀ k, coversN k = true → ∀ n < k, ∃ p ∈ wsDesc, p.2 = n
  | 0, _, n, hn => by omega
  | k + 1, h, n, hn => by
    simp only [coversN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact coversN_sound k h.2 n hlt
    · exact hasN_sound n wsDesc h.1

lemma wsDesc_ok : checkDesc wsDesc (buildSig 10440) = true := by
  decide +kernel

lemma wsDesc_covers : ∀ n < 101, ∃ p ∈ wsDesc, p.2 = n :=
  coversN_sound 101 (by decide +kernel)

end A247034H1

theorem result : OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  obtain ⟨p, hp, hpeq⟩ := A247034H1.wsDesc_covers n (Nat.lt_succ_of_le hn)
  have hchk : A247034H1.checkDesc A247034H1.wsDesc (A247034H1.sigList 10440) = true := by
    rw [← A247034H1.buildSig_eq 10440 le_rfl]
    exact A247034H1.wsDesc_ok
  have ⟨h1, h2⟩ := A247034H1.checkDesc_sound 10440 A247034H1.wsDesc hchk p hp
  exact ⟨p.1, h1, h2.trans hpeq⟩

end Child0

-- Adapted from proofs/oeis-a247034.R1.H2.lean.
namespace Child1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/278695 (proofs/oeis-a247034.lean, @Valdemar1703)

/-!
# Every finite abundancy rank occurs

A proof of the conjecture in OEIS A247034. Credit @Valdemar1703.

Use an elementary prime count to find an interval with many primes
whose left boundary avoids every near-tie between higher prime powers
in the colossally abundant number construction. Near the maximizer
only exchanges of first powers are possible. Their size order and
abundancy order are opposite, by comparing products of small monic
integer polynomials at two consecutive arguments.
-/
open Finset
open scoped BigOperators
namespace AbundancyRank

noncomputable section

section Order
open Polynomial

/-- At a sufficiently large integer, the leading term decides the sign.
Here it suffices to bound each coefficient separately. -/
private theorem sign_eval (p : ℤ[X]) (x : ℤ) (hx : 0 < x)
    (hs : ∀ i, |p.coeff i| < x) (hp : p ≠ 0) :
    0 < p.eval x ↔ 0 < p.leadingCoeff := by
  have lower (d : ℕ) : |∑ i ∈ range d, p.coeff i * x ^ i| < x ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ, pow_succ]
      refine lt_of_le_of_lt (abs_add_le ..) ?_
      rw [abs_mul, abs_pow, abs_of_pos hx]
      have h := mul_le_mul_of_nonneg_right
        (show |p.coeff d| + 1 ≤ x by have := hs d; omega)
        (show 0 ≤ x ^ d by positivity)
      linarith
  rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree]
  have h := abs_lt.mp (lower p.natDegree)
  have he := leadingCoeff_ne_zero.mpr hp
  constructor
  · intro ht
    by_contra! hneg
    have := mul_le_mul_of_nonneg_right (show p.leadingCoeff ≤ -1 by omega)
      (show 0 ≤ x ^ p.natDegree by positivity)
    linarith
  · intro ht
    have := mul_le_mul_of_nonneg_right (show 1 ≤ p.leadingCoeff by omega)
      (show 0 ≤ x ^ p.natDegree by positivity)
    linarith

/-- Multiplication by X restores the degree lost in taking the
forward difference. The top coefficient is then multiplied by the degree. -/
private def stepPoly (p : ℤ[X]) : ℤ[X] := (taylor 1 p - p) * X

private theorem step_top (p : ℤ[X]) :
    (stepPoly p).natDegree ≤ p.natDegree ∧
    (stepPoly p).coeff p.natDegree = (p.natDegree : ℤ) * p.leadingCoeff := by
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    rintro (_|i) hi
    · omega
    rw [stepPoly, coeff_mul_X, coeff_sub]
    by_cases h : i = p.natDegree
    · rw [h, coeff_taylor_natDegree, coeff_natDegree, sub_self]
    have hi' : p.natDegree < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt hi',
      coeff_eq_zero_of_natDegree_lt (p := taylor 1 p) (by rwa [natDegree_taylor]), sub_self]
  · cases h : p.natDegree with
    | zero => simp [stepPoly]
    | succ k =>
      have hd : (hasseDeriv k p).natDegree < 2 := by
        have := natDegree_hasseDeriv_le p k
        omega
      rw [stepPoly, coeff_mul_X, coeff_sub, taylor_coeff, eval_eq_sum_range' hd]
      simp only [sum_range_succ, range_zero, sum_empty, hasseDeriv_coeff,
        zero_add, Nat.choose_self, Nat.cast_one, one_pow, mul_one, one_mul]
      rw [add_comm 1 k, Nat.choose_succ_self_right, ← h, coeff_natDegree]
      ring

private def PositiveCoeffs (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

private theorem pcMul {p q : ℤ[X]} (hp : PositiveCoeffs p) (hq : PositiveCoeffs q) :
    PositiveCoeffs (p*q) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg fun a _ => mul_nonneg (hp _) (hq _)

private theorem pcX : PositiveCoeffs X := by
  intro i
  rw [coeff_X]
  split <;> norm_num

private theorem pcTaylor {p : ℤ[X]} (hp : PositiveCoeffs p) :
    PositiveCoeffs (taylor 1 p) := by
  intro i
  rw [taylor_coeff, eval_eq_sum_range]
  refine sum_nonneg ?_
  intro j _
  rw [hasseDeriv_coeff, one_pow, mul_one]
  exact mul_nonneg (by positivity) (hp _)

private theorem smallSub {p q : ℤ[X]} (hp : PositiveCoeffs p) (hq : PositiveCoeffs q)
    {x : ℤ} (h : p.eval 1 + q.eval 1 < x) (i : ℕ) : |(p-q).coeff i| < x := by
  have leval (r : ℤ[X]) (hr : PositiveCoeffs r) : r.coeff i ≤ r.eval 1 := by
    rw [eval_eq_sum_range' (show r.natDegree < i + r.natDegree + 1 by omega)]
    simpa only [one_pow, mul_one] using
      (single_le_sum (f := fun j => r.coeff j) (fun j _ => hr j)
        (show i ∈ range (i + r.natDegree + 1) by simp))
  rw [coeff_sub, abs_lt]
  have := leval p hp
  have := leval q hq
  have := hp i
  have := hq i
  omega

private theorem degreeGap {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    (he : p.natDegree = q.natDegree) (hne : q - p ≠ 0) :
    (q-p).natDegree < q.natDegree := by
  have h := degree_sub_lt_left (p := q) (q := p)
    (by rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hp.ne_zero, he])
    hq.ne_zero (hq.trans hp.symm)
  rw [degree_eq_natDegree hne, degree_eq_natDegree hq.ne_zero] at h
  exact WithBot.coe_lt_coe.mp h

private theorem orderPolynomial (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic)
    (he : p.natDegree = q.natDegree) (hp' : PositiveCoeffs p) (hq' : PositiveCoeffs q)
    (x : ℤ) (hx : 0 < x)
    (hsmall : q.eval 1 + p.eval 1 < x)
    (hsmall' : p.eval 2 * q.eval 1 + p.eval 1 * q.eval 2 < x)
    (h : p.eval x < q.eval x) :
    p.eval x * q.eval (x+1) < p.eval (x+1) * q.eval x := by
  let d := q - p
  have hd : 0 < d.eval x := by simpa [d] using sub_pos.mpr h
  have hne : d ≠ 0 := by intro e; rw [e, eval_zero] at hd; exact lt_irrefl _ hd
  have hl := (sign_eval d x hx (smallSub hq' hp' hsmall) hne).mp hd
  have hg := degreeGap hp hq he hne
  let a := (taylor 1 p * q) * X
  let b := (p * taylor 1 q) * X
  have hab : a-b = d * stepPoly q - stepPoly d * q := by
    simp only [a,b,d,stepPoly,map_sub]
    ring
  have hn : (a-b).natDegree ≤ d.natDegree + q.natDegree := by
    rw [hab]
    exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add_left (step_top q).1 _))
      (natDegree_mul_le.trans (Nat.add_le_add_right (step_top d).1 _)))
  have ht : 0 < (a-b).coeff (d.natDegree + q.natDegree) := by
    rw [hab, coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl (step_top q).1,
      coeff_mul_add_eq_of_natDegree_le (step_top d).1 le_rfl,
      coeff_natDegree, coeff_natDegree, (step_top q).2, (step_top d).2, hq.leadingCoeff]
    have hpos : (d.natDegree : ℤ) < q.natDegree := by exact_mod_cast hg
    nlinarith
  have hl' : 0 < (a-b).leadingCoeff := by
    rwa [← coeff_natDegree, natDegree_eq_of_le_of_coeff_ne_zero hn ht.ne']
  have hs : a.eval 1 + b.eval 1 < x := by
    simpa [a,b, taylor_eval] using hsmall'
  have haw := (sign_eval (a-b) x hx
    (smallSub (pcMul (pcMul (pcTaylor hp') hq') pcX)
      (pcMul (pcMul hp' (pcTaylor hq')) pcX) hs)
    (leadingCoeff_ne_zero.mp hl'.ne')).mpr hl'
  simp only [a,b,eval_sub,eval_mul,eval_X,taylor_eval,sub_pos] at haw
  exact lt_of_mul_lt_mul_right haw hx.le

private def shifted (x : ℕ) (s : Finset ℕ) : ℤ[X] :=
  ∏ i ∈ s, (X + C ((i:ℤ)-x))

private theorem shMonic (x : ℕ) (s : Finset ℕ) : (shifted x s).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

private theorem shDegree (x : ℕ) (s : Finset ℕ) : (shifted x s).natDegree = s.card := by
  rw [shifted, natDegree_prod _ _ (fun i _ => (monic_X_add_C _).ne_zero)]
  simp only [natDegree_X_add_C, sum_const_nat, mul_one]

private theorem shPos {x : ℕ} {s : Finset ℕ} (h : ∀ i ∈ s, x ≤ i) :
    PositiveCoeffs (shifted x s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp [shifted, coeff_one]
    split <;> norm_num
  | @insert a s ha ih =>
    rw [shifted, prod_insert ha]
    refine pcMul ?_ (ih fun i hi => h i (mem_insert_of_mem hi))
    intro i
    have hh := h a (mem_insert_self _ _)
    rw [coeff_add, coeff_C]
    exact add_nonneg (pcX i) (by split <;> omega)

private theorem shBound {x A : ℕ} {s : Finset ℕ} (h : ∀ i ∈ s, x ≤ i ∧ i ≤ x + A)
    {t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    0 ≤ (shifted x s).eval t ∧ (shifted x s).eval t ≤ ((A:ℤ)+2)^s.card := by
  simp only [shifted, eval_prod, eval_add, eval_X, eval_C]
  have h0 (i : ℕ) (hi : i ∈ s) : 0 ≤ t + ((i:ℤ)-x) := by have := h i hi; omega
  refine ⟨prod_nonneg h0, ?_⟩
  rw [← prod_const]
  exact prod_le_prod h0 (fun i hi => by have := h i hi; omega)

private theorem shValue (x : ℕ) (s : Finset ℕ) :
    (shifted x s).eval (x:ℤ) = ↑(∏ i ∈ s, i) ∧
    (shifted x s).eval (x+1:ℤ) = ↑(∏ i ∈ s, (i+1)) := by
  simp only [shifted, eval_prod, eval_add, eval_X, eval_C, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  constructor <;> apply prod_congr rfl <;> intros <;> ring

private def gain (p : ℕ) : ℝ := 1 + 1 / (p:ℝ)

private theorem gains {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, gain i) = (↑(∏ i ∈ s, (i+1)) : ℝ) / ↑(∏ i ∈ s, i) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  have h : (0:ℝ) < i := by exact_mod_cast hs i hi
  rw [gain, Nat.cast_add, Nat.cast_one, add_div, div_self h.ne']

/-- For boundedly many factors from a sufficiently short interval,
the smaller product gives the larger product of abundancy gains. -/
private theorem short_products {x A : ℕ} {s t : Finset ℕ}
    (hs : ∀ i ∈ s, x ≤ i ∧ i ≤ x + A) (ht : ∀ i ∈ t, x ≤ i ∧ i ≤ x + A)
    (he : s.card = t.card) (hx : 2 * (A+2)^(2*s.card) < x)
    (hlt : (∏ i ∈ s, i) < ∏ i ∈ t, i) :
    (∏ i ∈ t, gain i) < ∏ i ∈ s, gain i := by
  have h0 : 0 < x := by omega
  have ps : ∀ i ∈ s, 0 < i := fun i hi => h0.trans_le (hs i hi).1
  have pt : ∀ i ∈ t, 0 < i := fun i hi => h0.trans_le (ht i hi).1
  let M := ((A:ℤ)+2)^s.card
  have hM : 1 ≤ M := one_le_pow₀ (by omega)
  have hM' : 2 * M^2 < (x:ℤ) := by
    unfold M
    rw [← pow_mul, mul_comm s.card]
    exact_mod_cast hx
  have hs1 := shBound hs (t := 1) (by decide) (by decide)
  have ht1 := shBound ht (t := 1) (by decide) (by decide)
  have hs2 := shBound hs (t := 2) (by decide) (by decide)
  have ht2 := shBound ht (t := 2) (by decide) (by decide)
  rw [← he] at ht1 ht2
  have e : (shifted x s).eval (x:ℤ) < (shifted x t).eval (x:ℤ) := by
    rw [(shValue _ _).1, (shValue _ _).1]
    exact_mod_cast hlt
  have b := orderPolynomial _ _ (shMonic x s) (shMonic x t)
    (by rw [shDegree,shDegree,he]) (shPos fun i hi => (hs i hi).1)
    (shPos fun i hi => (ht i hi).1) x (by omega)
    (by nlinarith only [hM,hM',hs1.2,ht1.2])
    (by nlinarith only [hM', mul_le_mul hs2.2 ht1.2 ht1.1 (by omega),
          mul_le_mul hs1.2 ht2.2 ht2.1 (by omega)]) e
  rw [(shValue _ _).1, (shValue _ _).2, (shValue _ _).2, (shValue _ _).1] at b
  rw [gains pt, gains ps, div_lt_div_iff₀
    (by exact_mod_cast prod_pos pt) (by exact_mod_cast prod_pos ps)]
  rw [mul_comm (↑(∏ i ∈ t, (i+1)) : ℝ)]
  exact_mod_cast b

end Order

open Real

/-- The factor indexed by (q,k) is gained by moving from q^k to q^(k+1). -/
private def denom (q k : ℕ) := q * ∑ i ∈ range (k+1), q^i
private def bump (x : ℝ) : ℝ := Real.log (1 + 1/x)
private def slope (p : ℕ) := bump p / Real.log p
private def wt (p q k : ℕ) : ℝ := bump (denom q k) - slope p * Real.log q

private theorem denom_zero (q : ℕ) : denom q 0 = q := by simp [denom]

private theorem denom_bound {q : ℕ} (hq : 0 < q) (k : ℕ) :
    q^(k+1) ≤ denom q k := by
  rw [denom, pow_succ', Nat.mul_le_mul_left_iff hq]
  exact single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self _))

private theorem denom_pos {q : ℕ} (hq : 0 < q) (k : ℕ) :
    0 < denom q k := lt_of_lt_of_le (by positivity) (denom_bound hq _)

private theorem denom_mono (q : ℕ) {j k : ℕ} (h : j ≤ k) :
    denom q j ≤ denom q k := by
  exact Nat.mul_le_mul_left q
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (by simp))

private theorem bump_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ bump x ∧ bump x ≤ 1/x := by
  unfold bump
  have ha : 0 < 1 + 1/x := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hl
  have he : (1 + 1/x)⁻¹ = 1 - 1/(x+1) := by field_simp; ring
  rw [he] at hl
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos ha]⟩

private theorem bump_pos {x : ℝ} (hx : 0 < x) : 0 < bump x :=
  lt_of_lt_of_le (by positivity) (bump_bounds hx).1

private theorem bump_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : bump y ≤ bump x :=
  Real.log_le_log (by have := hx.trans_le hxy; positivity)
    (add_le_add_right (one_div_le_one_div_of_le hx hxy) _)

private theorem bump_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)/(y*(x+1)) ≤ bump x - bump y ∧
    bump x - bump y ≤ (y-x)/(x*(y+1)) := by
  have hy : 0 < y := hx.trans_le hxy
  unfold bump
  rw [← Real.log_div (by positivity) (by positivity)]
  have hu := Real.log_le_sub_one_of_pos
    (show 0 < (1+1/x)/(1+1/y) by positivity)
  have hl := Real.log_le_sub_one_of_pos
    (show 0 < ((1+1/x)/(1+1/y))⁻¹ by positivity)
  rw [Real.log_inv] at hl
  have hhi : (1+1/x)/(1+1/y) - 1 = (y-x)/(x*(y+1)) := by field_simp; ring
  have hlo : ((1+1/x)/(1+1/y))⁻¹ - 1 = -((y-x)/(y*(x+1))) := by
    rw [inv_div]; field_simp; ring
  rw [hhi] at hu
  rw [hlo] at hl
  exact ⟨neg_le_neg_iff.mp hl,hu⟩

private theorem logHalf {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x :=
  le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hx)

private theorem logOne {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow 2 2 using 1 <;> norm_num
  exact le_trans (by linarith [he, Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hx)

private theorem slope_pos {p : ℕ} (hp : 2 ≤ p) : 0 < slope p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  exact div_pos (bump_pos (by linarith)) (Real.log_pos hp')

private theorem wt_mono {p q j k : ℕ} (hq : 0 < q) (hjk : j ≤ k) :
    wt p q k ≤ wt p q j := by
  exact sub_le_sub (bump_anti (by exact_mod_cast denom_pos hq j)
    (by exact_mod_cast denom_mono q hjk)) le_rfl

private theorem first_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 < wt p q 0 ↔ q < p := by
  have hp0 : 0 < (p:ℝ) := by positivity
  have hq0 : 0 < (q:ℝ) := by positivity
  have he : slope p * Real.log p = bump p :=
    div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hp : (1:ℝ) < p)).ne'
  rw [wt, denom_zero, sub_pos]
  constructor
  · intro h
    by_contra! hle
    have h1 := bump_anti hp0 (show (p:ℝ) ≤ q by exact_mod_cast hle)
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_log hp0 (show (p:ℝ) ≤ q by exact_mod_cast hle))
      (slope_pos hp).le
    linarith
  · intro h
    have h1 := bump_anti hq0 (show (q:ℝ) ≤ p by exact_mod_cast h.le)
    have h2 := mul_lt_mul_of_pos_left
      (Real.log_lt_log hq0 (show (q:ℝ) < p by exact_mod_cast h))
      (slope_pos hp)
    linarith

private theorem close_first {p q H : ℕ} (hp : 4 ≤ p) (hpq : p ≤ q) (hq : q ≤ p + H) :
    -wt p q 0 ≤ 2*(H:ℝ)/(p:ℝ)^2 := by
  have hp4 : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by positivity
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hq' : (q:ℝ) ≤ p + H := by exact_mod_cast hq
  have hq0 := hp0.trans_le hpq'
  have he : slope p * Real.log p = bump p :=
    div_mul_cancel₀ _ (by have := logOne hp4; linarith)
  have he' : slope p ≤ 1 / p := by
    calc
      _ ≤ slope p * Real.log p := le_mul_of_one_le_right (slope_pos (by omega)).le (logOne hp4)
      _ ≤ _ := he.le.trans (bump_bounds hp0).2
  have hb : bump p - bump q ≤ (H:ℝ)/(p:ℝ)^2 := by
    refine (bump_diff hp0 hpq').2.trans ?_
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
  have hc : slope p * (Real.log q - Real.log p) ≤ (H:ℝ)/(p:ℝ)^2 := by
    rw [← Real.log_div hq0.ne' hp0.ne']
    have hlog : Real.log ((q:ℝ) / p) ≤ H / (p:ℝ) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      field_simp
      linarith
    have hh := mul_le_mul he' hlog
      (Real.log_nonneg ((one_le_div hp0).mpr hpq')) (by positivity)
    rw [div_mul_div_comm, one_mul, ← sq] at hh
    exact hh
  rw [wt,denom_zero]
  rw [mul_div_assoc]
  linarith

/-! ## An elementary count of good prime boundaries -/

/-- A convenient scale for the sieve of exceptional thresholds.
U = LH is the search limit. H bounds the gaps in the chosen cluster.
R bounds the prime base of a higher power whose score can nearly vanish. -/
private structure Scale (n : ℕ) where
  H : ℕ
  L : ℕ
  U : ℕ
  R : ℕ
  hH : 4 ≤ H
  hL : 4 ≤ L
  size : L * H = U
  square : R^2 = U * H
  tall : 2 * H^3 ≤ L
  logU : 8 * Real.log U ≤ (H:ℝ)
  logUH : 2 * Real.log ((U:ℝ)*H) ≤ H
  volume : R * H * (2 * H^4 + 1) ≤ L
  primes : (n+3)*L ≤ U.primeCounting
  width : H + 2 * (2*H+2)^(2*(2*n+1)) < L

set_option maxHeartbeats 1000000 in
private theorem scale_exists (n z : ℕ) : ∃ a : Scale n, z ≤ a.L := by
  let j := 4*n + 16
  let T := 32*(n+4)*(j+1) + z
  let H := T^2
  let L := H^(2*j)
  let U := L*H
  let R := H^(j+1)
  have hj : 16 ≤ j := by unfold j; omega
  have ht : 4 ≤ T := by unfold T; nlinarith
  have hh : 4 ≤ H := by unfold H; nlinarith
  have hh1 : 1 ≤ H := by omega
  have hhl : H ≤ L := by
    simpa [L] using (pow_le_pow_right₀ hh1 (show 1 ≤ 2*j by omega))
  have hl : 4 ≤ L := by omega
  have hu : 4 ≤ U := by unfold U; nlinarith
  have hz : z ≤ L := calc
    _ ≤ T := by unfold T; omega
    _ ≤ H := by unfold H; nlinarith
    _ ≤ _ := hhl
  have hv : H + 2 * (2*H+2)^(2*(2*n+1)) < L := by
    have hu1 : 2*H+2 ≤ H^2 := by nlinarith
    have hu2 := Nat.pow_le_pow_left hu1 (2*(2*n+1))
    rw [← pow_mul] at hu2
    have hpow : H ≤ H^(2*(2*(2*n+1))) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ hh1 (show 1 ≤ 2*(2*(2*n+1)) by omega)
    have hpow' : H^(2*(2*(2*n+1))+1) ≤ L :=
      pow_le_pow_right₀ hh1 (by unfold j; omega)
    rw [pow_succ] at hpow'
    nlinarith
  have hlh : 2*H^3 ≤ L := calc
    _ ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ L := pow_le_pow_right₀ hh1 (show 4 ≤ 2*j by omega)
  have hvol : R * H * (2*H^4+1) ≤ L := calc
    _ ≤ R * H * H^5 := by
      have hh4 : 1 ≤ H^4 := one_le_pow₀ hh1
      apply Nat.mul_le_mul_left
      rw [pow_succ H 4]
      nlinarith
    _ = H^(j+1+1+5) := by rw [pow_add, pow_succ H (j+1)]
    _ ≤ _ := pow_le_pow_right₀ hh1 (by omega)
  have hsq : R^2 = U*H := by
    unfold R U L
    rw [← pow_mul, ← pow_succ, ← pow_succ]
    congr 1
    omega
  have hu' : U = T^(2*(2*j+1)) := by
    rw [pow_mul, pow_succ]
  have hlogT : Real.log T ≤ T := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < T by positivity)]
  have hlogU : Real.log U ≤ (2*(2*j+1):ℝ)*T := by
    rw [hu', Nat.cast_pow, Real.log_pow]
    push_cast
    gcongr
  have hlogUH : Real.log ((U:ℝ)*H) ≤ (2*(2*j+1)+2:ℝ)*T := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have hhlog : Real.log H ≤ 2*(T:ℝ) := by
      rw [show H = T^2 from rfl, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    linarith
  have hT : (32:ℝ)*(n+4)*(j+1) ≤ T := by
    exact_mod_cast (show 32*(n+4)*(j+1) ≤ T by unfold T; omega)
  have hh' : (H:ℝ) = (T:ℝ)^2 := by simp [H]
  have hlog₁ : 8*Real.log U ≤ H := by
    have h : (8:ℝ)*(2*(2*j+1)) ≤ T := by nlinarith only [hT, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
    linarith only [hh', hlogU, hlogUH, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)]
  have hlog₂ : 2*Real.log ((U:ℝ)*H) ≤ H := by
    have h : (2:ℝ)*(2*(2*j+1)+2) ≤ T := by nlinarith only [hT, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
    linarith only [hh', hlogU, hlogUH, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)]
  refine ⟨⟨H,L,U,R,hh,hl,rfl,hsq,hlh,hlog₁,hlog₂,hvol,?_,hv⟩,hz⟩
  have hb : (4:ℝ)*(n+3)*Real.log U ≤ H := by
    have h : (4:ℝ)*(n+3)*(2*(2*j+1)) ≤ T := by nlinarith only [hT, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
    linarith only [hh', mul_le_mul_of_nonneg_left hlogU (show (0:ℝ) ≤ 4*(n+3) by positivity),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) T)]
  have hU : (U:ℝ) = L*(H:ℝ) := by simp [U]
  have hls : Real.log ((U:ℝ)+1) ≤ Real.log U + 1 := by
    have h : (U:ℝ)+1 ≤ U * (2:ℝ) := by
      have : (4:ℝ) ≤ U := by exact_mod_cast hu
      linarith
    have hh' := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity)] at hh'
    linarith [Real.log_two_lt_d9]
  have hc : ((n:ℝ)+3)*L ≤ (U * Real.log 2 - Real.log ((U:ℝ)+1)) / Real.log U := by
    have hl' : (4:ℝ) ≤ L := by exact_mod_cast hl
    have hh4 : (4:ℝ) ≤ H := by exact_mod_cast hh
    apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < U by omega)))).mpr
    nlinarith only [hl',hh4,hU,hls,hlog₁,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) L),
      mul_le_mul_of_nonneg_left (logHalf (x := 2) le_rfl) (Nat.cast_nonneg (α := ℝ) U)]
  exact_mod_cast hc.trans (Chebyshev.pi_ge U)

namespace Scale
variable {n : ℕ} (a : Scale n)

private theorem u4 : 4 ≤ a.U := by
  rw [← a.size]
  nlinarith [a.hH, a.hL]

private theorem uPos : 0 < (a.U:ℝ) := by have := a.u4; positivity
private theorem lPos : 0 < (a.L:ℝ) := by have := a.hL; positivity
private theorem hPos : 0 < (a.H:ℝ) := by have := a.hH; positivity
private theorem logPos : 0 < Real.log a.U :=
  Real.log_pos (by have := a.u4; exact_mod_cast (show 1 < a.U by omega))

private def tol : ℝ := 2*a.H/(a.L:ℝ)^2

private theorem tol_bound : a.tol ≤ 1 / ((a.U:ℝ) * a.H) := by
  have ht := a.tall
  have he : 2*(a.H:ℝ)^3 ≤ a.L := by exact_mod_cast ht
  have hl := a.lPos
  have hh := a.hPos
  rw [tol, ← a.size, Nat.cast_mul]
  field_simp
  nlinarith only [he]

private theorem slope_lower {p q : ℕ} (hlp : a.L ≤ p) (hpu : p ≤ a.U) (hq : 2 ≤ q) :
    2 / ((a.U:ℝ) * a.H) ≤ slope p * Real.log q := by
  have hp : 4 ≤ p := a.hL.trans hlp
  have hp0 : 0 < (p:ℝ) := by positivity
  have hu := a.uPos
  have hh := a.hPos
  have hp' : (p:ℝ) ≤ a.U := by exact_mod_cast hpu
  have hlog := a.logPos
  have hq' := logHalf (x := q) (by exact_mod_cast hq)
  have he : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  calc
    _ ≤ (1/(2*a.U:ℝ)) / Real.log a.U * (1/2) := by
      field_simp
      linarith only [a.logU]
    _ ≤ _ := by
      refine mul_le_mul ?_ hq' (by norm_num) (slope_pos (by omega)).le
      exact div_le_div₀ (bump_pos hp0).le
        ((one_div_le_one_div_of_le (by positivity) (show (p:ℝ)+1 ≤ 2*a.U by
          have h : (4:ℝ) ≤ p := by exact_mod_cast hp
          linarith)).trans (bump_bounds hp0).1)
        he (Real.log_le_log hp0 hp')

private theorem badBound {p q k : ℕ} (hlp : a.L ≤ p) (hpu : p ≤ a.U)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (h : |wt p q k| ≤ a.tol) :
    q ≤ a.R ∧ k < a.H := by
  have hlow := a.slope_lower hlp hpu hq
  have ha := (abs_le.mp h).1
  unfold wt at ha
  have hw : 1/((a.U:ℝ) * a.H) ≤ bump (denom q k) := by
    linarith only [ha,hlow,a.tol_bound,show 2 / ((a.U:ℝ)*a.H) = 2 * (1 / ((a.U:ℝ)*a.H)) by ring]
  have hdp : 0 < (denom q k : ℝ) := by exact_mod_cast denom_pos (by omega) k
  have hu := a.uPos
  have hh := a.hPos
  have hden : denom q k ≤ a.U*a.H := by
    have := (one_div_le_one_div (show (0:ℝ) < a.U*a.H by positivity) hdp).mp
      (hw.trans (bump_bounds hdp).2)
    exact_mod_cast this
  have hpow := (denom_bound (q := q) (by omega) k).trans hden
  constructor
  · have hs : q^2 ≤ a.R^2 := by
      rw [a.square]
      exact (pow_le_pow_right₀ (by omega : 1 ≤ q) (by omega)).trans hpow
    exact (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : 2 ≠ 0)).mp hs
  · have hq0 : 0 < (q:ℝ) := by positivity
    have hl := Real.log_le_log (show (0:ℝ) < (q:ℝ)^(k+1) by positivity)
      (show (q:ℝ)^(k+1) ≤ (a.U:ℝ)*a.H by exact_mod_cast hpow)
    rw [Real.log_pow] at hl
    have hq' := logHalf (x := (q:ℝ)) (by exact_mod_cast hq)
    have hk' : (↑(k+1:ℕ) : ℝ) ≤ a.H := by
      linarith only [hl,a.logUH,mul_le_mul_of_nonneg_left hq'
        (Nat.cast_nonneg (α := ℝ) (k+1))]
    exact_mod_cast hk'

private theorem sep {p r q : ℕ} (hlp : a.L ≤ p) (hpr : p ≤ r) (hru : r ≤ a.U)
    (hq : 2 ≤ q) :
    ((r:ℝ)-p)/(4*(a.U:ℝ)^2*Real.log a.U) ≤
      slope p * Real.log q - slope r * Real.log q := by
  have hp := a.hL.trans hlp
  have hp4 : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by positivity
  have hpr' : (p:ℝ) ≤ r := by exact_mod_cast hpr
  have hru' : (r:ℝ) ≤ a.U := by exact_mod_cast hru
  have hr0 := hp0.trans_le hpr'
  have hu := a.uPos
  have hu' := a.logPos
  have hlog := Real.log_pos (x := p) (by linarith)
  have hq' := logHalf (x := q) (by exact_mod_cast hq)
  have lpr := Real.log_le_log hp0 hpr'
  have lru := Real.log_le_log hr0 hru'
  have lb : ((r:ℝ)-p)/(2*(a.U:ℝ)^2) ≤ bump p - bump r := by
    refine le_trans ?_ (bump_diff hp0 hpr').1
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpr') (by positivity)
      (by nlinarith)
  have hg : (bump p - bump r)/Real.log a.U ≤ slope p - slope r := calc
    _ ≤ (bump p - bump r)/Real.log r :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (bump_anti hp0 hpr'))
        (hlog.trans_le lpr) lru
    _ ≤ _ := by
      rw [sub_div]
      exact sub_le_sub (div_le_div_of_nonneg_left (bump_pos hp0).le hlog lpr) le_rfl
  rw [← sub_mul]
  have hgap := (div_le_div_of_nonneg_right lb hu'.le).trans hg
  refine le_trans ?_ (mul_le_mul hgap hq' (by norm_num)
    ((by have := sub_nonneg.mpr hpr'; positivity :
        (0:ℝ) ≤ ((r:ℝ)-p)/(2*(a.U:ℝ)^2)/Real.log a.U).trans hgap))
  apply le_of_eq
  ring

private theorem diameter {p r q k : ℕ} (hlp : a.L ≤ p) (hpr : p ≤ r) (hru : r ≤ a.U)
    (hq : 2 ≤ q) (hp : |wt p q k| ≤ a.tol) (hr : |wt r q k| ≤ a.tol) :
    r ≤ p + 2*a.H^4 := by
  have h1 := (abs_le.mp hp).1
  have h2 := (abs_le.mp hr).2
  unfold wt at h1 h2
  have hu := a.uPos
  have hu' := a.logPos
  have hb : (r:ℝ)-p ≤ (2*a.tol)*(4*(a.U:ℝ)^2*Real.log a.U) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact le_trans (a.sep hlp hpr hru hq) (by linarith only [h1,h2])
  have he : (2*a.tol)*(4*(a.U:ℝ)^2*Real.log a.U) =
      16*(a.H:ℝ)^3 * Real.log a.U := by
    have hl := a.lPos
    have hs : (a.U:ℝ)^2 = ((a.L:ℝ)*a.H)^2 := by rw [← Nat.cast_mul, a.size]
    rw [tol, hs]
    field_simp
    ring
  rw [he] at hb
  have hh : (r:ℝ) ≤ p + 2*(a.H:ℝ)^4 := by
    linarith only [hb, mul_le_mul_of_nonneg_left a.logU
      (show (0:ℝ) ≤ (a.H:ℝ)^3 by positivity)]
  exact_mod_cast hh

open scoped Classical in
private def bad (b : ℕ × ℕ) : Finset ℕ :=
  (Icc a.L a.U).filter fun p => 2 ≤ b.1 ∧ |wt p b.1 b.2| ≤ a.tol

private theorem card_bad (b : ℕ × ℕ) : #(a.bad b) ≤ 2*a.H^4 + 1 := by
  by_cases h : (a.bad b).Nonempty
  · let m := (a.bad b).min' h
    have hm : m ∈ a.bad b := min'_mem _ _
    have hsub : a.bad b ⊆ Icc m (m+2*a.H^4) := by
      intro p hp
      have hmp : m ≤ p := min'_le _ _ hp
      simp only [bad,mem_filter,mem_Icc] at hm hp
      exact mem_Icc.mpr ⟨hmp,a.diameter hm.1.1 hmp hp.1.2 hm.2.1 hm.2.2 hp.2.2⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private def black : Finset ℕ := ((Icc 1 a.R) ×ˢ range a.H).biUnion a.bad

private theorem card_black : #a.black ≤ a.L := by
  unfold black
  refine (card_biUnion_le_card_mul _ _ (2*a.H^4+1) (fun b _ => a.card_bad b)).trans ?_
  rw [card_product,Nat.card_Icc, Nat.add_sub_cancel,card_range]
  exact a.volume

private theorem good_count :
    a.L * n < #(a.U.primesLE \ (range a.L ∪ a.black)) := by
  let k := range a.L ∪ a.black
  have hk : k.card ≤ 2*a.L := by
    refine (card_union_le _ _).trans ?_
    rw [card_range]
    have := a.card_black
    omega
  have hi : #(a.U.primesLE ∩ k) ≤ k.card := card_le_card inter_subset_right
  have hc := card_sdiff_add_card_inter a.U.primesLE k
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  change a.L*n < #(a.U.primesLE \ k)
  nlinarith only [hc,hi,hk,a.hL,a.primes]

private theorem isGood {p : ℕ} (h : p ∈ a.U.primesLE \ (range a.L ∪ a.black)) :
    a.L ≤ p ∧ p ≤ a.U ∧ p.Prime ∧
    ∀ r k : ℕ, 2 ≤ r → 1 ≤ k → 2*(a.H:ℝ)/(p:ℝ)^2 < |wt p r k| := by
  rw [mem_sdiff,Nat.mem_primesLE,mem_union,mem_range,not_or,not_lt] at h
  obtain ⟨⟨hpu,hp⟩,hlp,ho⟩ := h
  refine ⟨hlp,hpu,hp,?_⟩
  intro r k hr hk
  have hl : (a.L:ℝ) ≤ p := by exact_mod_cast hlp
  have hl' := a.lPos
  have ht : 2*(a.H:ℝ)/(p:ℝ)^2 ≤ a.tol := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr)
  refine lt_of_le_of_lt ht (lt_of_not_ge ?_)
  intro hh
  have hbk := a.badBound hlp hpu hr hk hh
  apply ho
  exact mem_biUnion.mpr ⟨(r,k),mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hbk.1⟩,
    mem_range.mpr hbk.2⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hlp,hpu⟩,hr,hh⟩⟩

end Scale
/-- The good boundary and the endpoint can be very far out. -/
private structure Cluster (n : ℕ) where
  p : ℕ
  q : ℕ
  H : ℕ
  hp : 4 ≤ p
  hpq : p ≤ q
  close : q ≤ p + H
  top : q.Prime
  rich : n < #((Icc p q).filter Nat.Prime)
  wide : H + 2 * (2*H+2)^(2*(2*n+1)) < p
  isolated : ∀ r k : ℕ, 2 ≤ r → 1 ≤ k → 2*(H:ℝ)/(p:ℝ)^2 < |wt p r k|

private theorem cluster_exists (n z : ℕ) : ∃ c : Cluster n, z ≤ c.p := by
  obtain ⟨a,ha⟩ := scale_exists n z
  let g := a.U.primesLE \ (range a.L ∪ a.black)
  have hh : 0 < a.H := by have := a.hH; omega
  have hf (p : ℕ) (h : p ∈ g) : (p-1)/a.H ∈ range a.L := by
    obtain ⟨_,hpu,hp,_⟩ := a.isGood h
    rw [mem_range,Nat.div_lt_iff_lt_mul hh,a.size]
    have := hp.two_le
    omega
  obtain ⟨i,hi,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (n := n) (by rw [card_range]; exact a.good_count)
  let s := g.filter fun p => (p-1)/a.H = i
  have hc' : n < s.card := hc
  have hs : s.Nonempty := card_pos.mp (by omega)
  let p := s.min' hs
  let q := s.max' hs
  have hps : p ∈ s := min'_mem _ _
  have hqs : q ∈ s := max'_mem _ _
  have hp := a.isGood (mem_filter.mp hps).1
  have hq := a.isGood (mem_filter.mp hqs).1
  have hpq : p ≤ q := min'_le _ _ hqs
  have hqp : q ≤ p + a.H := by
    have h1 := Nat.mod_add_div (p-1) a.H
    have h2 := Nat.mod_add_div (q-1) a.H
    rw [(mem_filter.mp hps).2] at h1
    rw [(mem_filter.mp hqs).2] at h2
    have := Nat.mod_lt (q-1) hh
    omega
  have hcard : n < #((Icc p q).filter Nat.Prime) := by
    refine lt_of_lt_of_le hc' (card_le_card ?_)
    intro r hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hr,le_max' _ _ hr⟩,
      (a.isGood (mem_filter.mp hr).1).2.2.1⟩
  exact ⟨⟨p,q,a.H,a.hL.trans hp.1,hpq,hqp,hq.2.2.1,hcard,a.width.trans_le hp.1,
    hp.2.2.2⟩,ha.trans hp.1⟩

/-! ## Prime powers and the additive score -/

open ArithmeticFunction
open OMA.S_oeis_a247034

private def items (x : ℕ) : Finset (ℕ × ℕ) :=
  x.primeFactors.biUnion fun r => (range (x.factorization r)).image (Prod.mk r)

private theorem mem_items {x r k : ℕ} :
    (r,k) ∈ items x ↔ k < x.factorization r := by
  constructor
  · intro h
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,h⟩ := mem_image.mp hs
    cases h
    exact mem_range.mp hj
  · intro h
    have hm : r ∈ x.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact mem_biUnion.mpr ⟨r,hm,mem_image.mpr ⟨k,mem_range.mpr h,rfl⟩⟩

private theorem item_prime {x : ℕ} {u : ℕ × ℕ} (h : u ∈ items x) : u.1.Prime := by
  obtain ⟨r,hr,hu⟩ := mem_biUnion.mp h
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  exact (Nat.mem_primeFactors.mp hr).1

private theorem item_prod {M : Type} [CommMonoid M] (x : ℕ) (f : ℕ × ℕ → M) :
    (∏ u ∈ items x, f u) = ∏ r ∈ x.primeFactors, ∏ k ∈ range (x.factorization r), f (r,k) := by
  unfold items
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro r _
    exact prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro r hr s hs hne
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,he⟩ := mem_image.mp hb'
    exact hne (Prod.mk.inj he).1.symm

private theorem item_size (x : ℕ) (hx : 0 < x) :
    (∏ u ∈ items x, u.1) = x := by
  rw [item_prod]
  simp only [prod_const,card_range]
  exact (Nat.prod_primeFactors_pow_factorization hx.ne').symm

private def ab (x : ℕ) : ℝ := ((sigma 1 x : ℕ):ℝ) / x

private theorem ab_gt {x y : ℕ} : ab x < ab y ↔ abundancy x < abundancy y := by
  rw [← Rat.cast_lt (K := ℝ) (p := abundancy x) (q := abundancy y)]
  simp [ab,abundancy]

private theorem denom_next (q k : ℕ) :
    1 + denom q k = ∑ i ∈ range (k+2), q^i := by
  rw [sum_range_succ',denom,mul_sum]
  simp only [pow_succ',pow_zero,add_comm]

private def factor (u : ℕ × ℕ) : ℝ := 1 + 1 / (denom u.1 u.2:ℝ)

private theorem factor_pos (u : ℕ × ℕ) : 0 < factor u := by unfold factor; positivity

private theorem factor_first (q : ℕ) : factor (q,0) = gain q := by
  simp [factor,denom_zero,gain]

private theorem factor_telescope (q : ℕ) (hq : q.Prime) (e : ℕ) :
    (∏ k ∈ range e, factor (q,k)) = ((sigma 1 (q^e) : ℕ):ℝ) / (q:ℝ)^e := by
  rw [sigma_one_apply_prime_pow hq]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, ← denom_next]
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have hd : 0 < (denom q k:ℝ) := by exact_mod_cast denom_pos hq.pos k
    have hs : 0 < ((∑ i ∈ range (k+1), q^i : ℕ):ℝ) := by
      unfold denom at hd
      rw [Nat.cast_mul] at hd
      exact pos_of_mul_pos_right hd hq0.le
    change _ * (1 + 1 / (denom q k:ℝ)) = _
    rw [Nat.cast_add,Nat.cast_one,denom,Nat.cast_mul,pow_succ]
    field_simp
    ring

private theorem item_ab (x : ℕ) (hx : 0 < x) :
    (∏ u ∈ items x, factor u) = ab x := by
  rw [item_prod,ab]
  have he : sigma 1 x = ∏ r ∈ x.primeFactors, sigma 1 (r^x.factorization r) := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hx.ne']
    simp only [Finsupp.prod,Nat.support_factorization]
  have ht := Nat.prod_primeFactors_pow_factorization hx.ne'
  rw [he,show (x:ℝ) = ↑(∏ r ∈ x.primeFactors, r^x.factorization r) from
    congrArg (Nat.cast : ℕ → ℝ) ht]
  rw [Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro r hr
  rw [Nat.cast_pow]
  exact factor_telescope _ (Nat.mem_primeFactors.mp hr).1 _

private theorem ab_pos {x : ℕ} (hx : 0 < x) : 0 < ab x := by
  rw [← item_ab _ hx]
  exact prod_pos fun u _ => factor_pos u

private def score (p x : ℕ) := Real.log (ab x) - slope p * Real.log x

private theorem item_score (p x : ℕ) (hx : 0 < x) :
    score p x = ∑ u ∈ items x, wt p u.1 u.2 := by
  have he : (x:ℝ) = ∏ u ∈ items x, (u.1:ℝ) := by rw [← Nat.cast_prod, item_size x hx]
  rw [score,← item_ab _ hx,he,Real.log_prod (fun u _ => (factor_pos u).ne'),
    Real.log_prod (fun u hu => by exact_mod_cast (item_prime hu).ne_zero),
    mul_sum, ← sum_sub_distrib]
  rfl

private theorem slice {s : Finset (ℕ × ℕ)}
    (down : ∀ r k j : ℕ, (r,k) ∈ s → j ≤ k → (r,j) ∈ s) (r k : ℕ) :
    k < #(s.filter (fun u => u.1 = r)) ↔ (r,k) ∈ s := by
  have hc (i : ℕ) : #((range i).image (Prod.mk r)) = i := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_range]
  constructor
  · intro h
    by_contra he
    have hsub : s.filter (fun u => u.1 = r) ⊆ (range k).image (Prod.mk r) := by
      rintro ⟨q,j⟩ hh
      obtain ⟨hs,hq⟩ := mem_filter.mp hh
      change q = r at hq
      subst q
      exact mem_image.mpr ⟨j,mem_range.mpr (lt_of_not_ge (fun h => he (down r j k hs h))),rfl⟩
    exact h.not_ge ((card_le_card hsub).trans (hc k).le)
  · intro h
    have hsub : (range (k+1)).image (Prod.mk r) ⊆ s.filter (fun u => u.1 = r) := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨down r k j h (Nat.le_of_lt_succ (mem_range.mp hj)),rfl⟩
    have hv := card_le_card hsub
    rw [hc] at hv
    exact hv

private theorem realize {s : Finset (ℕ × ℕ)} (pr : ∀ u ∈ s, Nat.Prime u.1)
    (down : ∀ r k j : ℕ, (r,k) ∈ s → j ≤ k → (r,j) ∈ s) :
    ∃ M : ℕ, 0 < M ∧ items M = s := by
  let M := ∏ u ∈ s, u.1
  refine ⟨M,prod_pos (fun u hu => (pr u hu).pos),?_⟩
  ext ⟨r,k⟩
  have hf : M.factorization r = #(s.filter fun u => u.1 = r) := by
    rw [show M = ∏ u ∈ s, u.1 from rfl, Nat.factorization_prod_apply
      (fun u hu => (pr u hu).ne_zero)]
    calc
      _ = ∑ u ∈ s, if u.1 = r then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        rw [(pr u hu).factorization,Finsupp.single_apply]
      _ = _ := by simp
  rw [mem_items,hf,slice down]

private def Optimal (p M : ℕ) : Prop :=
  0 < M ∧ ∀ r k : ℕ, (r,k) ∈ items M ↔ r.Prime ∧ 0 < wt p r k

/-- All the positive score contributions of prime powers form an
initial segment for each prime, and only finitely many can occur. -/
private theorem optimal_exists {p : ℕ} (hp : 2 ≤ p) : ∃ M : ℕ, Optimal p M := by
  classical
  have hs : 0 < slope p * Real.log 2 :=
    mul_pos (slope_pos hp) (Real.log_pos (by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (slope p * Real.log 2))
  let s := ((range p) ×ˢ (range N)).filter fun u => u.1.Prime ∧ 0 < wt p u.1 u.2
  have spec (r k : ℕ) : (r,k) ∈ s ↔ r.Prime ∧ 0 < wt p r k := by
    refine ⟨fun h => (mem_filter.mp h).2,?_⟩
    rintro ⟨hr,hw⟩
    have hrp := (first_pos hp hr.two_le).mp (hw.trans_le (wt_mono hr.pos (Nat.zero_le _)))
    have hd : 0 < (denom r k:ℝ) := by exact_mod_cast denom_pos hr.pos k
    have hsl : slope p * Real.log 2 < 1 / (denom r k:ℝ) := calc
      _ ≤ slope p * Real.log r := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by exact_mod_cast hr.two_le)) (slope_pos hp).le
      _ < bump (denom r k) := sub_pos.mp hw
      _ ≤ _ := (bump_bounds hd).2
    have hdN : (denom r k:ℝ) < N := by
      apply lt_trans _ hN
      rw [lt_div_iff₀ hs, mul_comm, ← lt_div_iff₀ hd]
      exact hsl
    have hk : k < N := calc
      _ < 2^(k+1) := lt_trans (Nat.lt_succ_self k) (Nat.lt_two_pow_self)
      _ ≤ r^(k+1) := Nat.pow_le_pow_left hr.two_le _
      _ ≤ denom r k := denom_bound hr.pos k
      _ < N := by exact_mod_cast hdN
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hrp,mem_range.mpr hk⟩,hr,hw⟩
  have hdown (r k j : ℕ) (h : (r,k) ∈ s) (hjk : j ≤ k) : (r,j) ∈ s := by
    obtain ⟨hr,hw⟩ := (spec r k).mp h
    exact (spec r j).mpr ⟨hr,hw.trans_le (wt_mono hr.pos hjk)⟩
  obtain ⟨M,hM,he⟩ := realize (s := s) (fun u hu => (mem_filter.mp hu).2.1) hdown
  exact ⟨M,hM,by rw [he]; exact spec⟩

private theorem mem_zero {M r : ℕ} : (r,0) ∈ items M ↔ r ∈ M.primeFactors := by
  rw [mem_items,← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

private def Agrees (M y : ℕ) :=
  ∀ r k : ℕ, 1 ≤ k → ((r,k) ∈ items y ↔ (r,k) ∈ items M)

private theorem Agrees.rev {M y : ℕ} (h : Agrees M y) : Agrees y M :=
  fun r k hk => (h r k hk).symm

private def extra (M y : ℕ) := y.primeFactors \ M.primeFactors

private theorem differences {M y : ℕ} (h : Agrees M y) :
    items y \ items M = (extra M y).image (fun r => (r,0)) := by
  ext ⟨r,k⟩
  cases k with
  | zero => simp [extra,mem_zero]
  | succ k => simp [h r (k+1) (by omega)]

private theorem prod_swap {R : Type} [CommMonoid R] (f : ℕ × ℕ → R)
    {M y : ℕ} (h : Agrees M y) :
    (∏ u ∈ items y, f u) * (∏ r ∈ extra y M, f (r,0)) =
    (∏ u ∈ items M, f u) * (∏ r ∈ extra M y, f (r,0)) := by
  have he (s t : ℕ) (hs : Agrees s t) :
      (∏ u ∈ items s, f u) * (∏ r ∈ extra s t, f (r,0)) =
      (∏ u ∈ items s ∪ items t, f u) := by
    have hj : Set.InjOn (fun r : ℕ => (r,(0:ℕ))) (↑(extra s t)) :=
      fun _ _ _ _ e => (Prod.mk.inj e).1
    rw [← prod_image (f := f) hj, ← differences hs, ← prod_union disjoint_sdiff, union_sdiff_self_eq_union]
  rw [he y M h.rev, he M y h, union_comm]

private theorem size_swap {M y : ℕ} (hm : 0 < M) (hy : 0 < y) (h : Agrees M y) :
    y * (∏ r ∈ extra y M, r) = M * (∏ r ∈ extra M y, r) := by
  simpa only [item_size _ hy, item_size _ hm] using prod_swap Prod.fst h

private theorem ab_swap {M y : ℕ} (hm : 0 < M) (hy : 0 < y) (h : Agrees M y) :
    ab y * (∏ r ∈ extra y M, gain r) = ab M * (∏ r ∈ extra M y, gain r) := by
  simpa only [item_ab _ hy, item_ab _ hm, factor_first] using prod_swap factor h

namespace Optimal
variable {p M : ℕ} (ho : Optimal p M)
include ho

private theorem base {r : ℕ} (hp : 2 ≤ p) :
    r ∈ M.primeFactors ↔ r.Prime ∧ r < p := by
  rw [← mem_zero,ho.2]
  exact and_congr_right (fun hr => first_pos hp hr.two_le)

private theorem removed {y r : ℕ} (hp : 2 ≤ p) (h : r ∈ extra y M) :
    r.Prime ∧ r < p := (ho.base hp).mp (mem_sdiff.mp h).1

private theorem added {y r : ℕ} (hp : 2 ≤ p) (h : r ∈ extra M y) :
    r.Prime ∧ p ≤ r := by
  obtain ⟨hr,hm⟩ := mem_sdiff.mp h
  have hp' := (Nat.mem_primeFactors.mp hr).1
  exact ⟨hp',le_of_not_gt fun h => hm ((ho.base hp).mpr ⟨hp',h⟩)⟩

private theorem addPrime {q : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hpq : p ≤ q) :
    (q,0) ∉ items M ∧ items (M*q) = insert (q,0) (items M) := by
  have hn : (q,0) ∉ items M := by
    rw [mem_zero,ho.base hp]
    exact fun h => hpq.not_gt h.2
  have hz : M.factorization q = 0 := by rw [mem_items] at hn; omega
  refine ⟨hn, ?_⟩
  ext ⟨r,k⟩
  rw [mem_items, Nat.factorization_mul ho.1.ne' hq.ne_zero, Finsupp.add_apply,
    hq.factorization, Finsupp.single_apply, mem_insert, mem_items, Prod.mk.injEq]
  by_cases h : q = r
  · subst r
    simp [hz]
  · simp [h, Ne.symm h]

private theorem cost {q : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hpq : p ≤ q) :
    score p M - score p (M*q) = -wt p q 0 := by
  obtain ⟨hn,he⟩ := ho.addPrime hp hq hpq
  rw [item_score _ _ ho.1, item_score _ _ (Nat.mul_pos ho.1 hq.pos), he, sum_insert hn]
  ring

private theorem improves {q : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hpq : p ≤ q) :
    ab M < ab (M*q) := by
  obtain ⟨hn,he⟩ := ho.addPrime hp hq hpq
  rw [← item_ab _ (Nat.mul_pos ho.1 hq.pos), he, prod_insert hn, factor_first,
    item_ab M ho.1]
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  exact lt_mul_of_one_lt_left (ab_pos ho.1) (by unfold gain; exact lt_add_of_pos_right _ (by positivity))

end Optimal

namespace Cluster
variable {n M : ℕ} (c : Cluster n)

private theorem p2 : 2 ≤ c.p := le_trans (by decide) c.hp
private theorem Hlt : c.H < c.p :=
  lt_of_le_of_lt (Nat.le_add_right ..) c.wide
private theorem qlt : c.q < c.p^2 := by
  nlinarith only [c.hp,c.close,c.Hlt]

/-- Every changed item in a near maximizer has small absolute weight. -/
private theorem localize (ho : Optimal c.p M) {y : ℕ} (hy : 0 < y)
    (hs : score c.p (M*c.q) ≤ score c.p y) : Agrees M y := by
  let f := fun u : ℕ × ℕ => wt c.p u.1 u.2
  have hp (u : ℕ × ℕ) (hu : u ∈ items M \ items y) : 0 ≤ f u :=
    (((ho.2 _ _).mp (mem_sdiff.mp hu).1).2).le
  have hn (u : ℕ × ℕ) (hu : u ∈ items y \ items M) : 0 ≤ -f u := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
    exact neg_nonneg.mpr (le_of_not_gt fun h =>
      h2 ((ho.2 _ _).mpr ⟨item_prime h1,h⟩))
  have hi : (∑ u ∈ items M \ items y, f u) + (∑ u ∈ items y \ items M, -f u) ≤
      2*(c.H:ℝ)/(c.p:ℝ)^2 := by
    rw [sum_neg_distrib,← sub_eq_add_neg,sum_sdiff_sub_sum_sdiff]
    change (∑ u ∈ items M, wt c.p u.1 u.2) - (∑ u ∈ items y, wt c.p u.1 u.2) ≤ _
    rw [← item_score _ _ ho.1, ← item_score _ _ hy]
    exact (sub_le_sub le_rfl hs).trans
      ((ho.cost c.p2 c.top c.hpq).le.trans (close_first c.hp c.hpq c.close))
  intro r k hk
  constructor
  · intro h
    by_contra hb
    have hu := mem_sdiff.mpr ⟨h,hb⟩
    have hh := c.isolated r k (item_prime h).two_le hk
    rw [abs_of_nonpos (neg_nonneg.mp (hn (r,k) hu))] at hh
    exact hh.not_ge ((le_add_of_nonneg_of_le (sum_nonneg hp)
      (single_le_sum hn hu)).trans hi)
  · intro h
    by_contra hb
    have hu := mem_sdiff.mpr ⟨h,hb⟩
    have hh := c.isolated r k (item_prime h).two_le hk
    rw [abs_of_nonneg (hp (r,k) hu)] at hh
    exact hh.not_ge ((le_add_of_le_of_nonneg (single_le_sum hp hu)
      (sum_nonneg hn)).trans hi)

/-- A competitor has room for exactly one extra first power. -/
private def candidates (M : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (M*c.q)).filter (fun y => Agrees M y ∧
    (extra M y).card = (extra y M).card + 1)

private theorem mem_cand {y : ℕ} :
    y ∈ c.candidates M ↔
      (1 ≤ y ∧ y ≤ M*c.q) ∧ Agrees M y ∧ (extra M y).card = (extra y M).card + 1 := by
  classical
  simp only [candidates,mem_filter,mem_Icc]

private theorem single (ho : Optimal c.p M) {r : ℕ} (hr : r.Prime)
    (hp : c.p ≤ r) (hq : r ≤ c.q) :
    M*r ∈ c.candidates M ∧ (extra M (M*r)).card = 1 := by
  obtain ⟨hn,he⟩ := ho.addPrime c.p2 hr hp
  have hj : Agrees M (M*r) := by
    intro q k hk
    rw [he,mem_insert,Prod.mk.injEq]
    simp [show k ≠ 0 by omega]
  have hfir : extra M (M*r) = {r} := by
    ext q
    rw [extra,mem_sdiff, ← mem_zero, ← mem_zero, he,mem_insert,Prod.mk.injEq,mem_singleton]
    constructor
    · tauto
    · intro h; subst q; simp [hn]
  have hsec : extra (M*r) M = ∅ := by
    ext q
    simp only [extra,mem_sdiff,← mem_zero,he,mem_insert,notMem_empty]
    tauto
  have hs : (extra M (M*r)).card = 1 := by simp [hfir]
  refine ⟨c.mem_cand.mpr ⟨⟨Nat.mul_pos ho.1 hr.pos,Nat.mul_le_mul_left M hq⟩,hj,?_⟩,hs⟩
  simp [hsec,hs]

private theorem gain_ge (r : ℕ) : 1 ≤ gain r := by
  unfold gain
  exact le_add_of_nonneg_right (by positivity)

private theorem gain_pos (r : ℕ) : 0 < gain r := lt_of_lt_of_le one_pos (gain_ge r)

private theorem gain_anti {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) : gain s ≤ gain r :=
  add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hr) (by exact_mod_cast hrs)) _

private theorem need_extra (ho : Optimal c.p M) {y : ℕ} (hy : 0 < y)
    (h : Agrees M y) (hab : ab M < ab y) : (extra y M).card < (extra M y).card := by
  by_contra! hle
  have he : (∏ r ∈ extra M y, gain r) ≤ ∏ r ∈ extra y M, gain r := calc
    _ ≤ ∏ _r ∈ extra M y, gain c.p :=
      prod_le_prod (fun r _ => (gain_pos r).le) (fun r hr =>
        gain_anti (by have := c.hp; omega) (ho.added c.p2 hr).2)
    _ ≤ ∏ _r ∈ extra y M, gain c.p := by
      simp only [prod_const]
      exact pow_le_pow_right₀ (gain_ge _) hle
    _ ≤ _ := prod_le_prod (fun _ _ => (gain_pos _).le) (fun r hr =>
      gain_anti (ho.removed c.p2 hr).1.pos (ho.removed c.p2 hr).2.le)
  have he' := (ab_swap ho.1 hy h).le.trans (mul_le_mul_of_nonneg_left he (ab_pos ho.1).le)
  exact hab.not_ge (le_of_mul_le_mul_right he' (prod_pos fun r _ => gain_pos r))

private theorem extra_pos (M y : ℕ) : 0 < ∏ r ∈ extra M y, r :=
  prod_pos fun _ hr => (Nat.mem_primeFactors.mp (mem_sdiff.mp hr).1).1.pos

private theorem extra_bound (ho : Optimal c.p M) {y : ℕ} (hy : 0 < y)
    (h : Agrees M y) (hq : y ≤ M*c.q) :
    (∏ r ∈ extra M y, r) ≤ c.q * (∏ r ∈ extra y M, r) := by
  apply Nat.le_of_mul_le_mul_left _ ho.1
  rw [← size_swap ho.1 hy h, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hq

private theorem too_many (ho : Optimal c.p M) {y : ℕ} (hy : 0 < y)
    (h : Agrees M y) (hq : y ≤ M*c.q) : (extra M y).card < (extra y M).card + 2 := by
  by_contra! hle
  have h2 := c.p2
  have hlow : c.p^2 * (∏ r ∈ extra y M, r) ≤ ∏ r ∈ extra M y, r := calc
    _ ≤ c.p^2 * (∏ _r ∈ extra y M, c.p) :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun r hr => (ho.removed c.p2 hr).2.le)
    _ ≤ ∏ _r ∈ extra M y, c.p := by
      rw [prod_const,prod_const,← pow_add,add_comm]
      exact pow_le_pow_right₀ (by omega) hle
    _ ≤ _ := prod_le_prod' fun r hr => (ho.added c.p2 hr).2
  exact c.qlt.not_ge (Nat.le_of_mul_le_mul_right
    (hlow.trans (c.extra_bound ho hy h hq)) (extra_pos _ _))

private theorem must_belong (ho : Optimal c.p M) {y : ℕ} (hy : 0 < y)
    (hq : y ≤ M*c.q) (hab : ab (M*c.q) ≤ ab y) : y ∈ c.candidates M := by
  have hs : score c.p (M*c.q) ≤ score c.p y := by
    exact sub_le_sub (Real.log_le_log (ab_pos (Nat.mul_pos ho.1 c.top.pos)) hab)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hy)
        (by exact_mod_cast hq)) (slope_pos c.p2).le)
  have h := c.localize ho hy hs
  have hn := c.need_extra ho hy h ((ho.improves c.p2 c.top c.hpq).trans_le hab)
  have hu := c.too_many ho hy h hq
  exact c.mem_cand.mpr ⟨⟨hy,hq⟩,h,by omega⟩

private theorem single_le (ho : Optimal c.p M) {y r : ℕ} (hy : y ∈ c.candidates M)
    (hr : r ∈ extra M y) : M*r ≤ y ∧ r ≤ c.q := by
  obtain ⟨⟨hy0,hyq⟩,he,hc⟩ := c.mem_cand.mp hy
  have hb : (∏ v ∈ extra y M, v) ≤ ∏ u ∈ (extra M y).erase r, u := calc
    _ ≤ ∏ _v ∈ extra y M, c.p := prod_le_prod' fun v hv => (ho.removed c.p2 hv).2.le
    _ = ∏ _u ∈ (extra M y).erase r, c.p := by
      simp only [prod_const,card_erase_of_mem hr,hc,Nat.add_sub_cancel]
    _ ≤ _ := prod_le_prod' fun u hu => (ho.added c.p2 (mem_of_mem_erase hu)).2
  have hr' : M*r ≤ y := by
    refine Nat.le_of_mul_le_mul_right ?_ (extra_pos y M)
    rw [size_swap ho.1 hy0 he, mul_assoc, ← mul_prod_erase _ _ hr]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
  exact ⟨hr',Nat.le_of_mul_le_mul_left (hr'.trans hyq) ho.1⟩

private theorem close_removed (ho : Optimal c.p M) {y r : ℕ} (hy : y ∈ c.candidates M)
    (hr : r ∈ extra y M) : c.p - c.H ≤ r := by
  obtain ⟨⟨hy0,hyq⟩,he,hc⟩ := c.mem_cand.mp hy
  have hcnt : (extra M y).card = ((extra y M).erase r).card + 2 := by
    rw [card_erase_of_mem hr]
    have := card_pos.mpr (show (extra y M).Nonempty from ⟨r,hr⟩)
    omega
  have hb : c.p^2 * (∏ v ∈ (extra y M).erase r, v) ≤ ∏ u ∈ extra M y, u := calc
    _ ≤ c.p^2 * ∏ _v ∈ (extra y M).erase r, c.p :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun v hv =>
        (ho.removed c.p2 (mem_of_mem_erase hv)).2.le)
    _ = ∏ _u ∈ extra M y, c.p := by
      rw [prod_const,prod_const,hcnt,pow_add,mul_comm]
    _ ≤ _ := prod_le_prod' fun u hu => (ho.added c.p2 hu).2
  have hl := hb.trans (c.extra_bound ho hy0 he hyq)
  rw [← mul_prod_erase _ _ hr, ← mul_assoc c.q] at hl
  have h0 := prod_pos (f := fun v : ℕ => v) (s := (extra y M).erase r)
    (fun v hv => (ho.removed c.p2 (mem_of_mem_erase hv)).1.pos)
  have he' := (Nat.le_of_mul_le_mul_right hl h0).trans (Nat.mul_le_mul_right r c.close)
  by_contra! h
  have hsum : r + c.H < c.p := by omega
  nlinarith only [he', hsum, Nat.zero_le (c.H^2),
    Nat.mul_lt_mul_of_pos_left hsum (show 0 < c.p+c.H by omega)]

private theorem bounds_added (ho : Optimal c.p M) {y r : ℕ} (hy : y ∈ c.candidates M)
    (hr : r ∈ extra M y) :
    c.p-c.H ≤ r ∧ r ≤ c.p-c.H + 2*c.H := by
  have := (ho.added c.p2 hr).2
  have := (c.single_le ho hy hr).2
  have := c.close
  omega

private theorem bounds_removed (ho : Optimal c.p M) {y r : ℕ} (hy : y ∈ c.candidates M)
    (hr : r ∈ extra y M) :
    c.p-c.H ≤ r ∧ r ≤ c.p-c.H + 2*c.H := by
  have := (ho.removed c.p2 hr).2
  exact ⟨c.close_removed ho hy hr,by omega⟩

private theorem separate (ho : Optimal c.p M) (y z : ℕ) :
    Disjoint (extra M y) (extra z M) := by
  apply disjoint_left.mpr
  intro r hr hr'
  exact (ho.removed c.p2 hr').2.not_ge (ho.added c.p2 hr).2

private theorem reverse_order (ho : Optimal c.p M) {y z : ℕ}
    (hy : y ∈ c.candidates M) (hz : z ∈ c.candidates M)
    (hcy : (extra M y).card ≤ n+1) (hcz : (extra M z).card ≤ n+1)
    (hyz : y < z) : ab z < ab y := by
  obtain ⟨⟨hy0,_⟩,he,hc⟩ := c.mem_cand.mp hy
  obtain ⟨⟨hz0,_⟩,he',hc'⟩ := c.mem_cand.mp hz
  let s := extra M y ∪ extra z M
  let t := extra M z ∪ extra y M
  have hs : ∀ i ∈ s, c.p-c.H ≤ i ∧ i ≤ c.p-c.H+2*c.H := by
    intro i hi
    exact (mem_union.mp hi).elim (c.bounds_added ho hy) (c.bounds_removed ho hz)
  have ht : ∀ i ∈ t, c.p-c.H ≤ i ∧ i ≤ c.p-c.H+2*c.H := by
    intro i hi
    exact (mem_union.mp hi).elim (c.bounds_added ho hz) (c.bounds_removed ho hy)
  have hcard : s.card = t.card ∧ s.card ≤ 2*n+1 := by
    rw [show s.card = _ from card_union_of_disjoint (c.separate ho y z),
        show t.card = _ from card_union_of_disjoint (c.separate ho z y)]
    omega
  have hw : 2 * (2*c.H+2)^(2*s.card) < c.p-c.H := by
    have := Nat.pow_le_pow_right (show 0 < 2*c.H+2 by omega) (show 2*s.card ≤ 2*(2*n+1) by omega)
    have := c.wide
    omega
  have hless : (∏ i ∈ s, i) < ∏ i ∈ t, i := by
    rw [show (∏ i ∈ s, i) = _ from prod_union (c.separate ho y z),
        show (∏ i ∈ t, i) = _ from prod_union (c.separate ho z y)]
    apply lt_of_mul_lt_mul_left _ ho.1.le
    rw [← mul_assoc, ← mul_assoc, ← size_swap ho.1 hy0 he, ← size_swap ho.1 hz0 he',
      mul_assoc, mul_assoc, mul_comm (∏ i ∈ extra z M, i) (∏ i ∈ extra y M, i)]
    exact Nat.mul_lt_mul_of_pos_right hyz (Nat.mul_pos (extra_pos _ _) (extra_pos _ _))
  have hr := short_products hs ht hcard.1 hw hless
  rw [show (∏ i ∈ s, gain i) = _ from prod_union (c.separate ho y z),
      show (∏ i ∈ t, gain i) = _ from prod_union (c.separate ho z y)] at hr
  have hmul := mul_lt_mul_of_pos_left hr (ab_pos ho.1)
  rw [← mul_assoc, ← mul_assoc, ← ab_swap ho.1 hz0 he', ← ab_swap ho.1 hy0 he,
    mul_assoc, mul_assoc, mul_comm (∏ i ∈ extra z M, gain i) (∏ i ∈ extra y M, gain i)] at hmul
  exact lt_of_mul_lt_mul_right hmul
    (mul_nonneg (prod_nonneg fun i _ => (gain_pos i).le) (prod_nonneg fun i _ => (gain_pos i).le))

private theorem index_exists (s : Finset ℕ) (k : ℕ) (h : k < s.card) :
    ∃ x ∈ s, #(s.filter (· < x)) = k := by
  induction k generalizing s with
  | zero =>
    have he := card_pos.mp h
    refine ⟨s.min' he, min'_mem s he, ?_⟩
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y hy => not_lt_of_ge (min'_le _ _ hy)
  | succ k ih =>
    have he : s.Nonempty := card_pos.mp (by omega)
    let m := s.min' he
    have hm : m ∈ s := min'_mem _ _
    have hb : k < (s.erase m).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨x,hx,hc⟩ := ih _ hb
    have hs := mem_erase.mp hx
    have hmx : m < x := lt_of_le_of_ne (min'_le _ _ hs.2) hs.1.symm
    refine ⟨x,hs.2,?_⟩
    have heq : s.filter (· < x) = insert m ((s.erase m).filter (· < x)) := by
      ext t
      simp only [mem_filter,mem_erase,mem_insert]
      by_cases ht : t = m
      · subst t; simp [hm,hmx]
      · simp [ht]
    rw [heq, card_insert_of_notMem (by simp), hc]

private theorem many (ho : Optimal c.p M) : n < #(c.candidates M) := by
  let t := (Icc c.p c.q).filter Nat.Prime
  have hsub : t.image (M*·) ⊆ c.candidates M := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨hr',hp⟩ := mem_filter.mp hr
    exact (c.single ho hp (mem_Icc.mp hr').1 (mem_Icc.mp hr').2).1
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left ho.1 h)] at hcard
  exact c.rich.trans_le hcard

private theorem early (ho : Optimal c.p M) {x y : ℕ}
    (_hx : x ∈ c.candidates M) (hc : #((c.candidates M).filter (· < x)) = n)
    (hy : y ∈ c.candidates M) (hyx : y ≤ x) : (extra M y).card ≤ n+1 := by
  let t := (c.candidates M).filter (· < x)
  have he : (extra M y).image (M*·) ⊆ insert x t := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨hle,hrq⟩ := c.single_le ho hy hr
    obtain ⟨hr',hpr⟩ := ho.added c.p2 hr
    rcases (hle.trans hyx).eq_or_lt with he|hlt
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(c.single ho hr' hpr hrq).1,hlt⟩))
  have hcard := card_le_card he
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left ho.1 h),
    card_insert_of_notMem (by simp [t]),show t.card = n from hc] at hcard
  exact hcard

private theorem finish (ho : Optimal c.p M) :
    ∃ x : ℕ, c.p ≤ x ∧ count x = n := by
  obtain ⟨x,hx,hc⟩ := index_exists _ n (c.many ho)
  have hx' := c.mem_cand.mp hx
  have hxsmall := c.early ho hx hc hx le_rfl
  have hxlo : c.p ≤ x := by
    have hs : (extra M x).Nonempty := card_pos.mp (by rw [hx'.2.2]; omega)
    obtain ⟨r,hr⟩ := hs
    have hM : 1 ≤ M := ho.1
    exact (ho.added c.p2 hr).2.trans
      ((Nat.le_mul_of_pos_left _ hM).trans (c.single_le ho hx hr).1)
  have hxhi : ab (M*c.q) ≤ ab x := by
    obtain ⟨ht,ht'⟩ := c.single ho c.top c.hpq le_rfl
    rcases hx'.1.2.eq_or_lt with h|h
    · rw [h]
    · exact (c.reverse_order ho hx ht hxsmall (by omega) h).le
  refine ⟨x,hxlo, ?_⟩
  have hset : ((Ico 1 x).filter (fun y => abundancy x < abundancy y)) =
      (c.candidates M).filter (· < x) := by
    ext y
    rw [mem_filter,mem_Ico,← ab_gt,mem_filter]
    constructor
    · rintro ⟨⟨hy,hlt⟩,hab⟩
      exact ⟨c.must_belong ho hy (hlt.le.trans hx'.1.2) (hxhi.trans hab.le),hlt⟩
    · rintro ⟨hy,hlt⟩
      exact ⟨⟨(c.mem_cand.mp hy).1.1,hlt⟩,
        c.reverse_order ho hy hx (c.early ho hx hc hy hlt.le) hxsmall hlt⟩
  unfold count
  rw [hset,hc]

end Cluster

/-- Each rank occurs arbitrarily far out in the positive integers. -/
theorem ranks_unbounded (n z : ℕ) : ∃ x : ℕ, z ≤ x ∧ count x = n := by
  obtain ⟨c,hc⟩ := cluster_exists n z
  obtain ⟨M,ho⟩ := optimal_exists c.p2
  obtain ⟨x,hx,he⟩ := c.finish ho
  exact ⟨x,hc.trans hx,he⟩

end
end AbundancyRank

theorem result : OMA.R_oeis_a247034_R1.H2 := by
  intro n hn
  obtain ⟨x, hx, rank⟩ := AbundancyRank.ranks_unbounded n n
  exact ⟨x, by omega, rank⟩

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a247034.main :=
by
  have h1 := Child0.result
  have h2 := Child1.result
  intro n
  rcases Nat.lt_or_ge 100 n with h | h
  · exact h2 n h
  · exact h1 n h
