import OMAReductions.R_oeis_a242748_R1
import Mathlib

/-!
Finite primitive-root representation certificates.

The numerical certificates from the previous version
are retained. The divisor exponent inequalities are
proved explicitly, without relying on omega to analyze
a variable natural-number division.

The final argument unfolds the representation predicate
and proves positivity of the cardinality of a finite set
of ordered pairs.
-/

namespace A242748Finite

private theorem band {x y : Bool}
    (h : (x && y) = true) :
    x = true ∧ y = true := by
  cases x <;> cases y <;> simp_all

private theorem bor {x y : Bool}
    (h : (x || y) = true) :
    x = true ∨ y = true := by
  cases x <;> cases y <;> simp_all

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19,
   23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151,
   157, 163]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem small_prime_mem
    (q : ℕ)
    (hq : Nat.Prime q)
    (hb : q ≤ 166) :
    q ∈ trialDivisors := by
  interval_cases q <;>
    first
    | decide
    | exfalso
      revert hq
      decide

private theorem trialDivisors_ge
    (q : ℕ)
    (hq : q ∈ trialDivisors) :
    2 ≤ q := by
  have h :
      trialDivisors.all
        (fun d => decide (2 ≤ d)) = true := by
    decide
  exact of_decide_eq_true
    (List.all_eq_true.mp h q hq)

private def trialOK (p q : ℕ) : Bool :=
  decide (p < q * q ∨ p % q ≠ 0)

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    trialDivisors.all (trialOK p)

private theorem primeCheck_iff
    (p : ℕ)
    (hp : p ≤ 27500) :
    primeCheck p = true ↔ Nat.Prime p := by
  constructor
  · intro h
    unfold primeCheck at h
    obtain ⟨h2, hall⟩ := band h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨of_decide_eq_true h2, ?_⟩
    intro q hq hqsqrt hd
    let d := q.minFac
    have hdprime : Nat.Prime d :=
      Nat.minFac_prime (n := q) (by omega)
    have hdle : d ≤ q :=
      Nat.minFac_le (n := q) (by omega)
    have hddvd : d ∣ q :=
      Nat.minFac_dvd q
    have hdsqrt : d ≤ p.sqrt :=
      le_trans hdle hqsqrt
    have hdsq : d * d ≤ p :=
      Nat.le_sqrt.mp hdsqrt
    have hdbound : d ≤ 166 := by
      by_contra! hbad
      have hdlarge : 167 ≤ d := by omega
      have hmul : 167 * 167 ≤ d * d :=
        Nat.mul_le_mul hdlarge hdlarge
      omega
    have hdmem :=
      small_prime_mem d hdprime hdbound
    have ht :
        p < d * d ∨ p % d ≠ 0 :=
      of_decide_eq_true
        (List.all_eq_true.mp hall d hdmem)
    rcases ht with hbad | hmod
    · omega
    · exact hmod
        (Nat.mod_eq_zero_of_dvd
          (dvd_trans hddvd hd))
  · intro hprime
    have hdata :=
      Nat.prime_def_le_sqrt.mp hprime
    have h2 : decide (2 ≤ p) = true :=
      decide_eq_true hdata.1
    have hall :
        trialDivisors.all (trialOK p) = true := by
      apply List.all_eq_true.mpr
      intro q hq
      unfold trialOK
      apply decide_eq_true
      by_cases hsq : p < q * q
      · exact Or.inl hsq
      · right
        intro hmod
        have hqsqrt : q ≤ p.sqrt :=
          Nat.le_sqrt.mpr (le_of_not_gt hsq)
        exact hdata.2 q
          (trialDivisors_ge q hq)
          hqsqrt
          (Nat.dvd_of_mod_eq_zero hmod)
    simp [primeCheck, h2, hall]

/-!
Fast modular exponentiation.
Fuel 15 suffices for the bounded exponents.
-/

private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
      if e = 0 then 1 % m
      else
        let r :=
          pm m fuel (b * b % m) (e / 2)
        if e % 2 = 0 then r
        else r * b % m

private theorem pm_lt
    (m fuel b e : ℕ)
    (hm : 0 < m) :
    pm m fuel b e < m := by
  induction fuel generalizing b e with
  | zero =>
      exact Nat.mod_lt _ hm
  | succ fuel ih =>
      rw [pm]
      split
      · exact Nat.mod_lt _ hm
      · split
        · exact ih _ _
        · exact Nat.mod_lt _ hm

private theorem pm_cast
    (m fuel b e : ℕ)
    (he : e < 2 ^ fuel) :
    (pm m fuel b e : ZMod m) =
      (b : ZMod m) ^ e := by
  induction fuel generalizing b e with
  | zero =>
      have he1 : e < 1 := by
        simpa using he
      have he0 : e = 0 := by omega
      subst e
      simp [pm, ZMod.natCast_mod]
  | succ fuel ih =>
      by_cases hz : e = 0
      · subst e
        simp [pm, ZMod.natCast_mod]
      · have hh : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at he
          omega
        rw [pm, if_neg hz]
        by_cases hpar : e % 2 = 0
        · rw [if_pos hpar]
          rw [ih (b * b % m) (e / 2) hh]
          rw [ZMod.natCast_mod, Nat.cast_mul,
            ← pow_two, ← pow_mul]
          have h : 2 * (e / 2) = e := by
            omega
          rw [h]
        · rw [if_neg hpar]
          rw [ZMod.natCast_mod, Nat.cast_mul]
          rw [ih (b * b % m) (e / 2) hh]
          rw [ZMod.natCast_mod, Nat.cast_mul,
            ← pow_two, ← pow_mul, ← pow_succ]
          have h : 2 * (e / 2) + 1 = e := by
            omega
          rw [h]

private theorem pm_one_iff
    (p b e : ℕ)
    (hp : 1 < p)
    (he : e < 32768) :
    (b : ZMod p) ^ e = 1 ↔
      pm p 15 b e = 1 := by
  have he' : e < 2 ^ (15 : ℕ) := by
    exact he
  rw [← pm_cast p 15 b e he']
  have hone :
      ((1 : ℕ) : ZMod p) = (1 : ZMod p) :=
    Nat.cast_one
  rw [← hone,
    ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (pm_lt p 15 b e (by omega)),
    Nat.mod_eq_of_lt hp]

/-!
Every divisor pair of a positive integer at most
27499 contains an element at most 166.
-/

private def expCheck
    (k p e : ℕ) : Bool :=
  if 0 < e ∧ e < p - 1 then
    decide (pm p 15 k e ≠ 1)
  else true

private def divCheck
    (k p d : ℕ) : Bool :=
  if (p - 1) % d = 0 then
    expCheck k p d &&
      expCheck k p ((p - 1) / d)
  else true

private def rootCheck (k p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ 27500) &&
    (decide (pm p 15 k (p - 1) = 1) &&
      (List.range 166).all
        (fun j => divCheck k p (j + 1)))

private theorem expCheck_sound
    (k p e : ℕ)
    (he0 : 0 < e)
    (helt : e < p - 1)
    (h : expCheck k p e = true) :
    pm p 15 k e ≠ 1 := by
  unfold expCheck at h
  rw [if_pos (And.intro he0 helt)] at h
  exact of_decide_eq_true h

/-!
A separate arithmetic lemma treats the complementary
divisor as an independent natural-number variable.

This avoids normalization of variable division by omega.
-/

private theorem complementary_divisor
    (t e q : ℕ)
    (ht : 0 < t)
    (hq : 2 ≤ q)
    (heq : e * q = t) :
    0 < e ∧ e < t := by
  have he0 : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro hz
    have ht0 : 0 = t := by
      simpa only [hz, zero_mul] using heq
    exact (Nat.ne_of_gt ht) ht0.symm
  have he2 : e < e * 2 := by
    rw [Nat.mul_two]
    exact Nat.lt_add_of_pos_right he0
  have hm : e * 2 ≤ e * q :=
    Nat.mul_le_mul_left e hq
  have hlt : e < e * q :=
    lt_of_lt_of_le he2 hm
  exact ⟨he0, heq ▸ hlt⟩

private theorem small_complementary_divisor
    (t e q : ℕ)
    (ht : t ≤ 27499)
    (heq : e * q = t)
    (hq : ¬ q ≤ 166) :
    e ≤ 166 := by
  by_contra! he
  have hebig : 167 ≤ e :=
    Nat.succ_le_of_lt he
  have hqbig : 167 ≤ q :=
    Nat.succ_le_of_lt (lt_of_not_ge hq)
  have hm : 167 * 167 ≤ e * q :=
    Nat.mul_le_mul hebig hqbig
  rw [heq] at hm
  omega

private theorem root_sound
    (k p : ℕ)
    (h : rootCheck k p = true) :
    IsPrimitiveRoot (k : ZMod p) (p - 1) := by
  unfold rootCheck at h
  obtain ⟨hb, hrest⟩ := band h
  obtain ⟨hpow, hall⟩ := band hrest
  have hdata : 1 < p ∧ p ≤ 27500 :=
    of_decide_eq_true hb
  obtain ⟨hp, hpbound⟩ := hdata
  have ht : 0 < p - 1 := by omega
  have htbound : p - 1 ≤ 27499 := by omega
  have hpowbound : p - 1 < 32768 :=
    lt_of_le_of_lt htbound (by decide)
  have hpow' :
      (k : ZMod p) ^ (p - 1) = 1 :=
    (pm_one_iff p k (p - 1) hp hpowbound).2
      (of_decide_eq_true hpow)
  have hcheck :
      ∀ d : ℕ, 1 ≤ d → d ≤ 166 →
        d ∣ p - 1 →
        expCheck k p d = true ∧
          expCheck k p ((p - 1) / d) = true := by
    intro d hd0 hdb hddvd
    have hm : d - 1 ∈ List.range 166 :=
      List.mem_range.mpr (by omega)
    have hh :=
      List.all_eq_true.mp hall (d - 1) hm
    have he : d - 1 + 1 = d := by omega
    change divCheck k p (d - 1 + 1) = true at hh
    rw [he] at hh
    unfold divCheck at hh
    rw [if_pos (Nat.mod_eq_zero_of_dvd hddvd)] at hh
    exact band hh
  apply IsPrimitiveRoot.iff_orderOf.mpr
  refine
    orderOf_eq_of_pow_and_pow_div_prime
      ht hpow' ?_
  intro q hq hqd
  let e := (p - 1) / q
  have heprod : e * q = p - 1 :=
    Nat.div_mul_cancel hqd
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨hepos, helt⟩ :=
    complementary_divisor
      (p - 1) e q ht hq2 heprod
  have heone : 1 ≤ e :=
    Nat.succ_le_of_lt hepos
  have hqone : 1 ≤ q :=
    le_trans (by decide : 1 ≤ 2) hq2
  have hedvd : e ∣ p - 1 :=
    ⟨q, heprod.symm⟩
  have hecheck : expCheck k p e = true := by
    by_cases hqsmall : q ≤ 166
    · exact
        (hcheck q hqone hqsmall hqd).2
    · have hesmall : e ≤ 166 :=
        small_complementary_divisor
          (p - 1) e q htbound heprod hqsmall
      exact
        (hcheck e heone hesmall hedvd).1
  have hn : pm p 15 k e ≠ 1 :=
    expCheck_sound k p e hepos helt hecheck
  have hebound : e < 32768 :=
    lt_trans helt hpowbound
  change (k : ZMod p) ^ e ≠ 1
  intro heq
  exact hn
    ((pm_one_iff p k e hp hebound).1 heq)

/-!
Prime enumeration boundaries.
Each block contains exactly 25 primes.
-/

private def boundaries : List ℕ :=
  [0, 98, 230, 380, 542, 692,
   864, 1040, 1224, 1428, 1584, 1778,
   1988, 2154, 2358, 2558, 2742, 2954,
   3182, 3372, 3572, 3770, 3990, 4202,
   4410, 4638, 4832, 5040, 5280, 5484,
   5694, 5882, 6134, 6338, 6572, 6794,
   6998, 7238, 7500, 7688, 7920, 8168,
   8388, 8630, 8832, 9050, 9284, 9480,
   9734, 9932, 10178, 10428, 10658, 10892,
   11150, 11394, 11658, 11898, 12110, 12348,
   12554, 12792, 13008, 13250, 13500, 13730,
   13968, 14252, 14520, 14738, 14948, 15200,
   15402, 15648, 15882, 16104, 16382, 16650,
   16904, 17138, 17390, 17610, 17892, 18120,
   18314, 18554, 18900, 19182, 19424, 19610,
   19892, 20118, 20358, 20628, 20898, 21140,
   21384, 21600, 21842, 22080, 22308, 22614,
   22818, 23060, 23322, 23600, 23828, 24050,
   24282, 24572, 24878, 25148, 25392, 25644,
   25914, 26162, 26400, 26684, 26892, 27128,
   27450]

private def boundary (b : ℕ) : ℕ :=
  boundaries.getD b 0

private def rootWords : List ℕ :=
  [
    0x825667, 0x14ca085, 0x11648b8,
    0xa0288, 0x4f03c0, 0x4b20b9,
    0xe8b2c0, 0x48c448, 0x6c0531,
    0x14c0648,
    0x11a5506, 0x1d61c16, 0x1319da7,
    0x1a0a4b, 0x1618b8c, 0x417525,
    0x18fb24a, 0x882525, 0xfc11ee,
    0x42141e,
    0x19da01a, 0xe40ac3, 0x1e50010,
    0x10bc186, 0xa88668, 0x4ca1c5,
    0x1024cb, 0x1472154, 0x11dc9a8,
    0x10a5922,
    0xb73454, 0x1040811, 0x456c08,
    0x1916883, 0xa80972, 0x6829a1,
    0x1c72084, 0x1860d40, 0x1e014f,
    0x4114c2,
    0x45001e, 0xf19108, 0x801002,
    0x8c0cb, 0xc40948, 0x4b4910,
    0x110f809, 0x403941, 0x4e0917,
    0xf44e68,
    0x1180ad2, 0x40a9a0, 0x1204496,
    0x11aec12, 0x70ab04, 0x2b231,
    0x64a903, 0x10582d, 0x13153e4,
    0x13d23c4,
    0x67d377, 0x128c84a, 0xf00abd,
    0xa8f439, 0x885b07, 0x4a448,
    0x1d64201, 0x37296, 0x20cb28,
    0x1e338a4,
    0x15c281, 0x71864a, 0xa36c6e,
    0x11c5360, 0xcd211b, 0x133a514,
    0xa41a8, 0x1c0c04d, 0x1e220e,
    0xab104c,
    0xcc04a8, 0x8efce6, 0x154900a,
    0xaa5008, 0x280380, 0x180f233,
    0x80a483, 0xf07b05, 0x18a4680,
    0x284730,
    0x344059, 0x7390da, 0xa3146,
    0x1228219, 0x122a960, 0xc0106d,
    0xe089a, 0x630e17, 0xa7e9a6,
    0x423681,
    0x10902e5, 0x420850, 0xc57249,
    0x99460, 0x678c96, 0x207914,
    0x4b4dc0, 0x1e01b12, 0x409e63,
    0x8a5260,
    0x4202a7, 0x14e01a4, 0x28404,
    0x1b10078, 0x421019, 0xfeb0dc,
    0x5f0808, 0xa252, 0x16e0a2,
    0x9c718b
  ]

private def good (i : ℕ) : Bool :=
  decide
    ((rootWords.getD ((i - 1) / 25) 0 /
      2 ^ ((i - 1) % 25)) % 2 = 1)

private def RootGood (i : ℕ) : Prop :=
  IsPrimitiveRoot
    (i : ZMod (Nat.nth Nat.Prime (i - 1)))
    (Nat.nth Nat.Prime (i - 1) - 1)

private def gate (i p : ℕ) : Bool :=
  if good i = true then rootCheck i p
  else true

private def walk :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | fuel + 1, x, c =>
      if primeCheck x = true then
        if gate (c + 1) x = true then
          walk fuel (x + 1) (c + 1)
        else none
      else walk fuel (x + 1) c

private theorem walk_sound
    (fuel x c r : ℕ)
    (hb : x + fuel ≤ 27500)
    (hc : Nat.count Nat.Prime x = c)
    (h : walk fuel x c = some r) :
    Nat.count Nat.Prime (x + fuel) = r ∧
      ∀ i : ℕ,
        c < i → i ≤ r →
          good i = true → RootGood i := by
  induction fuel generalizing x c r with
  | zero =>
      change some c = some r at h
      have he : c = r := Option.some.inj h
      subst r
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hc
      · intro i hi hir _
        omega
  | succ fuel ih =>
      have hx : x ≤ 27500 := by omega
      have hsum :
          x + (fuel + 1) = x + 1 + fuel := by
        omega
      by_cases hp : primeCheck x = true
      · have hp' : Nat.Prime x :=
          (primeCheck_iff x hx).1 hp
        rw [walk, if_pos hp] at h
        by_cases hg : gate (c + 1) x = true
        · rw [if_pos hg] at h
          have hc' :
              Nat.count Nat.Prime (x + 1) =
                c + 1 := by
            rw [Nat.count_succ, if_pos hp', hc]
          obtain ⟨hrank, hroots⟩ :=
            ih (x + 1) (c + 1) r
              (by omega) hc' h
          refine ⟨?_, ?_⟩
          · rw [hsum]
            exact hrank
          · intro i hci hir hgi
            by_cases he : i = c + 1
            · subst i
              have hroot :
                  rootCheck (c + 1) x = true := by
                simpa only [gate, if_pos hgi]
                  using hg
              have hnth :
                  Nat.nth Nat.Prime
                    (c + 1 - 1) = x := by
                have hidx : c + 1 - 1 = c := by
                  omega
                rw [hidx, ← hc]
                exact Nat.nth_count hp'
              unfold RootGood
              rw [hnth]
              exact root_sound (c + 1) x hroot
            · exact hroots i (by omega) hir hgi
        · rw [if_neg hg] at h
          cases h
      · have hnp : ¬ Nat.Prime x := by
          intro hp'
          exact hp
            ((primeCheck_iff x hx).2 hp')
        rw [walk, if_neg hp] at h
        have hc' :
            Nat.count Nat.Prime (x + 1) = c := by
          rw [Nat.count_succ, if_neg hnp,
            hc, Nat.add_zero]
        obtain ⟨hrank, hroots⟩ :=
          ih (x + 1) c r
            (by omega) hc' h
        refine ⟨?_, hroots⟩
        rw [hsum]
        exact hrank

private def blockCheck (b : ℕ) : Bool :=
  decide
    (boundary b ≤ boundary (b + 1) ∧
      boundary (b + 1) ≤ 27500) &&
    decide
      (walk
        (boundary (b + 1) - boundary b)
        (boundary b)
        (25 * b) =
        some (25 * (b + 1)))

private theorem block_data
    (b : ℕ)
    (h : blockCheck b = true) :
    boundary b ≤ boundary (b + 1) ∧
      boundary (b + 1) ≤ 27500 ∧
      walk
        (boundary (b + 1) - boundary b)
        (boundary b)
        (25 * b) =
        some (25 * (b + 1)) := by
  unfold blockCheck at h
  obtain ⟨hb, hw⟩ := band h
  have hbounds :
      boundary b ≤ boundary (b + 1) ∧
        boundary (b + 1) ≤ 27500 :=
    of_decide_eq_true hb
  exact
    ⟨hbounds.1, hbounds.2,
      of_decide_eq_true hw⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksA
    (b : ℕ) (hb : b < 20) :
    blockCheck b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksB
    (b : ℕ)
    (hl : 20 ≤ b) (hb : b < 40) :
    blockCheck b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksC
    (b : ℕ)
    (hl : 40 ≤ b) (hb : b < 60) :
    blockCheck b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksD
    (b : ℕ)
    (hl : 60 ≤ b) (hb : b < 80) :
    blockCheck b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksE
    (b : ℕ)
    (hl : 80 ≤ b) (hb : b < 100) :
    blockCheck b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem blocksF
    (b : ℕ)
    (hl : 100 ≤ b) (hb : b < 120) :
    blockCheck b = true := by
  interval_cases b <;> decide

private theorem blocks_ok
    (b : ℕ)
    (hb : b < 120) :
    blockCheck b = true := by
  by_cases hA : b < 20
  · exact blocksA b hA
  · by_cases hB : b < 40
    · exact blocksB b (by omega) hB
    · by_cases hC : b < 60
      · exact blocksC b (by omega) hC
      · by_cases hD : b < 80
        · exact blocksD b (by omega) hD
        · by_cases hE : b < 100
          · exact blocksE b (by omega) hE
          · exact blocksF b (by omega) hb

private theorem boundary_count
    (b : ℕ)
    (hb : b ≤ 120) :
    Nat.count Nat.Prime (boundary b) = 25 * b := by
  induction b with
  | zero =>
      have hz : boundary 0 = 0 := by rfl
      rw [hz, Nat.count_zero, Nat.mul_zero]
  | succ b ih =>
      have hsmall : b < 120 := by omega
      obtain ⟨hlo, hhi, hw⟩ :=
        block_data b (blocks_ok b hsmall)
      have he :
          boundary b +
            (boundary (b + 1) - boundary b) =
            boundary (b + 1) := by
        omega
      have hbound :
          boundary b +
            (boundary (b + 1) - boundary b)
              ≤ 27500 := by
        omega
      have hrank := ih (by omega)
      have hs :=
        walk_sound
          (boundary (b + 1) - boundary b)
          (boundary b)
          (25 * b)
          (25 * (b + 1))
          hbound hrank hw
      simpa only [he] using hs.1

private theorem good_sound
    (i : ℕ)
    (hi : 0 < i)
    (hu : i ≤ 3000)
    (hg : good i = true) :
    RootGood i := by
  let b := (i - 1) / 25
  have hb : b < 120 := by
    dsimp [b]
    omega
  have hlow : 25 * b < i := by
    dsimp [b]
    omega
  have hupp : i ≤ 25 * (b + 1) := by
    dsimp [b]
    omega
  obtain ⟨hlo, hhi, hw⟩ :=
    block_data b (blocks_ok b hb)
  have he :
      boundary b +
        (boundary (b + 1) - boundary b) =
        boundary (b + 1) := by
    omega
  have hbound :
      boundary b +
        (boundary (b + 1) - boundary b)
          ≤ 27500 := by
    omega
  have hrank :=
    boundary_count b (by omega)
  have hs :=
    walk_sound
      (boundary (b + 1) - boundary b)
      (boundary b)
      (25 * b)
      (25 * (b + 1))
      hbound hrank hw
  exact hs.2 i hlow hupp hg

/-!
Additive covering certificate.
-/

private def pairCheck
    (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ n - k) &&
    (good k && good (n - k))

private def cover (n : ℕ) : Bool :=
  if 1 < n ∧ n ≤ 3000 then
    (List.range 51).any (pairCheck n)
  else true

private def coverBlock (b : ℕ) : Bool :=
  (List.range 25).all
    (fun j => cover (25 * b + j))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem coverA
    (b : ℕ) (hb : b < 30) :
    coverBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem coverB
    (b : ℕ)
    (hl : 30 ≤ b) (hb : b < 60) :
    coverBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem coverC
    (b : ℕ)
    (hl : 60 ≤ b) (hb : b < 90) :
    coverBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem coverD
    (b : ℕ)
    (hl : 90 ≤ b) (hb : b ≤ 120) :
    coverBlock b = true := by
  interval_cases b <;> decide

private theorem coverBlocks_ok
    (b : ℕ)
    (hb : b ≤ 120) :
    coverBlock b = true := by
  by_cases hA : b < 30
  · exact coverA b hA
  · by_cases hB : b < 60
    · exact coverB b (by omega) hB
    · by_cases hC : b < 90
      · exact coverC b (by omega) hC
      · exact coverD b (by omega) hb

private theorem finite_pair
    (n : ℕ)
    (hn : 1 < n)
    (hu : n ≤ 3000) :
    ∃ k : ℕ,
      0 < k ∧ k ≤ n - k ∧
        RootGood k ∧ RootGood (n - k) := by
  have hb : n / 25 ≤ 120 := by omega
  have h := coverBlocks_ok (n / 25) hb
  unfold coverBlock at h
  have hm : n % 25 ∈ List.range 25 :=
    List.mem_range.mpr (by omega)
  have hh :=
    List.all_eq_true.mp h (n % 25) hm
  have he :
      25 * (n / 25) + n % 25 = n := by
    omega
  change cover
    (25 * (n / 25) + n % 25) = true at hh
  rw [he] at hh
  unfold cover at hh
  rw [if_pos (And.intro hn hu)] at hh
  obtain ⟨k, _, hk⟩ :=
    List.any_eq_true.mp hh
  unfold pairCheck at hk
  obtain ⟨hineq, hbits⟩ := band hk
  obtain ⟨hkbit, hmbit⟩ := band hbits
  have hd : 0 < k ∧ k ≤ n - k :=
    of_decide_eq_true hineq
  refine ⟨k, hd.1, hd.2, ?_, ?_⟩
  · exact good_sound k hd.1
      (by omega) hkbit
  · exact good_sound (n - k)
      (by omega) (by omega) hmbit

/-!
The target counts a finite set of ordered pairs.

The finiteness and nonemptiness arguments are kept
separate from the numerical certificates.
-/

private theorem ncard_pair_pos
    (n : ℕ)
    (s : Set (ℕ × ℕ))
    (hb : ∀ j ∈ s, j.1 ≤ n ∧ j.2 ≤ n)
    (hne : s.Nonempty) :
    0 < s.ncard := by
  classical
  have hf : s.Finite := by
    refine
      (Finset.finite_toSet
        ((Finset.range (n + 1)).product
          (Finset.range (n + 1)))).subset ?_
    intro j hj
    obtain ⟨h1, h2⟩ := hb j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
  exact (Set.ncard_pos hf).mpr hne

private theorem representation_bounds
    (n k m : ℕ)
    (h : OMA.S_oeis_a242748.P n k m) :
    k ≤ n ∧ m ≤ n := by
  unfold OMA.S_oeis_a242748.P at h
  constructor <;> omega

set_option maxHeartbeats 2000000 in
private theorem representation_of_roots
    (n k m : ℕ)
    (hk : 0 < k)
    (hkm : k ≤ m)
    (hsum : k + m = n)
    (hkr : RootGood k)
    (hmr : RootGood m) :
    OMA.S_oeis_a242748.P n k m := by
  have hm : 0 < m := by omega
  have hkn : k < n := by omega
  have hmn : m < n := by omega
  change
    IsPrimitiveRoot
      (k : ZMod (Nat.nth Nat.Prime (k - 1)))
      (Nat.nth Nat.Prime (k - 1) - 1) at hkr
  change
    IsPrimitiveRoot
      (m : ZMod (Nat.nth Nat.Prime (m - 1)))
      (Nat.nth Nat.Prime (m - 1) - 1) at hmr
  have hkorder := hkr.eq_orderOf
  have hmorder := hmr.eq_orderOf
  have hkpow := hkr.pow_eq_one
  have hmpow := hmr.pow_eq_one
  have hkprime :
      Nat.Prime (Nat.nth Nat.Prime (k - 1)) :=
    Nat.prime_nth_prime (k - 1)
  have hmprime :
      Nat.Prime (Nat.nth Nat.Prime (m - 1)) :=
    Nat.prime_nth_prime (m - 1)
  classical
  unfold OMA.S_oeis_a242748.P
  repeat' apply And.intro
  all_goals
    first
    | assumption
    | exact hkorder.symm
    | exact hmorder.symm
    | exact hkr
    | exact hmr
    | exact hkr.dvd_of_pow_eq_one
    | exact hmr.dvd_of_pow_eq_one
    | omega
    | simpa only [Nat.pred_eq_sub_one] using hkr
    | simpa only [Nat.pred_eq_sub_one] using hmr
    | simpa only [Nat.pred_eq_sub_one] using hkorder
    | simpa only [Nat.pred_eq_sub_one] using hmorder
    | simpa only [Nat.pred_eq_sub_one] using hkorder.symm
    | simpa only [Nat.pred_eq_sub_one] using hmorder.symm
    | exact?

end A242748Finite

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_oeis_a242748_R1.H1 := by
  intro n hn hu
  obtain ⟨k, hk, hkm, hkr, hmr⟩ :=
    A242748Finite.finite_pair n hn hu
  have hsum : k + (n - k) = n := by omega
  classical
  unfold OMA.S_oeis_a242748.a
  apply A242748Finite.ncard_pair_pos n
  · intro j hj
    change
      OMA.S_oeis_a242748.P n j.1 j.2 at hj
    exact A242748Finite.representation_bounds
      n j.1 j.2 hj
  · refine ⟨(k, n - k), ?_⟩
    change OMA.S_oeis_a242748.P n k (n - k)
    exact A242748Finite.representation_of_roots
      n k (n - k) hk hkm hsum hkr hmr
