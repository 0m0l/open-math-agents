import OMAReductions.R_oeis_a033932_R1
import Mathlib

-- Reduction oeis-a033932.R1.H2.R1 of step oeis-a033932.R1.H2
-- Credit: @connoranderson
--
-- Two quantitative sieve estimates. For the tail we obtain, conditionally,
-- more than pi(L)/(4n) primes in (n!, n!+L], L = (n+1)^2 - 1.
-- Small indices are settled by independent BLS and elliptic curve witnesses.
-- The verifier is adapted from @tprice-engineering (PR #133432).
-- PARI 2.19.1 supplied candidate points. Each is checked by the kernel.

namespace OMA.R_oeis_a033932_R1_H2_R1

open Finset OMA.S_oeis_a033932

/-- Enough shifts have no prime divisor through the sieve cutoff. -/
def H1 : Prop := ∀ n : ℕ, 120 < n →
  let N := n.factorial
  let L := (n+1)^2 - 1
  let K := max L (99 * N.sqrt / 100)
  Nat.primeCounting L < 2*n*((Icc 1 L).filter fun r => K < (N+r).minFac).card

/-- Count prime divisors in the last band by the jump of the integer quotient.
There is no restriction on the cofactor in this estimate. -/
def H2 : Prop := ∀ n : ℕ, 120 < n →
  let N := n.factorial
  let L := (n+1)^2 - 1
  let K := max L (99 * N.sqrt / 100)
  4*n*((Ioc K (N+L).sqrt).filter
    fun p => p.Prime ∧ N / p < (N+L) / p).card ≤ Nat.primeCounting L

/-- Two distinct positive shifts within a window of width L cannot both
be divisible by the same number larger than L. -/
theorem shift_unique {N L r s p : ℕ} (hr : r ≤ L) (hs : s ≤ L) (hp : L < p)
    (hpr : p ∣ N + r) (hps : p ∣ N + s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · have := Nat.le_of_dvd (show 0 < N + s - (N + r) by omega) (Nat.dvd_sub hps hpr)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < N + r - (N + s) by omega) (Nat.dvd_sub hpr hps)
    omega

/-- For any short interval, the number of surviving composite shifts is
at most the number of primes in the remaining factor range that have
a multiple in the interval. No primality predicate on the shift is needed
on the right. -/
theorem rough_composites (N L K : ℕ) (hN : 0 < N) (hL : L ≤ K) :
    (((Icc 1 L).filter fun r => K < (N+r).minFac).filter
      fun r => ¬ (N+r).Prime).card ≤
    ((Ioc K (N+L).sqrt).filter fun p => p.Prime ∧ N / p < (N+L) / p).card := by
  apply card_le_card_of_injOn (fun r => (N+r).minFac)
  · intro r hr
    obtain ⟨hr, hcomp⟩ := mem_filter.mp hr
    obtain ⟨hr, hK⟩ := mem_filter.mp hr
    obtain ⟨hr1, hrL⟩ := mem_Icc.mp hr
    have hp := Nat.minFac_prime (show N+r ≠ 1 by omega)
    have hd := Nat.minFac_dvd (N+r)
    have hs := Nat.minFac_sq_le_self (show 0 < N+r by omega) hcomp
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hK, Nat.le_sqrt'.mpr (hs.trans (Nat.add_le_add_left hrL _))⟩, hp, ?_⟩
    have hlow : N / (N+r).minFac < (N+r) / (N+r).minFac := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.div_mul_cancel hd]
      omega
    exact hlow.trans_le (Nat.div_le_div_right (Nat.add_le_add_left hrL _))
  · intro r hr s hs he
    change (N+r).minFac = (N+s).minFac at he
    obtain ⟨hr, hK⟩ := mem_filter.mp (mem_filter.mp hr).1
    have hsr := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).1).1).2
    exact shift_unique (mem_Icc.mp hr).2 hsr (lt_of_le_of_lt hL hK) (Nat.minFac_dvd _)
      (he.symm ▸ Nat.minFac_dvd (N+s) : (N+r).minFac ∣ N+s)

/-- A quantitative surplus gives a lower bound on the actual prime count. -/
theorem window_lower_bound (N L K n : ℕ) (hN : 0 < N) (hL : L ≤ K)
    (h₁ : Nat.primeCounting L <
      2*n*((Icc 1 L).filter fun r => K < (N+r).minFac).card)
    (h₂ : 4*n*((Ioc K (N+L).sqrt).filter
      fun p => p.Prime ∧ N / p < (N+L) / p).card ≤ Nat.primeCounting L) :
    Nat.primeCounting L < 4*n*((Icc 1 L).filter fun r => (N+r).Prime).card := by
  let S := (Icc 1 L).filter fun r => K < (N+r).minFac
  have hs : (S.filter fun r => (N+r).Prime).card ≤
      ((Icc 1 L).filter fun r => (N+r).Prime).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hr := rough_composites N L K hN hL
  have he := card_filter_add_card_filter_not (s := S) (fun r => (N+r).Prime)
  change (S.filter fun r => ¬ (N+r).Prime).card ≤ _ at hr
  change Nat.primeCounting L < 2*n*S.card at h₁
  have hb := Nat.mul_le_mul_left (4*n) (Nat.add_le_add hs hr)
  rw [he, Nat.mul_add] at hb
  linarith

theorem below_of_shift {n r : ℕ} (hr : 1 ≤ r) (hs : r < (n+1)^2)
    (hp : (n.factorial+r).Prime) : a n < (n+1)^2 :=
  lt_of_le_of_lt (Nat.sInf_le (s := {m : ℕ | 1 ≤ m ∧ (n.factorial+m).Prime})
    (show r ∈ {m : ℕ | 1 ≤ m ∧ (n.factorial+m).Prime} from ⟨hr,hp⟩)) hs

/-! Checked prime witnesses after factorials. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/294197a77e1bd430e6339830195952a35973009b/reductions/oeis-a033919.R1.H1.R1.lean
-- The BLS and projective curve verifiers are reused from @tprice-engineering, PR #133432.
namespace FactorialIntervals
/-! ## Primality certificates for the larger witnesses -/

/- The certificate base has multiplicative order divisible by `f` modulo each prime divisor. -/
private theorem factor_dvd_prime_sub_one {n f a : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (ha : a ^ (n - 1) ≡ 1 [MOD n])
    (hcheck : ∀ q : ℕ, q.Prime → q ∣ f → (a ^ ((n - 1) / q) % n - 1).Coprime n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ^ (n - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.of_dvd hpn)
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha'
  have hcoprime : f.Coprime s := by
    by_contra hnot
    obtain ⟨q, hq, hqf, t, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hd : d ∣ (n - 1) / q := by
      refine ⟨t, ?_⟩
      rw [hs, show d * (q * t) = (d * t) * q by ac_rfl, Nat.mul_div_cancel _ hq.pos]
    have he : (a : ZMod p) ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hmod : a ^ ((n - 1) / q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    let r := a ^ ((n - 1) / q) % n
    have hrmod : r ≡ 1 [MOD p] := ((Nat.mod_modEq _ _).of_dvd hpn).trans hmod
    have hr : 1 ≤ r := by
      by_contra! h
      have hrzero : r = 0 := by omega
      simp [Nat.ModEq, hrzero, Nat.mod_eq_of_lt hp.one_lt] at hrmod
    have hdr : p ∣ r - 1 := (Nat.modEq_iff_dvd' hr).mp hrmod.symm
    have hg := Nat.dvd_gcd hdr hpn
    rw [(hcheck q hq hqf).gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hfd : f ∣ d := hcoprime.dvd_of_dvd_mul_right (hs ▸ hf)
  have hanz : (a : ZMod p) ≠ 0 := by
    intro haz
    rw [haz, zero_pow (by omega : n - 1 ≠ 0)] at ha'
    exact zero_ne_one ha'
  exact hfd.trans (ZMod.orderOf_dvd_card_sub_one hanz)

/- With `n < f^3`, a composite `n` has exactly two prime factors `fa+1` and `fb+1`,
   counted with multiplicity. The certificate rules out the resulting quadratic. -/
private theorem prime_of_factor_bound {n f : ℕ} (hn : 2 ≤ n) (hfpos : 0 < f)
    (hsize : n < f ^ 3) (hfactor : ∀ p : ℕ, p.Prime → p ∣ n → f ∣ p - 1)
    (hdisc : let r := (n - 1) / f
      let d := (r % f) ^ 2 - 4 * (r / f)
      r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) : n.Prime := by
  have lower {m : ℕ} (hm : 2 ≤ m) (hmn : m ∣ n) : f + 1 ≤ m := by
    have hpm : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpf := hfactor _ hpm ((Nat.minFac_dvd m).trans hmn)
    have hfl := Nat.le_of_dvd (by have := hpm.two_le; omega : 0 < m.minFac - 1) hpf
    exact (by omega : f + 1 ≤ m.minFac).trans (Nat.minFac_le (by omega))
  have split {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
      ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ m = p * q := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q, he⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, q, hp, ?_, he⟩
    by_contra! hq
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at he
      omega
    · rw [mul_one] at he
      exact hnp (he ▸ hp)
  by_contra hnprime
  obtain ⟨p, q, hp, hq, hnpq⟩ := split hn hnprime
  have hpn : p ∣ n := ⟨q, hnpq⟩
  have hqn : q ∣ n := ⟨p, hnpq.trans (Nat.mul_comm p q)⟩
  have hqprime : q.Prime := by
    by_contra hqnot
    obtain ⟨u, v, hu, hv, hquv⟩ := split hq hqnot
    have hun : u ∣ n := (show u ∣ q from ⟨v, hquv⟩).trans hqn
    have hvn : v ∣ n := (show v ∣ q from ⟨u, hquv.trans (Nat.mul_comm u v)⟩).trans hqn
    have hprod := Nat.mul_le_mul (lower hp.two_le hpn)
      (Nat.mul_le_mul (lower hu.two_le hun) (lower hv hvn))
    rw [← hquv, ← hnpq] at hprod
    have hpow : f ^ 3 ≤ (f + 1) * ((f + 1) * (f + 1)) := by
      have hle : f ≤ f + 1 := Nat.le_succ f
      simpa only [pow_succ', pow_zero, mul_one] using Nat.mul_le_mul hle (Nat.mul_le_mul hle hle)
    exact (not_le_of_gt hsize) (hpow.trans hprod)
  obtain ⟨a, ha⟩ := hfactor p hp hpn
  obtain ⟨b, hb⟩ := hfactor q hqprime hqn
  have hpa : p = f * a + 1 := by have := hp.two_le; omega
  have hqb : q = f * b + 1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at hpa
    exact hp.ne_one hpa
  have hbpos : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0] at hqb
    exact hqprime.ne_one hqb
  have hnform : n = f * ((a + b) + f * (a * b)) + 1 := by
    rw [hnpq, hpa, hqb]
    ring
  have hsum : a + b < f := by
    by_contra! hsum
    have hab : a + b ≤ a * b + 1 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      nlinarith [Nat.zero_le (a' * b')]
    have h1 := Nat.mul_le_mul_left f (hsum.trans hab)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : f * f ≤ (a + b) + f * (a * b) := by omega
    have h3 := Nat.mul_le_mul_left f h2
    have h4 : f ^ 3 ≤ f * ((a + b) + f * (a * b)) := by
      simpa only [pow_succ', pow_zero, mul_one] using h3
    omega
  have hr : (n - 1) / f = (a + b) + f * (a * b) := by
    rw [show n - 1 = f * ((a + b) + f * (a * b)) by omega, Nat.mul_div_cancel_left _ hfpos]
  have hrem : ((n - 1) / f) % f = a + b := by
    simp only [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
  have hquo : ((n - 1) / f) / f = a * b := by
    rw [hr, Nat.add_mul_div_left _ _ hfpos, Nat.div_eq_of_lt hsum, zero_add]
  have hsquare : (a + b) ^ 2 = 4 * (a * b) + (max a b - min a b) ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      nlinarith [Nat.sub_add_cancel h]
    · rw [max_eq_left h, min_eq_right h]
      nlinarith [Nat.sub_add_cancel h]
  dsimp only at hdisc
  rw [hrem, hquo] at hdisc
  rcases hdisc with hzero | hnegative | hnot_square
  · exact (Nat.mul_pos hapos hbpos).ne' hzero
  · omega
  · rw [hsquare, Nat.add_sub_cancel_left, Nat.sqrt_eq'] at hnot_square
    exact hnot_square rfl

/- The structurally recursive modular powering strategy is also used in `proofs/oeis-a380475.lean`. -/
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

private theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powModAux fuel a n e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powModAux]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powModAux, if_neg hz, ih _ hhalf]
    have hsq : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hparity
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powMod (a n e : ℕ) : ℕ := powModAux 512 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 512) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 512 e he

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qe => qe.1 ^ qe.2).prod

private def PrimeFactors (factors : List (ℕ × ℕ)) : Prop :=
  ∀ qe ∈ factors, (qe : ℕ × ℕ).1.Prime

private theorem noFactors : PrimeFactors [] := by simp [PrimeFactors]

private theorem factor (e : ℕ) {q : ℕ} {fs : List (ℕ × ℕ)}
    (hq : q.Prime) (hf : PrimeFactors fs) : PrimeFactors ((q, e) :: fs) := by
  intro qe hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hq
  · exact hf _ hm

private theorem factor_mem_of_prime_dvd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hfs : PrimeFactors fs) (hd : q ∣ factorProduct fs) : ∃ qe ∈ fs, (qe : ℕ × ℕ).1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons qe fs ih =>
    change q ∣ qe.1 ^ qe.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hd' := hq.dvd_of_dvd_pow hd
      have heq := (Nat.dvd_prime (hfs qe (List.mem_cons_self ..))).mp hd'
      exact ⟨qe, List.mem_cons_self .., (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨qe', hm, heq⟩ := ih (fun qe' h => hfs qe' (List.mem_cons_of_mem _ h)) hd
      exact ⟨qe', List.mem_cons_of_mem _ hm, heq⟩

private def checkCertificate (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let f := factorProduct fs
  let r := (n - 1) / f
  let d := (r % f) ^ 2 - 4 * (r / f)
  decide (2 ≤ n ∧ n < 2 ^ 512 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 512 := (Nat.sub_le n 1).trans_lt hbound
  apply prime_of_factor_bound hn hfpos hs _ hd
  intro p hp hpn
  refine factor_dvd_prime_sub_one (a := a) hn (Nat.dvd_of_mod_eq_zero hfd) ?_ ?_ hp hpn
  · rw [powMod_eq _ _ _ he] at ha
    exact ha.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
  · intro q hq hqf
    obtain ⟨qe, hm, heq⟩ := factor_mem_of_prime_dvd hq hfactors hqf
    have hquotient := (Nat.div_le_self (n - 1) qe.1).trans_lt he
    have hc := hcoprime qe hm
    rw [powMod_eq _ _ _ hquotient, heq] at hc
    exact hc

/-! ## Elliptic-curve certificates for the remaining candidates -/

namespace EllipticCertificate

open WeierstrassCurve.Affine

private def shortCurve {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, a, b⟩

private structure Coords (R : Type*) where
  x : R
  y : R
  z : R

private abbrev RawPoint (R : Type*) := Option (Coords R)

private def xDiff {R : Type*} [CommRing R] (L M : Coords R) : R := L.x * M.z - M.x * L.z
private def yDiff {R : Type*} [CommRing R] (L M : Coords R) : R := L.y * M.z - M.y * L.z
private def ySum {R : Type*} [CommRing R] (L M : Coords R) : R := L.y * M.z + M.y * L.z

/- Homogeneous coordinates for the result of an addition with slope `u / d`.
   They use the same denominator for both affine coordinates. -/
private def finishAdd {R : Type*} [CommRing R] (L M : Coords R) (u d : R) : Coords R :=
  let square := d * d
  let z := L.z * M.z
  let v := u * u * z - square * (L.x * M.z + M.x * L.z)
  ⟨d * v, u * (L.x * square * M.z - v) - L.y * d * square * M.z, d * square * z⟩

/- The second output records the factors that must remain nonzero after reduction
   to each prime divisor. This lets the entire scalar multiplication run without inverses. -/
private def projectiveAdd {R : Type*} [CommRing R] [DecidableEq R] (a : R) :
    RawPoint R → RawPoint R → RawPoint R × R
  | none, M => (M, 1)
  | L, none => (L, 1)
  | some L, some M =>
    let dx := xDiff L M
    if dx = 0 then
      let sy := ySum L M
      if sy = 0 then (none, 1)
      else
        let u := 3 * L.x ^ 2 + a * L.z ^ 2
        let d := 2 * L.y * L.z
        (some (finishAdd L M u d), d * sy)
    else
      (some (finishAdd L M (yDiff L M) dx), dx)

private def Represents {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    (W : WeierstrassCurve.Affine F) : RawPoint R → W.Point → Prop
  | none, .zero => True
  | some T, .some x y _ => f T.z ≠ 0 ∧ f T.x / f T.z = x ∧ f T.y / f T.z = y
  | _, _ => False

private theorem finishAdd_sound {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (f : R →+* F) {a b : F} {L M : Coords R} {u d : R}
    {x₁ x₂ y₁ y₂ : F} {h₁ : (shortCurve a b).Nonsingular x₁ y₁}
    {h₂ : (shortCurve a b).Nonsingular x₂ y₂}
    (hz₁ : f L.z ≠ 0) (hz₂ : f M.z ≠ 0) (hd : f d ≠ 0)
    (hx₁ : f L.x = x₁ * f L.z) (hy₁ : f L.y = y₁ * f L.z)
    (hx₂ : f M.x = x₂ * f M.z)
    (hnot : ¬ (x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂))
    (hslope : (shortCurve a b).slope x₁ x₂ y₁ y₂ = f u / f d) :
    Represents f (shortCurve a b) (some (finishAdd L M u d))
      (Point.some _ _ h₁ + Point.some _ _ h₂) := by
  rw [Point.add_some hnot]
  simp only [Represents, finishAdd, map_mul, map_sub, map_add, addX, addY, negAddY, negY]
  rw [hslope]
  simp only [shortCurve, zero_mul, add_zero, sub_zero]
  refine ⟨mul_ne_zero (mul_ne_zero hd (mul_ne_zero hd hd)) (mul_ne_zero hz₁ hz₂), ?_, ?_⟩
  · rw [hx₁, hx₂]
    field_simp
    ring
  · rw [hx₁, hx₂, hy₁]
    field_simp
    ring

private theorem projectiveAdd_sound {R F : Type*} [CommRing R] [DecidableEq R]
    [Field F] [DecidableEq F] (f : R →+* F) {a : R} {b : F}
    {L M : RawPoint R} {P Q : (shortCurve (f a) b).Point}
    (hP : Represents f (shortCurve (f a) b) L P)
    (hQ : Represents f (shortCurve (f a) b) M Q)
    (hnz : f (projectiveAdd a L M).2 ≠ 0) :
    Represents f (shortCurve (f a) b) (projectiveAdd a L M).1 (P + Q) := by
  cases L with
  | none =>
    cases P with
    | zero => simpa only [projectiveAdd, ← Point.zero_def, zero_add] using hQ
    | some x y h => exact False.elim hP
  | some L =>
    cases M with
    | none =>
      cases Q with
      | zero => simpa only [projectiveAdd, ← Point.zero_def, add_zero] using hP
      | some x y h => exact False.elim hQ
    | some M =>
      cases P with
      | zero => exact False.elim hP
      | some x₁ y₁ hp =>
        cases Q with
        | zero => exact False.elim hQ
        | some x₂ y₂ hq =>
          obtain ⟨hz₁, hx₁, hy₁⟩ := hP
          obtain ⟨hz₂, hx₂, hy₂⟩ := hQ
          replace hx₁ := (div_eq_iff hz₁).mp hx₁
          replace hx₂ := (div_eq_iff hz₂).mp hx₂
          replace hy₁ := (div_eq_iff hz₁).mp hy₁
          replace hy₂ := (div_eq_iff hz₂).mp hy₂
          have hz := mul_ne_zero hz₁ hz₂
          have hdx : f (xDiff L M) = (x₁ - x₂) * (f L.z * f M.z) := by
            simp only [xDiff, map_sub, map_mul, hx₁, hx₂]
            ring
          have hdy : f (yDiff L M) = (y₁ - y₂) * (f L.z * f M.z) := by
            simp only [yDiff, map_sub, map_mul, hy₁, hy₂]
            ring
          have hsy : f (ySum L M) = (y₁ + y₂) * (f L.z * f M.z) := by
            simp only [ySum, map_add, map_mul, hy₁, hy₂]
            ring
          by_cases hd : xDiff L M = 0
          · have hx : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp <| by
                rw [← hdx, hd, map_zero]).resolve_right hz
            by_cases hs : ySum L M = 0
            · have hy : y₁ = -y₂ := eq_neg_of_add_eq_zero_left <| (mul_eq_zero.mp <| by
                  rw [← hsy, hs, map_zero]).resolve_right hz
              rw [Point.add_of_Y_eq hx (by simpa [shortCurve, negY] using hy)]
              simp [projectiveAdd, hd, hs, Represents, Point.zero_def]
            · have hdsy : f ((2 * L.y * L.z) * ySum L M) ≠ 0 := by
                simpa only [projectiveAdd, if_pos hd, if_neg hs] using hnz
              rw [map_mul] at hdsy
              obtain ⟨hden, hsum⟩ := mul_ne_zero_iff.mp hdsy
              have hy : y₁ + y₂ ≠ 0 := by
                intro he
                exact hsum (by simp [hsy, he])
              have hy' : y₁ ≠ (shortCurve (f a) b).negY x₂ y₂ := by
                simp only [shortCurve, negY, zero_mul, sub_zero]
                exact fun he => hy (by rw [he, neg_add_cancel])
              simp only [projectiveAdd, if_pos hd, if_neg hs]
              apply finishAdd_sound f hz₁ hz₂ hden hx₁ hy₁ hx₂ (fun he => hy' he.2)
              rw [slope_of_Y_ne hx hy']
              simp only [shortCurve, negY, zero_mul, mul_zero, add_zero, sub_zero, map_add,
                map_mul, map_ofNat, map_pow, hx₁, hy₁]
              have htop : 3 * (x₁ * f L.z) ^ 2 + f a * f L.z ^ 2 =
                  (3 * x₁ ^ 2 + f a) * f L.z ^ 2 := by ring
              have hbot : 2 * (y₁ * f L.z) * f L.z = (y₁ - -y₁) * f L.z ^ 2 := by ring
              rw [htop, hbot, mul_div_mul_right _ _ (pow_ne_zero _ hz₁)]
          · simp only [projectiveAdd, if_neg hd] at hnz ⊢
            have hx : x₁ ≠ x₂ := by
              intro he
              exact hnz (by simp [hdx, he])
            apply finishAdd_sound f hz₁ hz₂ hnz hx₁ hy₁ hx₂ (fun he => hx he.1)
            rw [slope_of_X_ne hx, hdx, hdy, mul_div_mul_right _ _ hz]

private def projectiveMul {R : Type*} [CommRing R] [DecidableEq R]
    (a : R) (P : RawPoint R) : ℕ → ℕ → RawPoint R × R
  | 0, _ => (none, 1)
  | fuel + 1, k =>
    if k = 0 then (none, 1) else
      let half := projectiveMul a P fuel (k / 2)
      let double := projectiveAdd a half.1 half.1
      if k % 2 = 0 then (double.1, half.2 * double.2)
      else
        let triple := projectiveAdd a double.1 P
        (triple.1, half.2 * double.2 * triple.2)

private theorem projectiveMul_sound {R F : Type*} [CommRing R] [DecidableEq R]
    [Field F] [DecidableEq F] (f : R →+* F) {a : R} {b : F}
    {L : RawPoint R} {P : (shortCurve (f a) b).Point}
    (hP : Represents f (shortCurve (f a) b) L P) : ∀ fuel k,
    k < 2 ^ fuel → f (projectiveMul a L fuel k).2 ≠ 0 →
    Represents f (shortCurve (f a) b) (projectiveMul a L fuel k).1 (k • P) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk _
    have h : k = 0 := by simpa using hk
    simp [h, projectiveMul, Point.zero_def, Represents]
  | succ fuel ih =>
    intro k hk hnz
    by_cases hzero : k = 0
    · simp [hzero, projectiveMul, Point.zero_def, Represents]
    have hb : k / 2 < 2 ^ fuel := by
      rw [pow_succ'] at hk
      omega
    let M := projectiveMul a L fuel (k / 2)
    let D := projectiveAdd a M.1 M.1
    let S := projectiveAdd a D.1 L
    by_cases heven : k % 2 = 0
    · have hDs : f (M.2 * D.2) ≠ 0 := by simpa only [projectiveMul, if_neg hzero, if_pos heven] using hnz
      rw [map_mul, mul_ne_zero_iff] at hDs
      have hM := ih (k / 2) hb hDs.1
      have hD := projectiveAdd_sound f hM hM hDs.2
      have he : k = k / 2 + k / 2 := by omega
      simpa only [projectiveMul, if_neg hzero, if_pos heven, ← add_nsmul, ← he, M, D] using hD
    · have hSs : f (M.2 * D.2 * S.2) ≠ 0 := by
        simpa only [projectiveMul, if_neg hzero, if_neg heven] using hnz
      rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hSs
      have hM := ih (k / 2) hb hSs.1.1
      have hD := projectiveAdd_sound f hM hM hSs.1.2
      have hS := projectiveAdd_sound f hD hP hSs.2
      have he : k = k / 2 + k / 2 + 1 := by omega
      have hh : (k / 2) • P + (k / 2) • P + P = k • P := by
        rw [← add_nsmul, ← succ_nsmul, ← he]
      simpa only [projectiveMul, if_neg hzero, if_neg heven, M, D, S, hh] using hS

/- For each affine x there are at most two ordinates, and there is one point at infinity. -/
private def pointCode {p : ℕ} [Fact p.Prime] {a b : ZMod p} :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_injective {p : ℕ} [Fact p.Prime] {a b : ZMod p} :
    Function.Injective (pointCode (a := a) (b := b)) := by
  rintro (_ | ⟨x, y, hy⟩) (_ | ⟨u, v, hv⟩) heq
  · rfl
  · cases heq
  · cases heq
  simp only [pointCode, Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, hbit⟩ := heq
  rcases Y_eq_of_X_eq hy.1 hv.1 (rfl : x = x) with h | h
  · rw [Point.some.injEq]
    exact ⟨rfl, h⟩
  have hyv : y = -v := by
    simpa only [negY, shortCurve, zero_mul, sub_zero] using h
  have hvy : -y = v := by rw [hyv, neg_neg]
  rw [hvy, ← hyv] at hbit
  have hle : y.val ≤ v.val ↔ v.val ≤ y.val := by
    constructor
    · intro h
      exact of_decide_eq_true (hbit.symm.trans (decide_eq_true h))
    · intro h
      exact of_decide_eq_true (hbit.trans (decide_eq_true h))
  have hval : y.val = v.val := by omega
  rw [Point.some.injEq]
  exact ⟨rfl, ZMod.val_injective p hval⟩

private theorem pointCard_bound {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (shortCurve a b).Point ≤ 2 * p + 1 := by
  have h := Nat.card_le_card_of_injective pointCode (pointCode_injective (a := a) (b := b))
  simpa [Nat.card_eq_fintype_card, ZMod.card, mul_comm] using h

private theorem start_nonsingular {F : Type*} [Field F] (a x y : F) (hy : 2 * y ≠ 0) :
    (shortCurve a (y ^ 2 - x ^ 3 - a * x)).Nonsingular x y := by
  rw [nonsingular_iff', equation_iff]
  simp only [shortCurve, zero_mul, add_zero]
  exact ⟨by ring, Or.inr hy⟩

private def curveCertificate (n q fuel a x y : ℕ) : Bool :=
  let result := projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q
  decide (2 ≤ n ∧ q < 2 ^ fuel ∧ 4 * n < (q - 1) ^ 2 ∧ (2 * y).Coprime n) &&
    (result.1.isNone && decide (result.2.val.Coprime n))

private theorem certifyCurve {n q : ℕ} (fuel a x y : ℕ) (hq : q.Prime)
    (hcheck : curveCertificate n q fuel a x y = true) : n.Prime := by
  simp only [curveCertificate, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcheck
  obtain ⟨⟨hn, hfuel, hlarge, hstart⟩, hinfty, hunit⟩ := hcheck
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero n := ⟨by omega⟩
  let f := ZMod.castHom hdiv (ZMod p)
  let a' := f (a : ZMod n)
  let x' := f (x : ZMod n)
  let y' := f (y : ZMod n)
  let b' := y' ^ 2 - x' ^ 3 - a' * x'
  have hY : 2 * y' ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime (2 * y) n).mpr hstart
    simpa only [y', Nat.cast_mul, Nat.cast_two, map_mul, map_ofNat] using (hu.map f).ne_zero
  let P : (shortCurve a' b').Point := .some x' y' (start_nonsingular a' x' y' hY)
  have hP : Represents f (shortCurve a' b') (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) P := by
    simp [Represents, P, x', y']
  let result := projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q
  have hnz : f result.2 ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime result.2.val n).mpr hunit
    rw [ZMod.natCast_zmod_val] at hu
    exact (hu.map f).ne_zero
  have hrep := projectiveMul_sound f hP fuel q hfuel (show f result.2 ≠ 0 from hnz)
  change Represents f (shortCurve a' b') result.1 (q • P) at hrep
  rw [show result.1 = none from hinfty] at hrep
  have hadd : q • P = 0 := by
    cases hpq : q • P with
    | zero => rfl
    | some x y h => simp [hpq, Represents] at hrep
  have horder : addOrderOf P = q := addOrderOf_eq_prime hadd (Point.some_ne_zero _)
  have hcard := addOrderOf_dvd_natCard P
  rw [horder] at hcard
  let : Finite (shortCurve a' b').Point := Finite.of_injective _ (pointCode_injective (a := a') (b := b'))
  have hle := (Nat.le_of_dvd Nat.card_pos hcard).trans (pointCard_bound a' b')
  have hqle : q - 1 ≤ 2 * p := by omega
  have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hcontr : (q - 1) ^ 2 ≤ 4 * n := calc
    (q - 1) ^ 2 ≤ (2 * p) ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hqle hqle
    _ = 4 * p ^ 2 := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left _ hpSq
  exact (not_le_of_gt hlarge) hcontr

end EllipticCertificate
/-- Normalize both nonzero coordinates to the same value by rescaling. -/
private theorem verifyPoint {n q : ℕ} (fuel a x : ℕ) (hq : q.Prime)
    (h : EllipticCertificate.curveCertificate n q fuel a x x = true) : n.Prime :=
  EllipticCertificate.certifyCurve fuel a x x hq h
private theorem ml2 : Nat.Prime 0x2 := by norm_num

private theorem shift1 : ∃ r : ℕ, 1 ≤ r ∧ r < (1+1)^2 ∧ (Nat.factorial 1 + r).Prime := by
  exact ⟨1, by decide, by decide, ml2⟩

private theorem ml3 : Nat.Prime 0x3 := by norm_num

private theorem shift2 : ∃ r : ℕ, 1 ≤ r ∧ r < (2+1)^2 ∧ (Nat.factorial 2 + r).Prime := by
  exact ⟨1, by decide, by decide, ml3⟩

private theorem ml7 : Nat.Prime 0x7 := by norm_num

private theorem shift3 : ∃ r : ℕ, 1 ≤ r ∧ r < (3+1)^2 ∧ (Nat.factorial 3 + r).Prime := by
  exact ⟨1, by decide, by decide, ml7⟩

private theorem ml29 : Nat.Prime 0x1d := by norm_num

private theorem shift4 : ∃ r : ℕ, 1 ≤ r ∧ r < (4+1)^2 ∧ (Nat.factorial 4 + r).Prime := by
  exact ⟨5, by decide, by decide, ml29⟩

private theorem ml127 : Nat.Prime 0x7f := by norm_num

private theorem shift5 : ∃ r : ℕ, 1 ≤ r ∧ r < (5+1)^2 ∧ (Nat.factorial 5 + r).Prime := by
  exact ⟨7, by decide, by decide, ml127⟩

private theorem ml727 : Nat.Prime 0x2d7 := by norm_num

private theorem shift6 : ∃ r : ℕ, 1 ≤ r ∧ r < (6+1)^2 ∧ (Nat.factorial 6 + r).Prime := by
  exact ⟨7, by decide, by decide, ml727⟩

private theorem ml5 : Nat.Prime 0x5 := by norm_num

private theorem ml101 : Nat.Prime 0x65 := by norm_num

private theorem ml5051 : Nat.Prime 0x13bb := certify 2 (factor 1 ml101 (factor 2 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem shift7 : ∃ r : ℕ, 1 ≤ r ∧ r < (7+1)^2 ∧ (Nat.factorial 7 + r).Prime := by
  exact ⟨11, by decide, by decide, ml5051⟩

private theorem ml23 : Nat.Prime 0x17 := by norm_num

private theorem ml877 : Nat.Prime 0x36d := by norm_num

private theorem ml40343 : Nat.Prime 0x9d97 := certify 5 (factor 1 ml877 (factor 1 ml23 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem shift8 : ∃ r : ℕ, 1 ≤ r ∧ r < (8+1)^2 ∧ (Nat.factorial 8 + r).Prime := by
  exact ⟨23, by decide, by decide, ml40343⟩

private theorem ml37 : Nat.Prime 0x25 := by norm_num

private theorem ml613 : Nat.Prime 0x265 := by norm_num

private theorem ml362897 : Nat.Prime 0x58991 := certify 3 (factor 1 ml613 (factor 1 ml37 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem shift9 : ∃ r : ℕ, 1 ≤ r ∧ r < (9+1)^2 ∧ (Nat.factorial 9 + r).Prime := by
  exact ⟨17, by decide, by decide, ml362897⟩

private theorem ml19 : Nat.Prime 0x13 := by norm_num

private theorem ml71 : Nat.Prime 0x47 := by norm_num

private theorem ml269 : Nat.Prime 0x10d := by norm_num

private theorem ml3628811 : Nat.Prime 0x375f0b := certify 2 (factor 1 ml269 (factor 1 ml71 (factor 1 ml19 (factor 1 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem shift10 : ∃ r : ℕ, 1 ≤ r ∧ r < (10+1)^2 ∧ (Nat.factorial 10 + r).Prime := by
  exact ⟨11, by decide, by decide, ml3628811⟩

private theorem ml11 : Nat.Prime 0xb := by norm_num

private theorem ml39916801 : Nat.Prime 0x2611501 := certify 26 (factor 1 ml11 (factor 1 ml7 (factor 2 ml5 (factor 4 ml3 (factor 8 ml2 noFactors))))) (by decide +kernel)

private theorem shift11 : ∃ r : ℕ, 1 ≤ r ∧ r < (11+1)^2 ∧ (Nat.factorial 11 + r).Prime := by
  exact ⟨1, by decide, by decide, ml39916801⟩

private theorem ml47 : Nat.Prime 0x2f := by norm_num

private theorem ml4789 : Nat.Prime 0x12b5 := certify 2 (factor 1 ml19 (factor 1 ml7 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml19157 : Nat.Prime 0x4ad5 := certify 2 (factor 1 ml4789 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml479001629 : Nat.Prime 0x1c8cfc1d := certify 2 (factor 1 ml19157 (factor 1 ml47 (factor 1 ml19 (factor 1 ml7 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem shift12 : ∃ r : ℕ, 1 ≤ r ∧ r < (12+1)^2 ∧ (Nat.factorial 12 + r).Prime := by
  exact ⟨29, by decide, by decide, ml479001629⟩

private theorem ml163 : Nat.Prime 0xa3 := by norm_num

private theorem ml397 : Nat.Prime 0x18d := by norm_num

private theorem ml578827 : Nat.Prime 0x8d50b := certify 2 (factor 1 ml397 (factor 6 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml6227020867 : Nat.Prime 0x17328cc43 := certify 2 (factor 1 ml578827 (factor 1 ml163 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem shift13 : ∃ r : ℕ, 1 ≤ r ∧ r < (13+1)^2 ∧ (Nat.factorial 13 + r).Prime := by
  exact ⟨67, by decide, by decide, ml6227020867⟩

private theorem ml89 : Nat.Prime 0x59 := by norm_num

private theorem ml653 : Nat.Prime 0x28d := by norm_num

private theorem ml947 : Nat.Prime 0x3b3 := by norm_num

private theorem ml54418409 : Nat.Prime 0x33e5be9 := certify 3 (factor 1 ml947 (factor 1 ml653 (factor 1 ml11 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml87178291219 : Nat.Prime 0x144c3b2813 := certify 2 (factor 1 ml54418409 (factor 1 ml89 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem shift14 : ∃ r : ℕ, 1 ≤ r ∧ r < (14+1)^2 ∧ (Nat.factorial 14 + r).Prime := by
  exact ⟨19, by decide, by decide, ml87178291219⟩

private theorem ml61 : Nat.Prime 0x3d := by norm_num

private theorem ml14813 : Nat.Prime 0x39dd := certify 2 (factor 2 ml23 (factor 1 ml7 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml59 : Nat.Prime 0x3b := by norm_num

private theorem ml73 : Nat.Prime 0x49 := by norm_num

private theorem ml34457 : Nat.Prime 0x8699 := certify 3 (factor 1 ml73 (factor 1 ml59 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml1307674368043 : Nat.Prime 0x1307777582b := certify 5 (factor 1 ml34457 (factor 1 ml14813 (factor 1 ml61 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem shift15 : ∃ r : ℕ, 1 ≤ r ∧ r < (15+1)^2 ∧ (Nat.factorial 15 + r).Prime := by
  exact ⟨43, by decide, by decide, ml1307674368043⟩

private theorem ml13 : Nat.Prime 0xd := by norm_num

private theorem ml951035904001 : Nat.Prime 0xdd6e284001 := certify 11 (factor 1 ml13 (factor 2 ml7 (factor 3 ml5 (factor 6 ml3 (factor 14 ml2 noFactors))))) (by decide +kernel)

private theorem ml20922789888023 : Nat.Prime 0x130777758017 := certify 5 (factor 1 ml951035904001 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem shift16 : ∃ r : ℕ, 1 ≤ r ∧ r < (16+1)^2 ∧ (Nat.factorial 16 + r).Prime := by
  exact ⟨23, by decide, by decide, ml20922789888023⟩

private theorem ml97 : Nat.Prime 0x61 := by norm_num

private theorem ml1553 : Nat.Prime 0x611 := certify 3 (factor 1 ml97 (factor 4 ml2 noFactors)) (by decide +kernel)

private theorem ml18637 : Nat.Prime 0x48cd := certify 2 (factor 1 ml1553 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml137 : Nat.Prime 0x89 := by norm_num

private theorem ml593 : Nat.Prime 0x251 := by norm_num

private theorem ml1187 : Nat.Prime 0x4a3 := certify 2 (factor 1 ml593 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml386963 : Nat.Prime 0x5e793 := certify 2 (factor 1 ml1187 (factor 1 ml163 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml636167173 : Nat.Prime 0x25eb2405 := certify 2 (factor 1 ml386963 (factor 1 ml137 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml355687428096031 : Nat.Prime 0x1437eeecd801f := certify 3 (factor 1 ml636167173 (factor 1 ml18637 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem shift17 : ∃ r : ℕ, 1 ≤ r ∧ r < (17+1)^2 ∧ (Nat.factorial 17 + r).Prime := by
  exact ⟨31, by decide, by decide, ml355687428096031⟩

private theorem ml10369 : Nat.Prime 0x2881 := certify 13 (factor 4 ml3 (factor 7 ml2 noFactors)) (by decide +kernel)

private theorem ml109 : Nat.Prime 0x6d := by norm_num

private theorem ml128621 : Nat.Prime 0x1f66d := certify 2 (factor 1 ml109 (factor 1 ml59 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml17 : Nat.Prime 0x11 := by norm_num

private theorem ml53 : Nat.Prime 0x35 := by norm_num

private theorem ml133349 : Nat.Prime 0x208e5 := certify 2 (factor 1 ml53 (factor 1 ml37 (factor 1 ml17 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml6402373705728037 : Nat.Prime 0x16beecca730025 := certify 2 (factor 1 ml133349 (factor 1 ml128621 (factor 1 ml10369 (factor 2 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem shift18 : ∃ r : ℕ, 1 ≤ r ∧ r < (18+1)^2 ∧ (Nat.factorial 18 + r).Prime := by
  exact ⟨37, by decide, by decide, ml6402373705728037⟩

private theorem ml9001 : Nat.Prime 0x2329 := certify 7 (factor 3 ml5 (factor 2 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml43 : Nat.Prime 0x2b := by norm_num

private theorem ml193 : Nat.Prime 0xc1 := by norm_num

private theorem ml846499 : Nat.Prime 0xceaa3 := certify 3 (factor 1 ml193 (factor 1 ml43 (factor 1 ml17 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml30477349997 : Nat.Prime 0x71897746d := certify 2 (factor 1 ml846499 (factor 1 ml9001 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml30050667097043 : Nat.Prime 0x1b54b7566bd3 := certify 2 (factor 1 ml30477349997 (factor 1 ml29 (factor 1 ml17 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml60101334194087 : Nat.Prime 0x36a96eacd7a7 := certify 5 (factor 1 ml30050667097043 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml121645100408832089 : Nat.Prime 0x1b02b9306890059 := certify 6 (factor 1 ml60101334194087 (factor 1 ml23 (factor 1 ml11 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem shift19 : ∃ r : ℕ, 1 ≤ r ∧ r < (19+1)^2 ∧ (Nat.factorial 19 + r).Prime := by
  exact ⟨89, by decide, by decide, ml121645100408832089⟩

private theorem ml941 : Nat.Prime 0x3ad := by norm_num

private theorem ml406513 : Nat.Prime 0x633f1 := certify 5 (factor 1 ml941 (factor 3 ml3 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml450203924533057 : Nat.Prime 0x1997544ff8f41 := certify 5 (factor 1 ml406513 (factor 1 ml593 (factor 1 ml137 (factor 1 ml71 (factor 1 ml3 (factor 6 ml2 noFactors)))))) (by decide +kernel)

private theorem ml2432902008176640029 : Nat.Prime 0x21c3677c82b4001d := certify 2 (factor 1 ml450203924533057 (factor 1 ml193 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem shift20 : ∃ r : ℕ, 1 ≤ r ∧ r < (20+1)^2 ∧ (Nat.factorial 20 + r).Prime := by
  exact ⟨29, by decide, by decide, ml2432902008176640029⟩

private theorem ml587 : Nat.Prime 0x24b := by norm_num

private theorem ml307 : Nat.Prime 0x133 := by norm_num

private theorem ml353 : Nat.Prime 0x161 := by norm_num

private theorem ml2003 : Nat.Prime 0x7d3 := certify 5 (factor 1 ml13 (factor 1 ml11 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml4007 : Nat.Prime 0xfa7 := certify 5 (factor 1 ml2003 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml31 : Nat.Prime 0x1f := by norm_num

private theorem ml6449 : Nat.Prime 0x1931 := certify 3 (factor 1 ml31 (factor 1 ml13 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml4725156362123 : Nat.Prime 0x44c2944378b := certify 2 (factor 1 ml6449 (factor 1 ml4007 (factor 1 ml353 (factor 1 ml37 (factor 1 ml7 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml2901246006343523 : Nat.Prime 0xa4eaaf99d3763 := certify 2 (factor 1 ml4725156362123 (factor 1 ml307 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml51090942171709440031 : Nat.Prime 0x2c5077d36b8c4001f := certify 3 (factor 1 ml2901246006343523 (factor 1 ml587 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem shift21 : ∃ r : ℕ, 1 ≤ r ∧ r < (21+1)^2 ∧ (Nat.factorial 21 + r).Prime := by
  exact ⟨31, by decide, by decide, ml51090942171709440031⟩

private theorem ml461 : Nat.Prime 0x1cd := by norm_num

private theorem ml2767 : Nat.Prime 0xacf := certify 3 (factor 1 ml461 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml41 : Nat.Prime 0x29 := by norm_num

private theorem ml1848281 : Nat.Prime 0x1c33d9 := certify 6 (factor 1 ml41 (factor 1 ml23 (factor 2 ml7 (factor 1 ml5 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml181 : Nat.Prime 0xb5 := by norm_num

private theorem ml251 : Nat.Prime 0xfb := by norm_num

private theorem ml3359 : Nat.Prime 0xd1f := certify 11 (factor 1 ml73 (factor 1 ml23 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml6719 : Nat.Prime 0x1a3f := certify 11 (factor 1 ml3359 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml1221003557 : Nat.Prime 0x48c70925 := certify 2 (factor 1 ml6719 (factor 1 ml251 (factor 1 ml181 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml13540546052013103 : Nat.Prime 0x301b0e0d7ebc2f := certify 3 (factor 1 ml1221003557 (factor 1 ml1848281 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1124000727777607680031 : Nat.Prime 0x3ceea4c2b3e0d8001f := certify 3 (factor 1 ml13540546052013103 (factor 1 ml2767 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem shift22 : ∃ r : ℕ, 1 ≤ r ∧ r < (22+1)^2 ∧ (Nat.factorial 22 + r).Prime := by
  exact ⟨31, by decide, by decide, ml1124000727777607680031⟩

private theorem ml479 : Nat.Prime 0x1df := by norm_num

private theorem ml5749 : Nat.Prime 0x1675 := certify 2 (factor 1 ml479 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml1021 : Nat.Prime 0x3fd := certify 10 (factor 1 ml17 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml89849 : Nat.Prime 0x15ef9 := certify 3 (factor 1 ml1021 (factor 1 ml11 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml107 : Nat.Prime 0x6b := by norm_num

private theorem ml647 : Nat.Prime 0x287 := by norm_num

private theorem ml744765583 : Nat.Prime 0x2c64388f := certify 3 (factor 1 ml647 (factor 1 ml163 (factor 1 ml107 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml521335908101 : Nat.Prime 0x79620aa705 := certify 2 (factor 1 ml744765583 (factor 1 ml7 (factor 2 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml25852016738884976640097 : Nat.Prime 0x57970cd7e2933680061 := certify 5 (factor 1 ml521335908101 (factor 1 ml89849 (factor 1 ml5749 (factor 1 ml3 (factor 5 ml2 noFactors))))) (by decide +kernel)

private theorem shift23 : ∃ r : ℕ, 1 ≤ r ∧ r < (23+1)^2 ∧ (Nat.factorial 23 + r).Prime := by
  exact ⟨97, by decide, by decide, ml25852016738884976640097⟩

private theorem ml4772680013332611072001 : Nat.Prime 0x102ba3d916230e00001 := certify 37 (factor 1 ml23 (factor 1 ml19 (factor 1 ml17 (factor 2 ml11 (factor 3 ml7 (factor 3 ml5 (factor 10 ml3 (factor 21 ml2 noFactors)))))))) (by decide +kernel)

private theorem ml620448401733239439360131 : Nat.Prime 0x83629343d3dcd1c00083 := certify 2 (factor 1 ml4772680013332611072001 (factor 1 ml13 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem shift24 : ∃ r : ℕ, 1 ≤ r ∧ r < (24+1)^2 ∧ (Nat.factorial 24 + r).Prime := by
  exact ⟨131, by decide, by decide, ml620448401733239439360131⟩

private theorem ml2609 : Nat.Prime 0xa31 := certify 3 (factor 1 ml163 (factor 4 ml2 noFactors)) (by decide +kernel)

private theorem ml2410717 : Nat.Prime 0x24c8dd := certify 6 (factor 1 ml2609 (factor 1 ml11 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml853 : Nat.Prime 0x355 := by norm_num

private theorem ml3413 : Nat.Prime 0xd55 := certify 2 (factor 1 ml853 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml6827 : Nat.Prime 0x1aab := certify 2 (factor 1 ml3413 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml11851673 : Nat.Prime 0xb4d799 := certify 3 (factor 1 ml6827 (factor 1 ml31 (factor 1 ml7 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml157 : Nat.Prime 0x9d := by norm_num

private theorem ml1571 : Nat.Prime 0x623 := certify 2 (factor 1 ml157 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml14688851 : Nat.Prime 0xe02253 := certify 2 (factor 1 ml1571 (factor 1 ml17 (factor 1 ml11 (factor 2 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml160856811929096053 : Nat.Prime 0x23b7a6b0ebc4f75 := certify 2 (factor 1 ml14688851 (factor 1 ml11851673 (factor 1 ml11 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

private theorem ml15511210043330985984000041 : Nat.Prime 0xcd4a0619fb0907bc00029 := certify 3 (factor 1 ml160856811929096053 (factor 1 ml2410717 (factor 1 ml5 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem shift25 : ∃ r : ℕ, 1 ≤ r ∧ r < (25+1)^2 ∧ (Nat.factorial 25 + r).Prime := by
  exact ⟨41, by decide, by decide, ml15511210043330985984000041⟩

private theorem ml1873 : Nat.Prime 0x751 := certify 10 (factor 1 ml13 (factor 2 ml3 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml22314923 : Nat.Prime 0x1547fab := certify 2 (factor 1 ml1873 (factor 1 ml37 (factor 1 ml23 (factor 1 ml7 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml709 : Nat.Prime 0x2c5 := by norm_num

private theorem ml13697 : Nat.Prime 0x3581 := certify 3 (factor 1 ml107 (factor 7 ml2 noFactors)) (by decide +kernel)

private theorem ml194223461 : Nat.Prime 0xb939d65 := certify 2 (factor 1 ml13697 (factor 1 ml709 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml411911113078888125121 : Nat.Prime 0x16546a3ef256e2d2c1 := certify 7 (factor 1 ml194223461 (factor 1 ml22314923 (factor 1 ml11 (factor 1 ml5 (factor 3 ml3 (factor 6 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift26 : ∃ r : ℕ, 1 ≤ r ∧ r < (26+1)^2 ∧ (Nat.factorial 26 + r).Prime := by
  have s0 : Nat.Prime 0x14d9849ea37eeac9180003b := verifyPoint 69 0x5ec33f4d79359bfd19b695 0x7db2dfccca0a240b30730e ml411911113078888125121 (by decide +kernel)
  exact ⟨59, by decide, by decide, s0⟩

private theorem ml3389 : Nat.Prime 0xd3d := certify 3 (factor 2 ml11 (factor 1 ml7 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml151 : Nat.Prime 0x97 := by norm_num

private theorem ml317 : Nat.Prime 0x13d := by norm_num

private theorem ml487 : Nat.Prime 0x1e7 := by norm_num

private theorem ml414353237 : Nat.Prime 0x18b28755 := certify 2 (factor 1 ml487 (factor 1 ml317 (factor 1 ml61 (factor 1 ml11 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml2051332769470583 : Nat.Prime 0x749ad210a5877 := certify 5 (factor 1 ml414353237 (factor 1 ml151 (factor 1 ml97 (factor 2 ml13 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml2252437228858401074989 : Nat.Prime 0x7a1ad88db90a3baf2d := certify 2 (factor 1 ml2051332769470583 (factor 1 ml3389 (factor 4 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift27 : ∃ r : ℕ, 1 ≤ r ∧ r < (27+1)^2 ∧ (Nat.factorial 27 + r).Prime := by
  have s0 : Nat.Prime 0x232f0fcbb3e62c3358800001 := verifyPoint 71 0x0 0x15dd1a68c012868c8c91a410 ml2252437228858401074989 (by decide +kernel)
  exact ⟨1, by decide, by decide, s0⟩

private theorem ml827 : Nat.Prime 0x33b := by norm_num

private theorem ml67 : Nat.Prime 0x43 := by norm_num

private theorem ml1877 : Nat.Prime 0x755 := certify 2 (factor 1 ml67 (factor 1 ml7 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml6209117 : Nat.Prime 0x5ebe5d := certify 2 (factor 1 ml1877 (factor 1 ml827 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml223 : Nat.Prime 0xdf := by norm_num

private theorem ml11287 : Nat.Prime 0x2c17 := certify 3 (factor 1 ml19 (factor 1 ml11 (factor 3 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml67723 : Nat.Prime 0x1088b := certify 5 (factor 1 ml11287 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml576180240809 : Nat.Prime 0x862704c1a9 := certify 3 (factor 1 ml67723 (factor 1 ml251 (factor 1 ml223 (factor 1 ml19 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml21465423169627533919 : Nat.Prime 0x129e480a4e316b25f := certify 3 (factor 1 ml576180240809 (factor 1 ml6209117 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift28 : ∃ r : ℕ, 1 ≤ r ∧ r < (28+1)^2 ∧ (Nat.factorial 28 + r).Prime := by
  have s0 : Nat.Prime 0x3d925ba47ad2cd59dae000043 := verifyPoint 65 0x0 0x2ceb8ba35de3f05a501bf0825 ml21465423169627533919 (by decide +kernel)
  exact ⟨67, by decide, by decide, s0⟩

private theorem ml271 : Nat.Prime 0x10f := by norm_num

private theorem ml3253 : Nat.Prime 0xcb5 := certify 2 (factor 1 ml271 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml541 : Nat.Prime 0x21d := by norm_num

private theorem ml829 : Nat.Prime 0x33d := by norm_num

private theorem ml12557693 : Nat.Prime 0xbf9d7d := certify 3 (factor 1 ml829 (factor 1 ml541 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml828807739 : Nat.Prime 0x31669a3b := certify 2 (factor 1 ml12557693 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml975453167823060601 : Nat.Prime 0xd89817ceb1f7e79 := certify 14 (factor 1 ml828807739 (factor 1 ml3253 (factor 1 ml67 (factor 2 ml5 (factor 3 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift29 : ∃ r : ℕ, 1 ≤ r ∧ r < (29+1)^2 ∧ (Nat.factorial 29 + r).Prime := by
  have s0 : Nat.Prime 0x6f99461a1e9e1432dcb60000df := verifyPoint 60 0x0 0x21a81faf2bac7ead339c590b0 ml975453167823060601 (by decide +kernel)
  exact ⟨223, by decide, by decide, s0⟩

private theorem ml421 : Nat.Prime 0x1a5 := by norm_num

private theorem ml617 : Nat.Prime 0x269 := by norm_num

private theorem ml1429 : Nat.Prime 0x595 := certify 6 (factor 1 ml17 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml907 : Nat.Prime 0x38b := by norm_num

private theorem ml32653 : Nat.Prime 0x7f8d := certify 2 (factor 1 ml907 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml11167327 : Nat.Prime 0xaa665f := certify 6 (factor 1 ml32653 (factor 1 ml19 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml478682968417470993419 : Nat.Prime 0x19f30f879ac8e3540b := certify 2 (factor 1 ml11167327 (factor 1 ml1429 (factor 1 ml617 (factor 1 ml421 (factor 1 ml181 (factor 1 ml29 (factor 1 ml11 (factor 1 ml2 noFactors)))))))) (by decide +kernel)

private theorem ml1092354533928668806982159 : Nat.Prime 0xe750a86ec9c2ba6b2a0f := certify 7 (factor 1 ml478682968417470993419 (factor 1 ml163 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift30 : ∃ r : ℕ, 1 ≤ r ∧ r < (30+1)^2 ∧ (Nat.factorial 30 + r).Prime := by
  have s0 : Nat.Prime 0xd13f6370f96865df5dd5400006b := verifyPoint 80 0x1f548e57d70ab20197569ed4aa0 0x7f6a910a17f847762d59f36b042 ml1092354533928668806982159 (by decide +kernel)
  exact ⟨107, by decide, by decide, s0⟩

private theorem ml13249 : Nat.Prime 0x33c1 := certify 7 (factor 1 ml23 (factor 2 ml3 (factor 6 ml2 noFactors))) (by decide +kernel)

private theorem ml773 : Nat.Prime 0x305 := by norm_num

private theorem ml997 : Nat.Prime 0x3e5 := by norm_num

private theorem ml129474409 : Nat.Prime 0x7b79f69 := certify 17 (factor 1 ml997 (factor 1 ml773 (factor 1 ml7 (factor 1 ml3 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml653796306225763 : Nat.Prime 0x2529fd0968a63 := certify 2 (factor 1 ml129474409 (factor 1 ml479 (factor 1 ml251 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml1195376322043548490207 : Nat.Prime 0x40cd2dcf85fea759df := certify 3 (factor 1 ml653796306225763 (factor 1 ml13249 (factor 1 ml23 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift31 : ∃ r : ℕ, 1 ≤ r ∧ r < (31+1)^2 ∧ (Nat.factorial 31 + r).Prime := by
  have s0 : Nat.Prime 0x1956ad0aae33a4560c5cd2c00007f := verifyPoint 71 0x0 0x13a0d2cf3e456299db005f956df6a ml1195376322043548490207 (by decide +kernel)
  exact ⟨127, by decide, by decide, s0⟩

private theorem ml131 : Nat.Prime 0x83 := by norm_num

private theorem ml1777 : Nat.Prime 0x6f1 := certify 5 (factor 1 ml37 (factor 1 ml3 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml761 : Nat.Prime 0x2f9 := by norm_num

private theorem ml1523 : Nat.Prime 0x5f3 := certify 2 (factor 1 ml761 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml45691 : Nat.Prime 0xb27b := certify 7 (factor 1 ml1523 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1875158641 : Nat.Prime 0x6fc4a671 := certify 7 (factor 1 ml45691 (factor 1 ml19 (factor 1 ml5 (factor 3 ml3 (factor 4 ml2 noFactors))))) (by decide +kernel)

private theorem ml214570365270508028653 : Nat.Prime 0xba1c3125efa71c2ed := certify 14 (factor 1 ml1875158641 (factor 1 ml1777 (factor 1 ml137 (factor 1 ml131 (factor 1 ml23 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors)))))))) (by decide +kernel)

private theorem ml316705859139269850291829 : Nat.Prime 0x4310a8b5eb9bf7e7de75 := certify 2 (factor 1 ml214570365270508028653 (factor 1 ml41 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift32 : ∃ r : ℕ, 1 ≤ r ∧ r < (32+1)^2 ∧ (Nat.factorial 32 + r).Prime := by
  have s0 : Nat.Prime 0x32ad5a155c6748ac18b9a58000004f := verifyPoint 79 0x0 0x2a2ca50cfe0d7230b4afaf0acad713 ml316705859139269850291829 (by decide +kernel)
  exact ⟨79, by decide, by decide, s0⟩

private theorem ml313 : Nat.Prime 0x139 := by norm_num

private theorem ml1196287 : Nat.Prime 0x1240ff := certify 3 (factor 1 ml313 (factor 1 ml13 (factor 2 ml7 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1087 : Nat.Prime 0x43f := certify 3 (factor 1 ml181 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml6833 : Nat.Prime 0x1ab1 := certify 3 (factor 1 ml61 (factor 1 ml7 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml14854943 : Nat.Prime 0xe2ab1f := certify 5 (factor 1 ml6833 (factor 1 ml1087 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml29709887 : Nat.Prime 0x1c5563f := certify 5 (factor 1 ml14854943 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml677 : Nat.Prime 0x2a5 := by norm_num

private theorem ml79 : Nat.Prime 0x4f := by norm_num

private theorem ml83 : Nat.Prime 0x53 := by norm_num

private theorem ml1993 : Nat.Prime 0x7c9 := certify 5 (factor 1 ml83 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml16689383 : Nat.Prime 0xfea8e7 := certify 5 (factor 1 ml1993 (factor 1 ml79 (factor 1 ml53 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml135584547493 : Nat.Prime 0x1f917802a5 := certify 2 (factor 1 ml16689383 (factor 1 ml677 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml28913311136824966343403103 : Nat.Prime 0x17eaa1bcc73681ea69a65f := certify 3 (factor 1 ml135584547493 (factor 1 ml29709887 (factor 1 ml1196287 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift33 : ∃ r : ℕ, 1 ≤ r ∧ r < (33+1)^2 ∧ (Nat.factorial 33 + r).Prime := by
  have s0 : Nat.Prime 0x2ff9cad695c1530b2fbf0f1be5 := verifyPoint 85 0x0 0x281df45b354bb0f76215915138 ml28913311136824966343403103 (by decide +kernel)
  have s1 : Nat.Prime 0x688589cc0e9505e2f2fee5580000025 := verifyPoint 102 0x0 0x2e4a0c8d7e550f500b676378dc8344e s0 (by decide +kernel)
  exact ⟨37, by decide, by decide, s1⟩

private theorem ml743 : Nat.Prime 0x2e7 := by norm_num

private theorem ml1487 : Nat.Prime 0x5cf := certify 5 (factor 1 ml743 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml4513 : Nat.Prime 0x11a1 := certify 7 (factor 1 ml47 (factor 1 ml3 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml1471 : Nat.Prime 0x5bf := certify 6 (factor 2 ml7 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml547 : Nat.Prime 0x223 := by norm_num

private theorem ml2221 : Nat.Prime 0x8ad := certify 2 (factor 1 ml37 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml35537 : Nat.Prime 0x8ad1 := certify 3 (factor 1 ml2221 (factor 4 ml2 noFactors)) (by decide +kernel)

private theorem ml38877479 : Nat.Prime 0x2513927 := certify 7 (factor 1 ml35537 (factor 1 ml547 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml77754959 : Nat.Prime 0x4a2724f := certify 7 (factor 1 ml38877479 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml228755089379 : Nat.Prime 0x3542dda7e3 := certify 2 (factor 1 ml77754959 (factor 1 ml1471 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml527051725929217 : Nat.Prime 0x1df59cae6fb01 := certify 5 (factor 1 ml228755089379 (factor 2 ml3 (factor 8 ml2 noFactors))) (by decide +kernel)

private theorem ml106108651829078797479811 : Nat.Prime 0x1678295acad0c46e6f83 := certify 15 (factor 1 ml527051725929217 (factor 1 ml4513 (factor 1 ml1487 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift34 : ∃ r : ℕ, 1 ≤ r ∧ r < (34+1)^2 ∧ (Nat.factorial 34 + r).Prime := by
  have s0 : Nat.Prime 0x14be3a37674b70c949e8cd6c033 := verifyPoint 77 0x0 0xe992b17bfffeaaebf63a89400c ml106108651829078797479811 (by decide +kernel)
  have s1 : Nat.Prime 0xde1bc4d19efcac82445da75b00000061 := verifyPoint 105 0x0 0x991a3cb871760c824250a13b33e72b3 s0 (by decide +kernel)
  exact ⟨97, by decide, by decide, s1⟩

private theorem ml499 : Nat.Prime 0x1f3 := by norm_num

private theorem ml8233 : Nat.Prime 0x2029 := certify 10 (factor 3 ml7 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml8595253 : Nat.Prime 0x832735 := certify 5 (factor 1 ml8233 (factor 1 ml29 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml337 : Nat.Prime 0x151 := by norm_num

private theorem ml8101 : Nat.Prime 0x1fa5 := certify 6 (factor 2 ml5 (factor 4 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml2673331 : Nat.Prime 0x28cab3 := certify 10 (factor 1 ml8101 (factor 1 ml11 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml490091020092719 : Nat.Prime 0x1bdbc3529052f := certify 11 (factor 1 ml2673331 (factor 1 ml337 (factor 1 ml313 (factor 1 ml79 (factor 1 ml11 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml25224188388621319538287117 : Nat.Prime 0x14dd6dfe14e54e69a9220d := certify 2 (factor 1 ml490091020092719 (factor 1 ml8595253 (factor 1 ml499 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift35 : ∃ r : ℕ, 1 ≤ r ∧ r < (35+1)^2 ∧ (Nat.factorial 35 + r).Prime := by
  have s0 : Nat.Prime 0x1e5dcbe8a8bc8b95cf58cde1710000003d := verifyPoint 85 0x0 0x109c564714a0454759186550a7b32bc330 ml25224188388621319538287117 (by decide +kernel)
  exact ⟨61, by decide, by decide, s0⟩

private theorem ml1213 : Nat.Prime 0x4bd := certify 2 (factor 1 ml101 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml211063 : Nat.Prime 0x33877 := certify 3 (factor 1 ml1213 (factor 1 ml29 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml844253 : Nat.Prime 0xce1dd := certify 2 (factor 1 ml211063 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml2621 : Nat.Prime 0xa3d := certify 2 (factor 1 ml131 (factor 1 ml5 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml937 : Nat.Prime 0x3a9 := by norm_num

private theorem ml9371 : Nat.Prime 0x249b := certify 2 (factor 1 ml937 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml18743 : Nat.Prime 0x4937 := certify 5 (factor 1 ml9371 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml112459 : Nat.Prime 0x1b74b := certify 2 (factor 1 ml18743 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml13270163 : Nat.Prime 0xca7c93 := certify 5 (factor 1 ml112459 (factor 1 ml59 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml3965045083423 : Nat.Prime 0x39b2f1a8d1f := certify 3 (factor 1 ml13270163 (factor 1 ml2621 (factor 1 ml19 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml694137850245182872419841 : Nat.Prime 0x92fd49cb8a0b4b5cfe01 := certify 13 (factor 1 ml3965045083423 (factor 1 ml844253 (factor 1 ml5 (factor 4 ml3 (factor 9 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift36 : ∃ r : ℕ, 1 ≤ r ∧ r < (36+1)^2 ∧ (Nat.factorial 36 + r).Prime := by
  have s0 : Nat.Prime 0x70f3523e0fb28d14985dc71b3 := verifyPoint 80 0x0 0x325809fbb21c05bd94d69598c ml694137850245182872419841 (by decide +kernel)
  have s1 : Nat.Prime 0x44530acb7ba83a111287cf3b3e400000083 := verifyPoint 99 0x3ee263a11f07fc7e0706d370a3e9581635e 0x212c95539c3f1849be1d9217138fdc48ae s0 (by decide +kernel)
  exact ⟨131, by decide, by decide, s1⟩

private theorem ml167 : Nat.Prime 0xa7 := by norm_num

private theorem ml619 : Nat.Prime 0x26b := by norm_num

private theorem ml4245103 : Nat.Prime 0x40c66f := certify 3 (factor 1 ml619 (factor 1 ml127 (factor 3 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml25470619 : Nat.Prime 0x184a69b := certify 2 (factor 1 ml4245103 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1429207373329 : Nat.Prime 0x14cc365d611 := certify 11 (factor 1 ml25470619 (factor 1 ml167 (factor 1 ml7 (factor 1 ml3 (factor 4 ml2 noFactors))))) (by decide +kernel)

private theorem ml35621564572851997 : Nat.Prime 0x7e8d9fceb55f1d := certify 2 (factor 1 ml1429207373329 (factor 1 ml67 (factor 1 ml31 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift37 : ∃ r : ℕ, 1 ≤ r ∧ r < (37+1)^2 ∧ (Nat.factorial 37 + r).Prime := by
  have s0 : Nat.Prime 0x758f74465b85c831f16d61 := verifyPoint 55 0x0 0xe3158bfdf9a9cc520edbd ml35621564572851997 (by decide +kernel)
  have s1 : Nat.Prime 0x9e0008f68df506477ada0f38fff400000001 := verifyPoint 87 0x0 0x8a871f25d8f8d0a9c3c414c9ce55531f6fdd s0 (by decide +kernel)
  exact ⟨1, by decide, by decide, s1⟩

private theorem ml4663 : Nat.Prime 0x1237 := certify 3 (factor 1 ml37 (factor 1 ml7 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1486081 : Nat.Prime 0x16ad01 := certify 19 (factor 1 ml43 (factor 1 ml5 (factor 3 ml3 (factor 8 ml2 noFactors)))) (by decide +kernel)

private theorem ml9230221476397 : Nat.Prime 0x8651412822d := certify 2 (factor 1 ml1486081 (factor 1 ml4663 (factor 1 ml37 (factor 2 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml92302214763971 : Nat.Prime 0x53f2c8b915c3 := certify 2 (factor 1 ml9230221476397 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml16799003087042723 : Nat.Prime 0x3bae9ab39578a3 := certify 5 (factor 1 ml92302214763971 (factor 1 ml13 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml4535730833501535211 : Nat.Prime 0x3ef2272967a53beb := certify 11 (factor 1 ml16799003087042723 (factor 1 ml5 (factor 3 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift38 : ∃ r : ℕ, 1 ≤ r ∧ r < (38+1)^2 ∧ (Nat.factorial 38 + r).Prime := by
  have s0 : Nat.Prime 0x99d5c46c2a47bde06946cd := verifyPoint 62 0x0 0x8418156f56d3ed661ffdad ml4535730833501535211 (by decide +kernel)
  have s1 : Nat.Prime 0x125a03ddeb89f63758e54525901 := verifyPoint 88 0x0 0xf5e0502c8c357ae0fd2b92c40d s0 (by decide +kernel)
  have s2 : Nat.Prime 0x7c0cd5f97de2cf02b2ee90ed2535d15d := verifyPoint 105 0x0 0x38b2dccf5f6a9ba41786dfda7e42042 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1774015499125eee9c3c5e4275fe380000002b := verifyPoint 127 0x14e21e51e308643a7944203a6c2c5bbded73d5 0x163253243d7376cad1b5f713c62ae7df667e86 s2 (by decide +kernel)
  exact ⟨43, by decide, by decide, s3⟩

private theorem ml199 : Nat.Prime 0xc7 := by norm_num

private theorem ml48779 : Nat.Prime 0xbe8b := certify 2 (factor 3 ml29 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml1013 : Nat.Prime 0x3f5 := certify 3 (factor 1 ml23 (factor 1 ml11 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml2027 : Nat.Prime 0x7eb := certify 2 (factor 1 ml1013 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml231079 : Nat.Prime 0x386a7 := certify 3 (factor 1 ml2027 (factor 1 ml19 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1217354674429 : Nat.Prime 0x11b6ffe30fd := certify 2 (factor 1 ml231079 (factor 1 ml48779 (factor 3 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml208016366227258359313 : Nat.Prime 0xb46ce96f73b4c3e11 := certify 5 (factor 1 ml1217354674429 (factor 1 ml199 (factor 1 ml89 (factor 1 ml67 (factor 2 ml3 (factor 4 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift39 : ∃ r : ℕ, 1 ≤ r ∧ r < (39+1)^2 ∧ (Nat.factorial 39 + r).Prime := by
  have s0 : Nat.Prime 0x3b8e959cfb1db755531308797d7 := verifyPoint 68 0x0 0x38edeb6bd070663bc30fd55dd82 ml208016366227258359313 (by decide +kernel)
  have s1 : Nat.Prime 0x1dc74ace7d8edba5cdb871513d983 := verifyPoint 106 0x19b385af2c0aff9c0bed626245ed2 0x19bd579ffe507e134fa1d6c404229 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x53c08264c121c9c70aed1ad6d472df := verifyPoint 113 0x29cf10b6ed302fc8c135a3c4e92ad1 0x20a3874eb30264edc7b91448733412 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x392ac33e351cc7659cd325c1ff9ba8800000061 := verifyPoint 119 0x0 0x1a1d478c14f7f95fa0daca5aa7d661e0c8dc8d7 s2 (by decide +kernel)
  exact ⟨97, by decide, by decide, s3⟩

private theorem ml281 : Nat.Prime 0x119 := by norm_num

private theorem ml463 : Nat.Prime 0x1cf := by norm_num

private theorem ml4163297 : Nat.Prime 0x3f86e1 := certify 3 (factor 1 ml463 (factor 1 ml281 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml324737167 : Nat.Prime 0x135b188f := certify 5 (factor 1 ml4163297 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml2357 : Nat.Prime 0x935 := certify 2 (factor 1 ml31 (factor 1 ml19 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml1880887 : Nat.Prime 0x1cb337 := certify 6 (factor 1 ml2357 (factor 1 ml19 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1203767681 : Nat.Prime 0x47c00981 := certify 3 (factor 1 ml1880887 (factor 1 ml5 (factor 7 ml2 noFactors))) (by decide +kernel)

private theorem ml2511975492074044845703 : Nat.Prime 0x882ca9b1065882ee87 := certify 6 (factor 1 ml1203767681 (factor 1 ml324737167 (factor 1 ml17 (factor 1 ml7 (factor 3 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift40 : ∃ r : ℕ, 1 ≤ r ∧ r < (40+1)^2 ∧ (Nat.factorial 40 + r).Prime := by
  have s0 : Nat.Prime 0xa8ae4eabd6b1e045d376ad63 := verifyPoint 72 0x0 0x6e8e707fc926b461a07be32 ml2511975492074044845703 (by decide +kernel)
  have s1 : Nat.Prime 0x7f20de6aa21eac2652d9981dce7 := verifyPoint 96 0x0 0x23d038b87b2868a37079f15108c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x23a372d9dc9aa138b73e2aa63235f65 := verifyPoint 107 0x0 0x4e8a362d0788029e3843a80a329edf s1 (by decide +kernel)
  have s3 : Nat.Prime 0x8eeae81b84c7f27e080fde64ff05254000000035 := verifyPoint 122 0x6fc253cc7c7b01a0d07a63293a1a073832835347 0x66b2e9b7b105cfd8187029ae9f795544a749d1c s2 (by decide +kernel)
  exact ⟨53, by decide, by decide, s3⟩

private theorem ml20593 : Nat.Prime 0x5071 := certify 5 (factor 1 ml13 (factor 1 ml11 (factor 2 ml3 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml49939 : Nat.Prime 0xc313 := certify 7 (factor 1 ml41 (factor 1 ml29 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1425625340192329 : Nat.Prime 0x5109943fc2649 := certify 7 (factor 1 ml49939 (factor 1 ml20593 (factor 1 ml89 (factor 1 ml59 (factor 1 ml11 (factor 1 ml3 (factor 3 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift41 : ∃ r : ℕ, 1 ≤ r ∧ r < (41+1)^2 ∧ (Nat.factorial 41 + r).Prime := by
  have s0 : Nat.Prime 0x26594e873df786717bce788b9 := verifyPoint 51 0x0 0x169be97b4bed39d1e0750250c ml1425625340192329 (by decide +kernel)
  have s1 : Nat.Prime 0x13757bd919263b8497b83df822383b5 := verifyPoint 98 0x0 0x63988aa0f70e652f251853a6f26de8 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x16e39f2c684405d62f4a8a9e2cd7d2f74000000001 := verifyPoint 121 0x0 0x13995191835335c480d8b4dd6f14684d48116158a2 s1 (by decide +kernel)
  exact ⟨1, by decide, by decide, s2⟩

private theorem ml311 : Nat.Prime 0x137 := by norm_num

private theorem ml3943 : Nat.Prime 0xf67 := certify 3 (factor 1 ml73 (factor 3 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2294827 : Nat.Prime 0x23042b := certify 2 (factor 1 ml3943 (factor 1 ml97 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml809 : Nat.Prime 0x329 := by norm_num

private theorem ml1619 : Nat.Prime 0x653 := certify 2 (factor 1 ml809 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml6263 : Nat.Prime 0x1877 := certify 5 (factor 1 ml101 (factor 1 ml31 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1804883867 : Nat.Prime 0x6b94579b := certify 2 (factor 1 ml6263 (factor 1 ml1619 (factor 1 ml89 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1909008256133094260119 : Nat.Prime 0x677ccfbe9805013d97 := certify 6 (factor 1 ml1804883867 (factor 1 ml2294827 (factor 1 ml311 (factor 1 ml19 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift42 : ∃ r : ℕ, 1 ≤ r ∧ r < (42+1)^2 ∧ (Nat.factorial 42 + r).Prime := by
  have s0 : Nat.Prime 0x91b2bed70d7889397c4577b := verifyPoint 71 0x0 0x18f16d6b9996979cb17f323 ml1909008256133094260119 (by decide +kernel)
  have s1 : Nat.Prime 0x28b1ba668c5ca8d0efa84fca74bda89283 := verifyPoint 92 0x0 0x2953027ef8190661fb1eabc9a207abca4 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x3c1581d491b28f523c23abdf35b689c908000000061 := verifyPoint 134 0x0 0x1925ce5cd8415416af43b741baba729724a7ec8a3b7 s1 (by decide +kernel)
  exact ⟨97, by decide, by decide, s2⟩

private theorem ml113 : Nat.Prime 0x71 := by norm_num

private theorem ml2713 : Nat.Prime 0xa99 := certify 5 (factor 1 ml113 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml229 : Nat.Prime 0xe5 := by norm_num

private theorem ml24733 : Nat.Prime 0x609d := certify 2 (factor 1 ml229 (factor 3 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml148399 : Nat.Prime 0x243af := certify 3 (factor 1 ml24733 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml103 : Nat.Prime 0x67 := by norm_num

private theorem ml1871 : Nat.Prime 0x74f := certify 14 (factor 1 ml17 (factor 1 ml11 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml115627801 : Nat.Prime 0x6e45719 := certify 19 (factor 1 ml1871 (factor 1 ml103 (factor 2 ml5 (factor 1 ml3 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml173 : Nat.Prime 0xad := by norm_num

private theorem ml6079 : Nat.Prime 0x17bf := certify 17 (factor 1 ml1013 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml13331 : Nat.Prime 0x3413 := certify 2 (factor 1 ml43 (factor 1 ml31 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml6238909 : Nat.Prime 0x5f32bd := certify 6 (factor 1 ml13331 (factor 1 ml13 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml2503137635527 : Nat.Prime 0x246cea12cc7 := certify 3 (factor 1 ml6238909 (factor 1 ml6079 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml5196513731354053 : Nat.Prime 0x127633a3071dc5 := certify 17 (factor 1 ml2503137635527 (factor 1 ml173 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml37738072292230657995558650296067317 : Nat.Prime 0x744a1701b41fefa45c813575ae4f5 := certify 5 (factor 1 ml5196513731354053 (factor 1 ml115627801 (factor 1 ml148399 (factor 1 ml2713 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift43 : ∃ r : ℕ, 1 ≤ r ∧ r < (43+1)^2 ∧ (Nat.factorial 43 + r).Prime := by
  have s0 : Nat.Prime 0x2f353db3f08bc0ebffbc91b589a4eec1e5 := verifyPoint 115 0xb1234cf4051e9ea6b67d5477679c99543 0xad9b75e6f97de4b05f9d72cd652925436 ml37738072292230657995558650296067317 (by decide +kernel)
  have s1 : Nat.Prime 0x19744db39742d18676cc460c35f04325853354963d := verifyPoint 134 0x193891fd2d57e79fb2241fd312232f50dfdec1fcb6 0x136fe8e08f78bcc2d1f3d3c698deca883d67e0532a s0 (by decide +kernel)
  have s2 : Nat.Prime 0xa179cceb478fe12d019fdde7e05a924c458000000047 := verifyPoint 165 0x20aaabab756b279dc20682ad6720617872ec3bccfac6 0x3f415a575b39f08ce84a8ae4b09ef7a3575d0ba930ff s1 (by decide +kernel)
  exact ⟨71, by decide, by decide, s2⟩

private theorem ml331 : Nat.Prime 0x14b := by norm_num

private theorem ml25819 : Nat.Prime 0x64db := certify 3 (factor 1 ml331 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml5441 : Nat.Prime 0x1541 := certify 3 (factor 1 ml17 (factor 1 ml5 (factor 6 ml2 noFactors))) (by decide +kernel)

private theorem ml10883 : Nat.Prime 0x2a83 := certify 2 (factor 1 ml5441 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml2568389 : Nat.Prime 0x2730c5 := certify 2 (factor 1 ml10883 (factor 1 ml59 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml434484319592233 : Nat.Prime 0x18b2943879f29 := certify 5 (factor 1 ml2568389 (factor 1 ml25819 (factor 1 ml13 (factor 1 ml7 (factor 2 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift44 : ∃ r : ℕ, 1 ≤ r ∧ r < (44+1)^2 ∧ (Nat.factorial 44 + r).Prime := by
  have s0 : Nat.Prime 0x2d6f135f03f921a9c3ccac9 := verifyPoint 49 0x705a8c170d9f43bf109ce 0x1c2bf61a2938317b7315c48 ml434484319592233 (by decide +kernel)
  have s1 : Nat.Prime 0xdc453e5dff82cef95f3b7059555f0af41 := verifyPoint 90 0x1331c611882073c411589dcf9218eb718 0x8a05fff7252d7f6a5e28e5fe1abab8ba0 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x37114f977fe0b3be52785c1f18348b46a9 := verifyPoint 132 0x0 0x5d6c6d63299a505ff75d9049570ba74f5 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xa802db5e3fd92ea092169d68f6ac772145b3311d := verifyPoint 134 0x6b495f2a59763f8176b6189fbd846e518a142979 0xa25294a140a1e1a99db05a8996669dd842e9fa35 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x1bc0ef38704cbab3bc477a23da8f91251bf2000000002f := verifyPoint 160 0x11efdbad7831d7c7d38ebf00432523ee9ccb047dc0b000 0x1a1625804a07c794d6616f237dce8d2ec571f152a78656 s3 (by decide +kernel)
  exact ⟨47, by decide, by decide, s4⟩

private theorem ml379 : Nat.Prime 0x17b := by norm_num

private theorem ml1317031 : Nat.Prime 0x1418a7 := certify 6 (factor 1 ml307 (factor 1 ml13 (factor 1 ml11 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml1514585651 : Nat.Prime 0x5a46be33 := certify 6 (factor 1 ml1317031 (factor 1 ml23 (factor 2 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml3029171303 : Nat.Prime 0xb48d7c67 := certify 5 (factor 1 ml1514585651 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml7990469229905521 : Nat.Prime 0x1c634a18098671 := certify 17 (factor 1 ml3029171303 (factor 1 ml379 (factor 1 ml29 (factor 1 ml5 (factor 1 ml3 (factor 4 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift45 : ∃ r : ℕ, 1 ≤ r ∧ r < (45+1)^2 ∧ (Nat.factorial 45 + r).Prime := by
  have s0 : Nat.Prime 0x13a5e0a6174c823a7d3de9e0f := verifyPoint 53 0x0 0x11b21767d0bf228d6082d2673 ml7990469229905521 (by decide +kernel)
  have s1 : Nat.Prime 0x4aad76d7468dca6003b74d88d15 := verifyPoint 97 0x0 0x10343f4df93f8d34e8f87c81f97 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xaa7c9eecab30b5620203c0fafdb04789ce7 := verifyPoint 107 0xaa00e8a7a1eee8e9eb41ab737da824656cc 0x14f3dad5922429647f602017b39386a5277 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x4e0ea0cebbd7cd1981890784d6b3c8385e98a00000000ef := verifyPoint 140 0x867e0e463f558b486cafc335b7d05263a90d2339af469f 0xbfba3ee7c24ea317f19a5c5accc4537a3eba5908db9c49 s2 (by decide +kernel)
  exact ⟨239, by decide, by decide, s3⟩

private theorem ml719 : Nat.Prime 0x2cf := by norm_num

private theorem ml10067 : Nat.Prime 0x2753 := certify 2 (factor 1 ml719 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1423 : Nat.Prime 0x58f := certify 3 (factor 1 ml79 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1072943 : Nat.Prime 0x105f2f := certify 5 (factor 1 ml1423 (factor 1 ml29 (factor 1 ml13 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1361 : Nat.Prime 0x551 := certify 3 (factor 1 ml17 (factor 1 ml5 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml3495049 : Nat.Prime 0x355489 := certify 11 (factor 1 ml1361 (factor 1 ml107 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml73437969589 : Nat.Prime 0x11193e7cb5 := certify 7 (factor 1 ml3495049 (factor 1 ml103 (factor 1 ml17 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml24234529964371 : Nat.Prime 0x160a8a8cc153 := certify 2 (factor 1 ml73437969589 (factor 1 ml11 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml9423534415594312805693437 : Nat.Prime 0x7cb82d304ede0076cb7fd := certify 2 (factor 1 ml24234529964371 (factor 1 ml1072943 (factor 1 ml10067 (factor 2 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift46 : ∃ r : ℕ, 1 ≤ r ∧ r < (46+1)^2 ∧ (Nat.factorial 46 + r).Prime := by
  have s0 : Nat.Prime 0x1984d13200250e07ba7ccccd20db9 := verifyPoint 83 0x0 0xb9c8369f4fc9b020a93bb8b87729 ml9423534415594312805693437 (by decide +kernel)
  have s1 : Nat.Prime 0x4c8e7396006f2a5a4a79a5de24ffd := verifyPoint 113 0x0 0x9b79172e6eed04fcaab2565138ce s0 (by decide +kernel)
  have s2 : Nat.Prime 0x2e71982bf130d08a87792e2552a0a22eb75 := verifyPoint 115 0x0 0x1193f5217548967fbaea372c97b5f30d165 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x19cbb7b4e8064cd3f11481f633944349d05859 := verifyPoint 138 0x0 0xc5a087fdb2f404abcf775ac028838795a94ad s2 (by decide +kernel)
  have s4 : Nat.Prime 0xe06a0e525c0c6da95469f59de944dfa20ff6cc0000000065 := verifyPoint 149 0x8fe0fbc0f963b29473967782fd3df5c9ff6da2c022099c84 0x634aa7a4c5edfa3a1700852b64f2cd5e8639d066cd800bff s3 (by decide +kernel)
  exact ⟨101, by decide, by decide, s4⟩

private theorem ml227 : Nat.Prime 0xe3 := by norm_num

private theorem ml277 : Nat.Prime 0x115 := by norm_num

private theorem ml191780951 : Nat.Prime 0xb6e5857 := certify 13 (factor 1 ml277 (factor 1 ml227 (factor 1 ml61 (factor 2 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml257 : Nat.Prime 0x101 := by norm_num

private theorem ml1031 : Nat.Prime 0x407 := certify 14 (factor 1 ml103 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml4231 : Nat.Prime 0x1087 := certify 3 (factor 1 ml47 (factor 1 ml5 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml87443879407 : Nat.Prime 0x145c0fb5ef := certify 5 (factor 1 ml4231 (factor 1 ml1031 (factor 1 ml257 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml503102110554113281711 : Nat.Prime 0x1b45f1bfffef398eaf := certify 11 (factor 1 ml87443879407 (factor 1 ml191780951 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift47 : ∃ r : ℕ, 1 ≤ r ∧ r < (47+1)^2 ∧ (Nat.factorial 47 + r).Prime := by
  have s0 : Nat.Prime 0x1a4363031136f9066ef97bec07 := verifyPoint 69 0x0 0x30aa97b8d81178b177874044a ml503102110554113281711 (by decide +kernel)
  have s1 : Nat.Prime 0x94f7d9cb95d4dfdbcffa964d954afb := verifyPoint 101 0x51063d5cb36c0d0a4d489d6d19822a 0x67c059c411edde85408d3f4cef8ee1 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x1a52642470ac820aac8d667420850c256860d458f5 := verifyPoint 120 0x0 0x10800bae990ea8f3c21ec81e29e8fbd5d746b7a0b s1 (by decide +kernel)
  have s3 : Nat.Prime 0x293378a11ee64822167f7417fdd3a50ec0ee4f7400000000e9 := verifyPoint 165 0xbe0066e5f410c5ac91009c740f2e6108ad373d3b2f82dcbcd 0x189b1d88ea129b6a311112e5ec4c057362ee23db9696368464 s2 (by decide +kernel)
  exact ⟨233, by decide, by decide, s3⟩

private theorem ml2753 : Nat.Prime 0xac1 := certify 3 (factor 1 ml43 (factor 6 ml2 noFactors)) (by decide +kernel)

private theorem ml5507 : Nat.Prime 0x1583 := certify 2 (factor 1 ml2753 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml5683 : Nat.Prime 0x1633 := certify 2 (factor 1 ml947 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2727841 : Nat.Prime 0x299fa1 := certify 22 (factor 1 ml5683 (factor 1 ml5 (factor 1 ml3 (factor 5 ml2 noFactors)))) (by decide +kernel)

private theorem ml1117 : Nat.Prime 0x45d := certify 2 (factor 1 ml31 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml11171 : Nat.Prime 0x2ba3 := certify 2 (factor 1 ml1117 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml22343 : Nat.Prime 0x5747 := certify 5 (factor 1 ml11171 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml515318953 : Nat.Prime 0x1eb724a9 := certify 5 (factor 1 ml22343 (factor 2 ml31 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml297867235772823240137659 : Nat.Prime 0x3f136a4aff2160375bbb := certify 3 (factor 1 ml515318953 (factor 1 ml2727841 (factor 1 ml5507 (factor 1 ml53 (factor 2 ml11 (factor 1 ml3 (factor 1 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift48 : ∃ r : ℕ, 1 ≤ r ∧ r < (48+1)^2 ∧ (Nat.factorial 48 + r).Prime := by
  have s0 : Nat.Prime 0x27976e1a41f9c13845b17867d7f := verifyPoint 78 0x0 0x5d381602f4efd6c8b0b78ff0d3 ml297867235772823240137659 (by decide +kernel)
  have s1 : Nat.Prime 0x661c4db738a864a56357f4e6ab8bc3 := verifyPoint 106 0x0 0x284b953196b56df840306ffab430f s0 (by decide +kernel)
  have s2 : Nat.Prime 0x2c2d24bb517a1232eda9fb34df3e391967 := verifyPoint 119 0x0 0x81ab5172cd96d338e27e25839623a4870 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xb4d138c52815bad41dc3ace4e399c1de4ed3cd2cdc9 := verifyPoint 134 0x9485ce37e82a0b9329b8dce24ac5283671a15e88be1 0x1aa34688844b8c59bd3d18d5ce034f0d24a5c2b74aa s2 (by decide +kernel)
  have s4 : Nat.Prime 0x169a2718a502b75a83b875eee15f88e0e7030608af81 := verifyPoint 172 0x11247934462747dc6039c1c4529b3fa788963f246c10 0x18bdbae54ad1488922dae04044e38d2f36770ef8510 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x8863c44a54a20944b4681f34f59922332cfc44f3291cf96e1 := verifyPoint 173 0x5a618ad41b8e2aebf33ee65084ed0163860db7a0e46d7586f 0xa39f3773bcae660d9de86efdc7f3502496f8a0b8f348907c s4 (by decide +kernel)
  have s6 : Nat.Prime 0x7b9a69e35cb2d866437e5c47f97aef2c42caee5c00000000035 := verifyPoint 196 0x1608e598fb53040c13c5d007e58cd8ec0168847d675deb3b71f 0x315c836a018e1f68e0041dc9a78628b2ab07b69339344de859 s5 (by decide +kernel)
  exact ⟨53, by decide, by decide, s6⟩

private theorem ml9697 : Nat.Prime 0x25e1 := certify 10 (factor 1 ml101 (factor 1 ml3 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml211 : Nat.Prime 0xd3 := by norm_num

private theorem ml12043 : Nat.Prime 0x2f0b := certify 2 (factor 1 ml223 (factor 3 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml10164293 : Nat.Prime 0x9b1845 := certify 2 (factor 1 ml12043 (factor 1 ml211 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml30160323661627 : Nat.Prime 0x1b6e3f60cf3b := certify 2 (factor 1 ml10164293 (factor 1 ml9697 (factor 1 ml17 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1085771651818573 : Nat.Prime 0x3db80e99d244d := certify 2 (factor 1 ml30160323661627 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml17544614959374702792181 : Nat.Prime 0x3b718718e328594cdf5 := certify 10 (factor 1 ml1085771651818573 (factor 1 ml487 (factor 1 ml79 (factor 1 ml7 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift49 : ∃ r : ℕ, 1 ≤ r ∧ r < (49+1)^2 ∧ (Nat.factorial 49 + r).Prime := by
  have s0 : Nat.Prime 0x9e3869f76de949b63ffa5b0224c44309 := verifyPoint 74 0x61f0e6407f82a75003b17d1b615a72f5 0x3dc7015231fe97bc874f27f3f46f91a7 ml17544614959374702792181 (by decide +kernel)
  have s1 : Nat.Prime 0x4210357ef26e26d4abba4cab98455bdd802e2e61 := verifyPoint 128 0x1d22d6b290d4809480069f61ae49933494172d4f 0x7795719719750efde912a35ccd0896081c2874f s0 (by decide +kernel)
  have s2 : Nat.Prime 0x17ffe36f1e12041b4262a6fd4b94dd55d357e461df := verifyPoint 159 0x0 0xee259913575d426f348acf06e663df8aabb022727 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3f16d0b6b7509e74327329c4bcba93ad3e2df1c07e919c3d5c5b := verifyPoint 165 0x0 0x386449f4f2cfbe114ee251a3b58a39262d18f167fec9fa2b22b8 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x17a88e4484be3b6b92eb2fa9c6c087c778c8d79f9c00000000053 := verifyPoint 206 0x8c329eea9f9608352767741fd4990e94e70d42f8f2097019ab53 0x67347f94dab878df0a8a05075c4b198f26e6f43b65236c2eb0ea s3 (by decide +kernel)
  exact ⟨83, by decide, by decide, s4⟩

private theorem ml47129 : Nat.Prime 0xb819 := certify 3 (factor 1 ml137 (factor 1 ml43 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml2356451 : Nat.Prime 0x23f4e3 := certify 2 (factor 1 ml47129 (factor 2 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2773990552691 : Nat.Prime 0x285deb8b473 := certify 2 (factor 1 ml2356451 (factor 1 ml251 (factor 1 ml67 (factor 1 ml7 (factor 1 ml5 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml5547981105383 : Nat.Prime 0x50bbd7168e7 := certify 5 (factor 1 ml2773990552691 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml18374913421028497 : Nat.Prime 0x4147e2eb3d2c91 := certify 5 (factor 1 ml5547981105383 (factor 1 ml23 (factor 2 ml3 (factor 4 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift50 : ∃ r : ℕ, 1 ≤ r ∧ r < (50+1)^2 ∧ (Nat.factorial 50 + r).Prime := by
  have s0 : Nat.Prime 0x677d26df2eb5fb94376cfd := verifyPoint 55 0x0 0x24ab8bc5c8e3a535f5b847 ml18374913421028497 (by decide +kernel)
  have s1 : Nat.Prime 0x3413324f28de9ade842e8519bc447bb67c299 := verifyPoint 87 0x0 0x2aa6146f03ff3425c8e4f103e05f672cc6f4c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x15b323cdc66aca8ecb1ab4636967202af77c0f761 := verifyPoint 146 0x0 0x8f4f4cc9315915b9907c6c7d944b50d93631ba49 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xce98fc9f8eacce671ce76bacc8a803997ddc1f47c165f7 := verifyPoint 161 0x0 0xca5d57c9910242c6ba0b27520f688870dc26a11eb38c95 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2fedf5fb74358f1263f0a036e65dcd7f2419aeb36f37908245 := verifyPoint 184 0x0 0x330b43e0bf0f533111044e56c107593c37ebc944d812f1393 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1169725c593774f9ae4e6a33f12cd13bfcc686ddc2214700e529 := verifyPoint 198 0x0 0x84365f5bd871d12c3b37febcf715331fbc6c7e1f69d8e3cfcdd s4 (by decide +kernel)
  have s6 : Nat.Prime 0x49eebc961ed279b02b1ef4f28d19a84f5973a1d2c780000000003d := verifyPoint 205 0x0 0x2b09ed612e1d3758bd3b07bd4ebe4b812a5c8a66e686fd4253684a s5 (by decide +kernel)
  exact ⟨61, by decide, by decide, s6⟩

private theorem ml439 : Nat.Prime 0x1b7 := by norm_num

private theorem ml956143 : Nat.Prime 0xe96ef := certify 6 (factor 1 ml439 (factor 2 ml11 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml665475529 : Nat.Prime 0x27aa59c9 := certify 7 (factor 1 ml956143 (factor 1 ml29 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml169243 : Nat.Prime 0x2951b := certify 2 (factor 1 ml421 (factor 1 ml67 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml909850369 : Nat.Prime 0x363b3701 := certify 11 (factor 1 ml169243 (factor 1 ml7 (factor 1 ml3 (factor 8 ml2 noFactors)))) (by decide +kernel)

private theorem ml3639401477 : Nat.Prime 0xd8ecdc05 := certify 2 (factor 1 ml909850369 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml4843865246299912667 : Nat.Prime 0x4338ddc71190f9db := certify 2 (factor 1 ml3639401477 (factor 1 ml665475529 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml96877304925998253341 : Nat.Prime 0x54071538d5f53851d := certify 2 (factor 1 ml4843865246299912667 (factor 1 ml5 (factor 2 ml2 noFactors))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift51 : ∃ r : ℕ, 1 ≤ r ∧ r < (51+1)^2 ∧ (Nat.factorial 51 + r).Prime := by
  have s0 : Nat.Prime 0x92f204e2b2f2029a6562205621 := verifyPoint 67 0x3a53580b0fc5c5bad07b9a7cba 0x4dea5ef93ee186676e66eab9e8 ml96877304925998253341 (by decide +kernel)
  have s1 : Nat.Prime 0x1b3f4ca68610e16e4e7396f77d097314a89 := verifyPoint 104 0x10651fa7d8b0991aea53d756422b5ea75e0 0xea4ec661dbbbe457d55d3c3722d04bc832 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x1f594617ed69dec929ad5a9fa342fc11238c9489db3 := verifyPoint 137 0x7deb5c625e3bd1ca8d93c360e54e4fa98de3c08e41 0x19df8310b01575b15c04195588c58d0a99d247f1799 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x455dd41f35ef815d72de7c42c1aa453de3e0db086d6e03b := verifyPoint 169 0x26ed25c0395b1a713b027368e50e5e450f15922488f76d2 0xea74cf993010753a7a1349749e975564bd4dc26deaf533 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xeba8f91e823ee3e18972acc521c1c87ced2093cfdbe80000000010f := verifyPoint 187 0xe7cca50c51d1276ad744b7a5745304296fa4e5163e548849353c14 0xe8190325ee16e18f87ff2e7690e5ecccf8408c253c9ec75ea3cc197 s3 (by decide +kernel)
  exact ⟨271, by decide, by decide, s4⟩

private theorem ml2417 : Nat.Prime 0x971 := certify 3 (factor 1 ml151 (factor 4 ml2 noFactors)) (by decide +kernel)

private theorem ml3527 : Nat.Prime 0xdc7 := certify 5 (factor 1 ml43 (factor 1 ml41 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml63487 : Nat.Prime 0xf7ff := certify 3 (factor 1 ml3527 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml30119 : Nat.Prime 0x75a7 := certify 11 (factor 2 ml37 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml40901603 : Nat.Prime 0x2701be3 := certify 2 (factor 1 ml30119 (factor 1 ml97 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml30267186221 : Nat.Prime 0x70c109c2d := certify 2 (factor 1 ml40901603 (factor 1 ml37 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml363206234653 : Nat.Prime 0x5490c7521d := certify 2 (factor 1 ml30267186221 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml276763150805587 : Nat.Prime 0xfbb6f14a6a53 := certify 2 (factor 1 ml363206234653 (factor 1 ml127 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1274063214873138828521191 : Nat.Prime 0x10dcb1af322e75181aee7 := certify 3 (factor 1 ml276763150805587 (factor 1 ml63487 (factor 1 ml2417 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift52 : ∃ r : ℕ, 1 ≤ r ∧ r < (52+1)^2 ∧ (Nat.factorial 52 + r).Prime := by
  have s0 : Nat.Prime 0x14cfbcbb151c8815ae2603516aed := verifyPoint 81 0x0 0x132d6bef3a1f05645d6a04de4655 ml1274063214873138828521191 (by decide +kernel)
  have s1 : Nat.Prime 0x41207151d0c315418f95a4fc30310961b0ba65d0f := verifyPoint 109 0x0 0x3751a3e1913c93b03441c482b7f29967c6bc2e26d s0 (by decide +kernel)
  have s2 : Nat.Prime 0xae171bb491ff110442c29d858636c50ddb0d1b18e6f21965826f1 := verifyPoint 163 0x90621ba8816c0071320b641fb208ab32bc2b8330ca7eec5506ce0 0x6554ec643f763d9f509ca7f9c21787b392b7e5ce89261205e26ce s1 (by decide +kernel)
  have s3 : Nat.Prime 0x2fde529a3274c649cfeb4b180adb5cb9602a9e0638ab2000000000035 := verifyPoint 212 0x17e2b165ef32a046386dfee31d1fa68f608037d963fa1dc7bb776e9f8 0x226ba0184c5c946f8f86d1d4550b713720660bb4ee96bf8ab587770f4 s2 (by decide +kernel)
  exact ⟨53, by decide, by decide, s3⟩

private theorem ml139 : Nat.Prime 0x8b := by norm_num

private theorem ml233 : Nat.Prime 0xe9 := by norm_num

private theorem ml943651 : Nat.Prime 0xe6623 := certify 2 (factor 1 ml233 (factor 2 ml5 (factor 4 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml16985719 : Nat.Prime 0x1032e77 := certify 3 (factor 1 ml943651 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml16306290241 : Nat.Prime 0x3cbee3e41 := certify 7 (factor 1 ml16985719 (factor 1 ml5 (factor 1 ml3 (factor 6 ml2 noFactors)))) (by decide +kernel)

private theorem ml451878613068703675669 : Nat.Prime 0x187f13546e34453515 := certify 2 (factor 1 ml16306290241 (factor 1 ml587 (factor 1 ml139 (factor 1 ml83 (factor 1 ml31 (factor 1 ml11 (factor 1 ml3 (factor 2 ml2 noFactors)))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift53 : ∃ r : ℕ, 1 ≤ r ∧ r < (53+1)^2 ∧ (Nat.factorial 53 + r).Prime := by
  have s0 : Nat.Prime 0xf5763b14b4fd3003bc359cd := verifyPoint 69 0x0 0xdbca86c984862bf203909ee ml451878613068703675669 (by decide +kernel)
  have s1 : Nat.Prime 0x7c02861a89ac3e980ab9fc5353664f7b := verifyPoint 92 0x0 0x742c95163a606751281bc8eedc82161a s0 (by decide +kernel)
  have s2 : Nat.Prime 0x33091de68de695e69bc54bf061b0ace60101 := verifyPoint 127 0x0 0x2e107a039c4b12a0d92f8c9c6a0087e5ec5d s1 (by decide +kernel)
  have s3 : Nat.Prime 0xf73387e63fcba31fa6543ee1b7608deafef9213ffaf := verifyPoint 142 0x4113f956eebd9b3127cf144cc5da85d1b86310f0481 0xa3514b8efc633b793d2ec29617f0033d334b57c0e4e s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2aef3942c28d23cfb88afe68abfbc4f8b61d1e3717f077255 := verifyPoint 172 0x0 0x26f8ee94d4230ceb53eefd29a3318c05c2acbedbfbbbdbab7 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xabbce50b0a348f3ee22bf9a3007dc0a9e99dbe25adbef6003 := verifyPoint 194 0x0 0x37f64a3660dadf292c48bf9bdfb9f9d2d86a84d81c89ce118 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x78e70e1ac2a23a6c1c07475131f94f13ab9fbd8198f4a3f252613 := verifyPoint 196 0x0 0x5f3ecf709c4dbf681cf9f2c6448d7e983c30ad299af0b8beca3ea s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2d56a54a08fcd5e88a82babe72b026a09e1034f497cd8f1a9f1273 := verifyPoint 211 0x20b9a936667474d204275982c1368982ad114db645adc6d0dc1e46 0x1bbcd898b4819d134372aee5bc588caa8e0d48741a881ecceaa611 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x9e90719ec722d0d480bb68bfa3f6a3260e8d2b749bb6da000000000047 := verifyPoint 214 0x825bf724ee614a0e10542bc36d84ef9ef8e8df93bad4d763177236f266 0x8e03362d2d1817374c665d31ff3bfa5f257c0cbd3f4a1427eeff2fadf1 s7 (by decide +kernel)
  exact ⟨71, by decide, by decide, s8⟩

private theorem ml23311 : Nat.Prime 0x5b0f := certify 3 (factor 1 ml37 (factor 1 ml7 (factor 1 ml5 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml202525969 : Nat.Prime 0xc124d11 := certify 22 (factor 1 ml23311 (factor 1 ml181 (factor 1 ml3 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml7129 : Nat.Prime 0x1bd9 := certify 7 (factor 1 ml11 (factor 4 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml85549 : Nat.Prime 0x14e2d := certify 2 (factor 1 ml7129 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml342197 : Nat.Prime 0x538b5 := certify 2 (factor 1 ml85549 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml27221086957 : Nat.Prime 0x65680d2ed := certify 6 (factor 1 ml342197 (factor 1 ml947 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml33077862079198117999 : Nat.Prime 0x1cb0c2c4e97f7c06f := certify 3 (factor 1 ml27221086957 (factor 1 ml202525969 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml13087851533152160952428333 : Nat.Prime 0xad375da6ff0961399272d := certify 2 (factor 1 ml33077862079198117999 (factor 1 ml1087 (factor 1 ml13 (factor 1 ml7 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift54 : ∃ r : ℕ, 1 ≤ r ∧ r < (54+1)^2 ∧ (Nat.factorial 54 + r).Prime := by
  have s0 : Nat.Prime 0x69a0e3c057ae738cc528874b47cc7539 := verifyPoint 84 0x124a3c6634f4dcbbc723ef02ce050516 0x46bedaa4a5069221c0f65f7ee83995fe ml13087851533152160952428333 (by decide +kernel)
  have s1 : Nat.Prime 0x10f8a675486099d3fb4b347aeabc1b2bd1c0e4b563d := verifyPoint 127 0xf7d5910be41838ca8cf3a1a9011204701700a2d437 0x7a325963820a1e6e43ce4591ddf51d4f67ce525e7e s0 (by decide +kernel)
  have s2 : Nat.Prime 0x9adceeee34717bae550e4061fbc73f3bc4d8963ece6d := verifyPoint 169 0x78d88db1327f57e8f3d853bdd909569c148dfca4b745 0x1c9e25100fb459a46a2c963a17ac56e1015403015b06 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1bb80fea149ab2d7eb57018f7115a06523e6be297c015f2b4b56119 := verifyPoint 176 0x16a2c427f57484424002ca00b6564f6885a92cf310a1d6235543b9e 0x185c0d19e43f986c0b8f94aa63f759ab93db6a0d0c30e1f924f01cc s2 (by decide +kernel)
  have s4 : Nat.Prime 0x217277f77e01580cd32788186c96066a0711c72a98d891fc0000000000df := verifyPoint 217 0x2047c39a09c882685a177f4d101e803430536ab35c2c5384044b65cd531b 0x18e371def316e7971ea1afc4bd441ef79e0f0365f7b45e19e234d8cd7c24 s3 (by decide +kernel)
  exact ⟨223, by decide, by decide, s4⟩

private theorem ml86113 : Nat.Prime 0x15061 := certify 5 (factor 1 ml23 (factor 1 ml13 (factor 2 ml3 (factor 5 ml2 noFactors)))) (by decide +kernel)

private theorem ml714087067 : Nat.Prime 0x2a901a9b := certify 3 (factor 1 ml619 (factor 1 ml227 (factor 2 ml11 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml577 : Nat.Prime 0x241 := by norm_num

private theorem ml1163 : Nat.Prime 0x48b := certify 5 (factor 1 ml83 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml29295402457 : Nat.Prime 0x6d2245dd9 := certify 7 (factor 1 ml1163 (factor 1 ml577 (factor 1 ml107 (factor 1 ml17 (factor 1 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

private theorem ml28823010389709647232047153 : Nat.Prime 0x17d782862bbafcdb171831 := certify 3 (factor 1 ml29295402457 (factor 1 ml714087067 (factor 1 ml86113 (factor 4 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift55 : ∃ r : ℕ, 1 ≤ r ∧ r < (55+1)^2 ∧ (Nat.factorial 55 + r).Prime := by
  have s0 : Nat.Prime 0x9e8b6b26b037f81bdb419eeb95d := verifyPoint 85 0x6244515a3ccc25599478a990cf9 0x5976824326c69f7fc247636dfee ml28823010389709647232047153 (by decide +kernel)
  have s1 : Nat.Prime 0x3070c35cd69f9c9b6be8d59288605ad235c6c569 := verifyPoint 108 0xdf169dcb84c5d977d9a9785c097b6b0666f3d15 0x1f4d189c985b9bd2d223abd8735af654d425a905 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x464b8c9bed1dbe521a12ebee14b607e5f1b69d9f60628fd := verifyPoint 158 0x0 0x370d9253d4fe93eeea48d06f215e312f3158c0960e8969e s1 (by decide +kernel)
  have s3 : Nat.Prime 0x216cf60351d2684a2fa867fba77be2145f62a2ad34e93be300c5db0c5 := verifyPoint 187 0x0 0xf526b88be52b5e3e2de8e8be8684c076f290a2f7417da5fe1fe3c09e s2 (by decide +kernel)
  have s4 : Nat.Prime 0x72f97c62c1249eac15d7e3d3f543b60c784d1ca26d6875d24000000000047 := verifyPoint 226 0x38ae6fd6e928efdd5ffb3ca8abc13c01bf54a13a09946051fa8532aabe4b6 0x19c538bbd6a249e957999b1c06515aa47c51657c9c2931b97689f4b84c8fa s3 (by decide +kernel)
  exact ⟨71, by decide, by decide, s4⟩

private theorem ml149 : Nat.Prime 0x95 := by norm_num

private theorem ml306941 : Nat.Prime 0x4aefd := certify 2 (factor 1 ml149 (factor 1 ml103 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml613883 : Nat.Prime 0x95dfb := certify 2 (factor 1 ml306941 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml787 : Nat.Prime 0x313 := by norm_num

private theorem ml5591 : Nat.Prime 0x15d7 := certify 11 (factor 1 ml43 (factor 1 ml13 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml721619189 : Nat.Prime 0x2b0308f5 := certify 2 (factor 1 ml5591 (factor 1 ml787 (factor 1 ml41 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml2657938515605323 : Nat.Prime 0x97161890eb74b := certify 3 (factor 1 ml721619189 (factor 1 ml613883 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift56 : ∃ r : ℕ, 1 ≤ r ∧ r < (56+1)^2 ∧ (Nat.factorial 56 + r).Prime := by
  have s0 : Nat.Prime 0xeb37653b0b539011eeb4162ff := verifyPoint 52 0x0 0x4260cca672bf2b206dfc98109 ml2657938515605323 (by decide +kernel)
  have s1 : Nat.Prime 0x3ce43bb62a0cd8706a7f910ca2b82d47623 := verifyPoint 100 0x0 0x20cd99a8bf63bd5efead9e1b1de399e1598 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x7f55584a6850a4052d14fa64a97cb844b14179711 := verifyPoint 138 0x0 0x340153d894c648b368e64d2ff3a405bf491df071d s1 (by decide +kernel)
  have s3 : Nat.Prime 0xf3b95afe6baa59f1e84a2eedcfda18cf5e339cc9ef9 := verifyPoint 163 0x19adfb0e91134fdd4107040974157a2057aed86ef71 0x35a12a9fc11dd34c77a5d6d5da061d5e96790bb2d6c s2 (by decide +kernel)
  have s4 : Nat.Prime 0x5d4fee78a19246e2f4005bdfde98ee1eebaefb8108221281 := verifyPoint 172 0xc56ce3834e120a3d9c69d0d958179132eb6ee6bd9d40d20 0x38c2e538c282061d5ffd0d0d15682a65360931291156d61c s3 (by decide +kernel)
  have s5 : Nat.Prime 0x20c90b215c03ab1e323b26c7b99bebfd76c6284d965644eb0d85b := verifyPoint 191 0x200207df22a17c360938f2bc792970afa717e34273e40178c485d 0x4b3d8899980f07e8cf6c0cc2c92482e2c91e643b7a2f4978596d s4 (by decide +kernel)
  have s6 : Nat.Prime 0x192693359a4002b5a4c739d65da6cfd2ba50de4387eed9c5fe0000000000095 := verifyPoint 210 0x54b8917e43030e5560360b8c54e3a4a5fa6c5bf0cd7d74997c91bd4d3bec96 0xa74a495275813edc819353bb62b81c26688c8f0c1c7acb643acac930fac14d s5 (by decide +kernel)
  exact ⟨149, by decide, by decide, s6⟩

private theorem ml953 : Nat.Prime 0x3b9 := by norm_num

private theorem ml263 : Nat.Prime 0x107 := by norm_num

private theorem ml1579 : Nat.Prime 0x62b := certify 3 (factor 1 ml263 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml32377 : Nat.Prime 0x7e79 := certify 5 (factor 1 ml71 (factor 1 ml19 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml256821773693699671 : Nat.Prime 0x3906a0adf994657 := certify 3 (factor 1 ml32377 (factor 1 ml1579 (factor 1 ml953 (factor 1 ml83 (factor 1 ml73 (factor 1 ml29 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift57 : ∃ r : ℕ, 1 ≤ r ∧ r < (57+1)^2 ∧ (Nat.factorial 57 + r).Prime := by
  have s0 : Nat.Prime 0x33eadc02041312526a806a45f09f := verifyPoint 58 0x0 0xdc02863ad8a6b994da242f76438 ml256821773693699671 (by decide +kernel)
  have s1 : Nat.Prime 0x1bc4f525dfabe42452eca40a267929ed39f0f := verifyPoint 110 0x0 0x11ccd098e054d1241fe974fb2af1416d6fc62 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x8cbc709e68a5f945ee83a6e743c18ef29d43fbbb372b9 := verifyPoint 145 0x0 0x2cac73cb817e2b78adbb0883c9c05c241ce50c130cfcc s1 (by decide +kernel)
  have s3 : Nat.Prime 0x370bc048654c52c4732f2c2aa5c2148dfa13f6aac0895fd59 := verifyPoint 180 0x0 0x733ed3af603ff78c548be99bcc6fe863982cc27b3cf4a002 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x274e64ca3defcdf7a1aef093d7b7bfbfd00604cbc83fc3b4207e6ad := verifyPoint 194 0x0 0x13e1450e238d5c19f1841883a4dcd0e9430cf457750b0d5ab6cd555 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x6b78fc4c5c8c2da1dd4524c8bbb11931120a138ec401f1022016761eb7c1 := verifyPoint 218 0x363bc32a6c5c739980a1644ca58d2621721e1cd366c5064675165b6b2bf 0x3e80002737edac5a08074716760d471d057ace6ab913bdd0f11fa2838a57 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x59996c6ef58409a71b05be0bada2445eb7c017d09442e7d158e000000000006b := verifyPoint 239 0x1bb4ef98b822b34516e4f73837ac1258a2d189944206f7399b95f4a47680d380 0x3aa5e415a50152637368a8baa27453a9f6703a522e32417defe34b113b556ea9 s5 (by decide +kernel)
  exact ⟨107, by decide, by decide, s6⟩

private theorem ml239 : Nat.Prime 0xef := by norm_num

private theorem ml983 : Nat.Prime 0x3d7 := by norm_num

private theorem ml1531 : Nat.Prime 0x5fb := certify 2 (factor 1 ml17 (factor 1 ml5 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml53233904957 : Nat.Prime 0xc64fced3d := certify 2 (factor 1 ml1531 (factor 1 ml983 (factor 1 ml239 (factor 1 ml37 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml18951270164693 : Nat.Prime 0x113c6fb9e8d5 := certify 2 (factor 1 ml53233904957 (factor 1 ml89 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml37902540329387 : Nat.Prime 0x2278df73d1ab := certify 2 (factor 1 ml18951270164693 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml682245725928967 : Nat.Prime 0x26c7fb624be07 := certify 3 (factor 1 ml37902540329387 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml20221763316534581881 : Nat.Prime 0x118a22298ce119a79 := certify 11 (factor 1 ml682245725928967 (factor 1 ml19 (factor 1 ml13 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift58 : ∃ r : ℕ, 1 ≤ r ∧ r < (58+1)^2 ∧ (Nat.factorial 58 + r).Prime := by
  have s0 : Nat.Prime 0x2fd3fa2dfcf1b4c499a9cd2fab0f := verifyPoint 65 0x0 0x226b87588cd1dbc1e1c07ce1cb2 ml20221763316534581881 (by decide +kernel)
  have s1 : Nat.Prime 0x283cf30db51c6faeec0323d25ca438908f := verifyPoint 110 0x0 0xf54d7f69410af24fe24d36fc0482f183e s0 (by decide +kernel)
  have s2 : Nat.Prime 0x48ea6c6765a292d0cfeb8719bce190910e9fee5 := verifyPoint 134 0x0 0x42c51b99e7bd8171861b34352d3d170e28f1b6 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x329934ccaa9c5bf3084ba8a7b6e1c59c57f236f5f196f := verifyPoint 155 0x0 0x234cac50f0986507d53b9ec48103b7d70077e7a2d86a s2 (by decide +kernel)
  have s4 : Nat.Prime 0xc19af8e7f1fb414f9dc8c67696509dc25ed296b22feb4bad5 := verifyPoint 178 0x0 0x8b4524f11aecc2e00f98656e6f8741239f0de1acee2ffcfe3 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x18d5027a4b0d2bf9d3ac891d9c6b5cc2850bff50a2c41417f8945df := verifyPoint 196 0x0 0xca018b8261c88d0819df86bf8ddb20a029afc0b4d2e7ae5091cf77 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x2ac6f144ab49b0c15da438340275254fa39dc315fa3c89414a728482b := verifyPoint 217 0x0 0x15b7cad767d96d4be84c2c55740f3df80ba612ad1f7eeaddd9a3ff4d5 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xa1b261cb6e6b1b76db639846706e297e7c384795581c159f0171742338531 := verifyPoint 226 0x0 0x5f66c3288621b1bea5a9e9388cbcb49ebcfacf467dd80bea6018b545cda89 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x144cc291239fea2fdc1f4d0ea556c37d75a18565419728856e22c000000000011b := verifyPoint 244 0x0 0x80d3892414f46667904bc19521098373ec98a12c8a802b0618efc05086e5a68aa s7 (by decide +kernel)
  exact ⟨283, by decide, by decide, s8⟩

private theorem ml6791 : Nat.Prime 0x1a87 := certify 7 (factor 1 ml97 (factor 1 ml7 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml110183 : Nat.Prime 0x1ae67 := certify 5 (factor 1 ml619 (factor 1 ml89 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml443 : Nat.Prime 0x1bb := by norm_num

private theorem ml13291 : Nat.Prime 0x33eb := certify 2 (factor 1 ml443 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1674667 : Nat.Prime 0x198dab := certify 5 (factor 1 ml13291 (factor 1 ml7 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml247850717 : Nat.Prime 0xec5e6dd := certify 2 (factor 1 ml1674667 (factor 1 ml37 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml670914922301856643430671 : Nat.Prime 0x8e125eedc5ef36b2390f := certify 7 (factor 1 ml247850717 (factor 1 ml110183 (factor 1 ml6791 (factor 1 ml107 (factor 1 ml23 (factor 2 ml7 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift59 : ∃ r : ℕ, 1 ≤ r ∧ r < (59+1)^2 ∧ (Nat.factorial 59 + r).Prime := by
  have s0 : Nat.Prime 0x30fe0cb778b0d5a7bb415d94ef78c4f70455 := verifyPoint 80 0x0 0x1de91ff8ce283b416d82505e3457750f1894 ml670914922301856643430671 (by decide +kernel)
  have s1 : Nat.Prime 0xfc0af76bdfe5bb27e6380a0c1baac5fa946985 := verifyPoint 142 0x0 0xe1fc9ad05321751e0ef4cbed57107ae6257969 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x569a347e8b4dfc34e9f2a4fd3cb40a25406412c4938d := verifyPoint 152 0x30cc507dcbdc1454a8fffa3ca5c3f27c6e8a5820a82d 0x276e699e89524104d1f039f7b1763d4f1e0f2400169d s1 (by decide +kernel)
  have s3 : Nat.Prime 0xc4355eeeb39caf67e209bdd33c858d0960c4feb2547249 := verifyPoint 175 0x63ac9451d0bf063af48ad13717bd38fe7aa2cccec477f 0x2f64caeba886d42c158849553d8e5418c552128996a201 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x202906a0ddfc2d38b9f3d7566707b52d1d0577f8a63f9a744d71 := verifyPoint 184 0x1eb04e548b1d89b607133e0c19104b08dc58dcb4efe6c7cabac 0x2477e10ed9a3e650505b8b542bcf0c56c3de88e861f36a3c295 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x11c6e5613d832cae79b33c54b29554c49ecf81f05c9de686a1673f4f4f54793 := verifyPoint 206 0x0 0xeaa100b7824d9e4d69892d57496cd5416825809d4c743d77ac6e7a7fa32beb s4 (by decide +kernel)
  have s6 : Nat.Prime 0x4adb0d77335daf907bb36c2601aff0dea1c39be561dd656c0620240000000000125 := verifyPoint 249 0x319212a601578e8d239d088ac49105e0724644d13a068b1fa78653ba6373b4cbd11 0x485b90f50b9fa3bc59fd1d98ed91177802f2c6a1d2850c2e8a2034fb43c18262005 s5 (by decide +kernel)
  exact ⟨293, by decide, by decide, s6⟩

private theorem ml8933 : Nat.Prime 0x22e5 := certify 2 (factor 1 ml29 (factor 1 ml11 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml232259 : Nat.Prime 0x38b43 := certify 2 (factor 1 ml8933 (factor 1 ml13 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml442221137 : Nat.Prime 0x1a5bc251 := certify 5 (factor 1 ml232259 (factor 1 ml17 (factor 1 ml7 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml1993574454382879 : Nat.Prime 0x71525392fd11f := certify 7 (factor 1 ml442221137 (factor 1 ml229 (factor 1 ml193 (factor 1 ml17 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift60 : ∃ r : ℕ, 1 ≤ r ∧ r < (60+1)^2 ∧ (Nat.factorial 60 + r).Prime := by
  have s0 : Nat.Prime 0x5423041e643108bb029441 := verifyPoint 51 0x0 0x4574456a75de1d83996946 ml1993574454382879 (by decide +kernel)
  have s1 : Nat.Prime 0x179acaef70583e9862249c9cc09507cac1 := verifyPoint 87 0x0 0x14fb2380e3c2caafc80901977838e96ddf s0 (by decide +kernel)
  have s2 : Nat.Prime 0xedccc4f348b0c7f2b65ab0b6f4d68614c336f138c42d := verifyPoint 133 0x0 0x9c141d8880368230d00a02088bb3c9936fb4555f1f40 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x2c9664ed9da1257d82310125a4d9db23ef21c63a2c2dad := verifyPoint 176 0x0 0x9fdb5688da2e7c571f2558f0eb150df6401418792198a s2 (by decide +kernel)
  have s4 : Nat.Prime 0x22426f0681562a33a226661e64a617bbd28c2036bc4ece2c349b05 := verifyPoint 182 0x0 0xbc6b1fed3f24154b9f6e56b96e499aaeed245dd5ceb34d5227c9e s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2ab60078052812b6c4eb8d196e0c468f1fe91a024b53ef862894579a7b := verifyPoint 214 0x0 0x78ffbd897c8c5f86ac48ed495f177358417814b36d478f2f31be4b1af s4 (by decide +kernel)
  have s6 : Nat.Prime 0x3ee3db72b97fc08634b6e2d448c57d4c5de2d2f59d009e1254f0e54690ef67 := verifyPoint 230 0x0 0x204acda417d1ba235824232ad2665b4c5a585708729dcecc74e3e0db61d0ed s5 (by decide +kernel)
  have s7 : Nat.Prime 0x118b5727f009f525dcfe0d58e8653c742de9d889c2efe3c5516f8870000000000010f := verifyPoint 246 0x0 0x9ed14d02a8509b5550efd0c3cf24f949ccee33d715b40e8f206da9362926bd1ea88d s6 (by decide +kernel)
  exact ⟨271, by decide, by decide, s7⟩

private theorem ml2339 : Nat.Prime 0x923 := certify 2 (factor 1 ml167 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml601 : Nat.Prime 0x259 := by norm_num

private theorem ml7213 : Nat.Prime 0x1c2d := certify 5 (factor 1 ml601 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml4919267 : Nat.Prime 0x4b0fe3 := certify 2 (factor 1 ml7213 (factor 1 ml31 (factor 1 ml11 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml177093613 : Nat.Prime 0xa8e3bed := certify 5 (factor 1 ml4919267 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml1913 : Nat.Prime 0x779 := certify 3 (factor 1 ml239 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml1327 : Nat.Prime 0x52f := certify 3 (factor 1 ml17 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml31849 : Nat.Prime 0x7c69 := certify 14 (factor 1 ml1327 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml164259561353 : Nat.Prime 0x263ea1ff89 := certify 3 (factor 1 ml31849 (factor 1 ml1913 (factor 1 ml337 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml45722824617077917943337313 : Nat.Prime 0x25d22f4a027d2ec7e01161 := certify 5 (factor 1 ml164259561353 (factor 1 ml177093613 (factor 1 ml2339 (factor 1 ml7 (factor 1 ml3 (factor 5 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift61 : ∃ r : ℕ, 1 ≤ r ∧ r < (61+1)^2 ∧ (Nat.factorial 61 + r).Prime := by
  have s0 : Nat.Prime 0x1211fc380c506a6ce89e7e2c7 := verifyPoint 86 0x0 0x119d252ca8c0c5a698ed449b1 ml45722824617077917943337313 (by decide +kernel)
  have s1 : Nat.Prime 0x2b072cb888c4e1b4fb2c3ce8302e93 := verifyPoint 97 0x0 0x22d47e52c25b6e2dfefa1653202d2b s0 (by decide +kernel)
  have s2 : Nat.Prime 0x7554ae70638ef71080f32eda3b690c4f69417ff67 := verifyPoint 118 0x0 0x4bd7b3b1aa2cd71357180195b62ae0fdfbfbbc55c s1 (by decide +kernel)
  have s3 : Nat.Prime 0x17dc0dd494b9131720796f66add3654cff16deb772dfbde69 := verifyPoint 163 0x0 0x543b57513606df1ba59ebb1fb264d2bc7837975622b4bcb1 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xc5343ab45ccab68b0d6019d8d2a2a2a679a029f13b0047186297234039 := verifyPoint 193 0x0 0x5a4e02c116de9acbf636746c92f0f180f957d1968eb4ca7ac8b7ebf1ce s3 (by decide +kernel)
  have s5 : Nat.Prime 0x10704d90bee829dd715a6dc791f6ec953a499ae740d911936f95da4bbdf05b := verifyPoint 232 0x0 0x99546c6fb4e21181af0ea5efe66b4d121b80010696dc86d48292ecd518052 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x102e8c5a7bec8935fb95041073af10e2c5331ddec81bb53a1011297954570cef1 := verifyPoint 245 0x0 0x4515a1290fdebdafe37134cbe73c4eae40f99035fd476fb51f97a3569b6e6f22 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x42e33c484325f6a05a8892e2f601f67aef0b898d373294604679382b00000000000301 := verifyPoint 257 0x0 0x1f2717918defd327d786f24827319e6e156828ba74ab8ecd3bff503253de7d1b914e59 s6 (by decide +kernel)
  exact ⟨769, by decide, by decide, s7⟩

private theorem ml471697 : Nat.Prime 0x73291 := certify 5 (factor 1 ml317 (factor 1 ml31 (factor 1 ml3 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml104491 : Nat.Prime 0x1982b := certify 3 (factor 1 ml43 (factor 1 ml5 (factor 5 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml626947 : Nat.Prime 0x99103 := certify 2 (factor 1 ml104491 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1548559091 : Nat.Prime 0x5c4d22f3 := certify 2 (factor 1 ml626947 (factor 1 ml19 (factor 1 ml13 (factor 1 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml12388472729 : Nat.Prime 0x2e2691799 := certify 3 (factor 1 ml1548559091 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml297323345497 : Nat.Prime 0x4539da3659 := certify 7 (factor 1 ml12388472729 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml1783940072983 : Nat.Prime 0x19f5b1d4617 := certify 3 (factor 1 ml297323345497 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2319122094877901 : Nat.Prime 0x83d3ab0a7eccd := certify 2 (factor 1 ml1783940072983 (factor 1 ml13 (factor 2 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml376309489566941716190969 : Nat.Prime 0x4fafc73f0c022d7896f9 := certify 3 (factor 1 ml2319122094877901 (factor 1 ml471697 (factor 1 ml43 (factor 3 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift62 : ∃ r : ℕ, 1 ≤ r ∧ r < (62+1)^2 ∧ (Nat.factorial 62 + r).Prime := by
  have s0 : Nat.Prime 0x985cf48090224a976e6759a0d1cd8f0bd := verifyPoint 79 0x78ca5679db592b0a262078856f4d49334 0x27a5f133f359464b7cd4d4666985bce50 ml376309489566941716190969 (by decide +kernel)
  have s1 : Nat.Prime 0x1c916dd81b066dfc6bbd983b41119f1679 := verifyPoint 132 0x0 0x6ac05dea2e4f5fd9a0eca050aaa123e12 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xaab19e452fa6be38b391a2cef2d003d5f58cba2aa9 := verifyPoint 133 0x39a9122e496bf88b5bbd2dc1944bd18debaa573850 0x63b8a7c4094bb9e346bceccb940758261815ec1162 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x40029b59f1de87554356a0dae54e19e667942b61e2b := verifyPoint 168 0x1749d83958b5a638166269ff8d85582c10d2527f3bd 0xc46ea9a1e1dd4de07fa37ca5c679287d4e27a68adf s2 (by decide +kernel)
  have s4 : Nat.Prime 0x125317faee252360704f2df2d82d8680545dcd1e3836e3da7bcc10f7 := verifyPoint 171 0x17487509439bbb2874f931b974a23bbf45c025dcb3af6812c2d7f6e 0xabf7a904e5fbd6ff106987794baa21792e7382963d986724eab230c s3 (by decide +kernel)
  have s5 : Nat.Prime 0x6d2eb385d16ed787d6e02b236ee5d5c30cd2e0e3780ecda4a7f8d49c7ee865 := verifyPoint 221 0x37cec404aca588fc6cb3d58d3bfbeb4f320f1080fc15bfcbfea0f9d019401a 0xf6a79135f2650e74b586a7e77f0ab28e6f257e74f29e7db51b9c7a52a777b s4 (by decide +kernel)
  have s6 : Nat.Prime 0x10330899804331bad5ed1392f79479b1c5e4cb50335e3fef51115b9a6a00000000000083 := verifyPoint 247 0x88c1de4514f0846a47d468ae27af50d1b3f0a23200be0ef50d07fd3f0985dfa68c5d0d6 0x157f4c27b0d8ea778f5f983669df158c8fed21dacfa1b56e8b03ad483ef7cda1f799aef s5 (by decide +kernel)
  exact ⟨131, by decide, by decide, s6⟩

private theorem ml14627 : Nat.Prime 0x3923 := certify 2 (factor 1 ml103 (factor 1 ml71 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml433 : Nat.Prime 0x1b1 := by norm_num

private theorem ml53693 : Nat.Prime 0xd1bd := certify 2 (factor 1 ml433 (factor 1 ml31 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml6011 : Nat.Prime 0x177b := certify 2 (factor 1 ml601 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml468859 : Nat.Prime 0x7277b := certify 2 (factor 1 ml6011 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml3235127101 : Nat.Prime 0xc0d41f3d := certify 2 (factor 1 ml468859 (factor 1 ml23 (factor 2 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml48829769165707261760627941 : Nat.Prime 0x28641b172fadda5975e4e5 := certify 2 (factor 1 ml3235127101 (factor 1 ml53693 (factor 1 ml14627 (factor 1 ml787 (factor 1 ml37 (factor 1 ml11 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift63 : ∃ r : ℕ, 1 ≤ r ∧ r < (63+1)^2 ∧ (Nat.factorial 63 + r).Prime := by
  have s0 : Nat.Prime 0xb2b82d82896f3c0701efbb43d5a88dd1 := verifyPoint 86 0x0 0x254cbb85583917464d7590e50cca2791 ml48829769165707261760627941 (by decide +kernel)
  have s1 : Nat.Prime 0x3a29904f8b5a03390438e03080405bcf221 := verifyPoint 128 0x0 0x3871b1b221ad67b9bce196cca644f89fbd3 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xf44770c915151c690772977b3408b57e1337e3b := verifyPoint 138 0xc8e2c43b935512a714b2ae451817b7b1b1f7569 0x24fa52ceeec6a775f3f748538bb588bd7f4f93d s1 (by decide +kernel)
  have s3 : Nat.Prime 0x35d1da25e6778864161c7fbc4698b9035824d3b367fa69 := verifyPoint 156 0x115be652b04eee99af395037d2fa4f87f9e4ffaffe6890 0x30c40e9540d5dada6c7a9196e71f14cfe11b154346b02d s2 (by decide +kernel)
  have s4 : Nat.Prime 0x8dc04c4354bde97bd8df335beb45cec4042b53096f92e45a751 := verifyPoint 182 0x5ec4f8f6dce5d0d934ff62c4010d757df624a81a5c7e4939b63 0x368cc24a646f47ac2dd1b5757198b6780f8503b50de27313db6 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x323b17b95bdf7d7dbc2f261ca69e58be4d6be1f4b13604cbfb4df617832b := verifyPoint 204 0x2d7fb6aa571b7132caeab0e4d95d57156b95b1fa3a61e727456d29e94c2e 0x18624ab1822943a898f72393a15cf8391b9bafde886c6d78eccb8fcc0483 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x938d95b07de080a158ca7ff4297124f3e35132e04578b4ae04de1cb60e095 := verifyPoint 238 0x3103e6adc83bbf8a013492d3539d982bbcf998254d4c67ef178069533344 0x3eb334494caedb030921b5d74fc0400857b415794d5acb2c7b2f5532489c1 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xe7af2e4dbbd124f6dfcbf35b917d79a3a251c4aed2d42eee63c2d6a81da90067ed := verifyPoint 244 0x0 0x8c57e9c0f385643cb86786b864be47515dd1784f782b7f6de3ba08c9fd39e6f06f s6 (by decide +kernel)
  have s8 : Nat.Prime 0x3fc8f1dc690893cfaa557d12aed89f2bfb34e08bca431bbe4f3458b00160000000000010f := verifyPoint 264 0x0 0x27c6571ce9cddd60dc6b558af33a05b42b6c582ede31fecadd0f3df0e95bfc036fb8fb29c s7 (by decide +kernel)
  exact ⟨271, by decide, by decide, s8⟩

private theorem ml701 : Nat.Prime 0x2bd := by norm_num

private theorem ml115781 : Nat.Prime 0x1c445 := certify 3 (factor 1 ml827 (factor 1 ml7 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml389 : Nat.Prime 0x185 := by norm_num

private theorem ml2268649 : Nat.Prime 0x229de9 := certify 7 (factor 1 ml389 (factor 6 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml6016457149 : Nat.Prime 0x1669bd9bd := certify 6 (factor 1 ml2268649 (factor 1 ml17 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml246424962139385322457513 : Nat.Prime 0x342eb955ca5d89eec9a9 := certify 5 (factor 1 ml6016457149 (factor 1 ml115781 (factor 1 ml701 (factor 1 ml163 (factor 1 ml43 (factor 2 ml3 (factor 3 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift64 : ∃ r : ℕ, 1 ≤ r ∧ r < (64+1)^2 ∧ (Nat.factorial 64 + r).Prime := by
  have s0 : Nat.Prime 0x2149d6d1d6e4e1be0b78e2e4a93 := verifyPoint 78 0x0 0xaaace294508b77c2d220aea094 ml246424962139385322457513 (by decide +kernel)
  have s1 : Nat.Prime 0x44643c2fd6c3ccb5217e82e5657295c55b := verifyPoint 106 0x0 0x3da6b7ac6b7364e377f3859abfee095586 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x1ec012a09b40a85ccc683beaa8ab4f7c56165054f011 := verifyPoint 135 0x0 0xd534a788ce470dc1c244687c25192064cb5c211fad6 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x369b3f541a92aaba82b09d5e0d18d34b2570fdbee5b81d23 := verifyPoint 173 0x0 0x10667feb051f7e2eccc11bc0a0c4eb979b43d52efe9b46fd s2 (by decide +kernel)
  have s4 : Nat.Prime 0x54550b91350e87f28f51f387f14ef619b34aa83a16e8235e0f31760280aadcd := verifyPoint 190 0x0 0x25c2681f6f15695a8999a80099763fc13268bd52c5c592410b9d90c6b25a60 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x43e1b49f91c5024dae7ce7169cac9ef7ff6b5205de4432651e35eba5bb0305392d := verifyPoint 251 0x0 0x22f6e66bd44d95ed3bde01e21499887cf5850a503d3c1161cdeee93855f6b508d0 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xff23c771a4224f3ea955f44abb627cafecd3822f290c6ef93cd162c0058000000000000043 := verifyPoint 263 0x0 0x52d9473c97ad5709a105546fe5e5dfda294bbac9953946f76bb30ba3f8e01399f8fb8bbf55 s5 (by decide +kernel)
  exact ⟨67, by decide, by decide, s6⟩

private theorem ml6733 : Nat.Prime 0x1a4d := certify 2 (factor 1 ml17 (factor 1 ml11 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml1667 : Nat.Prime 0x683 := certify 2 (factor 1 ml17 (factor 2 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml13337 : Nat.Prime 0x3419 := certify 3 (factor 1 ml1667 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml29201 : Nat.Prime 0x7211 := certify 3 (factor 1 ml73 (factor 2 ml5 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml49477 : Nat.Prime 0xc145 := certify 11 (factor 1 ml31 (factor 1 ml19 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml197909 : Nat.Prime 0x30515 := certify 2 (factor 1 ml49477 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml74729577419818112017 : Nat.Prime 0x40d14cabaa34f9411 := certify 5 (factor 1 ml197909 (factor 1 ml29201 (factor 1 ml13337 (factor 1 ml6733 (factor 2 ml3 (factor 4 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift65 : ∃ r : ℕ, 1 ≤ r ∧ r < (65+1)^2 ∧ (Nat.factorial 65 + r).Prime := by
  have s0 : Nat.Prime 0x330e5afb1c506c56f57be9dcd3b := verifyPoint 67 0x15163f0438ce85b41217efc80b0 0x4e626b1b5be600763e88d7a9ac ml74729577419818112017 (by decide +kernel)
  have s1 : Nat.Prime 0xfd8a3ba19a3d07d9c0506512701dcbb := verifyPoint 106 0xd53a00f14794e4528abcc29b884e31a 0xe5724f049592aa8ec3c39bdc3deed6f s0 (by decide +kernel)
  have s2 : Nat.Prime 0xf84d3e823583410e411faf2885241053d5b := verifyPoint 124 0xaf07608d1acd00c6d85abb3cdf984f4b80b 0x108d20ccda809207e7fe96ca569df1501a5 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xeab905171696137f7987685ceb285312ed2971 := verifyPoint 140 0x87f25817b076a30b82ad610bf0b9642305722e 0x87fbc731a814d559c6df2d42cb00fcf9d47d33 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x13e59cd8c8da84b26cb73e74dd307934b376feb7e934037fa3653bbf := verifyPoint 152 0x0 0x8bb1ae6aea37815f785b6b5bc2e3f3b8c6d4497afcdc227e0b6f5d3 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x40c815a3daacb61ee8fed306f99401a8ab21b40df96c282d48712a12c16580000000000000c1 := verifyPoint 221 0x0 0xfc67ed71121cce55e72b991d0b9dd3fb3baa6a11e4c7603253cf97250e48d897d74fdfa267a s4 (by decide +kernel)
  exact ⟨193, by decide, by decide, s5⟩

private theorem ml857 : Nat.Prime 0x359 := by norm_num

private theorem ml4889 : Nat.Prime 0x1319 := certify 3 (factor 1 ml47 (factor 1 ml13 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml39113 : Nat.Prime 0x98c9 := certify 3 (factor 1 ml4889 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml28087 : Nat.Prime 0x6db7 := certify 3 (factor 1 ml151 (factor 1 ml31 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml168523 : Nat.Prime 0x2924b := certify 3 (factor 1 ml28087 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml283 : Nat.Prime 0x11b := by norm_num

private theorem ml1699 : Nat.Prime 0x6a3 := certify 3 (factor 1 ml283 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml20389 : Nat.Prime 0x4fa5 := certify 6 (factor 1 ml1699 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml244669 : Nat.Prime 0x3bbbd := certify 2 (factor 1 ml20389 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml125792242491414019 : Nat.Prime 0x1bee760c9335603 := certify 3 (factor 1 ml244669 (factor 1 ml168523 (factor 1 ml39113 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml71150608197993597426781 : Nat.Prime 0xf11150affff2472dc5d := certify 2 (factor 1 ml125792242491414019 (factor 1 ml857 (factor 1 ml11 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift66 : ∃ r : ℕ, 1 ≤ r ∧ r < (66+1)^2 ∧ (Nat.factorial 66 + r).Prime := by
  have s0 : Nat.Prime 0x27ad905693e1f9ee511bb76b := verifyPoint 76 0x0 0x1feafa5a1fdf00c8ec01dc00 ml71150608197993597426781 (by decide +kernel)
  have s1 : Nat.Prime 0x3d3944e251d0b1636799809d1a47cd58afa23 := verifyPoint 94 0x0 0x3bf88aeade06770acff36747bbfcb8bcb3cac s0 (by decide +kernel)
  have s2 : Nat.Prime 0x3dd699ac7fb6bd7a649c17afd70bf334374cf25b5c7f3 := verifyPoint 146 0x3965bd015834dd8bb1ba0aa9e14c2ac50c0bfadbcb451 0x3295997a30dc2771d0840c5533681c80e708c55649f22 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xe6117dda639cbd323676e9efd74160711dde9e4086b0bc4ac9b174d := verifyPoint 178 0x0 0xd704ec86e34664ace931b349836a3c459c1d87036815c52228e1462 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x559a021381901164eec3be8a7cd72517a7c78e619c28ea8b9b7bd2b50b := verifyPoint 220 0x0 0x3291f70cf3d469102ccee7415f1196be953023b3eec23e244537452120 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xa541d2eaf3b65b9195ddbc9bbfd0dca403120774f1e68bdb618ca982074f6a1a9cd9c8867 := verifyPoint 231 0x0 0x559a716770a5f8f282de9d1bf442ce2574506a0529cb068dc7da12566e6961f869798ff32 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x10b395943e6086f3f811b267cc58286d7c1eb06b9a4de25bacad2cd8d5dc2b000000000000011b := verifyPoint 292 0x0 0xe08a71fa63b39ad0b8bae7babe91b35902a3e8c2e6d8f7df53c2e2eac4f8f4ab4a7da82898c34 s5 (by decide +kernel)
  exact ⟨283, by decide, by decide, s6⟩

private theorem ml3319 : Nat.Prime 0xcf7 := certify 6 (factor 1 ml79 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml172589 : Nat.Prime 0x2a22d := certify 2 (factor 1 ml3319 (factor 1 ml13 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml1049 : Nat.Prime 0x419 := certify 3 (factor 1 ml131 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml2099 : Nat.Prime 0x833 := certify 2 (factor 1 ml1049 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml53299 : Nat.Prime 0xd033 := certify 2 (factor 1 ml47 (factor 1 ml7 (factor 4 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml225348173 : Nat.Prime 0xd6e8a4d := certify 2 (factor 1 ml53299 (factor 1 ml151 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml35948441949653 : Nat.Prime 0x20b1e61cd5d5 := certify 2 (factor 1 ml225348173 (factor 1 ml2099 (factor 1 ml19 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml156447619364889857 : Nat.Prime 0x22bd047ea332501 := certify 3 (factor 1 ml35948441949653 (factor 1 ml17 (factor 8 ml2 noFactors))) (by decide +kernel)

private theorem ml40501707267850463294659501 : Nat.Prime 0x218091f3514418e5e61bad := certify 2 (factor 1 ml156447619364889857 (factor 1 ml172589 (factor 3 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift67 : ∃ r : ℕ, 1 ≤ r ∧ r < (67+1)^2 ∧ (Nat.factorial 67 + r).Prime := by
  have s0 : Nat.Prime 0x187d830ce209db865fa9193e50e6f05 := verifyPoint 86 0x0 0x1b4c414082c865631a1d435e2fb52e ml40501707267850463294659501 (by decide +kernel)
  have s1 : Nat.Prime 0xa1ae3378c01015dca8458e2c8a591c8f8ef := verifyPoint 121 0x0 0x8bc14dd5522ab2629d4ed3eab64a46595c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x5bfac2480d3e01fbda8697a00081ea56550a56bb22d := verifyPoint 140 0x0 0x4d7a32a73969544ecacd419e54749669292a778be5d s1 (by decide +kernel)
  have s3 : Nat.Prime 0x19570cb37a2a016d58f1cbbde537a41134f205a8d1caea1aa3 := verifyPoint 171 0x0 0x1646d06e6d6e23f4121efb57211bf6e9604128fd224963a55b s2 (by decide +kernel)
  have s4 : Nat.Prime 0x1993fb13f479710e676ffaa65d01a98afb2faf6030b0de4dab97061 := verifyPoint 197 0x4b53741f8f7e992029c9bea568a0b5755fd8288ad1d212ad078a8d 0x2e0891f60f6a1afb83854273878718270a9cbf93ae09751a93ea6f s3 (by decide +kernel)
  have s5 : Nat.Prime 0x14bcbe866cabd94dea92845992d58fbb8be71666c55dbb6c67fb4da1f07 := verifyPoint 217 0x62b2e3e91e92d1326492698125e6a5541d9e2acd455b32d4e21aa7e47 0xdb78eab44a9568b62fb00d5747804a1a094482aa9346a87ec260f7c92a s4 (by decide +kernel)
  have s6 : Nat.Prime 0x48b26a285d95af99150201d7c2ae89ffa6e1d5bcb8e964de3905ba472ebd67 := verifyPoint 233 0x33116a445967cde661f6e644dfe6f4b12715380130b2e74816d7c7dc123f8e 0x36630cccae57825063812eac0c3b30919bfc2fe1c6e9ce4eb77888c67b6a90 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1db111dbb966413ab4974775ffc4aa1763b89172db145660d2cbe8cff5ef63862fbd9f := verifyPoint 247 0x0 0x477a92293d2c804acb6e63fd1f24eb00ed2d823c3a50b5338b2d6cd467e61dc40b34c s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1cb13c0bcd9f43bd61f7048aef76a159a0b8011bc04c719e1c7e69c9b6d900ca4957815966e49 := verifyPoint 277 0x0 0x1ac69d6b3097f352fa537150ce7f526375031d4c739ffbfc67cabe6c53c84d4ce4cf76af256db s7 (by decide +kernel)
  have s9 : Nat.Prime 0xac276846d1bb96704bca1b419cc7c819c45006d2ad751cb5d424710faf7b5d7243c83a25162db := verifyPoint 305 0xa2b6c5851784d2ca60b1855fbd8ceefc0b1145bca0bcb661f89450c74d5507f3381ad5dd57ce 0x9a11b02a7fe5cb08ae6b6c6a0842f258e9e5cdabb5f1088abdc1692dcabd47afd2cb3ceaf77ed s8 (by decide +kernel)
  have s10 : Nat.Prime 0x45f0025cc534351d9eca1b12a7b1294a77c082c2962623dfe3152bcbff89f410000000000000049 := verifyPoint 308 0x3e9b55b40f28c286083586a76a28e81d3d577cd4ad92ceb8a5e307fe98248b96ad026c21f316b2a 0x1e6a91ecb4efa077d0a85ed17fcf387d1d58b128324530522e382393139272b9fdce8bad6c91810 s9 (by decide +kernel)
  exact ⟨73, by decide, by decide, s10⟩

private theorem ml9133 : Nat.Prime 0x23ad := certify 6 (factor 1 ml761 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml8837 : Nat.Prime 0x2285 := certify 2 (factor 2 ml47 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml2927 : Nat.Prime 0xb6f := certify 5 (factor 1 ml19 (factor 1 ml11 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml989327 : Nat.Prime 0xf188f := certify 5 (factor 1 ml2927 (factor 2 ml13 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml83103469 : Nat.Prime 0x4f40eed := certify 2 (factor 1 ml989327 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml1304268391462129 : Nat.Prime 0x4a239a62a34f1 := certify 17 (factor 1 ml83103469 (factor 1 ml8837 (factor 1 ml37 (factor 1 ml3 (factor 4 ml2 noFactors))))) (by decide +kernel)

private theorem ml66548356218501005550395041 : Nat.Prime 0x370c299e8f282a9a759ea1 := certify 11 (factor 1 ml1304268391462129 (factor 1 ml9133 (factor 1 ml113 (factor 1 ml103 (factor 1 ml5 (factor 1 ml3 (factor 5 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift68 : ∃ r : ℕ, 1 ≤ r ∧ r < (68+1)^2 ∧ (Nat.factorial 68 + r).Prime := by
  have s0 : Nat.Prime 0x5797e409ad993c0bd2d7072770931 := verifyPoint 86 0x0 0x5413306f94054f1cf2554a66217db ml66548356218501005550395041 (by decide +kernel)
  have s1 : Nat.Prime 0x75ca006603b14efd9add354eef91b841 := verifyPoint 115 0x3965ec1b196d76b56a8aec76f971bcc 0x4f06b17af40106f603e5db942a924db7 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x11f1c60f8a900308a25749c182aa9d6809 := verifyPoint 127 0x0 0xa861dfe40233742470875877bbaf6a905 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x5ecd232a8e82fdda4c19c2e02f7f45040e635967c4ba83d := verifyPoint 133 0x4e60c0b29011ca29d1121567b6ea12a99f587755cc25798 0x26d68efab55ef7fb3153f252b68c32ba97d8b0eff55f8e2 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x64b7a4db1ba133053e47036d31b5f7c0c111cfa3b5ab1466348f := verifyPoint 187 0x0 0x593333a128656801b669ff32a428bc0713bf97cfdfba18ea42fb s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1a6d38e4e38c3ad6314099ccde961b0f57c68f57be6e67ce98d1e77feaad := verifyPoint 207 0x0 0x5c8232fb34eb27ddeec4c04e05e348d3bc3e460eb60975f69227b1eedf3 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xda05e86f44f86efabafc3e95acaca3b2420ab4a5df3fbc64c9e0cada6d243a095b7 := verifyPoint 237 0x0 0x4598d50ef894d286dc9828e7fbb9ff19d36c790512bf037d18c7079bd9380394387 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1fdb3e29bdad5feccda453596295e989d806352d467fe0b0ad99dcec1ebb54e16a27190bfd2b := verifyPoint 268 0x0 0x100c88a382a83d4ccfa73e2c921ecfd9cd941afd79c5ff8f784ec0d547c21292eaeac99bd5d2 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1293c0a0a461de1bde2daf30f48b0ef7c7cf22bbafe2218778519fa22fe0a4d440000000000000053 := verifyPoint 301 0x37179801452ba7eeb0ecc178a7057bcd280b8c6a788b70ecc6e10df44bbeac35649e67190a04e899 0xf67c0602f050d9bb717400d23a2d623567f0e44ac5e7f5a7ce560f750bcc608f6e487ecd3d63e7ab s7 (by decide +kernel)
  exact ⟨83, by decide, by decide, s8⟩

private theorem ml130457 : Nat.Prime 0x1fd99 := certify 3 (factor 1 ml709 (factor 1 ml23 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml187273 : Nat.Prime 0x2db89 := certify 5 (factor 2 ml17 (factor 4 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml23227 : Nat.Prime 0x5abb := certify 3 (factor 1 ml79 (factor 2 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml557449 : Nat.Prime 0x88189 := certify 19 (factor 1 ml23227 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml2427132947 : Nat.Prime 0x90ab1c13 := certify 2 (factor 1 ml557449 (factor 1 ml311 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml3913632627690080042023 : Nat.Prime 0xd428902b91ddcffc27 := certify 3 (factor 1 ml2427132947 (factor 1 ml187273 (factor 1 ml130457 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift69 : ∃ r : ℕ, 1 ≤ r ∧ r < (69+1)^2 ∧ (Nat.factorial 69 + r).Prime := by
  have s0 : Nat.Prime 0x161c68123a42a841ca9f64e35b24d := verifyPoint 72 0x0 0x10ab9ff6294f6cf0f685a35aca5ec ml3913632627690080042023 (by decide +kernel)
  have s1 : Nat.Prime 0x266ba7a9905d943b515737abaaed606ffa37a7a9d := verifyPoint 113 0x0 0x73a266c9efafe63e770f06cd8e3c8e1a3060dc23 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x32ada9a90fac8d538fa25e0c53d6649f1c504535dd60465 := verifyPoint 162 0xeab834b3b05d87d5b05fb6d6a1be65588df677ca692cbb 0x110a32408605eaf8ccbb20b47b2cc3b1002087ec5370293 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x65a36c86a1156af11cf69176e34bb2cce921072ae06159755841f1205705 := verifyPoint 186 0x60264416eeb3a154b9b80f837de03bcf4762df6c1ad111877b45a2a6405c 0x58a59808ecbaf82dd90631226060fb8f2941b06cb3879ea02cad90628773 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xaf6960e8ae0eba57c86241ab3b14e9f2c5a924ffb122530df535b016c546bc25437 := verifyPoint 239 0x0 0x6fee3c9962c602b2271edc1c641b95de5b78c1fd866df452e76544ef093d7f0d00d s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2f8022a7baab23a5159e9eda7c1a02d6097781c90996fd96f29fb9935cd1619afdaca03ff := verifyPoint 268 0xea60b10787376f08351622bbcb48d351d257847276d34b3b48663ec60761897fc0ba4094 0x1dbb4c8f2f0204bcee140561f17ff018714740031e81f2ca38f2b05f6a22ee9b450126b82 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x646d79c4fcc29a71a45087bcd007826504ade1ef927454f00a1debdd0b67b0fb6d4b9d382e70b := verifyPoint 290 0x55b5b04a0af7b55ed752fc36a5aa01ee88bc27f3878dda923fc30291c297b88245a7e27dfd523 0x3060c5bc70b1ce6a8859e2db189fce20731b2c347fae7c02f7dd02473c933fb47eb2210b2f594 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x501d2eb4c4e60dd82e2503831e97b08c8dad45c9667f309836e0006b6e78c6d3540000000000000083 := verifyPoint 307 0x1dc58e28dc6cd1d7a22c3486d5815498759f6bccda10b968b7bb18d735dfff9a354fe0debfd1e91a8f 0x4d1625d3d5d5b0ce5a523909b0e98b089c4bba704fec0b3245179af2b774ec0884e2828807ae552199 s6 (by decide +kernel)
  exact ⟨131, by decide, by decide, s7⟩

private theorem ml22481 : Nat.Prime 0x57d1 := certify 3 (factor 1 ml281 (factor 1 ml5 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml1103 : Nat.Prime 0x44f := certify 5 (factor 1 ml29 (factor 1 ml19 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml489733 : Nat.Prime 0x77905 := certify 5 (factor 1 ml1103 (factor 1 ml37 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml192713571277793 : Nat.Prime 0xaf459ff59be1 := certify 3 (factor 1 ml489733 (factor 1 ml22481 (factor 1 ml547 (factor 5 ml2 noFactors)))) (by decide +kernel)

private theorem ml1792236212883474901 : Nat.Prime 0x18df4d570682c9d5 := certify 2 (factor 1 ml192713571277793 (factor 1 ml31 (factor 2 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift70 : ∃ r : ℕ, 1 ≤ r ∧ r < (70+1)^2 ∧ (Nat.factorial 70 + r).Prime := by
  have s0 : Nat.Prime 0x2593df5d36bb0f8979b0e84020b := verifyPoint 61 0x160246cc0f9c868355185281e7e 0x244c181f4970a7341a1803b7f6c ml1792236212883474901 (by decide +kernel)
  have s1 : Nat.Prime 0xfc645ef02ac696fb5147f4ab4545421f1683 := verifyPoint 106 0x5e30e5174b38b557141e9e604361d56dee84 0x27707f9f8e61fcd745df31764c2c59b41a21 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x2cb7c3f2e81a8daff8f6109fcacbc6485a8eff3e08d := verifyPoint 144 0x25e89d3c0b8244f15b77f697a081596ee4ac1e649bf 0x14f0a05fa9c38ab4d7ee92090203c6930b540d6a1a3 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x596f87e5d0351b5ff1ec22068005cdc4a7eeb626c79 := verifyPoint 170 0x50d1fa78bbdb88ca6adf1ceed843be71bb65c648acd 0x511aa5e6219f55d0429521a954c5e9c28e375ffe16e s2 (by decide +kernel)
  have s4 : Nat.Prime 0x396765e9b133162204f6df9735fc6fc581bcbd0e35572c9 := verifyPoint 171 0x2e8b99c1b87f4e6eb5be484199166e1e4cb187157b8edae 0x12cd4bacf56201fb6de67ae11dabf8fbafa37c721bf12a6 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x3032ec5716f3e7fe7271153ea2d83b479cf58346bbaf808e4dd := verifyPoint 186 0x0 0xf40c7b5f4b2c34548196f9b604df9b1a2231395dc85866bf1e s4 (by decide +kernel)
  have s6 : Nat.Prime 0x48ae2e699bcfba901138f8b0011c18b523ddf35060db51104e9746aabd := verifyPoint 202 0x0 0x53d535392d04da0d02d171c631255defdd723e64730182f828ab01aae s5 (by decide +kernel)
  have s7 : Nat.Prime 0x858f956a32438b661ea6217fef0a11990d848e409cbc0a9d1d4ed61a6d6f3d := verifyPoint 231 0x0 0x68d8d0ff8d6a4878c48d840fb7fee26b082e533da33c30f50d12ec9dc4adb7 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x5bf207d48017d5b519c373d8175bd86b0fe25566e606a901944258bb7b125aedc2f605e59 := verifyPoint 248 0x2a30a8e1af52774399c21daab3955a51b8b14dbc84bdcc998e9eaaae12b09cece07ccdc26 0x12c39f61f0aae0c69f2b39daeae80eebf1d81fd2d56e800ed6846793a25d96f71a844251c s7 (by decide +kernel)
  have s9 : Nat.Prime 0xc30c90aac2c42fe648198f22e7db62fb6be7e513f5e9a9e56b7c4157f9ee5cfd90dde8c31c1521 := verifyPoint 291 0x8cb52caff38530db61f97cd99aa49b969bf0adb5055ec0ef7bb32a5fab92cc8c2a05cad591c709 0x8f364cb7aaa1f9e220fdc60c15f3164077938d90bf941e2a5423f34f7edb88fef638e91483e174 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x55557f4ab535d4f4bf8b2e9f456ffb4dff35743d3c97db55aac6a309a85ed48213f6178de73d459 := verifyPoint 312 0x0 0x3c205864f3698faffa975ff907134241ad8b7236a91b5b4ef8ea35c25ec009768b5acc2c79abc48 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x15e7fac56dd6e7c91c9e1ef5da5d7a466ebd61151206c7499f01401d6035065dc8f8000000000000008b := verifyPoint 315 0x12d508067d2f980e603268a8725a41c826db79ae533de190de0faef5261c50d39ebc6270563d527e651e 0x7f983ab15ce270c9f6fa80ca4f936d91f9f0003c5c4dd9dce6c68069b400bf4c701276c3dab3de26c04 s10 (by decide +kernel)
  exact ⟨139, by decide, by decide, s11⟩

private theorem ml8737 : Nat.Prime 0x2221 := certify 5 (factor 1 ml13 (factor 1 ml7 (factor 1 ml3 (factor 5 ml2 noFactors)))) (by decide +kernel)

private theorem ml11369 : Nat.Prime 0x2c69 := certify 3 (factor 1 ml29 (factor 2 ml7 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml841307 : Nat.Prime 0xcd65b := certify 2 (factor 1 ml11369 (factor 1 ml37 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml7593636983 : Nat.Prime 0x1c49db477 := certify 5 (factor 1 ml841307 (factor 1 ml4513 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml5892684062171593279 : Nat.Prime 0x51c704ef0b57fa3f := certify 3 (factor 1 ml7593636983 (factor 1 ml8737 (factor 1 ml131 (factor 1 ml113 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift71 : ∃ r : ℕ, 1 ≤ r ∧ r < (71+1)^2 ∧ (Nat.factorial 71 + r).Prime := by
  have s0 : Nat.Prime 0x7b6d8dd8c207f22e11c948097 := verifyPoint 63 0x0 0x4562ca009eff7a0e0e4cf1e36 ml5892684062171593279 (by decide +kernel)
  have s1 : Nat.Prime 0x5ac303aa844100a01eb8395f0cb856e801f := verifyPoint 99 0x0 0x2a4375a013524346b901f5fbb4e129b1d50 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x825488cbbfccc0e080f50f48fa9463fa73039e6006d := verifyPoint 139 0x0 0x49ae12ace3e00da830a6c37b00b57367d9f2635cbac s1 (by decide +kernel)
  have s3 : Nat.Prime 0xe19fb90076dbbe0d27080285fdc093b18f1438f3d93975e8d := verifyPoint 172 0x95f4b1ed5fe80518be419017498f80788433fbc64f4f26d01 0x27882e4aa448a9dee11a773178333fb289d5645756bda935f s2 (by decide +kernel)
  have s4 : Nat.Prime 0x46468d4e87c9b46e51b81c6b70ff83e66cf56b6d7c05546c9d9a567e36fc9 := verifyPoint 196 0x3481c8a936a01fd28ac802b6035195c71500faeb00d21d06feb41b20a601f 0x33d90c49ecc945094cb0d615e948e5f728e74f3c996d958a2ae1e41b1b291 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xdb9c7995685653d8bf5f58cfc11e7c4b44d0a23ba1efc0b16659cdfe80d629 := verifyPoint 243 0x74802f03df2d1c357d3d5dcf96c7bb082827aaf02f3addcf55b58e98d09541 0xd07ec55d498455fc9f497a8361a49afac6c27f7ec1edfa80d92fbfe4ebeaaa s4 (by decide +kernel)
  have s6 : Nat.Prime 0x55c91f7e5cc1b8c0aac13eb1276fe88e872f5a2acdab362ce6102851fc00c481 := verifyPoint 248 0xfd5727a798445e68f701ca613291ca8323e723322ed8aafee63f6cbe3215891 0x39a7ead2fa6744aba4ec8208ffda497cfaa02c971b0f8048c54d012781887b05 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x8f1a272c1f251b7c4d17a9df2e645ab4b93c4dd9f922450d93b2fd1e05f89e5206f59 := verifyPoint 255 0x31dc69a669b27b55979b78e8c32370390a4e04554f5683a4568a207c8f37849a8a8b 0x7661c28505b803213f68cbb6746a55b3d079bf467597e704d3d2d0a1d4a2e8629869 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xccf7a9ff530bf94895f5ca3a92c3359e0ecd9f7c1f3c5b995142eed4639e7380a17f5040153 := verifyPoint 276 0x7c6ced7c3cdf4279e20e81e27d2a209a406359dde7938db8f2cc39bdcce03914773c38a481c 0x8d9fbcb80e09b26091d3b50496c1f70592f04597280d0defc3f9973bbf641a4d6e5fabe8244 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x3b2ac5fc8a1306d7a9f9d17e647985ac3e39ef34296e7b7f02512b98766ba811677d76ee2c707a3 := verifyPoint 300 0x1226e611d206ab914c9b335e5ecbc3e09df3adae4ae25629cdd61b6e298b18529b43ca939823aa 0x22898a94724c8fd13fbb7a74890dd0b4f8e550e6c7b6bf4b0a174224bf4555c8a7b4d01de73bff7 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x21480f5e0daab3d94f9c85d718845b30e300968dfb443b563aee30a9ba428f23cd158d105834c1b1 := verifyPoint 314 0x16f7b7c57601daf6952042137ec714f8db90f484dd0702049c41871d52442938903853c9cf66bc0f 0x15327f78c0228728b59fcc3dc6399ca7c37daa03fcded833442182147973313b2131600e85cad609 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x613568cc1769a48c6efda962f8fece988b685ecd7ffe1456b1958c825aeb4c402bcc80000000000000359 := verifyPoint 318 0x476e46056afde9c2e2cea5036fd6b8195d0da84406000774c33c830c8559d4c7f1e727a7aead2df5e6454 0x3d0b1bf8721103ea692aa9c3805aaf711617f233c5e987dd456c71cbefd952ff25fd82f61d94395bca8c7 s10 (by decide +kernel)
  exact ⟨857, by decide, by decide, s11⟩

private theorem ml13451 : Nat.Prime 0x348b := certify 2 (factor 1 ml269 (factor 2 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml22839799 : Nat.Prime 0x15c81f7 := certify 11 (factor 1 ml13451 (factor 1 ml283 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml3511 : Nat.Prime 0xdb7 := certify 7 (factor 1 ml13 (factor 1 ml5 (factor 3 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml32869 : Nat.Prime 0x8065 := certify 6 (factor 1 ml83 (factor 1 ml11 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml723119 : Nat.Prime 0xb08af := certify 11 (factor 1 ml32869 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml5077741619 : Nat.Prime 0x12ea83033 := certify 2 (factor 1 ml723119 (factor 1 ml3511 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml115011080992110240821053 : Nat.Prime 0x185ac360a7805baf6f3d := certify 22 (factor 1 ml5077741619 (factor 1 ml22839799 (factor 1 ml163 (factor 2 ml13 (factor 2 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift72 : ∃ r : ℕ, 1 ≤ r ∧ r < (72+1)^2 ∧ (Nat.factorial 72 + r).Prime := by
  have s0 : Nat.Prime 0xf8d797165753530e692e1b5d := verifyPoint 77 0x0 0x6ed6f11605e53aa31e0743e5 ml115011080992110240821053 (by decide +kernel)
  have s1 : Nat.Prime 0x195342eca251a71b76fe1b2dbbe0f := verifyPoint 96 0x0 0x85eae5c373f83092cee085f7ecb3 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xb8c2011cd439f889f3fa8f16783ca3a23ac30ab5 := verifyPoint 113 0x0 0x9f53702af9ff577ba7230bace0f5d0ca69a6df25 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x18f1b1467467139e200085c7697a76c7cdc39b4f24b := verifyPoint 160 0x0 0x15eab32aa55146fb4e3088bad074ad8c4bd2f07148 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x47b097031b5558e36d6da55ba39740125812fe81c6e6062d5 := verifyPoint 169 0x0 0xf8701b57f04f843e6294e61350936485c2874180db8306b1 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2f5393b10d0b57ae233d622980f3fe78f7a6b3968252e0e993f := verifyPoint 195 0x0 0x1b1fb5681c1c56340e47d66cf253c044788b0792df3200f3669 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x38333f623f7d781ec9d8e491492ff155c52bfb854a46dc22221e31 := verifyPoint 202 0x0 0x34377d977f598977a16cec5ead642314a5e267a179d794048b611d s5 (by decide +kernel)
  have s7 : Nat.Prime 0xfaa0886569a282985acdf9c66d090880635f2422e8b0238357a182c0edaab := verifyPoint 214 0x0 0xae77c7bdc8ded5e5fcc16f8ad95200bc25bce0d1ea7938e5b5fccfb17e705 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xcbafbc7674f33245943ef75ec503c56521e2545e9931cdfe3282e102bff7af39ce96e2d := verifyPoint 244 0x0 0x9241592ad240dbca3def79655e0b927209e09ac13c480f1879532c57bd29f9a2c70fb8e s7 (by decide +kernel)
  have s9 : Nat.Prime 0x43f747b6d6ce164a4f9372b2d3655e21daea6d61c1e3398dee4b4fc1f1e5afa93bfbb1b17fd := verifyPoint 284 0x1833639fb58b0115c0b982f27f6f52cdabaf588854aa1a6f1f1cd43755143e49b24e7034829 0x1fa67c1386df276252d8c7857ca562e8c78a1276bb410a7b9675753674f9f697f22ca0afc24 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xceb561bd546641322f3c1ed41d0d2cdbf1fb5a6d4690a7cac55bd26f799366b6aabcc960b7651b10c11 := verifyPoint 299 0xc01052357621067be884a2920356c8f9c27df6b0eb40f3fbf969418cb097a97c30d4d78b67cf14e26c8 0x85fe6b40646815a81f654c23274ecfcb6dc2cb52c71341c357e145e386243fa6c613610c2287433acc0 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1b5705796695b6477f3757a3d607aa1ae7355aa9cbff75b861f20f84a9922d720c518400000000000000065 := verifyPoint 332 0xa7a5a51471afebc253e40387e9c88eab525c330b9949d3825668e52a0074977d45566a5c02c7726daf6fbc 0xdd70d3fefd1d03a8ed3d68902effc01c6eeeee8e69de54ee4f9cb3c8d6d2d89d36a85e6c72e547d96a0255 s10 (by decide +kernel)
  exact ⟨101, by decide, by decide, s11⟩

private theorem ml599 : Nat.Prime 0x257 := by norm_num

private theorem ml17971 : Nat.Prime 0x4633 := certify 3 (factor 1 ml599 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml4409 : Nat.Prime 0x1139 := certify 3 (factor 1 ml29 (factor 1 ml19 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml8819 : Nat.Prime 0x2273 := certify 2 (factor 1 ml4409 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml105829 : Nat.Prime 0x19d65 := certify 2 (factor 1 ml8819 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml19018529591 : Nat.Prime 0x46d97bb37 := certify 43 (factor 1 ml105829 (factor 1 ml17971 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml11788369307567077 : Nat.Prime 0x29e1759d0f03e5 := certify 5 (factor 1 ml19018529591 (factor 1 ml157 (factor 1 ml47 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift73 : ∃ r : ℕ, 1 ≤ r ∧ r < (73+1)^2 ∧ (Nat.factorial 73 + r).Prime := by
  have s0 : Nat.Prime 0x4376d4a14a5edcf9363e68605 := verifyPoint 54 0x0 0x3e031713b5ebb5e0ba20f95ad ml11788369307567077 (by decide +kernel)
  have s1 : Nat.Prime 0x875257bd6f624301f03dd64f0102803 := verifyPoint 99 0x0 0x691ba75aec1813ce9c2986cdeab6efc s0 (by decide +kernel)
  have s2 : Nat.Prime 0x292ffcfa8565cd5b16aac4c23d0592560ef := verifyPoint 124 0x0 0xc006b01b5c065fa03f25e0376af08bb25d s1 (by decide +kernel)
  have s3 : Nat.Prime 0x2bec2cc728418ffe23403e4b8457f8644d91d := verifyPoint 138 0x0 0x110ae66d29534c0b60c1b2db8ddc14ae82f12 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x107e05644ee52a03fbbce1b50af88e5edc6b8ae8bf7 := verifyPoint 146 0x0 0x64cce0de80729b9ebfc8438900970086519ddb4ebd s3 (by decide +kernel)
  have s5 : Nat.Prime 0xd3801f255fc4d9d1155742b6f20861e272a2caf53c147 := verifyPoint 169 0x0 0x5d9b22ecfdae7f4a250872cb914958fe2991c8008f692 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x34c499f8ab65378de5c60486803714e6b28113d3f1abd28d86cd3 := verifyPoint 180 0x0 0x1826d9c312151170b9df43246d47d458f0b7469ec3c6677345c44 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x116dfb8e6c99efb725c4861ca64270a9b27bc462ee1d0e82471f4d44dc8d := verifyPoint 210 0x0 0x967b91a71f5b4fa6e4f0bfeac064b2bfcd0502d3ec9c42de5ca04bc2776 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x370b8ee3e0dedc03affcc90a411b1235ace36401cdde5010ad51459e5c8ea258b := verifyPoint 237 0x0 0xed03ce5aa42dd6c23a6e61d6fc17d40ca8c593f2267e46a9fbae4480ae3b9cd0 s7 (by decide +kernel)
  have s9 : Nat.Prime 0xae6357227bbd59d704cae3afb4192016471e56b4e44bcb6783e86f17c2a89df5400553bb := verifyPoint 258 0xdb15b7a559672f164a3bb41ba993e2673f8be3ece52e086e1146f59a977516ea6d643cd 0x5d8454d882e1dec2a42903c1b5a4debe9e6d1bf4287838d40356193b9f86cee80a6e9e05 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xd3e59510567ac3f9d442c748aec5c78d11ca4e0771deb09bd1c81792fd6b17b51f33ec3f549d := verifyPoint 288 0x0 0xbebfedbecbdb381dee7fb9927da35c008084437d4181be98940ff1ab37552d8d92c5c8dbf3a2 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x53918f0f5e10298c463a2058c263ea9eaade34711b6e96091d18009ce91a91f56ac28510bced9ea0c9 := verifyPoint 304 0x24102c935d73bf05b0f03353d8a9dec4c6f89f4cfede8365a9f7cf6f4abd03886a7a96fe45e8eced5d 0x20b35bee9b612803fa47b5b751fe3ac98c52dfd2d8f078332e38063bd7ae313ae005db7604a33fa440 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x7cbd08f9e40b0fa6346c7fdb8082f81abee36da6b2bd89193ee066cd45aaef585833ea400000000000000001 := verifyPoint 327 0x36f797dd7db9618169d87331e72c1897b89f962850363f235fdf36624bb43fb820196a556815e3edb6cb2d84 0x5b8e84366cb254c3bf4cdaf266792832db638980e01e72f90ea34237eecd737059f9a7fc8534041813130253 s11 (by decide +kernel)
  exact ⟨1, by decide, by decide, s12⟩

private theorem ml491 : Nat.Prime 0x1eb := by norm_num

private theorem ml25321 : Nat.Prime 0x62e9 := certify 19 (factor 1 ml211 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml1063483 : Nat.Prime 0x103a3b := certify 2 (factor 1 ml25321 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml12761797 : Nat.Prime 0xc2bac5 := certify 2 (factor 1 ml1063483 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml375962539621 : Nat.Prime 0x57891d1665 := certify 2 (factor 1 ml12761797 (factor 1 ml491 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml129681510716550773 : Nat.Prime 0x1ccb8a59c322e75 := certify 3 (factor 1 ml375962539621 (factor 1 ml127 (factor 1 ml97 (factor 1 ml7 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml4594019908464140620037293 : Nat.Prime 0x3ccd251797b7d18827cad := certify 2 (factor 1 ml129681510716550773 (factor 1 ml997 (factor 1 ml47 (factor 1 ml7 (factor 3 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift74 : ∃ r : ℕ, 1 ≤ r ∧ r < (74+1)^2 ∧ (Nat.factorial 74 + r).Prime := by
  have s0 : Nat.Prime 0x26b1ec7a57201093b44b6bb4ef92a9 := verifyPoint 82 0x0 0x182de41713819a3d7978dd37db3668 ml4594019908464140620037293 (by decide +kernel)
  have s1 : Nat.Prime 0x9ac7b1e95c80426743a2268908ed91 := verifyPoint 118 0x955dc2f98c6945cc636937573a5500 0x6f6e0e77454cb3e01ea6166b9ebc77 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x21b71ae032822c8e054cd48cc61a7e43e95a1 := verifyPoint 120 0x7c2f0d40b594f71c4622c8f2ae008aa308cb 0x199edc390357c29b33207fbb74cfc83f56d8f s1 (by decide +kernel)
  have s3 : Nat.Prime 0xff019bdde990bd88935a1aacd08bebcf126ee8e76c87 := verifyPoint 146 0xa2df11a12aa609ffaf7f1bc70358c3b19183f7b87160 0x61799eeee9415113c01230be4f16ef6031df228ae467 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x40aef2f02cb856c44d66b73a4a6b7a718e12d25c7a3b6a931298bff3ee5 := verifyPoint 176 0x2c82a11e958631b12b75a5041203679a14a9669dbf6f1a49112d5468042 0x268754b8d38ab9a34b34c8fe082c9751ed44b7e1a51a3a52a52a953bc84 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x8cd01c2230c03c3e22cac344e4e4b9969d2ebd98925c46ee747de1101a1c54815b81 := verifyPoint 235 0x1621246e21573ef0fa4f24f802ac59fae7f5165eb7b40b67792607856a98c238b20 0x6595916a5bf45aea616f242725005267010690c5d24644ba83840969b9c35980495f s4 (by decide +kernel)
  have s6 : Nat.Prime 0x6f1c3632fa77af890773fe145c9c7a70d7f20bbc32ee97517392dded8450f45dd88ba5 := verifyPoint 272 0x2b624bf97e14ef9eecb26341109eee7298c192d41340e246e773913f360a3f294eb5cb 0x34796af5c24bbf11fd5b88ade9960b4f0e92355dfac7d0689fb71947a82ad1a59cb66d s5 (by decide +kernel)
  have s7 : Nat.Prime 0x7dddf565bfbb94d93a7165d310e942b3d4a01e6d890120831a45c551d2cf0b04d3945cc19 := verifyPoint 279 0x23f1b2925723c41c7e15eb562728d1455504ae481a62b75e974df6f4642ac26aecfd48767 0x17dc0e450c20d6ea9fb9c3abb7e9ed2edaef560a92307bdc3996b01c7507e757982bfb5f4 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1fca3e57d764843a9bae9623068f5f09a003c32441851a26762248f825e8991cd830c3b109e913 := verifyPoint 291 0x11abce2536e9f118fffc0f5a58a61b42c6b402bed56766cbdc01ea05cbabe01194362a93a0b2c0 0x17ebe753b12feadd27152ba535dc8db0d140fbc99578fbbbef52c9741e5e6d4b9d99b68059812 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x200d04158a982ce8ed7852a149e8c34dfbb6e181f17b638eda3a0ce57fce9305ddf70dc74f239047e92952ea3 := verifyPoint 309 0x0 0x6023c1b28bc4d3369de1c0b54ed4561bfa8974ba8deba5472b640a084340be8b1d9b5d1e00cb132d0a58a05e s8 (by decide +kernel)
  have s10 : Nat.Prime 0x240ea4983beb32860b275cf57325dbb7bb2dbdb22faac9a14c2cddb75623692f897f01b68000000000000000b3 := verifyPoint 354 0xf6256484f083bd78f700b7a3c63b4ecb2862be899e5d9064e084ab2c745a76f86cd8a97ac5350882e6424bb5 0x12c802313939f94ba6726efba07f54f5b278395795771b08fa83d02bd06bb929ce1366f86602f8484262f3aff4 s9 (by decide +kernel)
  exact ⟨179, by decide, by decide, s10⟩

private theorem ml19417 : Nat.Prime 0x4bd9 := certify 5 (factor 1 ml809 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml10169 : Nat.Prime 0x27b9 := certify 3 (factor 1 ml41 (factor 1 ml31 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml4969 : Nat.Prime 0x1369 := certify 11 (factor 1 ml23 (factor 3 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml258389 : Nat.Prime 0x3f155 := certify 2 (factor 1 ml4969 (factor 1 ml13 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml551787125611 : Nat.Prime 0x8079135b6b := certify 10 (factor 1 ml258389 (factor 1 ml10169 (factor 1 ml7 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml4261085071280320477771 : Nat.Prime 0xe6fe6f3822178afa4b := certify 2 (factor 1 ml551787125611 (factor 1 ml19417 (factor 1 ml491 (factor 1 ml5 (factor 4 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift75 : ∃ r : ℕ, 1 ≤ r ∧ r < (75+1)^2 ∧ (Nat.factorial 75 + r).Prime := by
  have s0 : Nat.Prime 0x8310a64fa860133bc5a075974f := verifyPoint 72 0x0 0x25d243c79a056a26ca15012f8e ml4261085071280320477771 (by decide +kernel)
  have s1 : Nat.Prime 0x9add87745328fd3be7b1f34e8f27f20a3 := verifyPoint 104 0x0 0x32d199bb016cb68ff08e4d439e411d45 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x7997ef5a554b2ed4048d004b5d1942f6b9d := verifyPoint 132 0x0 0x75f08eaa811aeac615ebeb611266bcdb364 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3ae597efc1506aaeb1f893ba7c7e4d99c7487 := verifyPoint 139 0x0 0x2843e1c0ecf2e3cd35f07559abcaf12ec3f81 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x39b82868f0ccaea4811a51af30277e05c6520cfc2fb := verifyPoint 146 0x0 0x11bf9ffa9a90f667e357610418e7ecdc90a08c9b067 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x9c5b7a97a6aeb7e7e92ac7da7b12f880b3553bd139bd38b := verifyPoint 170 0x0 0x1e965289f3dc4e15197d6452aa898668e37cdbcf76ebd34 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xc2bfedefef99a4e4cd2888d1f1984ca562531e0a80ec6c84ad6ce35 := verifyPoint 188 0x0 0x9fde70ca4f0d53c6dfec0f337d315347137e7998e9a491b02fd5ec2 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x76d2fe7aaede6c7da1b4c54aa839f9128f3c335eab5d4b2de52fabf471d := verifyPoint 220 0x29b59415ee844fde1c9a996cc6bf783f4136fc1f6e5c57cc66e9bc4c04f 0x827c97ff7a49af596ab3efbf5be59320f4ab9f7e697b85d8d554829fd5 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x25c288b24875da85e4550bf9fb797c32e04a82a3e7f5869c39427e96baed9cd := verifyPoint 235 0xca6e7197ec0b192634155a0daad2201d668a23643843b05675ca4259997b47 0x1f69b88c6d6d651f7017e51e0544db9e630a3f90e3f6c4c7600276511d27264 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x4aabf2d28fcb0f6346c92eef198cfddba1b3cc86033e2a213e6fc1d08d0fe22b4f := verifyPoint 250 0x0 0x3c455e7de45eefcc6b89633309dc0715cecf7cc3a0c91012a866fb01b98e163783 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x621b0f23e249623487a51bf8c4cabc1a89ccd8c635e0941fdd33fa3f094bcf3fa3141b := verifyPoint 263 0x0 0x1fe99069216f21e354a65a0d82edb415669904cf68a39aac4580ac858ccce8f7adbc00 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x704343f9e80f86f2653aaa1f2d6c6d71d0d32afd387d42abfbfba0827ae5df8e77a2adc915d3e11 := verifyPoint 279 0xf0253a9f6db309b974cd9c917d821a403e2123b1a67c8060c66ca73a5d297ce0127ac2ecd948ae 0x140ea98f16001d5fa15c7d0f7305e849e01b1ea7bcc36ffc3b1160ef035826fd7c8f142bf6f18c5 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xa3825f157f733af7bb96911b02c96ca4351c54d77cdbafe7f963cb475735b622b569efcd1074710795002879 := verifyPoint 315 0x40e69154a358933077be2f8f35a55132075f657451050c57134c9126868ba3f8e95c755e3c1272c623271c98 0x7892ce4d82b43f1828603d84ec4fae19cf61b6535b63648ad3f61b1e9d9ed86f175fc0cd4b534b872e772ff9 s11 (by decide +kernel)
  have s13 : Nat.Prime 0xa904a38998de7cd4544883be8bc175ed3d6669333f70912415124f4b63c5fd0ed483580778000000000000000e5 := verifyPoint 352 0x2e1660d435e1dfc92b593933259ac06b108c36f8d6eedae80a9bd768d0c586adf2310824d9ca3fc3169fc6a77a3 0x3250051a22572290a5a01bac255d90a5ae08785b430480252133c2482dc6ddb8d14cf9c0585ffc0e98efe665ecd s12 (by decide +kernel)
  exact ⟨229, by decide, by decide, s13⟩

private theorem ml1499 : Nat.Prime 0x5db := certify 2 (factor 1 ml107 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml7171217 : Nat.Prime 0x6d6c91 := certify 3 (factor 1 ml1499 (factor 1 ml23 (factor 1 ml13 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml509 : Nat.Prime 0x1fd := by norm_num

private theorem ml1019 : Nat.Prime 0x3fb := certify 2 (factor 1 ml509 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml659 : Nat.Prime 0x293 := by norm_num

private theorem ml11863 : Nat.Prime 0x2e57 := certify 3 (factor 1 ml659 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml260987 : Nat.Prime 0x3fb7b := certify 2 (factor 1 ml11863 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml56912391143 : Nat.Prime 0xd403e2be7 := certify 5 (factor 1 ml260987 (factor 1 ml1019 (factor 1 ml107 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml408947369089081693063 : Nat.Prime 0x162b48e97d91465387 := certify 3 (factor 1 ml56912391143 (factor 1 ml7171217 (factor 1 ml167 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift76 : ∃ r : ℕ, 1 ≤ r ∧ r < (76+1)^2 ∧ (Nat.factorial 76 + r).Prime := by
  have s0 : Nat.Prime 0x27da299ce55be5cefaae133586f7 := verifyPoint 69 0x0 0x22987d92e57d243f17f8a3e87e6b ml408947369089081693063 (by decide +kernel)
  have s1 : Nat.Prime 0x2d54c7eb733cddd02b70e0b36a77224cee7b115 := verifyPoint 110 0x0 0xc947afa3b1f243ddb222f09f68b3e030173127 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x14eb4934f49e11789adc061d803d14881aca4e52c8e13b3 := verifyPoint 154 0x0 0x14c3b879b51fd15388b7598ae33f9b7099bcd8e8b22d8b0 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1db143a769b5026d786ff65b8f247c2a6fcb61c445e389e54e7bc9636f7 := verifyPoint 185 0x1fc80ed834a227d5639733012812b1ace73457dae1e4188e76f49b801c 0x31a6bcb97e8898b9acc555771288c1d99989e1771be6d748ecee74fd0d s2 (by decide +kernel)
  have s4 : Nat.Prime 0x6f58bdb3cc66c91a83a3dbd758c8d2c1ac0cda752b523299f8439d500f59 := verifyPoint 233 0x29483c87e7eaaff860a46a43791249b0860f514076dd52380a09d3710015 0x18fff37f686d19e1eb464f89a2051285ce73c7658a200c5a0a53860fb87 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x405f4dabf22b6c43541abb187f5419c8b4b55265d3017d57d45a7b535d5551 := verifyPoint 239 0x1cdad593f064bf9b593d40d371ce3626dcb81ba92b7fec6f82137e96ed086e 0x2a8ab585310be3ec909f8e0b16f122de1bb03e95e4522a4809e717765dc6c9 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x202fa6d5f915b621aa0d5d8c3faa0ce18bb41ac29ef5a896e68f280ae3af3ff := verifyPoint 247 0x91e7ace20304d221e1be2a2e3a01379efae13419b3c76d2e94611c28855a6b 0x1c4d4b82b99b1da2856172cba7171ce36e25a5e8ceee9da33457762ef1ddcf1 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x151057920f2f35a97c0c562ff90562b2091b82c1df8a7a386a5df3c2534061b8eda10b := verifyPoint 250 0xc8ee012a2f8d0f82e4f675a7050cb3f56ad82e0ed9bde91d2b0e3e432494b42648945 0x16cdc5e989a4d44ebb0cdf810ada5efa2002df9650762146966ab21b8f42894e2fcb0 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xfcc41ad8b63683f1d0940a3fac40a0586d55320f812f86546fd00f8658382ba6007ef3 := verifyPoint 277 0x0 0x7ce11f2fe40fdf61d4e4f882c42e3f52b38c4392aef34606ed8637786d47944a9ea60e s7 (by decide +kernel)
  have s9 : Nat.Prime 0x4ffa0c7e91a73fbf82fed73e258072bbfa97c05d8c5011a68662649514e2da2b57dde8cb1 := verifyPoint 280 0x357f92cd0f0506b72f6b05e4b4aa7cb0f68a4bc84eece3ac1eeec5ffdf13b0c6e67904919 0x20d3ffd8980181bf4d716a3316f628212ef7e722fadb5807e4b3406324cee82d5e4fa24bf s8 (by decide +kernel)
  have s10 : Nat.Prime 0x2c9076142af5aa4b4cec73b467d625368709eccd2f6b9cfd0fcab44a766afaba667d98dc2f839d := verifyPoint 291 0x0 0xc48c21f9352b36aabd2bb9f294773bcbcd9fdbafc90c4271f2af532a4bef8112addaa137df0d s9 (by decide +kernel)
  have s11 : Nat.Prime 0x718e0ef8606521abaf55f73956afc968a34d711766d301ff1f752596704187775dc90c1ab036b795e983 := verifyPoint 310 0xa2d03f36373adb0e55cc62c3d6e9f3301a3b5481899ef0e47c87f6ce73aa2ed499d5a1fdba261fef40c 0x243d2fe991961b2baf51d0195004d8116800dbb7d4e26933ad505425cbfcf88ba45c59a78b6ee1f61fe s10 (by decide +kernel)
  have s12 : Nat.Prime 0x123f0bd62080beee31d376f31da1f9d256a0dfb87107c9c72b7dfd606beeb175d3e4270d5d91c412c8eebfa3da9b := verifyPoint 335 0x373d5452c9fc6db57ba77dfa7b95615843fb10408170ad442c6e34415abbd5ada348bd12eebbf2bf092f5c4797e 0x109ce1f587b9cd1c2913b6fe09492adbfc5f9ecec0bec6616ffaaad1ad9732cfec306a2ecdd4a5787b7197e6fd1f s11 (by decide +kernel)
  have s13 : Nat.Prime 0x322d608cd9620d0f0905871c917d6f026e3a673b36d56b16b6416f8a619ec7206716fe2237a000000000000000071 := verifyPoint 365 0xc90c8955a5fd871ec0d0a334ac60419fe29a4adaecee972558db3f4966fcd61e68b37b219c457d8270b006b8179b 0x6745872edb9ffc420e1d8b26d00863777a53a40f39269a75fffe26e54470c1c38e42b052e67d4026ad5602a75fdb s12 (by decide +kernel)
  exact ⟨113, by decide, by decide, s13⟩

private theorem ml4801 : Nat.Prime 0x12c1 := certify 7 (factor 2 ml5 (factor 1 ml3 (factor 6 ml2 noFactors))) (by decide +kernel)

private theorem ml278459 : Nat.Prime 0x43fbb := certify 2 (factor 1 ml4801 (factor 1 ml29 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml512579 : Nat.Prime 0x7d243 := certify 2 (factor 1 ml1013 (factor 1 ml23 (factor 1 ml11 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml856393414567 : Nat.Prime 0xc7650677a7 := certify 5 (factor 1 ml512579 (factor 1 ml278459 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml73478554969848601 : Nat.Prime 0x1050c5b3f963b19 := certify 31 (factor 1 ml856393414567 (factor 1 ml13 (factor 1 ml11 (factor 2 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift77 : ∃ r : ℕ, 1 ≤ r ∧ r < (77+1)^2 ∧ (Nat.factorial 77 + r).Prime := by
  have s0 : Nat.Prime 0x84564c91979afc5c17d9c35fdb := verifyPoint 57 0x4a91bb6cd7996fede7817a40c 0x122ee23b05293ab0d3d1314c7f ml73478554969848601 (by decide +kernel)
  have s1 : Nat.Prime 0x39d026306499b8accbd079aa3bc83e7b7 := verifyPoint 104 0x0 0x2fe65913e1b26e94406d2ba140a225e2a s0 (by decide +kernel)
  have s2 : Nat.Prime 0x12349fc118d40f22a041ccaa880a0fd2abf88e205104d9 := verifyPoint 130 0x0 0x7b209d6889c5268935c5aac8af16f5a0c22ce8280e93c s1 (by decide +kernel)
  have s3 : Nat.Prime 0x189859e6a523d4267e52849845ae6af3ee725fbe1fb543aaf1 := verifyPoint 181 0x1094a56d731c3e227fb58f6ac7f3f63601a9ec2070b8af8e1b 0x754d02a4eefde852e252ed28b10ca6f5d27248a16df758a36 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xb3d8f9a198f668e1ee858caed94cc9351bbb30f04546b73550088b1 := verifyPoint 197 0x879bef0980986d4d72f823fc7cd7dac682fee615aa8b343018280ad 0x17003da03d4ab48cd376d2b67094080031e30542b9990b45d0f5c9c s3 (by decide +kernel)
  have s5 : Nat.Prime 0xe94961abf30d5a820ea681240108551a6ed95aeb7b0360a1e658243cdf1b0815a2c1 := verifyPoint 220 0xc946eb3e72139b8dcb09223fc387d4486d36560dea9242c43e89201f634bfdc7243b 0xfd6ef957786d8808880e2704db536b00082b166e1c3b872d64c55a8128390aee9a9 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xaef70940f64a03e18afce0db00c63fd3d32be8aa83bf5538ae2514a3c879955d2c52f := verifyPoint 272 0x0 0x7cd5ba7b008e914e1907ecafaadf17d1959e55a7fe49f23a87c572d2015fb151f9136 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2d4137b6942a7a8087dec346551c67436b53fe31d65c04e459d6b9747bc6ac84d36e5ed077e5cb := verifyPoint 276 0x26adc45dc3161472920907c874ae8d66f11a3adc40b06d5038ecd230c652ba915cf83babeb455d 0x64249ee564e63d0d50670f5cfc98cb17686f97c5c17f3d5dfe240faf5d3dd6ac5c1fd05709ab3 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x790ac4e2d87e7c9c9b1b6b4f7d634f4f45aa0d76df8becb90706f18abbd4a9dccdecc1ebfe3049316c4191 := verifyPoint 310 0x306adfd6c73a5a0a402f861fa31a43e2ce2f101736d23f0bed72d43cf6db52bf7781c012d4780d94600a1 0x34753164425628ab708bba0bedefe5b351c269dbc44c06f1e5a7dcae8d3cb2fdc8955ff66a38479a12b953 s7 (by decide +kernel)
  have s9 : Nat.Prime 0xf17a60a5d627ded85b6a9a397c2ba63bb27910ccf7e313694e48eea7b1b2f18f1eb805a6c76938904c2a720e40025 := verifyPoint 343 0x699657b716dae1e7b9a87cd3c618e634c87027ccd05c9a1b1eeff0d04fcef3e32870b8f75bde01e4db42aa2a3dcc7 0x9e553538ae5f9bd80024dcd41d6638b9a77e41ff71b3fc2ac6b1ee2b94d21d7bbc6d80df3cb6622d247882b0b3df s8 (by decide +kernel)
  have s10 : Nat.Prime 0xf17a60a5d627ded85b6a9a397c2ba63bb27910ccf7e3135d4d1ae8c9f5cc1e4bf01ea704abb2000000000000000001 := verifyPoint 372 0x9fb570b375ef553b4c3c7d306ff774ab944bc148b4c02989871e0b305e9d03a187744c7a001e4b263d9b90acd0af3a 0x5feee20254d619ba1bc09ed1fd45574eee25b954343aeffbb39d7c44bc498fa6837c81125caf2c5c186513ea0c41c5 s9 (by decide +kernel)
  exact ⟨1, by decide, by decide, s10⟩

private theorem ml1063 : Nat.Prime 0x427 := certify 3 (factor 1 ml59 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml5449 : Nat.Prime 0x1549 := certify 7 (factor 1 ml227 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml319057 : Nat.Prime 0x4de51 := certify 35 (factor 1 ml23 (factor 2 ml17 (factor 1 ml3 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml110884182801541 : Nat.Prime 0x64d93c53bc85 := certify 6 (factor 1 ml319057 (factor 1 ml5449 (factor 1 ml1063 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

private theorem ml170827728487322858437 : Nat.Prime 0x942b601f9a1c1b3c5 := certify 5 (factor 1 ml110884182801541 (factor 1 ml233 (factor 1 ml29 (factor 1 ml19 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift78 : ∃ r : ℕ, 1 ≤ r ∧ r < (78+1)^2 ∧ (Nat.factorial 78 + r).Prime := by
  have s0 : Nat.Prime 0x21fa1a40bebcf90940c6fe162f := verifyPoint 68 0x0 0x1b4adef5ae699df078488acd4d ml170827728487322858437 (by decide +kernel)
  have s1 : Nat.Prime 0x1a4328772a87d3184f456c3badb9ba0cb8d := verifyPoint 102 0x0 0x7e5542fcc46dc9c7f6b8107e96dc3ff72d s0 (by decide +kernel)
  have s2 : Nat.Prime 0x62d8dbc279bb113e93f207297ae56d439244efeb25 := verifyPoint 137 0x0 0x53cc4ba28fe86ed1049c3702e1611f33545ce2db3a s1 (by decide +kernel)
  have s3 : Nat.Prime 0x4edf5b077b903cb32fc18bfdbaff2606cda30e709784fdacdbfa3df9 := verifyPoint 167 0x0 0x342c3a21da872eb041f9f275ece62af69b9939e3eada3f73371ca1d0 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xec3a9bc199f62ecc7454488a188e1780a8250e7fbd33eb5f2f5e1fc3247aa9 := verifyPoint 223 0x0 0x2cef3bf0a06dc6f61f87d1b7502820815653ac63825f8c580a8a5e6e5eefde s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1f367d27c5fd0cc12aeac0e747940d03f866281a43998443d1bf229716b010cb8c083200d := verifyPoint 248 0x0 0x9a9ca3fcfc43c8c42bb543f65e171b564f7145d6012be8b3f2585d95e3f771e926d7aa84 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x3ca760d7265784580e8ea38ad9b573448a4e91d21b21240c52cab37998a9e1ee73fba0677b20799d29 := verifyPoint 289 0x0 0x8d538a18f02f5e3237a41056ba83e8cb2e4ca14fbe1ad3fef8e324b83f686be4db5c88853a43fb7e8 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2f391095820a0339ced56db40aa0154e4cee4be7e4b52fae8041d9b414c0f930b2cc2227c5a1ecb63672f := verifyPoint 326 0x0 0x2aa09974b63581de6ff86ee9827b67a8d9deb8f11f12c832884a87b820a4392c9a7346252da2b3a844e2f s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1b1dc485d9abbfda31c48dfe6219ec3bf62cd5962853ef5a0639e11fd3971591e3e75fa5eed899b6776ba8d := verifyPoint 338 0x0 0x12aec3ad541e52761e419f9ea680109a8389acbc20f6f0aeff1e045785dcc8136a87ffcb64fe9d19e20288c s7 (by decide +kernel)
  have s9 : Nat.Prime 0xfd43067e24031cdee6d2ca32e6401d64083cbedd72a84603b626dc7edd7d197ebad4849a05b21f47b58091517 := verifyPoint 345 0x5aa9e14e1786f11fdc4db08d134cfb1f54b85e559d58836eda0eafda249db64739e2981e1e5b824e8fbddd044 0x30595bc2cc74a285e9f29edcb46986f61f2d863321a6926a3e0e5c4402af05985f2794cd3c9a2ffbc9c0c21fe s8 (by decide +kernel)
  have s10 : Nat.Prime 0x49934972874025e5ebda7afd83d54ca63060e31e73872fe66d7e32ed88e4313b232956e36c503c000000000000000071 := verifyPoint 356 0x3806191331d25a0e49f15310b6ed5197d5178c443affbaec404e838bcfb8e95a63a324d8edff74fe3e859f9d9182bbf1 0x1e75c3b863187a157e11f39da36b898074057c5288f63c3c59af4909b005d3390d06a8cea836d0f8415c4c11961fea98 s9 (by decide +kernel)
  exact ⟨113, by decide, by decide, s10⟩

private theorem ml2441 : Nat.Prime 0x989 := certify 6 (factor 1 ml61 (factor 1 ml5 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml312563 : Nat.Prime 0x4c4f3 := certify 2 (factor 1 ml317 (factor 1 ml29 (factor 1 ml17 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml251300653 : Nat.Prime 0xefa8b2d := certify 5 (factor 1 ml312563 (factor 1 ml67 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml6709 : Nat.Prime 0x1a35 := certify 2 (factor 1 ml43 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml422689 : Nat.Prime 0x67321 := certify 26 (factor 1 ml37 (factor 1 ml17 (factor 1 ml7 (factor 1 ml3 (factor 5 ml2 noFactors))))) (by decide +kernel)

private theorem ml4226891 : Nat.Prime 0x407f4b := certify 2 (factor 1 ml422689 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2382089784397 : Nat.Prime 0x22a9f9d8c4d := certify 14 (factor 1 ml4226891 (factor 1 ml6709 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml17534798081134753856871373 : Nat.Prime 0xe81234f05da2ad30bdbcd := certify 2 (factor 1 ml2382089784397 (factor 1 ml251300653 (factor 1 ml2441 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift79 : ∃ r : ℕ, 1 ≤ r ∧ r < (79+1)^2 ∧ (Nat.factorial 79 + r).Prime := by
  have s0 : Nat.Prime 0x5aa71cade48ecbc614de75d := verifyPoint 84 0x347606f3e482759c048dd2f 0x1d8c431291e0133ed187c64 ml17534798081134753856871373 (by decide +kernel)
  have s1 : Nat.Prime 0x91fb0fdfba95a0f61b92f24b616000d := verifyPoint 91 0x1db1cb8b942ed74ab309ad4849d6ed3 0x8134cb17a291cbc81f5c1c8ef70b43f s0 (by decide +kernel)
  have s2 : Nat.Prime 0x179ed6c4167b1f04ecc3824204044036dc6e1ed9 := verifyPoint 124 0x0 0x4e087504ee1728c85df0599de15e5078fdcd5b s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3a0e11f36b11143966bc75d192a285e601a079a90e29 := verifyPoint 157 0x0 0x348a7822657272b66abdf5519acb1b874a7eea61e016 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x3b989eb2ca2f283ba917fb7ecbe4e5d3ba17ea712cf27f97b := verifyPoint 174 0x0 0x372c89997636a4e9425598658d6be8de72d23357e702fe19 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x15f49f32eb70b27b75b6de8a914d8a370eaf674cd2f87ea4b2e5972b := verifyPoint 194 0x0 0x103a82f562ac5c65b14097e886b74777e9766eca1735fa2960bd89f5 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x250ccca5ed4e2d3056a49789d53308170af9cd89c5fb33196f97d8033 := verifyPoint 221 0x0 0x1356f2fe6584f9462977ea7455a53b5276a5b9ab1e16eb15ee5585a06 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x14b8e50f064edc9d8ca12a1996c361da93bb7b1863be6b361448fea1e93b4e117ab7 := verifyPoint 226 0x14ae1c175111cd476b34429a914e7e238d50f738ad7f6d3847d32857f98d1e9438ef 0x106002425794d32ac94213a1ac85cb992c1eee4abb2ec2579b0f3cb517a21da23fdd s6 (by decide +kernel)
  have s8 : Nat.Prime 0xbd7ec6a264af276cb6fdc5fbffa8add3c8f7cb472d0b14d0a265cb4b788275c2d454fb := verifyPoint 269 0xb9fd62a098d5fbef6293d31b221b73065a4f8b716e3d702b233606aa077f75c1040027 0x356ec2d64c297ff2ab854855b0892d450676bed554c52ebd4e3c8b920f225212b319fe s7 (by decide +kernel)
  have s9 : Nat.Prime 0x596633a956ac6e2853932135fccf67589aff9fc417710ecda11dcccace67157d6952d96a43af7 := verifyPoint 280 0x16378d886c65946691661a166884c48dc56256fa1058e2d7327bf31f1f642285a4deb6eeb11cf 0x168bb7b93cd1097b1f41abdb0407a3f95fc0efc4243b063cb321ef5075af63216fed9e029cc0b s8 (by decide +kernel)
  have s10 : Nat.Prime 0x16598cea55ab1b8a14e4c84d7f33d9d626bfe7ec5998abf8dcd7cedc76ccb0a12b7819c8fc1f33 := verifyPoint 307 0x0 0x6fe6d486e08f2f3cc4b699c8393d3ee7192941d32162197dca3b69941f398597bb45db4356a83 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x45d3d338c700554c8930b7db76318b75a666b475ebab32d13f8ea8b1bd969e09d8270b823121a250e65f := verifyPoint 309 0x0 0x30fc949cf9a39a0a68a40a0ee06ebd29063a14cf474a48aea74e04bd0dd990a69322fda286d87dfef9a5 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x1a5fbfdc01e060036b984c6db23494f47ec05550e1c8ef48916537452b0c7a9cdc13566db5b7844e6c166ba0d3835 := verifyPoint 335 0x0 0x5989970a37e7c23ab5f6b262bcb472d4ff9018d5f000113420c69cefe4c4e1182aa725062811298c33b113dd3fa3 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x16b473aa57bccbb1f3c86bf43baed2a748ede61665a6b7c81bc9f1b74d3e6b313fd9c1d02e6cc28400000000000000010f := verifyPoint 369 0x33b5d0e70fa8b298542261d72e63170bf511e61aad91719ce7313ccddc2bfed7abd006f46333ad1ae18de0d1187a25680 0x108bca1883fcb235d1bc13b0f204f3264d0bed1e1088e64fdc685109452d8ce50e0ff0832b0707a3bc17b183c812e74fb2 s12 (by decide +kernel)
  exact ⟨271, by decide, by decide, s13⟩

private theorem ml571861 : Nat.Prime 0x8b9d5 := certify 2 (factor 1 ml353 (factor 1 ml5 (factor 4 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml9719 : Nat.Prime 0x25f7 := certify 17 (factor 1 ml113 (factor 1 ml43 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml7600259 : Nat.Prime 0x73f883 := certify 2 (factor 1 ml9719 (factor 1 ml23 (factor 1 ml17 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml60802073 : Nat.Prime 0x39fc419 := certify 3 (factor 1 ml7600259 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml729624877 : Nat.Prime 0x2b7d312d := certify 6 (factor 1 ml60802073 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml32198345822011 : Nat.Prime 0x1d48c2f70f3b := certify 3 (factor 1 ml729624877 (factor 1 ml1471 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1401743207463933959952289 : Nat.Prime 0x128d4a6cb52a3743f57a1 := certify 22 (factor 1 ml32198345822011 (factor 1 ml571861 (factor 1 ml61 (factor 1 ml13 (factor 1 ml3 (factor 5 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift80 : ∃ r : ℕ, 1 ≤ r ∧ r < (80+1)^2 ∧ (Nat.factorial 80 + r).Prime := by
  have s0 : Nat.Prime 0x325f35d42b66a148bf8a4607eb65e9 := verifyPoint 81 0x1e5f3942fde53d91870cc1255a6e5e 0x12eb5162aa2ac0591d50b7270eeb50 ml1401743207463933959952289 (by decide +kernel)
  have s1 : Nat.Prime 0x8926c7cdb10779e622daef181c2e9ca3f0eebc25f1 := verifyPoint 118 0x23eec6f453a50aa6cb260167b60e8272daf2e2650c 0x726b855e46b0e87be2897c52efebdef7a3ae636333 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xa2394f2f42a6bc465d751def91c374874f383f2f2876b5d := verifyPoint 168 0x71e53fab80c0a9cd0076b98de5ebfed0b22e0c554cd2062 0x463c1f0ceb5099ddd1597f59b99ee145ba4852d75c5c125 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xc5f51f176cc4b6150fd332e8a68b689c1d32184a25dc25317bde83b9b6a9 := verifyPoint 188 0x6a87b955d227ddded31f99926105659198adeee418e5e974485b8b07d00e 0x169bc6514b1d18d2094f785541ba7595a319d979ec3ca1691f0cde7d859c s2 (by decide +kernel)
  have s4 : Nat.Prime 0x7998d159238fd4d86ff87b05684d2205e1d305ff47cc786e81de21624a11c49 := verifyPoint 240 0x4c82e56372b45e4f727dd01956df6ed526cd847a23036b3dd3da419a2861e50 0x45616a11f9b257ff0dabba421f76ce32088e2b6998c4ecfdb462e52a4f3aa93 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xc6cd20e9e7466711807e11dc37012892fd4147f9d84e4e82b70001f00990ce8197013177d7 := verifyPoint 251 0x256821b7f7255ca0e809f5e483a6f86dff97f7d6e2caeb6fb546571b82675c704aabdffe41 0x518c0ac34948bba8a23621b1ad3ac6b3a48728fe852502f8706aefca61673a09d16c70d96d s4 (by decide +kernel)
  have s6 : Nat.Prime 0x18d9a41d3ce8cce2300fc23b86e025125fa827420d608b22c000da2a4646eb601dcb7f934bd := verifyPoint 296 0x161f5abee044c0b760f9e0ca31143c41cdc837d01ef20be9a50f95dac4f8edc6e06c074fe0f 0x1537958d1bff31e9dfc6e86f9c0cb0619d5df4ffa9d2436107e50a2660e4cde92aee114895b s5 (by decide +kernel)
  have s7 : Nat.Prime 0x18d9a41d3ce8cce2300fc23b86e025125fa826ec2ef4c5814f1843b35efa2c2c8c5256a6bfb3 := verifyPoint 297 0x12d3fd2adc873069647d93e0073434f6bde4556f97e056958eca05b3a20eb25f259451e64e69 0x45c05b58babfe717e977fa6de9d41d5d86f9ec942ed73c9b8a5ee91008aadc130d8a1bd1ff9 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x8d55d5664a6c0d467159a0b28f1ad2d8800c5da6fe5292f09b02afa859374137a7affc47fcb53 := verifyPoint 301 0x0 0x177bdf32acdbadd313e9a153e88566286e6762a3b422c1a4ffb6990ac8c3d853b22c4afda2326 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x3a02225a9e61f3e1233ca17122bd46213472b147df09e2d80396cdc233b654fe386cd2e5528a83e55d7 := verifyPoint 308 0x1b451013ad32bc8edbf6183b5bd4faef5965f0ecf9dd2db8da5dd9a0479a3ee6e590afca2011ea516c4 0x17dba7fa095f59a2009c66c89c8a880abd8ef18a1430687e41d4e354b2f3373a23141562c5c4a064827 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x29b188b121d66749d153940950f80a67ddb26f6ba81d71ea70b209581cc2e4018a957f5d04901c2c187e3 := verifyPoint 330 0x103bff03654930ac7e834677622c7848438a1af16ce879f6d50fec77e3e851633f0f07593a831953b6174 0x20c5115619708771d34bbe1f4a90e20c22fca08baed56f3b6375d052007b2a4d17e12b61a0b3d09395fa3 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x748b0a4865bea20932e93107c77f74ea2b643775bb6bda92166769a95239ce4fcb814069e67f72149e2a018a8f48a7 := verifyPoint 338 0x0 0x692177d667cc28fcc78b538d3534fe4c6708ebb086762d093c727a071b69d29abfc3e2a17cff68218665ce250d0eaa s10 (by decide +kernel)
  have s12 : Nat.Prime 0x425a291ab7ed48c0bcbc43aa2dd4d0d052344e934774a7b0d5da24e34d859b05bd5461cbd9b71465cddf9183b0d33323b := verifyPoint 375 0x1131171d85ceee13be135dfeae5cf234c6932e99db135856aaffba00ee8074fcb57b720b8aaf0c7e9ce84e84470af057e 0x2b7e80e2d77faf03fcba94a4f619dc9c9091d3c5d164539cf9c3214196254922b73799b61c9eb59ccce3241d5fcf29676 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x71864253b6affa79c2ea1bc52a6a1d446ca57e6ffc4196e88af1b894823817f63f40c910e81fcc94000000000000000006b := verifyPoint 387 0x3969bc6ec6fc1000ceba4bf016e8563067355bd522e3d90b0eea9a88d8d1c2abc50835c74e76308f9f226c7039186d3ffe1 0x1007dae8dee1c6f8bd537050ee9c6b1d123c6a1f41e380871450367fa25a4c4307ae9cebf82ed88191f0d588243a66c4493 s12 (by decide +kernel)
  exact ⟨107, by decide, by decide, s13⟩

private theorem ml233173 : Nat.Prime 0x38ed5 := certify 2 (factor 1 ml127 (factor 1 ml17 (factor 3 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml1399039 : Nat.Prime 0x1558ff := certify 3 (factor 1 ml233173 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2206829 : Nat.Prime 0x21ac6d := certify 2 (factor 2 ml37 (factor 1 ml31 (factor 1 ml13 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml8990621347 : Nat.Prime 0x217e1fea3 := certify 3 (factor 1 ml2206829 (factor 1 ml97 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml75469379392113199 : Nat.Prime 0x10c1f002e160a2f := certify 3 (factor 1 ml8990621347 (factor 1 ml1399039 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift81 : ∃ r : ℕ, 1 ≤ r ∧ r < (81+1)^2 ∧ (Nat.factorial 81 + r).Prime := by
  have s0 : Nat.Prime 0xa3ebd747e20e8ae5fa96147ea5 := verifyPoint 57 0x0 0x34ddcb953548f8cb95a71c3449 ml75469379392113199 (by decide +kernel)
  have s1 : Nat.Prime 0xd00ed0ffad64a85ab38cfeae66d5d6d05cc11c1 := verifyPoint 104 0xdb4230dab891ce6fe11bfcf4b94c47dc0980db 0x89dcc5f8790eb620f6ef32dc22400eff324bb96 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x6a9824446abd94b70292df0bace838364ac3277517ab := verifyPoint 156 0x29fb0b7be19c627d57155b193bcc7b1e8e5b10caf7ab 0xe46df49d79a4bc9f6eae037426d0e815c876ed7f360 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x492ec50ac84748074322df83344865552e1aa71013b3f7c3ad9 := verifyPoint 175 0x0 0x40ddda4ad0f605ec89870c130204f8d8f34f85b75b4dc6bfda8 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xa8609b59cecc00b8b5773c40df5db34afc246027906de12540411 := verifyPoint 203 0x0 0x6468edb171d8cb539132f9cb1815767bba0ffb0f2efd56ff42fa1 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x111980afbe07c8af6f1758e154a20bcd8a818b848ca5a5ad94f16a509505 := verifyPoint 212 0x0 0xec0583968c71244d1c75409161dde6aac1d92a9b96af64ca3eb09fd9667 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x1a656f5911eb1bae358fe12a06bd7d32cd17726d8fe5756fc4346ab4594c658f9 := verifyPoint 237 0x0 0x526b0d8978d6dfdb8c21a7b474d882ccfd89816bc6026e5c301c20eb5b47136a s5 (by decide +kernel)
  have s7 : Nat.Prime 0x8b71a00462f306b31d0643322da7053dc8498b1610272ca4b34a7280bb1f6449165c5fbcc3 := verifyPoint 257 0x0 0x8a98cd9bf29cbe2e59e719f187f1115ac953917c0053aad2485367ae55aca071fcd47afc96 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x37e892c077f9f99371ff3339a0b40ce892e698450ccfb2d34169090c6bfe6106a0f012310663887ad := verifyPoint 296 0x0 0x538fe1027a29d031d42137e77a75cb471fbc2d3940a5f67f6c83435cdee9e4d50b0fa75c42f145d5 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x21d6f012efa45da4d6f241b5998b8ba79a94773f62126a6e267cb5fed4d3f8457dddb7143b3ba8db50de0425439 := verifyPoint 322 0x0 0x1ff8a20f775c69091abcd0c5ac5ac33faabeef8fe7a5c03d1a147abc9d013368ecc780d1fd39d3d561b012a9bf s8 (by decide +kernel)
  have s10 : Nat.Prime 0x23eb7afc7ccdae4086ac12c9626b9342a6605d016ed0c0bf93f67b66fd33bf94ea037f9e59720fbad400000000000000002bd := verifyPoint 362 0x1d043c239f0c903278653dbd184e0438fd1d9d830e8620d39efa6a386ad0d05e8e1ba37c7deed093ba6f56c3456a5261ad720 0x20684ddeb5a5239ed525f23c2f95b9a54da462021296cfd0c52833108f89ecb2dfc23cb5a0dfc2904074d1bdbe87131648dd6 s9 (by decide +kernel)
  exact ⟨701, by decide, by decide, s10⟩

private theorem ml2053 : Nat.Prime 0x805 := certify 2 (factor 1 ml19 (factor 3 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml55931 : Nat.Prime 0xda7b := certify 6 (factor 1 ml47 (factor 1 ml17 (factor 1 ml7 (factor 1 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml111863 : Nat.Prime 0x1b4f7 := certify 5 (factor 1 ml55931 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml580693 : Nat.Prime 0x8dc55 := certify 2 (factor 1 ml223 (factor 1 ml31 (factor 1 ml7 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml17069939117328257 : Nat.Prime 0x3ca504e96d0781 := certify 3 (factor 1 ml580693 (factor 1 ml111863 (factor 1 ml2053 (factor 7 ml2 noFactors)))) (by decide +kernel)

private theorem ml102419634703969543 : Nat.Prime 0x16bde1d788e2d07 := certify 3 (factor 1 ml17069939117328257 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml706695479457389846701 : Nat.Prime 0x264f5eb2555815a0ad := certify 2 (factor 1 ml102419634703969543 (factor 1 ml23 (factor 2 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift82 : ∃ r : ℕ, 1 ≤ r ∧ r < (82+1)^2 ∧ (Nat.factorial 82 + r).Prime := by
  have s0 : Nat.Prime 0x220f22523dddc76982b78a2be5945 := verifyPoint 70 0x0 0x15fb4ec33356e4731b3fce5915adc ml706695479457389846701 (by decide +kernel)
  have s1 : Nat.Prime 0x333177c025cea9d96311f9403c33fa68e3 := verifyPoint 114 0x0 0x229c70b3515b84dcefe323ab5c214063c9 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x174908b58922d55471574009e2e64669446b7572b := verifyPoint 134 0x0 0x1e424bf9d713e245784eb81a08c92ffdf7bea3a4 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x635389265cf895fc33782fbd98ef71e27b1d19be7a7 := verifyPoint 161 0x0 0x37170038e9a57a664fb125be4c936d02568c3e556 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2bd7ee101314bd46902e88dd603450c6ca70a6f66cfde6f3e8b := verifyPoint 171 0x0 0xcfb5674c9038425767b36585e1ba6876cf2f2993dd4fd378fa s3 (by decide +kernel)
  have s5 : Nat.Prime 0x7dda469ae255a344c235a3dcbd7fd65cd758acaf133542ce7749ecd := verifyPoint 202 0x0 0x7939cf9e3dc2b99222a61918c363d4fcf2c9df656f5ed88f8de0d95 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x96e4e4742c827760145065461514797e7b95a9dfbbef5411f05e25cea03450849 := verifyPoint 219 0x6d33277006b60fe3de330ccf3137c3d9d4e5eb7c5258b613da2998c91c471f0a0 0x78ded7d04a9e9ff9871066fb4c8c546181763140789061a7803bffe38ab1f4e08 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xbc9e1d9137a3153819647e979a5997de2920cfd5902ff6ca64a338064951f20fb1 := verifyPoint 260 0x4ef4f9e2f46e705ca0850a7beffb30b3542278534e25016501fb5f5daf7fadc4ec 0x474873dae3d615ece254b2b2ed5763ba06e458bd7e24e014755e32b5085cea3739 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x20e1cc858de40535fca53df5abdf7872b1c9673c694d6fcf6915be9db0cc45ec6fe9ee21 := verifyPoint 264 0x106c6637a64712045592c07f8ed8ca6342d4533af8be5aed786916a2e45b85ac1772a387 0x106963bba0645e3bf1483777674b042e5581bfee3a17de67f0890884035e37c0e703ce49 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x17820d18efd7aef6219336923eb143c7d972a6ea606e8766f3b6c0f814f21ee678753325c96083 := verifyPoint 286 0x115c69c832a1e9a01b445db08838882f095301e21f0378951dfedfd120922d305d775a2ff9425a 0xc00c10ea60e851587f6609e906583320533128767a3e14cc04c8d5c6bfde73d0363e48ad700ec s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1f188ecb9ea9562957827781118b718b83f93613f014e0e663ad177e80a374963faf2f6bc85b07de1f6b := verifyPoint 309 0x10c8d8fa951ef248dc18c05ad39b684706404a0349e1f2b82a034d37d802d700fd5192d89c102af834f5 0x525d6c1f03dee18619dc910c3380d50914be7109355d973c96bdb99c6be6f2abf0a2c02edd7a6c85eb s9 (by decide +kernel)
  have s11 : Nat.Prime 0x35cf7f1a5b8f08198a6ec4cc595c4d7c6d6040948076ca23eada54ba3e75e5dc2b13a23649d2f0075d1b105 := verifyPoint 333 0x17bb85820de0f17e1bcaef54fe6e0e3d200171c0a8efdfd4211a0c3791ab6a1e1dadbf58709c0ed25fadeb6 0x1fcc5e8f0f11469b3892ea2401d0efb76add7d958403c7a30999f5493a02c7e6a70f4872c1d47d54c6bb502 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x2edcce5f0250963bce30eb5f3eaa84732678dcfdd3c8761606990997084b0540573435bbddc1a550da5520ab3f7 := verifyPoint 346 0x1db1547679640aa54566790944bb8631ca5ac7b557d3ced6a0efa774a7951abf23f479020076649f42754b2b375 0x1f2d7e189acc3ec2b9724713464eb0d97ff5f546c358d66d53cb7c535d643a0ad33fc3516460709ad1f6dd4453b s11 (by decide +kernel)
  have s13 : Nat.Prime 0xd7b283c4dff88a2d8f41bc2ce8c0fc18be91083432dcca3f9f09d2f80fc7013a18ef313751885269ae6c012faa3638e5 := verifyPoint 362 0x0 0x6a717b885f5dabed1e837f45d1494df4c4a7f8196e4388cd879c1dd89d1953219e771913ce698ef8f7681efefbdd24ef s12 (by decide +kernel)
  have s14 : Nat.Prime 0xb816d64dff9e1d0ab231e048186752b594addca757eddbd5d64f386fd1a935db2f51ee0b8a68909d7e8000000000000000007f := verifyPoint 384 0x6d6f2faf97c378bb785b55eac361939db03485a25ffd0ce06dc331d485f09a7c5f8fe893e4cbb02e6223a902975ee6943c20c7 0x74d823b73d38e4ef4270f311988e399ecf1f9caac88459303356526826a0d5ebd4fcfcdaa1f08ab94b122279d202c5d8edfc16 s13 (by decide +kernel)
  exact ⟨127, by decide, by decide, s14⟩

private theorem ml2593 : Nat.Prime 0xa21 := certify 7 (factor 4 ml3 (factor 5 ml2 noFactors)) (by decide +kernel)

private theorem ml6473 : Nat.Prime 0x1949 := certify 3 (factor 1 ml809 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml154081 : Nat.Prime 0x259e1 := certify 19 (factor 1 ml107 (factor 1 ml5 (factor 2 ml3 (factor 5 ml2 noFactors)))) (by decide +kernel)

private theorem ml283252032893 : Nat.Prime 0x41f323057d := certify 3 (factor 1 ml154081 (factor 1 ml6473 (factor 1 ml71 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml2088839850553165357 : Nat.Prime 0x1cfd0cc6e4e6c62d := certify 2 (factor 1 ml283252032893 (factor 1 ml2593 (factor 1 ml79 (factor 2 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml75198234619913952853 : Nat.Prime 0x41395cbf83073de55 := certify 2 (factor 1 ml2088839850553165357 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift83 : ∃ r : ℕ, 1 ≤ r ∧ r < (83+1)^2 ∧ (Nat.factorial 83 + r).Prime := by
  have s0 : Nat.Prime 0x53b36e124f5f11f90dae30fd := verifyPoint 67 0x0 0x3a0c5ceefdbd5a859c76dfb3 ml75198234619913952853 (by decide +kernel)
  have s1 : Nat.Prime 0x344afa9502d22d6a3386c9af814c99 := verifyPoint 95 0x0 0x13951bd7e48e1879ab4c5aff3b0449 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x95a2798e5fe8aa625237b7a6edd40875d8d22e1b := verifyPoint 118 0x0 0x31241f0380fddc45fe4173ebb6da3c827c282392 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x60497f9c773bce1712702fbeec2f59ac060328a9a26ad := verifyPoint 160 0x0 0x20fa761266c1eb8c5510409c3e765782e0693a0baa84 s2 (by decide +kernel)
  have s4 : Nat.Prime 0xab3000118ef1c7b3c0c6f70c69d59d78c3e401bac44818d5575399 := verifyPoint 179 0x0 0x23426a104bd31984878dbaeccb8fe6eee708e3c97b527cf45cc3f2 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2f0cbf29be7e23694d8be7887df3b065a47f639afc6ba6f957b895f25078b03 := verifyPoint 216 0x196a5656af5f8b8d66717a0a4b2fc9fb9310f4a104d5366100f01d02c48db37 0x14b3040d19bdf533c67a41a76c6b10f3dbf934d682f23a39dcd7f459a62742f s4 (by decide +kernel)
  have s6 : Nat.Prime 0x5e197e537cfc46d29b17cf10fbe760d007bd5cb65b6dbee2bf5fe30e32869cf := verifyPoint 250 0x2660b9a6c3f083c3d579487403ed9556395c8a350ee61bae18291fe4bb60c6 0x30e1ca7291469ce3023595e9f93d3a879cd5108141949660ca7d3a55ba5da6 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x20bd9a682c6f89a99255b68e6ebe90deff02fa3e2c2bcde5f055b3c332e4e89d45586b428761 := verifyPoint 251 0x1c2966ad7920abc5c28e6f18207a067a1d240059c146ec9ef42b55f78dd6f8d17068728a8947 0x1c57e9d7d206f54756c2d8ad0fd31c9450e6f5917edbe854d72501c48e03f7d5ed4976072d07 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1867b1e0bbfae8298cf2ea73be06e68d11a73e318c53a1895a191f50a52137ae0724ae7e3b29e4804fd2e9 := verifyPoint 302 0x90e9e431c8e6c243e32c990206f6f77b19c291966fa25b7d78c4d13d21002f8ae37969131cbda1b72e0f0 0xededf702a576273a24da8373ba658f6a6802a78a47e08b7338d7dc6a9ca451813884ad08c73ddab0a2e8a s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1ea01ff743e49bd6241fd4b5be3628d086671ecbad57f670dce4ea48d2eef8453fd087fbd5f34923167440569 := verifyPoint 341 0x10ba2a418c3d32e3b73854ffb073796e80b4cad1965bc326d162ff04170cb831fe785c2294581a8354e5a019e 0x9339f291a947ff42a6ea3329cb7cfd9fd68e85779e68aaf714d997fcad12594128175f845da0435e249d9540 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xb074982dac2e2de2d223669326f20d297664266f87c1d04832d377ea62548b11ca59db953c8c36171fb35f5399d1 := verifyPoint 353 0x8094e9e4fdb193f34e53ac28ecef86ea905b1c785ec543b34d03858e2010e67e08dc150413830cf3e10e93631dbf 0x96e49a8d0f3ef6e3cd6cefe117181d2e5e9b7d59f0f6fc94fea1f73bf1587996beea8200445c34fa094d632eaf20 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x12ce300b1e5da92b78721c952641102b200b75894befa73c204a81e35cdaadf06891475d3fdd81ff2f515d3d42e11628b5ef9 := verifyPoint 368 0x0 0x92a1b60d99a884b78532be92597217cea9eee0f8ef8229126d2bee18ac77f32db7008481bc7b20ea64af72eecff8bc91ec9c s10 (by decide +kernel)
  have s12 : Nat.Prime 0x1dd7b3bda4f021b53be315dbaff4bfe86f9a2f4520c10f232a3e52e0088e586048422ada0984baab5a587ed46a05f75d37f926d5 := verifyPoint 401 0x193fb110216b2d4eb761a007c4a8cfdf2a77496522272afb628ed7690b4e70b9537c59f69043ae96cd35181e956ce5a599abdfdb 0x135bdd2799ce7c5d3b7cba910e449f6cf2c474d39490f2a34a84371dd09a921ed1ae90b85e34d09e0ba1a29bb354ca1986f90da5 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x3baf677b49e0436a77c62bb75fe97fd0df345e8a41821e46547baf4c40f9dc761057902dbddfe6e310038000000000000000009d := verifyPoint 413 0x32cd94d31d16546322d32a03aae289b2c95c30bf2bb37f90ca5d71c93a926ebddc977dec6e1b057a4053c32fe61e2a0b7477cab2 0xd27c55b983957457dffb92f6b5f56dcd72eac2e9a315c330bfea9827b2a2bc8a8e71c1f912dd508848e44feea3a5158fe854d32 s12 (by decide +kernel)
  exact ⟨157, by decide, by decide, s13⟩

private theorem ml11617 : Nat.Prime 0x2d61 := certify 10 (factor 2 ml11 (factor 1 ml3 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml293 : Nat.Prime 0x125 := by norm_num

private theorem ml12893 : Nat.Prime 0x325d := certify 3 (factor 1 ml293 (factor 1 ml11 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml180503 : Nat.Prime 0x2c117 := certify 5 (factor 1 ml12893 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml181277294693951 : Nat.Prime 0xa4dee8c18e3f := certify 7 (factor 1 ml180503 (factor 1 ml11617 (factor 1 ml19 (factor 1 ml13 (factor 1 ml7 (factor 2 ml5 (factor 1 ml2 noFactors))))))) (by decide +kernel)

private theorem ml45681878262875653 : Nat.Prime 0xa24b6d1e880605 := certify 2 (factor 1 ml181277294693951 (factor 1 ml7 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift84 : ∃ r : ℕ, 1 ≤ r ∧ r < (84+1)^2 ∧ (Nat.factorial 84 + r).Prime := by
  have s0 : Nat.Prime 0x520dfc4d2011c94f743dbc9a1 := verifyPoint 56 0x0 0x24defff02fe778505a960467a ml45681878262875653 (by decide +kernel)
  have s1 : Nat.Prime 0x46b0dca0b882a9253814b2971a79065f79f787 := verifyPoint 99 0x1e73f566d43f96eabcc2d85bbd7a480cb7b5de 0x3e2a2e13e58643eb27eb9c92c85e841eda0926 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x241ef90c03a78b8bab92d338df8bfbfd26c28779a5 := verifyPoint 151 0x0 0x1b34de45902e6a6add6a6ee4b27a0ba02ffdfff3b6 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x525c72723b74dde729f87ee69bc773a0ef975ff265491c81 := verifyPoint 166 0x365f8b4563dcef5fd0015b4685ba5b9be4ae7d086249a7dc 0x2474aaca57fae13c87f2f85b5d95e3f27886cdb1be4292ef s2 (by decide +kernel)
  have s4 : Nat.Prime 0x8826327035a9409291b17846d5075219d7e54b8fad90f4135b1 := verifyPoint 191 0x0 0x30cdd6f49bf3ce26ed371f2871c0e578cd67b6e79ec7ef5444b s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2adfb1a3db016eb3e866ea637d3f51b2af621f48dea6d2d782c39ecf3085519 := verifyPoint 204 0x0 0x7b72b0e52287aeca50bb81287ce2a6ffb2194c1e69b0635d36fc06536c661a s4 (by decide +kernel)
  have s6 : Nat.Prime 0x384599270f71e14c210713a294631b3b0b017ff76ad76d5b03ccbf0cd483d259 := verifyPoint 250 0x0 0x3838f2e56de77c37f655999bc20ff220c7477d57daaedb44a5638c34d3a06fcf s5 (by decide +kernel)
  have s7 : Nat.Prime 0x965243b06ced29659ad6647eb53e8335087b762154485c950d4d4724b818ad94ecc7 := verifyPoint 254 0x0 0x259af8dde0a8ae4e2ad0daab0e05db0497761eed4d3325201ebbd9f012796c10f280 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xc2231171e7db5fb093c4cb2fce3be62db704c84f5060deafc3dff3fe00987523274ba02fc87 := verifyPoint 272 0xa33d86c980a0c994daaddb59eb77562a0209bf8366d66422af795735869738b9170745a703 0xfb0ce69190eab9eb6785797387765bde76b2f2a1f000c6909e0eceb63d25a9a23c96b71a20 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x4f02a5a98b8c9801ad23a77184bf00bdbaec42463ba898f978d88b8448ff86b74f1dfe22388240ed := verifyPoint 300 0x11590ee33e98ffbcdda3d269d9bb6ce9b37f906fbd14b57644b7054eb350d190c9603e806b2fe6ab 0x2e9e0f6a1d93e8655fa87ac79a7036f476f1f00f1a7b77dfb151282f2628bd8f147d490b3f3a60f3 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xd2bd3f7c4785ef2ff89da90c77e0b32a0e214884ed1c851a169d08b560d8316a9fe191355348fc248a7 := verifyPoint 319 0xb97471779cf2ac72f579296e90ba093c7c992bd85409c30fc2a7364f53e15fd6e27ba3510c24295d540 0x123beb1838d2bf58598d06a0364e788c3e03832cdb69c806aae1b2349ad57438858c8c8ee1d3264eb4d s9 (by decide +kernel)
  have s11 : Nat.Prime 0x2c11f993476d686ae717d679c82ed7449876ac12a433c768f8ca74cdc5a933ddd91202b26a76b1e62bcc73b4f49 := verifyPoint 332 0x0 0x6692a48975d31b16c3d19ff557e49ff61a3b109e7e03d2a26744c2411a987b70a9a7cec721e53913d870e5a652 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xb047e64d1db5a1ab9c5f59e720bb5d1261dab04a90cf22d7e2b5f35916756f7d063f4dfb579db9f404b15751079 := verifyPoint 362 0x813548a9b723ab0afa4ad5df5035938bba76b7f821bcefee59e7e6e10a40d943c191cee1e0621feec7f8b64ed33 0x830868e78608aaa4b3ce07cdfa290ecf389c06c6b723aabca2bab4bd0275b780057b68d5dcc87f7071b2ed493a9 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1e9ad31455b0785bd59b5a3aa6943b398c6166345fd27b7a90ca6a17ceab53055229616b2cb31244b32f29c317f2e36095 := verifyPoint 364 0x1693f2b94e0ae6eaf234c1554f046aa67c5aa2148d8577f057756259b501cca7b93bd2e42811a229e7460a183755b62561 0x16ef40cd5de93ff9e2926ef7c6efc4470e5d03a4b70a29615fafb5778a94c744f48d69d3f2cd9fad5872f4550220c36c03 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x13958df4743d961eef4d06582b789df0893d2f055d7eb1ef13b895850551fc56bd5cbb4f024d77c2814126000000000000000000e3 := verifyPoint 389 0x8345998ccdef26811deef8a92d7437144ef0f43e34f9699c64b19a831f6fd87e2994780a91baf56e49ab38ae29981d99dff3aef21 0x9a0a12d60b936b6f326ffe2ea783f7f19a433d9812a0a7f99697183f2f0d335ee73122e7a261bb43a0a04a12c87374d9050d72dd0 s13 (by decide +kernel)
  exact ⟨227, by decide, by decide, s14⟩

private theorem ml633899333 : Nat.Prime 0x25c88945 := certify 2 (factor 1 ml1913 (factor 1 ml443 (factor 1 ml17 (factor 1 ml11 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml290917956491023 : Nat.Prime 0x108969d74970f := certify 3 (factor 1 ml633899333 (factor 1 ml223 (factor 3 ml7 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml2909179564910231 : Nat.Prime 0xa55e2268de697 := certify 7 (factor 1 ml290917956491023 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml197102733881797970713 : Nat.Prime 0xaaf59942ba2eb0b19 := certify 5 (factor 1 ml2909179564910231 (factor 1 ml941 (factor 2 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift85 : ∃ r : ℕ, 1 ≤ r ∧ r < (85+1)^2 ∧ (Nat.factorial 85 + r).Prime := by
  have s0 : Nat.Prime 0x606c4dcf2015c245bfee760b5 := verifyPoint 68 0x2be137aa42eeb309caf8029bc 0x82dfc5c284974cf91d96c2ca ml197102733881797970713 (by decide +kernel)
  have s1 : Nat.Prime 0x85c889ef2218988d8450f633fe113ecd := verifyPoint 99 0x130f9e3172560233effb9f32fb29c835 0x4e635445c776cfed47978af1f58bd0aa s0 (by decide +kernel)
  have s2 : Nat.Prime 0x67791aaef45f05fd7917ac9118a7fbbf98b := verifyPoint 128 0x11bec2026202490426db42d84a7cd380f9b 0x3cfb09a7a83d3666e3a7b4be006ccfdf969 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x35a65b4b197ba70d4774b4b13fc0bf782a8d5b97 := verifyPoint 139 0x302fc163de4679f20e836b66eaf8c2b6e4eb1ee9 0x32dd3bc2963f541405da0aeb4a2a4c72bdabf692 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x57e096a0b2f4aa9fa008fdb2bedbc79009f5d4183efcc13d := verifyPoint 158 0x0 0x2ece096767a1576d189562bf4cb32add0c08c57b3d0f7f11 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1512594c48e332fafa3731e9c4781b304b0b5d279481e02d71469 := verifyPoint 191 0x0 0xe5b6871cd9a9af37123787a0abce1bc72a92d1655adb5cb05ab3 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x20b61901ed523b3f1ef8390afe90038f8503e75c41342c6683655ffbb := verifyPoint 209 0x0 0xd0405ce891ad7857ee282fdaf1105dbb1d7ee6c7f598862ff5bc0f9a s5 (by decide +kernel)
  have s7 : Nat.Prime 0xe359ca01fb921c6816dccff3b515a6e41fef9cd35691e6d1a361e6b2c90af90ab := verifyPoint 226 0x61b22b5c98bce604ecf4aff2a2777d6cc7439af5daff2f77196248679ac79d714 0x2eb51a9324ceb6ad4d410be7821c3ae091fab8e24f288dfd071396f41b991d43e s6 (by decide +kernel)
  have s8 : Nat.Prime 0x71ace500fdc90e340b6e67f9da8ad37224cbf5cf75adc9ac60c11cdac73eb6ee67 := verifyPoint 260 0x4ab0ead41bf394cf72d0cfe1f7141fe65d50c527a437f463d4a996fbb7f2f83b2 0x28f46f61465ad9db56aa23973836bbb4851923d562c76f877b726921e09ea4efd1 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x6b03c395eeea465efec2efe236bcb10e75dba572e9addb6653ad2eff99663deee98d := verifyPoint 263 0x0 0x63698883de669c7e3232b324cd402c4da18730e109714581b9c9e1d50b6d5817e5aa s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1020347cc56a5dd0fc8fbea6506270fb5ec2639e3d771279d9d9cbf020d1805943950987a431 := verifyPoint 271 0xa719265eea2687e3c7386bb1729a1c82cac83ffe57cae1365cb846a78a4549ad7cfdff4c8b 0x91aa70c45ac239d8ca6028696a3bd1dbe60ea6ff571d93d3251b775b2537101ba709075ec1a s9 (by decide +kernel)
  have s11 : Nat.Prime 0xf45f947b4e9938c8177f130541213e535544f9ca68e417b1f31c10d1681d19597fec5280bd93ee07f := verifyPoint 301 0x4c7df907e8baff19df316517fe822f7b1f45fd061c5d76a518592c21884da89d2946c18b9fee3341b 0x1675a9ac79bd672e114e84ee451559808ef6d20f1d17315e8b4ffc00519349b9b95045ee4c751c2e1 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x4d523dfb03de7af74f6f3504a99b84b85dfad3090af6e86fd047490774364469f66dd253448c223a8ae5 := verifyPoint 324 0x4758e5cded72f4ba3f4bf1b717a909c21d19c3421f5cac9463dbb401bf63a11446044d770e611113a629 0x23c0907e18b395649accafd88aa1d2ea8ec960a468a8d6f60c8632e21bf477b64fca6a717f4883163175 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x22cf4667417de8dbd682d09e595b4380004f2b81d22fb65ad87dc6b1f861f76924ebc1add382e8346cda4ace1 := verifyPoint 335 0x1b687ded3238b119765faf44ce090fcbec13f544e51e16bcb67afbd35872d35b5c64a21a6814aad8b60eb9d57 0xf6d8bfa96cebbb697b4f9eaa87f5796ea65a4637f7327c2d06cc4311cbb5486c930520e85f93ef9bcc0a72af s12 (by decide +kernel)
  have s14 : Nat.Prime 0xfa980ae4f6095b881b925bb6f366713e4a39f144e4105b1f9254a96a277984ce3ddb8d1883e054b6989272404ed3 := verifyPoint 354 0x0 0x8dccf8ece95554a49e766be6967246311b5c09cd1168608434a1ec4bb5a1ae5a2d4e3837310fdd6027c626622282 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x3363b1cf1e6c242bdc38fb3e6568b776d4d69857c3bdca02eb377dcf564b5d5d4c8e2726a1e10768193e622cf8ccd8e6dceb := verifyPoint 368 0x23f37dc12bd2e2901df2c5f7fc7ed141062d405593a23442847e05bd10eb8a27720365e78a38cf408d26abeddacefde1ee8b 0x128530079533ce079c41bafb7c42700cae2431274677e52934e7946a0f012cd4b22757a25aa418eca202447a0c9d677809b5 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x3363b1cf1e6c242bdc38fb3e6568b776d4d69857c3bdca02eb6ddf9a36df5dd400c656936b3912340c4586d35e3155074601d := verifyPoint 398 0x49c3f3cc31e65b7f52814917c41d59ad89a00fa1a30367faebee613f95f72af363e2f699966642b17689f8f1d1725bb58238 0x1df8a47b3a1141dadcc754032eb39125823451a7d787f15e5dc9ab35bc7ce125e3d4053818f6350de7c47655f43f6ce3112e8 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x100f2790b981cb4db4d1ce837fb0b95522830f9b6d2b4f20e9981614e8d6f13b0993c9e7999478b36f9501519162161f3a62d5 := verifyPoint 402 0x66a85aaa3899fff3bf00eea18a99281528cf544d873f6b6763a7f9376c5d2be68b1c271eb1f3d1b4072d53d8420d64c3a2ea5 0x651c8986eecdf708c61847722dc222a1bc1c595228b398cb07de04eeebd57e1accd9b10099150da7e399e028d08fc9aa20b98 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x680a8222a9872d84574931b466f0c70dd91509cc80b1114618c49a52ac438c8ccdfca313bc3b8c394eaa19e00000000000000000083 := verifyPoint 405 0x6581ed673c115a6219c2b4053dc2295ebde2d5b5bf43cd3f4e9200ca08620272c951894fa92b029ae5654ee77dd355baa3b620c1272 0x1cacf8cc19b846f19b7e3e41ad53366a590fef7a43ec69ccfa96e434dc0e88b10426184b64d3274217ba41f8f6b67e7ebc37683fb8f s17 (by decide +kernel)
  exact ⟨131, by decide, by decide, s18⟩

private theorem ml571 : Nat.Prime 0x23b := by norm_num

private theorem ml2249609 : Nat.Prime 0x225389 := certify 3 (factor 1 ml193 (factor 1 ml47 (factor 1 ml31 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml883 : Nat.Prime 0x373 := by norm_num

private theorem ml19961099 : Nat.Prime 0x130950b := certify 2 (factor 1 ml883 (factor 1 ml127 (factor 1 ml89 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml153843392431956967 : Nat.Prime 0x2228fc014f2a3e7 := certify 3 (factor 1 ml19961099 (factor 1 ml2249609 (factor 1 ml571 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml51731071452384985809487 : Nat.Prime 0xaf458d52afb1ddb024f := certify 3 (factor 1 ml153843392431956967 (factor 1 ml479 (factor 1 ml13 (factor 3 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift86 : ∃ r : ℕ, 1 ≤ r ∧ r < (86+1)^2 ∧ (Nat.factorial 86 + r).Prime := by
  have s0 : Nat.Prime 0x6e7fee1cbf94c05a6d8a8e9555e67 := verifyPoint 76 0x0 0x1df3275c8cc6898b1d80183ec32b7 ml51731071452384985809487 (by decide +kernel)
  have s1 : Nat.Prime 0x22f67a57189e10df81d680ed2f59abb := verifyPoint 115 0xaade775e66fbd6c2c2981bd2b382af 0x15e7d012cfce964f23d373908461a64 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xc98e48dc16cc1779b98203d1901031ebf8226d1d5 := verifyPoint 122 0x0 0xa90fe282d8959ac1c3ebf74a359f8addb76e3d3e9 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x19eadb51497031b58565266490597ef404a98d80f0640f := verifyPoint 164 0x0 0x82370690e51df7c9890e6fb9d3f3c980caeb305abc36f s2 (by decide +kernel)
  have s4 : Nat.Prime 0x4df92877d5acd0626907834662af9c6ada71bdd6a3fd3b432731 := verifyPoint 181 0x0 0x2d289926ffccbbe4a1c00cf1d9f2b2d13bef27dedd960200b0d7 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x84f32a2ca11892d4854aa0791692907bd5cc36cb61f35102efcff503d299 := verifyPoint 207 0x0 0x71e1281e367c458722c2a878a2b325f4425447464e67db24725be49ffb68 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x28ad39ff783081c5e4b13c6b962a8af3958ac6ca7b285dfb23a6d92bba7614757 := verifyPoint 240 0x0 0x9360726a1bd56aacdfbafece1f4b16e0941ca6f181ace47aa1ccc855b5a431b4 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1e81eb7f9a2461546b84ed50b09fe836a8fa436ed0105d66b639a2bd243de53547 := verifyPoint 258 0x0 0x193605d09d01b7763e13fb7148a9ce2e63469c06546c95d6545d821d722963b21 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xb8799c079813fc8a7a27cb03ec06f02a858dd7908a4782afe5aa549f9a492fbc26133 := verifyPoint 261 0x716732e6596d4579fd888471d68b6cc49f8523128c66ea1492debc38ec70e29b5219a 0x420056f85d6f07fe33920e15c5c4eee049bb6e2df91861a6e138295f41c9379d2962c s7 (by decide +kernel)
  have s9 : Nat.Prime 0x206d606d55bb83645778feafb07d3837797c617661b8cf62bdf18a8b9730c23808282e5 := verifyPoint 276 0xcd83da57063c26542b062d7e3a7c899d13744f95e568b9fbb476a48176ec2b3a3e7228 0x1309361b378bbf6709b585c2e6b6d45e34b3fcc580e8dcefecaed2a9386f6a22de54bfe s8 (by decide +kernel)
  have s10 : Nat.Prime 0x10f68b574dbf1e3e6d488795b2762ef877f555e77c42cf4423f153db1c6e13d56484c2a7aca1 := verifyPoint 282 0x24b5e0a982b31e683d0338976130110001d8ad5e195e35c2513dd9a00efdbadd55bee06c805 0x1b4add2a7a3cb9878ee805cb55b2bc056a713b04af0f9cefffc5024616f060371a55a1e4f9a s9 (by decide +kernel)
  have s11 : Nat.Prime 0x17ec541f8e0b8b1d368b8c076481a0da36dda5b83424f1ec02b3d5ff531db5b760c0533808214251 := verifyPoint 301 0x111bc8bd3fb149bc1c63b7c336f90ff7c9d454432004e22d6e7b0945ab170aa24526c5d9d2ae299a 0xf0f32e2b1fc19a747743d4244ce161506ac6f5ab6ed8fdc52e4ea7d6b4c0f443a17499ce06bc034 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x122f5a751b85cf79cc8b7de9cb51194b0f4ca1726e6261642f96352934e213e83e57603fb70c9a15912ee5e1af095 := verifyPoint 317 0x8062b145f553f6cfd9737600d90f35a7643c4dbc67d3df5a9d7bd2c48802aa6f4f947a4b0e2565558a05529c9e18 0xfe6be017415e519409cd5f9d7c0cca13a574fea54768e0096618a60a20dda29563d79dd2bc08e6e16c8a06b3a5b3 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x4f8f98beee419daf156cb76988dc05ada52d92c9457eb663b33ca073d3c0fe3d39478b8ec59d1b5297b1f0dd846afc2abf2500f := verifyPoint 369 0x1cd282a012f32766f63727c69644b16eed585db1ae353fba306a3b4abeb12faf0fbcdcb06da58f36c7985d58e117ffd223ada1d 0x249b8823fc6dfcac76c47e01abd0c684b42b94985d72962e87f0a68e4ee5dd93d28679e8e41e4210dc907a613ebdc3f661e06c2 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x22f387b7a4f3694a755296b29a94e2dea6ed114ab33b7bcd8c520bd7c5deb1374d32dec8a13c011b406d24b1400000000000000000071 := verifyPoint 411 0x10666099199d8d5be92ecb35c39035e2e308fd9dee01eeeb05a12773a4a83dbe0203e03e64e59807b0b7f112cb57902bdc65654914831 0x185f057dec3ebb8d3c8b29d9b8564d1607130a11b92d37459c59729b1d5127849ebb83cd19f6ea5e2210f4dd0a7790bcb6cf389fe1a30 s13 (by decide +kernel)
  exact ⟨113, by decide, by decide, s14⟩

private theorem ml1607 : Nat.Prime 0x647 := certify 5 (factor 1 ml73 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1319 : Nat.Prime 0x527 := certify 13 (factor 1 ml659 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml347 : Nat.Prime 0x15b := by norm_num

private theorem ml2083 : Nat.Prime 0x823 := certify 2 (factor 1 ml347 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml24907 : Nat.Prime 0x614b := certify 2 (factor 1 ml593 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml136862819279 : Nat.Prime 0x1fdda8e3cf := certify 7 (factor 1 ml24907 (factor 1 ml2083 (factor 1 ml1319 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1916079469907 : Nat.Prime 0x1be1f3c7553 := certify 2 (factor 1 ml136862819279 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml12316558832562197 : Nat.Prime 0x2bc1d85211f015 := certify 2 (factor 1 ml1916079469907 (factor 1 ml1607 (factor 2 ml2 noFactors))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift87 : ∃ r : ℕ, 1 ≤ r ∧ r < (87+1)^2 ∧ (Nat.factorial 87 + r).Prime := by
  have s0 : Nat.Prime 0x24701c80d8ee495595e758559 := verifyPoint 54 0xf3a61e9b9768e3318637d870 0x14cebb17d6207b9880fce1fde ml12316558832562197 (by decide +kernel)
  have s1 : Nat.Prime 0x1b58a36432cdd4c30eac2e1438c1 := verifyPoint 98 0x7f1179ccfe5c6dd2e5091a9f160 0x4dd33377ad2a8b373aff4f2224b s0 (by decide +kernel)
  have s2 : Nat.Prime 0x13fb74e4675f8747f971d6c9d6815c99 := verifyPoint 109 0xb73804ef9f910cf001649ea5cfdec95 0xe78b582ba957139ff020985365aa476 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1bfaef5abebba49689e781ea72f157b22867 := verifyPoint 125 0x0 0x773be442de21cdef1153baf04430e33482f s2 (by decide +kernel)
  have s4 : Nat.Prime 0x37abad31bbc17e55458070a76694eef285ff14d91863eab3 := verifyPoint 141 0x0 0x422994114aa3dcd3e21be133448ae3f405113d2bf77195d s3 (by decide +kernel)
  have s5 : Nat.Prime 0x925a524fbe97ad1e2bb6a8282cc242d9b86bf2e7fd8d011705 := verifyPoint 190 0x0 0x6c8a39b7eae138ec5144370c0bea7418077354a0eabc33112f s4 (by decide +kernel)
  have s6 : Nat.Prime 0xa2febadf189b2fb956fb78b4d7537244a6c96796944b2607be9ad20e0cd48d387 := verifyPoint 200 0x0 0x77459b21105829eed96553a70d1b66a43e79ce7bbff09b87adc954281641c1dc1 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x24abf919ad187c38fe34a46c89d90f7bb79e3403eca4547f75cbba6d17a01e00320641 := verifyPoint 260 0x225d7181c4a129a1fc3f39571f5cd0dd23b8fe4bec2dd364042788e356f81267b045eb 0x11fe6151f2c4d3b50be2a12bdfa57242b55ccceac4808017a0b7390f4e273f1466131e s6 (by decide +kernel)
  have s8 : Nat.Prime 0xdee3b2ac5bfe62fd12a50b20a53165c84dbcb95ae6aa03d0e1cf65d94cbd885347722b0f9d := verifyPoint 278 0x60b189286f3ba64bcc4018b9a8444a91d4df7c548e5d8a156997785e052276118a5159c901 0xd3b8bc44c6bb91aaf92ac961ff1fbf46946320274fb4c4ffc405269c5183845e0c9b21157 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x164f8ac280b556a894fdc53d248911d02cc80429505c04655e948402943a0fed111836c1f75dd := verifyPoint 296 0x150ae94b543df99bc86bd58d469f0690de3a3878afa7c2cfa841fe51d5294385a53827162f230 0x1615f7db47a1ebb8c942e6405ce2f3262322366e649f39a6a73394b955ac1a4de39f3b21e64eb s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1a9a4a261f54dfee45273251a7658350fea4903fe00aedb6ab5d1551ce7e3b4e6d9a301dada2f9367ff85 := verifyPoint 305 0x2afbc2593b7f340ad2a12aaeec02bb9d4af9640a9f23922aa2704066914ca7037b51649a84f7018ffa27 0x95143d1367698cba436c1bc64d07b74d4bad8ec14aa76be87da95f514d20fa380bc1639e95229bafc724 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1becbdd5853fc0983f7128078c0db9f286291be840580148005da8ee1e20459066877ba8cc77e2ae5406dd99c0816afb := verifyPoint 337 0xc3de5092357ecb5aa1e9c1026291e54cd5d8d36bd50961bd42bc4ec709fcc8ce00b76c2628aadaef4003ec7e2b1f92c 0x127c823d058dc0acf1f7d9736e6a1e6425acc1bb872f08b874d66634ec98ab376a884ca504f6f46abf0e0a4f053a2a8b s10 (by decide +kernel)
  have s12 : Nat.Prime 0x5e3f00b0a1b72a01d61de71978ae539284cabe2fd9290452b8826e071b1868ca63463ebab7d509880679b01ab700e40c3 := verifyPoint 381 0x4d9442aab15c40b56978dd2b8580933af9e45ceec6e399d3ab981250184c4afe91ed6a4d66d0ba2c179def8387015731f 0x192cb3d28bc4bc163424667231adb4ff2218565b125b5ff1e38981150038201e50c7d72da87143dc6a698b96a1935ef7 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x639b762aadea255590dbfa8edb9bbe338a7886a171f369a1ae5ab9e8491c1ca81cd78503a0de449836e4056f25e943c8d30b := verifyPoint 387 0x0 0xfb3d779bfd31ccc5049ad83216cbd752a1ba6fd54810dba63bfd18d7f89c8303c5b0dfd3f43c032f7e5b4b81bbd7c9ef29f s12 (by decide +kernel)
  have s14 : Nat.Prime 0x770fd33f03e1e0a04726f17ec28029599b8410ecfa34f4434252d7ccd60e9f5bfc6db37b8739c80392199864e16fc5b52c0e9b := verifyPoint 399 0x12ecf9b119f4110c23bce969296631cde11bb289cd0c6a1045bd398f42079c04607c565724433fda56d0913f502581b03b8cb0 0x517490d1ca1de6a6be6585962e2db0f825c743e11c5546390f3e1859deaa92f6f904dddd462bbee33442a123b0f53160283888 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x9e463981b4d934eb1095f4e7d1eefef7ee8bffc0065c84f5a91a65821417e0ebf6686fad0e57a34ec4b3545f2b7dacdf763bb0535 := verifyPoint 407 0x66431afa21db1796fb40c3fe51e108532963f3bd4eb3edfcea87de5c275cccfacb469d3986558cfed888aa01c9b35f3da590d025f 0x7a8bb32d97392dc098ce956d1b6a9b0c850b787ec1f51fa316735c5310a51b74680e6c4338940ff9fd60494c8c2ff62e74397b49b s14 (by decide +kernel)
  have s16 : Nat.Prime 0xbe0c31f690eb8c84ddf1136b2889919aaba90e062e93712daafe206543eae39cb3c49b62ecb646042e517783cc0000000000000000016f := verifyPoint 420 0x0 0x87f8fbb116f533d755b09d26fd47145864d3817ed8bff62202c4db01de678108d1765d5c854f91a8c14ef8423e0c88b90d3a12d4d2b6c4 s15 (by decide +kernel)
  exact ⟨367, by decide, by decide, s16⟩

private theorem ml431 : Nat.Prime 0x1af := by norm_num

private theorem ml2287 : Nat.Prime 0x8ef := certify 19 (factor 1 ml127 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1511 : Nat.Prime 0x5e7 := certify 11 (factor 1 ml151 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml9067 : Nat.Prime 0x236b := certify 3 (factor 1 ml1511 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2446875023 : Nat.Prime 0x91d8598f := certify 5 (factor 1 ml9067 (factor 1 ml2287 (factor 1 ml59 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml425756254003 : Nat.Prime 0x63210cdf33 := certify 13 (factor 1 ml2446875023 (factor 1 ml29 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml20919107784183403 : Nat.Prime 0x4a51d1547e8e6b := certify 3 (factor 1 ml425756254003 (factor 1 ml431 (factor 1 ml19 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift88 : ∃ r : ℕ, 1 ≤ r ∧ r < (88+1)^2 ∧ (Nat.factorial 88 + r).Prime := by
  have s0 : Nat.Prime 0x4177bb75f580a49a194cca7 := verifyPoint 55 0x0 0x1341f956a50569021fb4af9 ml20919107784183403 (by decide +kernel)
  have s1 : Nat.Prime 0x6f5b8fa92c9efc703701b275ddb3f8613 := verifyPoint 91 0x0 0xfaa5a14951db6b38311a636bc2261e2e s0 (by decide +kernel)
  have s2 : Nat.Prime 0x258ab0d68bae079f2f81ec6c345729121e1e485aff := verifyPoint 131 0x195977383bc35506719aeb8ade1c017a4f39532e9d 0x23fbf128b0ec13c9974788639d0499f8f04da06342 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3f5a0a6a0bb5acdca02b3d81d584bae0b6f8c11155b := verifyPoint 166 0x0 0x33f102f1d18e252036092cc5d164d164ba0e22ce404 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x76c8bc50a46bd15b57bf2d54187694c546b75e06d1167fbc1cb := verifyPoint 170 0x0 0x17d171959527595edb63ffd7af68a1c951cc9bf69059890f350 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1cf5acf95135fece27db25560d4ca73a1d207c89c02afbb8ed30029ff3e9b1b := verifyPoint 203 0x0 0xd0dd00bedc5f67bbe95b377228a8ffd8d1be84a14bec04ddaab43a2a041f69 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x4ca74a4c3df3ee4cd971cccced56785391298bcdb1d60cfd2e876ab5336171467595a23b := verifyPoint 249 0x3c0499db835deae80cf464fc3fb6fbdbc3dba545c74ffef584b8439996f2c6957c070b67 0x327998d68dda1b5e90b45d97fc5f62e53c70ed15ec910deedea2dc5e1e9a2a77860ae326 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x465abdc92faf631272a632de21106094a6ac798158261b6c752377e8a354481fbbba1e3221381 := verifyPoint 287 0x0 0x5b5cef818154193c7a9110733f424d5eefc1e6ff4de62efd8296bc675cc41113ceab0358dff3 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x974df110605d9da3da16cb83c2196c4eac7bd6018f1eebb73c4a98faae3c686204dec02475cccf31f6e27d := verifyPoint 307 0x48e65da05cde38ca7f2e419b98d5c799b25d0bb23ec12fc1459ef130149e7edd59ca39f513db95f257cdc8 0x476878b50096fd709d05d797c897815cf082ab4e1368ec90f09a528c708903bb3f47a3ccf0a913c2515a9a s7 (by decide +kernel)
  have s9 : Nat.Prime 0x48675f052595b9a9f6304782b854521e5fe1c7ac3223d01e06ff78acd2177df37005cd9ac0cbc633ae497b2f98d3 := verifyPoint 344 0x0 0x3515c494b1e9c4224fd6951d41a4998922584a2272076ec042f8abc15e2202a4bfe9aab16cd330be912acce1ffe4 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x5f44ad4e9ffa9e44f081f9a8d1e15952cdcfbe9becb37fb3b48a52fed516119dc86f03aef6fda6bad3e85b61bd9cd4f29 := verifyPoint 367 0x0 0x3c2560795b8562086e3c4a57d787ab49fd476d0303381989e3a5d0a840572b90ffbf232fc5784bb9503a9d6a77eafa548 s9 (by decide +kernel)
  have s11 : Nat.Prime 0xa61e1e3952cfddacb16682b5b046f1e27442b79a9e115531f7ae5994673eb7a5d2dd9215b9a2fb85fd18f1f206c2943a70a21 := verifyPoint 387 0x8e4167b57ebfb92c5b373a2be85a85e9bf24451d17b07d26c658d5c6cbe153d75851d9d661a86a13134a1af7d850656c4b606 0x27ea3fd7bc2aa3687abb70591a256aa804ef4c4b4fd8282cc8e82d0d91bf138e460c8cbd2c7c025f33eb3ce17dc37d46c5b5c s10 (by decide +kernel)
  have s12 : Nat.Prime 0x26873c428b94f609eda52690e3c27459e5b6f9557c69452276d2c0015ea4cf4a5a06cf8305f07fd70c5ca9bf44126126cc605769 := verifyPoint 404 0x159f138d367e11e2cf2f5469fc8a2c31a2830c186b06b6e6ca44b3fe34ccfd378a0da6ead4c494c4b8c3bf35a51738664159d71 0x8c09074aacc27e6a155fabd240815cfba98b61490a8648f9090364436b57c75e2c32963d9526b6e65958c9dc861316fd809a115 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x4154312cc1d0f84dac4adeacd5ef4a0d2b021cd22002aee7b2c75b22cf58be3dddcb956a015ea8116fec01154e2000000000000000000259 := verifyPoint 414 0x132f2af7cc6b8fac164706c55fc743b96a4bafb498b436bb2753c7d7d8487d8a8878bf6b3153ec462c08f4764050863de2d200bea1b4a5e8 0x189c55d41c24a821da0c2233679140189368572dbc118501e6c987af9d7b4141201fd1a27e12ef59d251c07fdb27d88e849d6413a581e454 s12 (by decide +kernel)
  exact ⟨601, by decide, by decide, s13⟩

private theorem ml3271 : Nat.Prime 0xcc7 := certify 3 (factor 1 ml109 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml18217 : Nat.Prime 0x4729 := certify 7 (factor 1 ml23 (factor 1 ml11 (factor 2 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml37321 : Nat.Prime 0x91c9 := certify 23 (factor 1 ml311 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml671779 : Nat.Prime 0xa4023 := certify 3 (factor 1 ml37321 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2687117 : Nat.Prime 0x29008d := certify 2 (factor 1 ml671779 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml48368107 : Nat.Prime 0x2e209eb := certify 2 (factor 1 ml2687117 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml193472429 : Nat.Prime 0xb8827ad := certify 2 (factor 1 ml48368107 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml69171586554439219 : Nat.Prime 0xf5bf310520a633 := certify 2 (factor 1 ml193472429 (factor 1 ml18217 (factor 1 ml3271 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift89 : ∃ r : ℕ, 1 ≤ r ∧ r < (89+1)^2 ∧ (Nat.factorial 89 + r).Prime := by
  have s0 : Nat.Prime 0x6a2ce99ba2cecd9f7c476291 := verifyPoint 56 0x0 0x4b59e06ae9f10d8c6878c459 ml69171586554439219 (by decide +kernel)
  have s1 : Nat.Prime 0x2c20ddb7a708509e50ad5079f12052ed := verifyPoint 95 0x0 0x50fa37846a099f4a54ece8127ce3a5d s0 (by decide +kernel)
  have s2 : Nat.Prime 0x32d875b7875fc61d1f9308ca63a9d1acf170abe781 := verifyPoint 126 0x0 0x2dca18a8c9299e0297b7d6dc6901364abd4cf79d44 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1147ca0b6136ba7b7e40c84251657100ad191f1ab0be6d2bcba53 := verifyPoint 166 0x0 0x8dcc2d1fce0d2b0a7e13d921db1c8b908f997275fb5863dcbb6b s2 (by decide +kernel)
  have s4 : Nat.Prime 0x51831c6391317e80bca016d058c0398adfe28353146c1c849f9d7d6f67 := verifyPoint 209 0x25aad7136006b402043344a5112e9c409a05ce42efc820f7d7297a2d32 0x3bf72780bbe936982aca174502bae59f92d9442b09860035aca2d14a1b s3 (by decide +kernel)
  have s5 : Nat.Prime 0x3e9005ff8996016c96064d529c46558aaaace09ef7dab28314ee626f4372301 := verifyPoint 231 0x25cf613c710a6094c5c31ac3dc725ed0e735c3840a0b855e1a24d50159d1cca 0x87f1f67a9a0d087c8e6d340ec663bfab2f6b355640815d384a6e6ccf49b23e s4 (by decide +kernel)
  have s6 : Nat.Prime 0x2d2e4a26eb3c257a0b055fd7d2459e8f4ee08b044a917dd37e32c669e9063173b19d := verifyPoint 250 0x269bbfa9c77c121199c5a9ae3f86f58be2ba3a9d2c73b652c452ab6f321f160115e8 0x28cd688a79e274cb29ecf0d6e71c2ab4a9addf97aa23344a6571c226e47a119fe2c5 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xadaac735d0ddbc02859ff49ddddd3d5d16984b07037118b801c5747f4b5621bc3ab917ad38319 := verifyPoint 270 0x3ab525d7d180d47f165d9fe6c5d11925005779b5401b4c63d4a5023f024b0b8692c5fd2a1f3f2 0x4fb70d1c098d70962b4f4ef5a113995c5ac1b170e21c7b042ce4da000b253c4c2056d1f0e87c0 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x3ab4f220cab9b7a2567f9c0ce6580e0285ef85e33ab015bb0245c9c75303f82dbe928d41abcbb07b47 := verifyPoint 308 0x0 0x303a10b34d4542b400fa09a9a23be4b48aa3eb7daf898bcd98342eb0d7975811ff9ba5d2a77eb59d25 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x177aaedd8571ded51cb57df02f21a9900d47f57b9dca50e7ccf15b1bb3a2697068f58d4bbc21d4a319378b43 := verifyPoint 326 0x4c5a65d03311a36f94b4dc3744cc6e2d5ece6490b3b97e2c72797dfe65c4e27f7bb08f9ea7234b986e31cbb 0xa182ee924a1307f92d9cb0761435d2516de7c84d98885eb7bdaecbed661b9e9b1e16250b16c806f3657958b s8 (by decide +kernel)
  have s10 : Nat.Prime 0x27ea7548f8fb8e0af239afd717d938d84523191e50982512cdf63971b3c13e4742f18b7d99a89f209c78b37bab1ff := verifyPoint 349 0x14839e4ee23ab3953a3ee1b64b15e6e5489fd9c6e840fdfee2906ad7ddf6200fa247f495e5c8363d0ada6f58575f8 0x20a15c27ec4d64c63f51f4113784d2ceadffbf80f5afaf7c0ad65ba0cf8781c43404f21f71f1e1e55f6c943b67145 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x82dea73b193b1a0c097d7c715193d46caa64fbf9b13364054a65e5f821cfe513c8db2506f6bb1ab2b55723a8c6eba5e05 := verifyPoint 370 0x0 0x3a9ef412ce8a56edb2b6795d66fa3a8cd346d781c912da474897192f811298a82ffe9f94e3ccdf6f3ef63ab96b8a7f355 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x42e08c48db197c0441348480ff7e518864c63964bdcde13f952f0ad2b84784ab5190bf27ed46421aed989af540340073cacc7d := verifyPoint 388 0x3247d9da89416c75f3c7be15715548c487df3d1024d2715229e7250790bbeb3646174f73d5add64ad8db22ed228692cfd04b21 0xfb40c1c505967d151b22ea2d45d5dbced089f33b519c95567eaf26272292752f70094b2a82262a37244affb835b682cafb1fc s11 (by decide +kernel)
  have s13 : Nat.Prime 0x765a414a868fc15b710154e55847a4a19ea6463f9b43a21f2464991c1a77bee541a436b61af2e8536cc8da50eaad471097324e712211 := verifyPoint 407 0x6dc74bef355a3753bc04cb13f43f7ce36bfb665e2f01620766945e160981b52d913261ace331f82d376ad9f1dd2da7e65f8841e6494f 0x48f58dccb760b1a14a07b539c32a798e1ba0abdc89fc7d687e8c568af161a4cf58ebc5d3072bf0814b1d1a1b714a391196f0c79cf8d6 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x1207bff25a7fe674ee3733eef072ea149f2b54b3b0a74db2be8b5357fdbdbebe8a195ff4d47fdefb023e0ae898f729edea55185c5b1229 := verifyPoint 431 0x0 0x24a9d357ffdc28d3bf2c845c429c31e3f8e76439138ef9ea523044e2378e11eb424e7e135a8d72a95a034aa0fee57c0a6eba86b06ac96 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x16b645188f61a65300e6076a166030be93f3bc050d20eece8d274eaf1a15da23821bc6f1da79e86e0fe90c606829200000000000000000006d := verifyPoint 437 0xd3aaf4ed0ac530a678b32a60e26e7e3a5c8e72fbca9478dbcf3304682a54b1108bcf426143af8fbde15216d94ac19709bd507ed728209dffc 0xa934a3832304990c79079b8b92d87bf792089a2fe55c18ba3022e98e8bae797975cff3d11f75ca674913dc72b291d73dc599ab74850fc4309 s14 (by decide +kernel)
  exact ⟨109, by decide, by decide, s15⟩

private theorem ml683 : Nat.Prime 0x2ab := by norm_num

private theorem ml12037 : Nat.Prime 0x2f05 := certify 5 (factor 1 ml59 (factor 1 ml17 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml457 : Nat.Prime 0x1c9 := by norm_num

private theorem ml13711 : Nat.Prime 0x358f := certify 6 (factor 1 ml457 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1279 : Nat.Prime 0x4ff := certify 3 (factor 1 ml71 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml30697 : Nat.Prime 0x77e9 := certify 10 (factor 1 ml1279 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml210826997 : Nat.Prime 0xc90f6f5 := certify 2 (factor 1 ml30697 (factor 1 ml101 (factor 1 ml17 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml101322287194917382049 : Nat.Prime 0x57e211360132927a1 := certify 3 (factor 1 ml210826997 (factor 1 ml13711 (factor 1 ml12037 (factor 1 ml13 (factor 1 ml7 (factor 5 ml2 noFactors)))))) (by decide +kernel)

private theorem ml2491312397548628589820813 : Nat.Prime 0x20f8e50d0efb054ca3b8d := certify 2 (factor 1 ml101322287194917382049 (factor 1 ml683 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift90 : ∃ r : ℕ, 1 ≤ r ∧ r < (90+1)^2 ∧ (Nat.factorial 90 + r).Prime := by
  have s0 : Nat.Prime 0x1f25a18579a4c733fdb438721f0f := verifyPoint 82 0x0 0x1b25f36fe1c9ce21fa3c08ef4f85 ml2491312397548628589820813 (by decide +kernel)
  have s1 : Nat.Prime 0xa1574cb5fe7705f201df5f02ece1e27c6dcfef := verifyPoint 109 0x0 0x4cb0f9eca5533e5ebaf8aee3eb275f028769a3 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xb55c21c5ef417b70a6e0c34dfab59a8334c4b713d823 := verifyPoint 152 0x0 0x3be889b6080dd1fa26c18394b52fe78de9ed0d0c1e60 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xa016dfd249c6ccfa716794cb415851fcc81b24f19d5c5343d40aaeb2abfd := verifyPoint 176 0x0 0x51e26ce9de71ce469e6fb7ed8d7860b1843f115804fdad0b3e10a144aff9 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x20b75524bd53506db61620fa53ee558b703e3151b57c72b7d52df08696752ec2b3b := verifyPoint 240 0x10bb0e4525cf044c1fedccfbf0ad9ec0ab86fa007b3bd3146763ccd0d0c9b71fd21 0x81e4f343b6caf6ccb60c0e6b0f6ba55dce2295b6f026805392ea008b2efc2cc8e5 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x142b1399116c1016a5093676ddafbdc9f5c5bf50a0647f8f3c76488a99f1a386630cd2110e743d := verifyPoint 266 0x19556e842a47c48e0cf50803f50caf66399e771ee88340dc7af25eaff15f4281f69cbb1e9bf92 0x1c11234ac20e2ba97cba9f64877480ad9945f77b18338025c7899cd22e6e81536af42f22e037b s4 (by decide +kernel)
  have s6 : Nat.Prime 0x2c4b23cea8ebf3afd840c408c15e11b849f10e4763cca4c805df1417645f8387ae1f19d1cdc866e576bb := verifyPoint 309 0x0 0xc40368a0dfb06b8ff70a809c76464faf7504570648a94e549c8d6db28e75bad532fa3ccdb541de0423b s5 (by decide +kernel)
  have s7 : Nat.Prime 0x886f7169e154edff60645149ae790f509063f340db9a3538325c72270a0fd737bfa64c1aac2a10493b25403309a97 := verifyPoint 334 0x0 0x77471999ea56742566ea3a007a8c45ee38e994c6770dffc48e03c4263e2f81654b1305be587a07bbd70f9ac3d4164 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x19b7012034b841db61eae85223225122ef36d698f963d087d94f39e511c80ed74456e0560985d80e9cc7fee60c5cc965 := verifyPoint 372 0x1642fe1204e0c6a9656d2f6a427cdb17703647c6bc3b7b4f9e4e07160bdeb2263fec5c3fa4a3dfe8943465578602aa40 0x1947d3cab7d654dd389cef6a1420b5b76fb4889d6c025a2e442719be143aefae5a41a9fe0001efb4e934aa39537a32e2 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x28eb7475da5cee22016af65660d9141a511e668f222342f27df073cf3f1187d2c6149e33730f7a556b14349bc0d6de964dfe9d := verifyPoint 381 0x70f3da65880f2c2710775da9e3b35373a8b83f68574cd5f63ee10cb42affab40e6c65a87ff60f8f310613de917e349d0c69da 0x1bba2135bd050ab50aebf8d6f26514af97412dd958c4b7fdfd050aa6256fc0cc649db4109e3491538a7bfb489fbc2be70d610e s8 (by decide +kernel)
  have s10 : Nat.Prime 0x170471824ad445f320cc2a90967a1b4ecda119b08333d5a866d9144d6f7899202a4e448715ef3c2e9a30250f3e98ac12245b319 := verifyPoint 406 0x0 0x2a9979e257e20b4db19ec69918c8e14c26f9d35cbfee5ddfa89f9f6ea79bb7d9665b380c829f33d531bb926ca21ad98b6c42b9 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x170471824ad445f320cc2a90967a1b4ecda119b08333d5a866d8c17432e935eb0616145c311aa3fc6c43b50c9e1576ffa84d6cb9 := verifyPoint 409 0x738ef05120f4b16a32a92e28394b2c14cf0b043be5c8b24a6028f1a4607f893a3fdaea9e8f74ccc50bb77f81f9e9fced4b5b07 0xf282cd2c49b9f489c8e17e2031d207ef39a9fb5b65b3c3212becdaab9a3030718631922e3ba9967647caf85871ea93b0256d2cf s10 (by decide +kernel)
  have s12 : Nat.Prime 0xe6717c6b732b3851215c0e2592887f65f4b3e432318ff414fdac0714074bb3c3ae8712248e12a8f844d5c8ebfa01d3f3d84c40d94f := verifyPoint 413 0xb98a23e17d5f44687a22e161974ac18fdcccb3a5c134001c248f8f318edacfb956410eadae0463f2edd8b05f6b4e05cf0377b9721b 0x291f9225158edcb20db910eaa3d1c7d16446c9dcf5c2f903e964d3c71fdbdd0c64b59939f647dbc005b44b56dbb470f2f2765203cd s11 (by decide +kernel)
  have s13 : Nat.Prime 0x11e075c2e5e32e526b328028f22a0ec20cc7a487d4d046d350ddc4599a4d5d129743d00452bed9d7ad7f69d43612a34ec34e91cabd86d9 := verifyPoint 424 0x6a1f0e8f9b9c55173452d55d844670354d356aec51cbbb5f71297af7703b86e19b12dc40f0c9966abcbe5a706d4efef65c7eb080247f6 0x9c480505245f132ff0ddb55a3d509940eeb797e283274c94a37dfa7b269f70b7e330d9c260fdfc8567c65fe5901b8affd443e3a642fa4 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x7fc144aa26854792e50de9b4bddd1230003b019c69d93f49d9fd1a98f2baeb07bbdc3f106cedbb6b197ee59e49e7540000000000000000000ef := verifyPoint 437 0x74903f244cf4fb522676d7034001bac8c979a8d8ac555a1f330d9338f0f9c0150e624795e789533a0477b3abf9ca8d2f7c5c5ec7a8bb97ad7a3 0x50a45b031c5f72798bfb99b3e16a8c4004f50e8b4f94b4163f1d57b33a86b11e1487ac99bc6605832a5f3575d7db6e472d1c6c8741feb5b9e30 s13 (by decide +kernel)
  exact ⟨239, by decide, by decide, s14⟩

private theorem ml3469 : Nat.Prime 0xd8d := certify 2 (factor 2 ml17 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml9857 : Nat.Prime 0x2681 := certify 5 (factor 1 ml11 (factor 1 ml7 (factor 7 ml2 noFactors))) (by decide +kernel)

private theorem ml102841 : Nat.Prime 0x191b9 := certify 13 (factor 1 ml857 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml14641936777229 : Nat.Prime 0xd511770c00d := certify 2 (factor 1 ml102841 (factor 1 ml9857 (factor 1 ml157 (factor 1 ml23 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml297202032704194243 : Nat.Prime 0x41fdfac91db86c3 := certify 2 (factor 1 ml14641936777229 (factor 1 ml199 (factor 1 ml17 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml6185963108705098973803 : Nat.Prime 0x14f577bc0bae686c26b := certify 2 (factor 1 ml297202032704194243 (factor 1 ml3469 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift91 : ∃ r : ℕ, 1 ≤ r ∧ r < (91+1)^2 ∧ (Nat.factorial 91 + r).Prime := by
  have s0 : Nat.Prime 0x3a5a3c6a95cdea454e84eea93bbc50705f := verifyPoint 73 0x0 0xa659a2cd5f616fa7a5e5f5bebc63f0438 ml6185963108705098973803 (by decide +kernel)
  have s1 : Nat.Prime 0xb05790625627d6b4bdff1a213e56debe467aca49 := verifyPoint 134 0x0 0x516e62f3fdc03de59ae5c1028a1f0599f35e781a s0 (by decide +kernel)
  have s2 : Nat.Prime 0x3104bedd1a53f6301e935e2a64031112746ac511008ab9 := verifyPoint 160 0x0 0x21d56f1333eb28a1261ba281fc95e14bc89c8b012d340c s1 (by decide +kernel)
  have s3 : Nat.Prime 0x6e391525a9d759e78f6b66494d20494c043e655280eda89278b99 := verifyPoint 182 0x356492653c5f6b4af43b73d2a4aacb66613fcced9f70a3f3a3c23 0xf64666931f73c925a599b9dc6201218ed04700c5c5a71f6eb1ae s2 (by decide +kernel)
  have s4 : Nat.Prime 0x26cf9176370197e40cfbed10276c33ece861102ef60119d7099022f19 := verifyPoint 211 0xa00feebf9ab900440b97f108f2d498083b49cd8b09a458340dc9afe2 0x17eba18b141f270c26833caddbafb41a7e67ffa675f1985ddec5cb858 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x330eb7ee33dd1539d708c2f6b243d5a4323291d641d2b110e3cec9aea3dcf4fd5 := verifyPoint 226 0x263d5729f144a432d3dab9468f70c2accc10b3b2243678bf99513fae67fdd2fff 0x7630ac669ac761e6a40c6abe9b8f0b4c390bd4934d28dc8ce3852dd090818131 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x311ee70010b1704db75a93e16a9cb6e789d1aa8e374deb4dacc60e1a70925c5cc88e1 := verifyPoint 258 0x21d0332c49a89f25622cfd65b0b03ccef889fc7df3c08d0f404a68224fdd921fcde9d 0x2dbfbd4cad6227d99b05c1ccb13ce03bef7180545ad90e9f24d4563f9341ebd64fd12 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xc416125da15d50f30c246c08c5b9386833f0ad969dd4c08cb4b5a7f7b99a485a3e2724c2610a0985cdbb1a5 := verifyPoint 274 0x0 0x63cb840df6e9294d7975522989c133f69aa095759ee41df116acdcd87eacb76d06094862ea384dd3577013e s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1fc8cfe41b4aff421584db5f0004c0ebac0350333cff60f771b6f15276534459d185344819608497db084e30429 := verifyPoint 348 0x0 0x63514123d3912edb5cacb16366e3f571dce6dcc868c2c3563cfa9faf0f1b8591670449540a3f5172742ae639ba s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1fc8cfe41b4aff421584db5f0004c0ebac0350333cff615cca74fe25d3c063282fb83ac6883a75dd87f55ffa1bcd := verifyPoint 361 0x0 0x517cf17dc0dc98fa071110b828be3f2393bc687738b0b822f749efba071151267b27c631a1730712d7317e1fc7c s8 (by decide +kernel)
  have s10 : Nat.Prime 0xbcaae5ea5a138e2ff269d77a3876a5739c30b4a4469f4a462f73e49a24ed0720902d6f64b52c0c19a2bcc4b12a5af8be77cd42d0db := verifyPoint 365 0x457e735a52ccf6dae78c00dba070ed4127012f7b08c3703fdb456e06ba5cd212622c918d2517e01fefafdb46e5a9ee7afd7221b8a4 0xaefb56a32ad26c6f19ab205f60d79aa0c3fdf3efbe49c8ec79b7191647cf93343e3ecf32c846f32ee1a7d08b62f4ad1df838b072ee s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1eae6a87eaf447ec7d83e0db5161711c999e7289ca9732979332b0b59b9bafc0b9a0935b6461dc0de990a1d04ca4f425343502d87ddaf723 := verifyPoint 424 0x6332cf8b333e1e34e3531ee89c379ad2422caffd584cb64209d83ab52b2cf352c4d53b9d3c49296379d1044ca6197248f2de6657f5465dc 0x17e2a2e38d502628dfbf1a1c3666bd248eefea4a389a7e8720bf82f0efead6eba2f03f36a307943cbddbb5f554c9c696b2a794d906007d74 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x2d69b3687bb16071376bf2133f7d95771014f99299a0397f407cf8745e48718bbfc74a6ad6b8819f12101b9f44453adc000000000000000000095 := verifyPoint 445 0x2a4e949014346af887930756ccaecfc95c294f4a033dbef5b051eadf48ce87cce3c8366697fe101f304db6f9e99963f7373410742f8c8fc16e8ab 0x168c4d70b1aa5e636b0bfadfdb30707dc6eface819dd8411a056fa652cafbe215729b4b3e2d7a9dea14ff65fb12fb5556054e2b4b01fffa791fd9 s11 (by decide +kernel)
  exact ⟨149, by decide, by decide, s12⟩

private theorem ml241 : Nat.Prime 0xf1 := by norm_num

private theorem ml110023 : Nat.Prime 0x1adc7 := certify 6 (factor 1 ml1667 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml3740783 : Nat.Prime 0x39146f := certify 5 (factor 1 ml110023 (factor 1 ml17 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1129 : Nat.Prime 0x469 := certify 11 (factor 1 ml47 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml1471109581 : Nat.Prime 0x57af59cd := certify 2 (factor 1 ml1129 (factor 1 ml127 (factor 1 ml19 (factor 1 ml5 (factor 3 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

private theorem ml14711095811 : Nat.Prime 0x36cd98203 := certify 2 (factor 1 ml1471109581 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1759877399346177229496569 : Nat.Prime 0x174ab251dab449b20a0f9 := certify 37 (factor 1 ml14711095811 (factor 1 ml3740783 (factor 1 ml241 (factor 1 ml97 (factor 1 ml19 (factor 2 ml3 (factor 3 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift92 : ∃ r : ℕ, 1 ≤ r ∧ r < (92+1)^2 ∧ (Nat.factorial 92 + r).Prime := by
  have s0 : Nat.Prime 0x7345532aaa9e29e4c55db4ad3 := verifyPoint 81 0x0 0x355c4c3164b25d1c839767329 ml1759877399346177229496569 (by decide +kernel)
  have s1 : Nat.Prime 0x4f0ec20da8f254c6a3d82ab095e982c3 := verifyPoint 99 0x0 0x15727cebd3e50f120ad0415098d2335c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x17392d331fd2351ea570762cbec22e7b748acd7e0e1 := verifyPoint 127 0x0 0xb22e93ed23aac8776aa130f2355a797696a8561157 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xb8db3cb3eebece9961b5f880499a193060804400dade3495 := verifyPoint 169 0x2e2a64052d01ea83ddfa1b18483d16704371a245e3cb6808 0x535e1b9bd22d7cfe8190c949a8426fcb781d666ca1f88b s2 (by decide +kernel)
  have s4 : Nat.Prime 0x99499ce0d8e79d5defc93f43fd98af5b59f89e36955e77eca3fa3dc355b := verifyPoint 192 0x0 0x19b6e088c3f5cddca2eef321145e2d12fbdd372b06e9e4cf37d258f1643 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x17673f80d339596085109f3247fa36151e0774019ec1bcf935bd8a47167e53fbc6ab10f := verifyPoint 236 0x0 0x609a34582798daa61912aa8fd5003cd67d27fbe8a3caf66c6b24ac5a0a2f31309cecae s4 (by decide +kernel)
  have s6 : Nat.Prime 0x202b90fadf7932434cd135f0d01028f4fd9feb8eae3c0e49f09c3c91bfe031cf99db531ae1c3 := verifyPoint 281 0x0 0x2ac547b2a1027832d6b5bb9b5fc4b0a0521f1f2f870e9bcabfb8c8e247fbf536a3ab3b05379 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x710512e85e434ffcf4f1fac8e88db61c8e3e140840c8decff7e1813440b5463b53b96c2205cb3ad0c9be99 := verifyPoint 302 0x0 0x2a3bd0a75ae09f5e9f868f6f2ca8f4479fe9018a440abbd05b2b211031938389d207be25791c815cd56e94 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x16735247ec331303e8523f8d395aab9013aa810d06c0c6fbc2c883b83c912c5e7a127945228800575de4f441ecac3 := verifyPoint 343 0x14578955058d9b395b9f53211694b51d8f7a0fd21b10b09d45f62ed420477bd714eac4b5e35df9b77f00793e7fed0 0x1384b750fd6070e7e2241a0db998b44bc5e2e5aaf8c3d5d9861e47817da847be513998c3980f892606185d4b470cb s7 (by decide +kernel)
  have s9 : Nat.Prime 0x13bb5b513698e3b66f3049db1f68b0c9a148db6c72ef6ee1d49250c717d189f16e83655df6e78dc130f9d69eedb1529 := verifyPoint 369 0xec73eca1c67c981f2aa92fae94a13119bd47b424d2dbf38dd592e4c6b1c89adbe014186636bbe70c180e147ad45914 0xb1870cbb27b029199ab4a6791991163bc442298a15d75a2123ce492d341a5137b4348ec2f68b3cf5443084247c3521 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xc62b8fcfbdf453ba1424c7cb2d2ca83b6c6cab66a63b1e8b0e75a7bd8e30d1d2a9d0299eb02a3b948f4c641f13ebab91fbd1 := verifyPoint 377 0x2972d7f2f0cdc40ee9666ff4fa0c27a391f5e9084a93a29dbe878cf324b97e8c69ac1901fb48364a680ec0909bd6d11a6909 0x5d78f28efeba7c920fff36e4adf2385ea0b57e28407db81b17c1e7e92a6857f2f781afc802e7e1da2afc619108d7a510d3b1 s9 (by decide +kernel)
  have s11 : Nat.Prime 0xbe89fa8b0e3a84161af3d5622eb969ee5957d090e0b33ba9a8a9cc76e28826b263f78daf40c7f924c03410b73522b8afaa10b1cc9dc5b9 := verifyPoint 400 0xa310b0d9898ee146a203821c094f994105255fec8bc6fe169a5c0c492402ca13d3e38ae3cbb507fe13a6284ae39f2d5f147b1df4f3d5d1 0x9afe587573c76ffb5d9da9d6598358d1ee34507f6f75197ca28f67dbe9d1cc92b8a79e5eb435b81fef9ad79742d9a25f603259c378b15e s10 (by decide +kernel)
  have s12 : Nat.Prime 0x4378ce1753b6da9befe54e14b779aa31e5e5279bfd8197e590f8b8a62ce4ce1c8bf8d8bcaf094c9b3f20dd7b3bf0592193a077ed033c54e220f := verifyPoint 440 0x36f13cd0a16982f376ac73f9acfba7068c7b2fcde1e2ff107e352a32565cb36123efccf3d52bc2713016dd79fe8f6497fe21d5c877ad51ddc92 0x37f198a36db8f71bcd1f5fb2d99444f0089d4ac52ec42cc1e02bd2116f2ff277e0c0abdf26f79dc0a8fbff3402d212ed7cd4d58b06e95a938b2 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1051fc798c73bea8afeacafeead121b6c9c789b0af3594a9bb2ce949d1e208ce38eb9ebe652a4e952a7dc9ed3c88e12710000000000000000000061 := verifyPoint 459 0x0 0x1051b57f2993057d8d596e36a77fb628154ae93ac232d52e50d65fc32f8d5bf93932b61c8345fd538449d340e3684ce6ac61ac8d5479ff480f0487e s12 (by decide +kernel)
  exact ⟨97, by decide, by decide, s13⟩

private theorem ml419 : Nat.Prime 0x1a3 := by norm_num

private theorem ml2089 : Nat.Prime 0x829 := certify 7 (factor 1 ml29 (factor 2 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml101641 : Nat.Prime 0x18d09 := certify 13 (factor 2 ml11 (factor 1 ml7 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml2845949 : Nat.Prime 0x2b6cfd := certify 2 (factor 1 ml101641 (factor 1 ml7 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml5691899 : Nat.Prime 0x56d9fb := certify 2 (factor 1 ml2845949 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml139497903093053 : Nat.Prime 0x7edf62f5f53d := certify 2 (factor 1 ml5691899 (factor 1 ml2089 (factor 1 ml419 (factor 1 ml7 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml278995806186107 : Nat.Prime 0xfdbec5ebea7b := certify 2 (factor 1 ml139497903093053 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml64871546862781227427 : Nat.Prime 0x38446082ae22e61a3 := certify 11 (factor 1 ml278995806186107 (factor 1 ml271 (factor 1 ml13 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift93 : ∃ r : ℕ, 1 ≤ r ∧ r < (93+1)^2 ∧ (Nat.factorial 93 + r).Prime := by
  have s0 : Nat.Prime 0x5826591d425edb3cf5c309 := verifyPoint 66 0x0 0x2dbff3bdd69cab76ab26ac ml64871546862781227427 (by decide +kernel)
  have s1 : Nat.Prime 0x73ca58452fce2475a36e15435b629 := verifyPoint 87 0x477b023358b6bd2d2fa0e8de7d5ff 0xacc2637c826867899b4bc0ebce27 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x7fb11477cc480495179d770d8f7c83bb9 := verifyPoint 115 0x56b458558673cc82bf7cae1bf009f03b9 0xb4bd9c52b6f9677db6ea5d92167ecb09 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x2568e0ff18d91957b058b8568ec78b2149f := verifyPoint 131 0x19731b5b04bdbe2edf8d23a73291109c97e 0x1093b1fc29ded50b46e47c5bf83a798f8f6 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x231252ef274b87c234a2d01a80c972f1e3c1 := verifyPoint 138 0x142e988f2b803c41f9b03e08bed7541faa3d 0x34b0dd172107d8b4d16aa5de88fdb4f3f3 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x26226b1b27c3c79e8476728b356319ee57772d128495d := verifyPoint 142 0x54cb824d7649aa53c6dd5c4a6c8ed6e94c0948157f76 0x14a72defc85da1cb83a8245f6181b5ad0967f6ff7d720 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x43088045bbe624e4a4d8355a54efd12351d00eec90b905d := verifyPoint 178 0x163412d19044489e2510b622b64118ac402bab813740b3b 0x1584722fb2524653e71626ecb9063167d09cd5fd89ebcb4 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x73fe06506e26356028afccd10d5be3879745a171f8d56bb2daf65b := verifyPoint 187 0x23e117ff7c9d090122d590ac91c7d28f8db06915f2549e68cf42eb 0x19b073ff3f526e64d0e1471ae57be712b9fdadebaee911f0980e84 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x2e1669e00a4e6799e9de624f307865a6e667c628378200711626107138e2d := verifyPoint 215 0x36854ce1f478ca98514c25be02a6413457f8d3b098c8df8b9e34362207bf 0x12ce8c2c0808a8ce4a88498d889e5690442242964ae8da2b9bbaee944cb2f s7 (by decide +kernel)
  have s9 : Nat.Prime 0x36267f314773fb8b4fcfb547958df1c58765dbb29c4a6cc4f0b33554b76f12b309 := verifyPoint 242 0x23b8fb15ff1fe27f7b35bd2d27a3de76d478d056abdc96767ebed334d5590c25cc 0x1e62b8758d34f546db5ba110395dbc95aba26757d33a6319906c0a5d7713d38af1 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x2613116ea63d8cddf41e0b765527cdfee2ce8094358cd8606ec9b289520869aa7379 := verifyPoint 262 0x20a51294bf479acbc9cf997be75f48fe3a546b27ba70034972fa1d6ea63b7facbdd3 0x4ed5e84867d2275ed2f40dc3be52a6766d567dde385eb7269ae239fce25061ee012 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1a26b205c2868fba3cf0e851ac3c454aa85dfca9565cbb82c4a4675bf39699b4e8753a6cd := verifyPoint 270 0x121026dfed874077beb72b215004df524e3207805afee84c9dafd97cf79bc6f081767dd31 0xae33bdc34447c641ab1ff1183d30ba1889daf8d1573116d541edf2b49fbf82cbfdd2f1ca s10 (by decide +kernel)
  have s12 : Nat.Prime 0x1c9032084a4150f186009a6ec74febcc15e9c6fcb7fe802cdf14c20c67d13e7a6c7b55f5aa69ef4753acd := verifyPoint 289 0xd941e7bedbe949605c1585af1efc2f96008c073974013cfe618467ce76a45c556ed190ca90898198c08e 0x1500f87cd3816af5007a469858a186a7588394575a1760cb052bbd0e583d9350daeae8062cf9296492159 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1f84e2bcdc03869c3d0050b5f7fb27b980f463b0edbf4a1e26eef44f669f98979e9cad43980253bcf2ec9c85f25 := verifyPoint 337 0xf6b0557d34b42b46187ea92f6cc93445a6bf0705eb75a7ec9c0e3a2c816f35db4ca5a609cbdb5b0a96750e97de 0x12f4b44351ef269195d8bd70a73b208a0257568ecc474142554f6668b6f4588902ed68a2638815fcfb321ad801 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x119ebbd710f3d2d9a2bc79799ef100eeb6c9d95c567f19d6c5b0c17424fd6987c5e459c0e69ba2cf581d21046b96f792f := verifyPoint 361 0x6a20eee369f53ec7a68ba22bf29700034495873a91285301ed8f4c4801e5b26e918c86482b9adc37bb94bdd3507b44a1 0xd489408359297c15f7f9cc64adad8c5c2356918ae25ce1ccd4b6dc1525b7e0b5bd5dcb1fad3530c47a985786d22922c2 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x34c6caba9d47eed6d1033280f894d3f6530cddef13914534fb286c5a760b88c3d01b3f8ab2801d48565f2848791cd46a8fa2fe52f5 := verifyPoint 385 0x85cca0ffc11e188020b646060287bd30f177c728788bcc6f402fe5e35e7ce21807aa47da74992b1835ff827b3bc18cd37b51795dc 0x33a8c55fea79f85184ec7013f637e57c681c8f744bc37577bfc6ac676c27bb40661e9c17b0588e7a924f5482fbef3cbf2eec232d58 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x871ddcaf09805408b93546814de8ce3486995603fe418f8566ed7a7a72e3bdda3d547ffff7ee687cd10f520873be90d8c9abfa1fd2852c1 := verifyPoint 422 0xc4608c62b9f5b75bfb49570c85b40da3d3bd1997c9780c2e3694837447809561043844d299631724652c446b02427719490100d8dfdda7 0x53b958e045929d006aa22a341666db7968d6a408d864750b5b0aa64a4e186f345ae732b04254a6ab54f4418656e9b35eade35cae7c934ea s15 (by decide +kernel)
  have s17 : Nat.Prime 0x64c407fa28c444338334d45b0a7ce56785acf289017dcf3f45000cbc19707ff7f02de6b487d3bc3505a6cc5c71e9ea0743fa6ad130b731d39ea41 := verifyPoint 444 0x4a205d8dd7613e2298c50cf9fe6cc879ccc6f2dd5b5a7920f9b3b8940787f091cd88e0a7c4ba8853e1075c6e62a366ec05de9760c3e1c20253fb3 0x4c9b60ec2c59a2115e29a8054a5512ba292cb08635d1573cf9b573dc12daf93a4eb42b6e2130d3771ecf1cc61a8d16512bd9eedc3c13c33d5c45a s16 (by decide +kernel)
  have s18 : Nat.Prime 0x5edc8b828060c4347e84bbe9b4df93f674d7d052fa67701a8ff50bfd13f1d32eaad98ab2ac05e8c306fb25b2efdb9cb30d0000000000000000000089 := verifyPoint 467 0x3011e07eec3d6fbdc907bcc1be736625d3aa62c51a4a9915c3adca4ec92cc437626a9c4ed34f869ac812b523507ace3a375ca5e9924b76ec5f6f3561 0x452c93608f270c9709dbabbb7fa7b131fe0f88791ee114de677deb851c2a56d47dd4adb80843cb58fd425a814fa30851d4ad898ee258cb2677ba1c78 s17 (by decide +kernel)
  exact ⟨137, by decide, by decide, s18⟩

private theorem ml2309 : Nat.Prime 0x905 := certify 2 (factor 1 ml577 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml8353 : Nat.Prime 0x20a1 := certify 5 (factor 1 ml29 (factor 2 ml3 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml33413 : Nat.Prime 0x8285 := certify 2 (factor 1 ml8353 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml3408127 : Nat.Prime 0x3400ff := certify 3 (factor 1 ml33413 (factor 1 ml17 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml6331644058326343 : Nat.Prime 0x167e98c2f0d547 := certify 3 (factor 1 ml3408127 (factor 1 ml19157 (factor 1 ml2309 (factor 1 ml7 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml6268327617743079571 : Nat.Prime 0x56fd92c1df58c893 := certify 2 (factor 1 ml6331644058326343 (factor 1 ml11 (factor 1 ml5 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml2206451321445564008993 : Nat.Prime 0x779ca9ca931a13ca21 := certify 3 (factor 1 ml6268327617743079571 (factor 1 ml11 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml57111786004296978808774813 : Nat.Prime 0x2f3de41f7e3160a8e9209d := certify 6 (factor 1 ml2206451321445564008993 (factor 1 ml719 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift94 : ∃ r : ℕ, 1 ≤ r ∧ r < (94+1)^2 ∧ (Nat.factorial 94 + r).Prime := by
  have s0 : Nat.Prime 0x1e232b9757310a76a7af0a3b3 := verifyPoint 86 0x0 0xeb372a7ec732b075b88b254b ml57111786004296978808774813 (by decide +kernel)
  have s1 : Nat.Prime 0xcd293a0fb1fe843215cb464afc93cf := verifyPoint 97 0x0 0x1488e412a9fc49dbdc248fa35e76f2 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x2c13db795f3dae670fea30c2d8624dab := verifyPoint 120 0x2cc0926326903dd889cc462cbb37264 0x71058a89a4ff9d6d52399449273d037 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1061c4724be2f6bf9e380c2ee545fc055d1d910e605cce1553 := verifyPoint 126 0x94fa8bf6e9d2c73fac74451a25689d689e840a30403186171 0xf8db06adffd3c60f27850a7f18f8b871ce450536b4b3b32ba s2 (by decide +kernel)
  have s4 : Nat.Prime 0x69ce38ab7aeae2030fa886b7f924a2af649a7b18a6aea432cfbcf2e11 := verifyPoint 197 0x0 0x2a9d6c580d0e080b428819c3c80262d23ec5f28df7deb2a6468600e78 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x17a47d2bf844c20a77404d493e27b25333cf64b9406086f6de8771e596f40b9 := verifyPoint 227 0x103b5797aecec179a92b7b28d903a259a8acc1424b5b496452f4fc0b2a53313 0x14daf5415f06f07b6e141fa7d60a2eb7f96954e91eb9abcb17f31c9ff28e368 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x93c40e52cfadbcc16951e309c4781a891a607b16a124717f21f2e23441ac6681 := verifyPoint 249 0x0 0x4314c3b82a1fa1c5e5c3f92f645978d092d7f14f9075730ef05cbc314ed545ed s5 (by decide +kernel)
  have s7 : Nat.Prime 0x872ce9da615bbf1c2e8898e17f6a9ec64c1ae34e4d7ff67af9ec707e3d7bf6eea4d := verifyPoint 256 0x0 0x3329507b669e13fc4085bd38208e550cd3a71a085b08fe7f41bdc480cb5b0a0e6fb s6 (by decide +kernel)
  have s8 : Nat.Prime 0x47f0c7dea58857da7592b8f43e50cc7a54c4b7ace63d2d72eda5f19f1d8328d674ca13dc955b25 := verifyPoint 268 0x0 0x3068537af63393600576eee7bfad1e1aba603a500c0b1c0b9c35bd16dddfa50994cc2bcde7d250 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x5135442a936a906615fd9fc99b83bf84441b863f1d5aef0b9fba4ef5e4e7595ce185d87deb9f59e35c33455f := verifyPoint 311 0x0 0x49d9a22a110b55dda84b8bf82e093e4614caa28a281716318f3b80dc0a6c722f5c7368de4ac0ee5b3c5f0be8 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x24086982002efd983bebec213d8fe23f5914527e0b2f738c700872039f6909b35ddc7df94beaab35b9f10a6c9085 := verifyPoint 351 0x651eaea436f7ef07a6bc6712040f2a69ab370347d4aface48b0b9d31c83787fdabf2fb58fc708bfb6437be9f201 0x19206eed0518fc18470fb36ad30de4243dd2c7d956e0ca63c7bf0fea491c700ea7985d8d5cd47bbf6bdef59a02fb s9 (by decide +kernel)
  have s11 : Nat.Prime 0x46d348e236bc5d15aa47c93196314084e3e7a1e51f9c54ed4a729b92de613df85978d5f33397c430721948eb4d06973 := verifyPoint 366 0x32c78f0eaad5ba591c8f6472f76abddf783ae0efc6b5461e3f21c6687e8ddf8af0f6a1ce2628c81f735789cf0d2700f 0x1014d1a2049cba182eb7eec05d24808f410eabe13a58192a469c02ba5fe37a9f67d55cedb4753efa932dd6e31fffdc9 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x48d5b1d90d8d4d601f7f58624be67d83cd1934cd44f5990c66a3a50492bd3cd2dce29bde72d4506c18c49746fce92ed768ee3dd7 := verifyPoint 379 0x121e8751946c3d49cc36593135983be7543306c6be9ae0ba3bd792583c7290330e48801ce10e410b4d9d789a247786b4fe68093c 0xba184fef4de3b63bb5ede38077c11f32582d378e5361b7aa6abc52609d5b37baf5c7279ebc8524ea7a367d4e391d5403c3ea145 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x282fe86102ba36f1496103843c60ecc0f8ea2862424c82b217a1c7a795b7e6359cd1672d1044a800613d5694810dacab7ee3ba863fb := verifyPoint 415 0x1d39386ceef432e0327047968ab9b3e55e3f0f2869d02a1f4cb81cb4e1a681045a2f1692c2ad8cf3c690a4fa0cc045074a134163862 0x7fa46d0e1599bbd061f0eb4f1dbd1da2d4e1650d415a75657ace3df3a4c06661acf2ed9de0fb53567085ecb9d3eb4175e6d8043528 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x836f3bd2cc0faa12b3427b17b21f417f62d291a2e50f022ca88be8dc7b42bde441f818996d11ec4ba81d9cdea275d4350cd8bc26c688a88a075 := verifyPoint 426 0x0 0x4b3dea5e07988b2c007e98622bc9c670f69b3c64b013007b756c8adca6b599f97d224159a3543a25aa6335cbc1eb80720dfa1e60d415153302a s13 (by decide +kernel)
  have s15 : Nat.Prime 0x22d4fb39eb23880b4674bcffd06a18547ee73e7e77f1fb29c0dbfa66ed52cb8b22bbe0ed9b2a2b779c9037d7b412a389bec6000000000000000000010f := verifyPoint 460 0x577e3026af28f7ac5afbf0d91b5847052f9a58d30e7783196ddbe772986e2909e81b34ac40d3f82a8ebb0ef506284426cd47314f587c432dc9791f53e 0xde78542ee00aa5931a55d7cdfd28f8b5cf39b5a92fb918874a0ef2594a4492a8d6320e5a786350dc3a4b9cc0b17d31cd0f3a533e617dab11e92feff5b s14 (by decide +kernel)
  exact ⟨271, by decide, by decide, s15⟩

private theorem ml1759 : Nat.Prime 0x6df := certify 6 (factor 1 ml293 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml25153 : Nat.Prime 0x6241 := certify 10 (factor 1 ml131 (factor 1 ml3 (factor 6 ml2 noFactors))) (by decide +kernel)

private theorem ml21681887 : Nat.Prime 0x14ad6df := certify 5 (factor 1 ml25153 (factor 1 ml431 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2448487798758601 : Nat.Prime 0x8b2e2fd7b5cc9 := certify 17 (factor 1 ml21681887 (factor 1 ml1759 (factor 1 ml107 (factor 2 ml5 (factor 1 ml3 (factor 3 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift95 : ∃ r : ℕ, 1 ≤ r ∧ r < (95+1)^2 ∧ (Nat.factorial 95 + r).Prime := by
  have s0 : Nat.Prime 0x2e0cacb25cf3a9e22e4a78f := verifyPoint 52 0x0 0x9cbeff773a48cfb2e91c20 ml2448487798758601 (by decide +kernel)
  have s1 : Nat.Prime 0x150a1f15d35f7168fe558cfc77809e11 := verifyPoint 90 0x0 0x1ddf82f9b70c44917bfe610b65e46d0 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x2b983f7eb143dad213bf1d92d0ce4a068126d023a169 := verifyPoint 125 0x0 0x6bd3f880180d1c10b076d2f3493a57e960bbae876d9 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xae60fdfac50f6b484efc76a74b36c96291eacf5a8f971 := verifyPoint 174 0x0 0x90d4af01e68eda0a00883214e8568883c40a4d260a6b3 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x5655feef11e413e745727b78fc9fb1a2ddc80e28f9a95433a5f5f05 := verifyPoint 180 0x0 0x466da263f620dd41e09e5e57cca8ecdf2039e6fa8318e06352fd786 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xc939fc0f05021f93415fbb462282eac4bf1a46916319553963adb308a9684d0dd := verifyPoint 219 0x48295e3ee5fa5b6e6b8e1e2c321b4137f130e19d5cc6f9f7f50ce247eb934edd0 0x74ff722a3ff1ab440cdadcd47d1fa35bb0e45258ab06662e61f6e5ad1d48136f2 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x5f1c6823195e00ec99e63f84264fe0f6fc748c2ff10f1d0b9c63831e2960c690b9b := verifyPoint 260 0x16381c5acf3be3b9c636418e74670db320a25d628620156e3c45eba2d229bf17a0f 0x59a1362b4d93e5b1f82536e273fb73f0e131f7e18040fc9e805d6ec3d74baa9985b s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2290f6bc61a76c26fef95e9c6aec3883394ce5382f2c4d54c0eb7d944b2a66affd2ab50569 := verifyPoint 267 0x0 0x1786852bb2a079a0565454464f08e6cd6ff6d8c6767e8a547ce30845a5d9c32b1d43ad64b9 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1e95424dac66a1308097a235649a00001a3288fa1c77380e7761ea7eaebb2520eacf8ce1a43cb := verifyPoint 294 0x2a913b90ab4bba0d8cb62151f0762d46652359dcc91f2e01e187a21b5c4518d1eeae7fb0b24 0x10efc01495f916010194af0a3995ce222009bb639743aee06fa93ae1962d877b769c10966c16d s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1ce72f59481e3df5c6874ddc55c34a6018c222547142af8d95698d2147d2ed82450515ddd8d38683 := verifyPoint 305 0x0 0x61681fbc1320174683d52d2d4b87c0444dbe61b4f05b30afad2e9e894ed78ddfb8abb12e809fcd7 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1967309d78629475037ceb6ea760a45e75c2a02c3ce1fc7687fbb163b990f1e86a91e7f7e972cfd8bf := verifyPoint 317 0x126776c32452c0e7d8baf8652304b719a512db5e3f93cd44f7a334a3fe82b8a99109f1877790b60e03 0xe09629cabbcc5c41a5ab9e5b06cd4b049a5ba7ff531e49b02e34a2e99aacb61afb1e0af334035312c s9 (by decide +kernel)
  have s11 : Nat.Prime 0x669895240e8e750f38eb015179ae4bbf3e6e5ec842128666128f9f88bdb1b0a1bb00382048461aef97dc4f9 := verifyPoint 325 0x524a5f43af9b53cfb6a6f7fe31b8d7b1fda2719d1cdf0906e5d8afe6c3eda8204903f60f039efb78b807ed6 0x5011448154a6d418404457471c6d1c4175dc12a584757c366d915757c43b96914297a7ede79091a1694121f s10 (by decide +kernel)
  have s12 : Nat.Prime 0x5f510cc2a524c5013f93e11530044f6f2dbb2f7a7e2648b4aac780bea4c374ce9c1a624b6c16a75cced9ffbec61a0f6f := verifyPoint 347 0x310db237d782eb541a5ef5272552a31e09de8f506de0b79f4f91e3a304b542ef4c880d228d043d2b713381907be22f70 0x3da13c00a60b1dffb9fb7e6b6beeeacec64a5a995ca3e63377a9721abe234a4afa65bd2ccd7c12d5511278cbd3c94995 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x6d982ff42367ba00843c090b88c60cdeb917efccf43ba7db417426b213a5fdbe53bb76b37a64fe8f4d6e4069c064eb60259b1aa8cf := verifyPoint 383 0x30bf49e8b1d5f30253154028fb5947a7ce154cf6b598ecf78bcddf37972583b1978029f240958a7b5f8d146e68ce264aba2e1c4295 0x62ecc9225a1ab5defb3435aaeb1b730e0156cfbcf999b89a614360bf1492018f4a9b1aa502b66939e1e0e243b47769efdcc31e7f90 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x4734eb1cbbc2e139c1c9d59833610b185bb234d84f7d94b60709b2a9ba47d83b5dbecb9299492e7363cecce16b73f8e21a2e804f102be8241f7f1 := verifyPoint 423 0x0 0x3905dfad577e261c6642cd1c84c1f76296027e59c88adb07ba49f80a4decf991a1b34b23ef72d50cc5f0c84d62fd4dacc90df15ea0026a44a2cf6 s13 (by decide +kernel)
  have s15 : Nat.Prime 0xced093a7e422f7c2f255222ee575f075b17d030ee82cc347e91a1ec3211b988a1e3b8782c94a621631984b90bd2eab01dcb7a0000000000000000000223 := verifyPoint 467 0x60c73015cd382ae9dc1877e8236c96b54efb6e299d90f8b27edc02199795b6339a9e9dde48436c9d94e06beed31f15c09c6a175e4c68b2c0c26aadaaff8 0x270c2d54790e774f4310472102dc7986c4f73540f894029295671184f2f147fcb57d38dd5949a2aa97da7607d3fe15679813a62e490c6d1bc0b9199b566 s14 (by decide +kernel)
  exact ⟨547, by decide, by decide, s15⟩

private theorem ml1951 : Nat.Prime 0x79f := certify 3 (factor 1 ml13 (factor 2 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml70237 : Nat.Prime 0x1125d := certify 2 (factor 1 ml1951 (factor 2 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml421423 : Nat.Prime 0x66e2f := certify 3 (factor 1 ml70237 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml191 : Nat.Prime 0xbf := by norm_num

private theorem ml887 : Nat.Prime 0x377 := by norm_num

private theorem ml23063 : Nat.Prime 0x5a17 := certify 5 (factor 1 ml887 (factor 1 ml13 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml140453671 : Nat.Prime 0x85f2727 := certify 3 (factor 1 ml23063 (factor 1 ml29 (factor 1 ml7 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml2307091999847 : Nat.Prime 0x21929662c67 := certify 5 (factor 1 ml140453671 (factor 1 ml191 (factor 1 ml43 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml5833569791109133687 : Nat.Prime 0x50f500d143827577 := certify 3 (factor 1 ml2307091999847 (factor 1 ml421423 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift96 : ∃ r : ℕ, 1 ≤ r ∧ r < (96+1)^2 ∧ (Nat.factorial 96 + r).Prime := by
  have s0 : Nat.Prime 0x917a03c73186795d3695b2b931aa57 := verifyPoint 63 0x0 0x82cf1951a4d10ef802f5aa2615a3a7 ml5833569791109133687 (by decide +kernel)
  have s1 : Nat.Prime 0xbe029806b29ced2bd4eec4aa564e64c4ba221ab9 := verifyPoint 120 0x0 0x8dcc448cf331503aff9a4bb18fb5c7de5179f3b9 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x39a7f3628640b6b1eadf0ea4992fc340d24a6a17007357f3f5 := verifyPoint 160 0x0 0x1f30bfcbc3e07307424708afe6cd5538f99b549a6b2dd90412 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x188c82a0f3298dc9c100f93c14f63681b8758c78d1a6fc6b72cb := verifyPoint 198 0x0 0x1843ffcf1a8668c841fd7779fd209de33b2a68e8cac31f1efbd2 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x233e5c669ea293986ae7eddfa8140ad725e4c4120f4dfd15edda0f1f774bb := verifyPoint 205 0x1bdfc3159f2825dcbba905158b38a7f8263e00d071b29b68f84ee6fb03b05 0x142187c55458b6199c0c8823bb3ad29e8d00c306d061523fe82f8c344d3e7 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x41405d231e841033992e1730ae37db71f690b5020d6109e25146d9ad8fbe092e9 := verifyPoint 242 0x8dd6b97d8e94f27952c24b92eebda1d9a8477bde0e3a2170b35b14b4ba08973c 0x2ff45408458fb50f1f405bc7e8b2dce36eb1729d20ae377d8209438aa1057585e s4 (by decide +kernel)
  have s6 : Nat.Prime 0x184079a5b89c5e2c076d7e01392e5564eb268897bd312f94328c0e5a573dd5151da619 := verifyPoint 259 0x15888d9689ad40787443ec6552f4c1b94137b6c3061589fc4ee2304aba98135e7df446 0x15bd745a3159ddf4fb1e42807b3b452f16cfb9faacc051081ddc49576615aab404e992 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3080f34b7138bc580edafc02725caac9d64d1430c3198a5999e88e3126bd229714cd99 := verifyPoint 277 0x407a8b45152dee51c62e849fb9e347465e8e91cb37ba1ff4fcc3f4ca1fdaf9001f156 0x1974e40bd94619f81427ff7f1310427bfec289412a5d05240e60e7b0d0efef51d72c43 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x3b58c94a4b3f748cb7fef7dba6ad0bbde84ade39c08ffb3832fff7c32954bc1ac97ea459420133f := verifyPoint 278 0x0 0x662c113847ce7d12046ac04fd67359a0a00966fafeea11ee695fb4a712520f186bd24bd47702d6 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x20da69ebd37e60a128777c8247c35c9cc3e5097c1ff95b014dc515d744a2de2bc418de221b462067c864144bd0b7f := verifyPoint 314 0x0 0x1bbaee78d496a461d60fbf0c6c3bed7cef9b361d02ecf428e0093aef8cc4bdb3fb5734e1827a331551226cb59823e s8 (by decide +kernel)
  have s10 : Nat.Prime 0x98fa47c7da99721610c202f0f3049957c40be75aa452117b368fcd9fafcbed80ea8d59cbb1307d6ad40f8705373fbc8ac7 := verifyPoint 370 0x0 0xe0d76e8c6d652f079005ce5f3663b81dda8477d0a447ffec2ce96ad84e8ea09f5208e1d3942e5596edd2653dab8d2506b s9 (by decide +kernel)
  have s11 : Nat.Prime 0x18d02880949eff97403bd806210af0f7525686489dc327c1e231b0fb77d718ff01a0f07d6372c04c3f1cbe387b141f6862606f := verifyPoint 392 0xe426aeb79f174b22cab62a785506a5634e9933d55d91b6264086c648e6f246afd36619ce2835091a1e4de8968b9787965c9f6 0x68e1c566e5bad1d280b7f10dbf15670c072fdfbd245d19f14a3824056b72a488d11e063b16481e38e09fdb81b2b4caa45b115 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x107ec8d261d35d2d806dc2b0078942a35942ad17dc85b561c356412bbec4ca208a58a6059500247b9f5cf9058e56e0ea2318636f01b5 := verifyPoint 405 0x0 0x54e2e7c4c0dc8b8b8eef57226914f0c6c1e21752793fd7c7719cb09f452d9ea2fbd05cc8abf611e4d21521fb92ef24938bb17462fc8 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x5381d8a90f3e07b65a2ba99b2626e15af3e18c48cc64e63eece4aa15d14343755bb15c5d8da98d3580820b4ccd92a5b0a04d138a2b68f := verifyPoint 429 0x5d4945b286f12e0289c7b2affaf1d94e3abffb68411f0e360ece1fa3a4b5002577fbd18b6b08501a895dbc8831148c859dc19862a070 0x5159311f25e4a02add459d88b097ef844a0b782be9cbdcbbc1762fe9f66e0070ff206a7e48b78510a93262f2dddcdc1e2be8161c94060 s12 (by decide +kernel)
  have s14 : Nat.Prime 0xeadd315b7ade75b0dd9acd045b4d59cfcdea5a8cbedbc790fa431e45b95b599fd386d953ac8f7505b46926b3b26048d9558aa5763093d5 := verifyPoint 435 0xb4e5f7cea8f113d976135b212ea3b703c7105398b19db02597616ff9b90eb2f329f55d0bac185f20116ef4c18acc5c50a30f6267eec251 0xe3145773c6f91ab5dcfc089e2011996c32aae75ecf3fe55b967609a19942bc96674312059cc95115569fc20a36e8475576c68b3b27f6ec s13 (by decide +kernel)
  have s15 : Nat.Prime 0x4164a093412495d055aacd052af537e0ef7b23915fd650ef1806603234f3aee91e0d6fc2fd6de7d00bc78964bcc34bce42d82095f2e3ceb336da99 := verifyPoint 440 0x0 0x2924fe5962aa2cfdee67299b247ffff0a72f526ff73f89f81db76071596f212a6a813d20fc8348175a371c25df5d2a4c1bbc38cc53b4bf94856e82 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x432e60f747ec95e9080278a04f21ec681607818a59752d25a1ae8cd39465dfacfc554a79509ccf1c660ccf85679defcda32c678ef471838767e8ae15 := verifyPoint 471 0x1c684326c750cc59bd3e2b3ce8dbb288b54909f1dbcc60a69cf2e021c55766d5872a28084952023be1f00f4077b1fc01707ad8f8584c9b1393d948e2 0x37232a8090cdf4706d6090939ec9c7cb4b8d085ddb296afc0d4b05f4dbe94b50d95c5c1731a883f6ab67203e8019adc4ee8f0e908b51376cfe5cbbc9 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x4d8e375ef58d1ce91adfecd1960c3a2c228ee1259710c93af769cb892c6a5933cb5652d10b7be4c852991c5646f18020b2c4dc000000000000000000000c7 := verifyPoint 479 0x0 0x3f851be97e3dbb8bebb463f3f49bcd38a1ed2bbe1f2ab5e9c3c79a508a8611388ae81a8418eb46c820175841ff992bf255a600fdc2ecc796de36e669e5f27 s16 (by decide +kernel)
  exact ⟨199, by decide, by decide, s17⟩

private theorem ml3701 : Nat.Prime 0xe75 := certify 2 (factor 1 ml37 (factor 2 ml5 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml4463 : Nat.Prime 0x116f := certify 5 (factor 1 ml97 (factor 1 ml23 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml4013 : Nat.Prime 0xfad := certify 2 (factor 1 ml59 (factor 1 ml17 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml10859179 : Nat.Prime 0xa5b2ab := certify 3 (factor 1 ml4013 (factor 1 ml41 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml4039614589 : Nat.Prime 0xf0c7a07d := certify 2 (factor 1 ml10859179 (factor 1 ml31 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml57249696906853828807 : Nat.Prime 0x31a7fc803cfcd48c7 := certify 6 (factor 1 ml4039614589 (factor 1 ml4463 (factor 1 ml3701 (factor 1 ml13 (factor 1 ml11 (factor 1 ml3 (factor 1 ml2 noFactors))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift97 : ∃ r : ℕ, 1 ≤ r ∧ r < (97+1)^2 ∧ (Nat.factorial 97 + r).Prime := by
  have s0 : Nat.Prime 0x122998e34a1a098ef83fe9972fc463 := verifyPoint 66 0x0 0x6de6705725e052a0786db35889bc8 ml57249696906853828807 (by decide +kernel)
  have s1 : Nat.Prime 0x758221044ef037f2a1a91483ff7c09e5638d5ab := verifyPoint 117 0x0 0x2272da1d7534515f12ca7310c6616bfd110471c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x10fbcec59f68b816115d7274f5c7d14fabeb9cb4f1 := verifyPoint 155 0x10766a00f21aa87a0f7e8c5395d9342201437f4588 0x86795df717ea76c3c9b914a70b81d94048ac942cd s1 (by decide +kernel)
  have s3 : Nat.Prime 0xc92312a785ddbbf07f498277a10439ad9fdbf80e71411d31 := verifyPoint 165 0xa2d67c5103e76e7da1601062bdfeba0e63430037f7263fbd 0x596e251d3c38c540d00c73c44651029e35c3daf0f9c3a74c s2 (by decide +kernel)
  have s4 : Nat.Prime 0x23a6976e715a2d2fc08fa77ff5cbf1809ca0c27112e80bb8a03 := verifyPoint 192 0x17d55309767e17414ca8f0032ff9fffceaa0587b5e4875453ce 0x1f38a29fb7472e71315a68980117653aaf366e97f3a82d1af05 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x325e6e12d9c617b7675ef5f699884d5e178406a55cdc78686b35a3 := verifyPoint 202 0x1aa6e862a42506abc24003d15cd92747fe24c3f1bf4063d5de404d 0x1aa8fcfdb0bed969f6ef2776e6ff4fb628ab72b2b0735c59b30244 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x173786bcb0614eee89a5c55faac56d3dc963b2c1d0d89b5720f3e3e3 := verifyPoint 214 0x27f4e4aba16c00b7f58b72eb22648b8e4630c5362e6f16d7eb7471e 0x3417ea9806522bac7ae3b1ff93191144ce2588437692cef29d73651 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xde6149ffb52f0e19ad5060d4a5a5ac185ea8a14aa1260087a1d3cea98f5 := verifyPoint 221 0x8174a5baecb8e5509f3b17872838391b1732e38c80f656383073efb5df4 0xae8927d93f45c59304008e13cb1a910e577af92fa0c5894e0f3a226bf2c s6 (by decide +kernel)
  have s8 : Nat.Prime 0x231ba864bcf18e8d759e1cc281d187fa95bb8c4c8afff05f33b03e3f983091e980efce08f := verifyPoint 236 0x0 0x1402dd625d2fcab28beb1d688c2bdf8ba83097447486919a6cd6bceb368787eb4b3a9803 s7 (by decide +kernel)
  have s9 : Nat.Prime 0xb529b7efd2fa7897f3ece267afe236ac0ea4cbe4e388209d95b397514d1100ef4e2c78a6aff := verifyPoint 290 0x6f84bd6b7cbf0478d77aa6b8e7e398bdbc2db774c230847e46ae26f054a1941bf675b0944f8 0x366e7982d793cf95144fcfbd4c7da31711694a43374f7a33367ecbdc43baf2446d1ac1f082e s8 (by decide +kernel)
  have s10 : Nat.Prime 0x6016fd88599a783686b092aa37e721d837eee8b8d63d8b6faaf9c1d0af5d69d93575957947bc333f2d := verifyPoint 300 0x31bbaa079ccfb39f23ab82322e3a56ed374b4049fe8a004bc9a3ccfef0a68824918e72a0fbd74b2895 0x265312edbf7b633eda82aa76e8c56e0bcef47adf734ccba3f428a36e592bb1db2c8b8959c551e8d89 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x2758ea095950f4c1b3df45ce9bac3127ddc76063d010e62b3e221f18a4789f0e696b680afa94ba31eae29b := verifyPoint 327 0x0 0xc621ef62d9fb210b024ad7f71bb9dc9cbb182ca8525ed352394fc2fe5bd73c25dba2eb9b8706404ac5201 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x6436740fcf7a2f5d561ca5ca347a8d3188d7c97e35eb03fe30f1eaf3f278836113faf00dfb746babcb93a713 := verifyPoint 342 0x0 0x55ade660f649535def3cf4e4c664d577ae361f25ac52417e65926684bbb7c8820d5130e76ed4c61d85f7a60f s11 (by decide +kernel)
  have s13 : Nat.Prime 0x2cf01b1386fdbe754eb960a828806488926923aec4959f5ab1055c1b2d2976393a0f8e287359699bf5cb00e2a5a7 := verifyPoint 351 0x0 0x6df9c11946dcc56184b8f835b458ff97c5ac9084ea2e792961e17d51c92c710666ff0324cf0fd78250c7e693aef s12 (by decide +kernel)
  have s14 : Nat.Prime 0x47ace31fb0521dd438955ab395c170d9788de422d39aa950eec5019ebac723bd3c8a439d1085bc341440602f16cc1851 := verifyPoint 366 0x0 0xe2ec8edd70b9f3de83d3c41e90419c8573d3622a5856f97fb60f1198610fffcbd0975c5aa78c604ef03722be4152e87 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x2b8be9ae185936dd87c7dd16ee18b2546f00485218f2a5b4f2cbcb118853bfb261ac4a919374ab7f49c98abaabdc042aa786e5 := verifyPoint 383 0x18ff6ed7ef114af2490766606c312b46ac9b3030f97cce5c2531b817f24b7362fad265dc8cac36b5b4587acea7ccfcdfdf2546 0xa237e2759c69eac130966d37bf2da776867070845af0a285038ff2034b8da2cc0dbc1e68864f4495753c6abb5eca09ea588ad s14 (by decide +kernel)
  have s16 : Nat.Prime 0x2b0eb76e43d3365fcae17e7b4c2c2b53bc4127822ceaec188a91909a80ea0c0660cf812c2669cb9081d7b023f357eb0db724db36f := verifyPoint 406 0x74a2790b3768ff378f3895af7600ff4edf7ffd8d95515a7b4399e8a8951f2fef84a81048b12bc81f8674c75bc8af5a40c48a6a50 0xeb441f01e058608e554a261576fcf4e346dd6ed67406e2a09501f285aa3e78305a1d60feaf3ccc24e53c8966d8db3023e79bb959 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x388350c0b905375dba47f601d3f9f8dde71583dadaf455e035df0ff5c0ea0ca51e032af5bd514ddf5ddc1df07835415053d4890ac3 := verifyPoint 418 0x0 0x26d749896d6799a6a291b1cc8bbdda2f5a7dec6ca72df5d7bec5685ff24d21032ed9bca4132a3ae85e313e127de2c539f1778b6ea4 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x1347291a59a53393cbae8d3640116d7d54a699f0b78e79f2e02fd94d381388508409b5a9754670dff0c1a6e49d44e889ebcc2f7ab46359a3 := verifyPoint 422 0x417ef057332ff93e84374be82b1d36430bca01551e1821d227f501310ddbaffd41c44253cc89b4e6bf7010222e3f6c0d6dd728db2ca0778 0x873013e584e7f6f41019fdc15346fd594c0de10d585c5451564be2a4359311ba942a5ce3be4d0d27ab9557cdead72f5b0a043662b9d5c63 s17 (by decide +kernel)
  have s19 : Nat.Prime 0xf22df45b062b57f0aec0cdf984daef76776cede001eddbfb205919da7acc3020a2e919929f27b451187639c04fd7ac358230991dccdc9aa59 := verifyPoint 445 0x3469104b9cbc51503997345714ccb637d55faa9d42bae98f527a27d568cc2b92d88375f88167bb4026abe85d4f6ad9fa638ca1b3d90c4aa21 0x2ac4fe08dae528e22804f83153267d372fbfda3a441b353b6641a208c865dcc51734a8f9699ee97ee77bb1baca14b24c4493463da66e8dfb1 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x3f0188a47658e2bef3d6d5163c5a5d70980decdad9407bcd13686e43e153a712720a2d3861907cce934c3130bd4f746b284bbf6ea91ec31fc7ee7 := verifyPoint 452 0x17b6b79fb9a580dbc7aa1362b5b993694b6eacd97c497819eabaef760b3431044934e26636e6dcd1955fb4eee794267582d8a16db07f9abc2222 0x2f33a934ca645ca4abedb7df9a3250352004fc1873f36c1f3935823fbf4978aec9e6dfa78ae667376a727799148502d487878155d154011337f0 s19 (by decide +kernel)
  have s21 : Nat.Prime 0x3bce74b41c565f3b4174ec441b49c6b1e05537d3bc383583a96c20aa6edfa24524bd989a17dc525bc0f64a8aed573e09d42442d28d937fc42b057bb := verifyPoint 466 0x0 0x213b12bdbcc0761a9bcf24d986b7ad6fc94ef24c5ca7e7fee8d7798a8ccfe7f1216e79a293f53de903051ae1076d2c206c9577e6839362b8f47dacf s20 (by decide +kernel)
  have s22 : Nat.Prime 0x11411b95b6a127e65b1ddada13e0aa4cc13acbecc4403629e3aae9c2559fe15846a1fcacdae6821cb3702281f5002aa3b5ef984bd15e612a5081a2853a4a5 := verifyPoint 474 0x0 0xe0959e483b9368172e83e9a4f71fafe4a8c43ddde524a2be06f12ef3557dc7a3a5a84b451ea240cb8f90956abb2f8ac103694260e47e944e4f2ab6dbf77f s21 (by decide +kernel)
  have s23 : Nat.Prime 0x1d62e2fafb0a77f4532ed8bb69daa20ab918234f3e3d5c3f57bf161ef9d44bcca00bb5613559f1afe74c03bcb0e1818c63bc975c000000000000000000000e5 := verifyPoint 497 0x2f9e76fd079e0e9daa69162668c2df3e907283a3c1da518962836f55c45d3201a3f07949587179900fea304b73045d446390cdea7a3d82042eb43d1ca2e9c9 0x1674b5fe894c332d6ee7df734ce991412ed6f3e629a7c1d6154f520b4c240adaa091b5ba2145444163ec112bc86fed0185dba4e2a46e3c3ac626ff1a9136bfc s22 (by decide +kernel)
  exact ⟨229, by decide, by decide, s23⟩

private theorem ml1663 : Nat.Prime 0x67f := certify 3 (factor 1 ml277 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2251 : Nat.Prime 0x8cb := certify 7 (factor 3 ml5 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml40519 : Nat.Prime 0x9e47 := certify 6 (factor 1 ml2251 (factor 2 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml401 : Nat.Prime 0x191 := by norm_num

private theorem ml1061849 : Nat.Prime 0x1033d9 := certify 3 (factor 1 ml401 (factor 1 ml331 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml1001709438328943 : Nat.Prime 0x38f0ca73d606f := certify 7 (factor 1 ml1061849 (factor 1 ml40519 (factor 1 ml1663 (factor 1 ml7 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml45028842671762645737 : Nat.Prime 0x270e695d6415d22e9 := certify 5 (factor 1 ml1001709438328943 (factor 1 ml1873 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift98 : ∃ r : ℕ, 1 ≤ r ∧ r < (98+1)^2 ∧ (Nat.factorial 98 + r).Prime := by
  have s0 : Nat.Prime 0x773b58f56c6366d61831de54708d3 := verifyPoint 66 0x0 0x334c89672fd0e1a19797f169ed89e ml45028842671762645737 (by decide +kernel)
  have s1 : Nat.Prime 0x12eb53c2995dd9ce6ea3da61dcfc6d2b5 := verifyPoint 115 0x0 0x9cf94cda3a3834a15258680b986c8e5e s0 (by decide +kernel)
  have s2 : Nat.Prime 0x439283f785fff667c92bade94446b70c6c187a0157 := verifyPoint 129 0x0 0x3da67f6e933515674c44b0cc9d463e47043a5a147c s1 (by decide +kernel)
  have s3 : Nat.Prime 0xe0ba49fc88812c3cd6925252e25e4221d3859acc6f9e75a5e8f := verifyPoint 167 0x5dc61a7efb43fa5b3e69103663d289d2c9bb6bd0d8086aa61 0xcaf45055b58f55b4ee99a340d1920dccbecebe13483cf8671b9 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x5674006b94b437e87f508a282b5f032f945642f6258569ac3be995fd := verifyPoint 204 0x0 0x272cd30cba9472926d8311612aed1f87c8af8e2885c8f4a4ccb85f5f s3 (by decide +kernel)
  have s5 : Nat.Prime 0x19c56ea25dbcd40a86bd41bac04117c10bcbe65ae8e8c6c3e4f9bf46694d0d1 := verifyPoint 223 0x0 0x8a7e2279b5b9d983cd593b965a51938ad96832d3333091b097242863fbb7db s4 (by decide +kernel)
  have s6 : Nat.Prime 0x977f8426316ac078cd7a009b9fe977fb67b469c5b2c868fa4b56d71c9b1f9f96b45a81941e635f := verifyPoint 249 0x0 0x5a4d142fae3bc40afdf69faaa8786730fc94aa310e4992b38a8e24257d8578ed81317ccd397f88 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x493eac0a3e68163bd29b1d7f8122ec3ee90b2eb8236f791aaf79fb0000b3b86102299cd93b30ef088cff5236b61f3 := verifyPoint 312 0x0 0x19e6e0e5f7972fc2f79614380fc1e5c0bca38f30012e199338adf9d87faab8cf1db0ad2cee18a904a85ec9424c9e2 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x9440e6b49ef769aab7855fc99d97ba0ac8ee96a10d976831a3d086549622be343c1b21cf9a10569cc8cc189cda31de0a1f := verifyPoint 371 0x1f4d13b1f793b55d4d87b4d6f5ec275cdd94f66b30f77c4441ed4ed2f50d1a5c659b9a13340bdfbdf7da5439634f5363e1 0x7ff622ab58ed89e5234ea9a518f73464b08644a1483b54fee265653012ca0644a575de7d9cecc5709dea15a3fe8c055a5e s7 (by decide +kernel)
  have s9 : Nat.Prime 0xd32d0c29c6a8ad4fa39331137302eed718bb5f6aaefc2d0a50bf49d36bc7ef95cc33b577db257a95e9d4dcea2a76100b7f9d41cfb8b1376767 := verifyPoint 392 0x8c1b30937a64158be8ad1cb18b4ff0f0589b94240c99198987d8f2b70f9364e24f83c7e15d521b758124752753ff162315f59708493835d1f7 0xcd061c2ce9709c443944459b604269aaf52ac19827f7eaced076b0fcc093e4e24cb5cbed4cf909ff056b18e27bb9ef420cd949aefca10ce405 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x535f00958d312f3e1926d807baefa82d74c0574544f9c8431acd69042303b5ba9c6e9cd122098017c0d61642560c9bc49e1d9cfb49d816364d32f1b := verifyPoint 456 0x270ca1baa5998965a26b1edd63dae1a3a13767556a371bd527519d5306a2460433e2cbe57b0816a0fb3ca34f1f7034c573e56faf1e020be5563e307 0x2a4082140cef1d8ce032fbe0fb68ee1e694303bd23ea3cf49359dddd829e5b0a545b1c08a72bd1aeaacfd6014bc337eb0fda1d652058715e439dc42 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x5dcae0a83ed75525dc4bb308b24d9d332358622ded99014b7e271624a76471c1c34ae23fe58bc4ea2a09bf3d22b8f2b022f470c6315b0bf86a3789df5 := verifyPoint 475 0x2f5dee758ce129b61f5bc5da83f208d247b1b78b935c6d6d69e9b231377f6123496568fa6859dbe76e857a161ad4ed87761f6513a7c4a4af5ce5a2ca7 0x34e3cc7a5f80c40fb337b5d48cb9ca4db01d27f02dda12036444db822a6cdc7e60969098246a272ea89ec30f9b5f6e63905f5517b0477e580b0736c93 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xb3fdae4141a01eb87d7eef7be85b2081adb3d8455d37d503f972677dba3450455447b6f366c6e85568b196e3bb65397be2e31f13800000000000000000000133 := verifyPoint 483 0x1638db387d193d8bc404c3b9a79777433cf556f481c477e3d2d9637dfff2f9f7ffcdaa446f82104dccd60c041948e315e797be01b27438b8f53ac07d6004a077 0x867b152172143655d1ac44a1c329faaf765d8ab43744186acb81d06a031e0f99ff61f4f1369eb9d1da62ae66f8425d324d6ca1e6f85ec137d3e5fd327b0509a1 s11 (by decide +kernel)
  exact ⟨307, by decide, by decide, s12⟩

private theorem ml158269 : Nat.Prime 0x26a3d := certify 2 (factor 1 ml109 (factor 2 ml11 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml40763 : Nat.Prime 0x9f3b := certify 2 (factor 1 ml229 (factor 1 ml89 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml570683 : Nat.Prime 0x8b53b := certify 2 (factor 1 ml40763 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2167714265449 : Nat.Prime 0x1f8b5d6b969 := certify 11 (factor 1 ml570683 (factor 1 ml158269 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml14397958151112259 : Nat.Prime 0x3326dddd168643 := certify 3 (factor 1 ml2167714265449 (factor 1 ml41 (factor 4 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml25801141006793168129 : Nat.Prime 0x16610110b9dabd501 := certify 3 (factor 1 ml14397958151112259 (factor 1 ml7 (factor 8 ml2 noFactors))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift99 : ∃ r : ℕ, 1 ≤ r ∧ r < (99+1)^2 ∧ (Nat.factorial 99 + r).Prime := by
  have s0 : Nat.Prime 0x59f712d76927d384ea3fe21ed := verifyPoint 65 0x3d33fa9f288c10f5ec173a930 0x11378dd3bfacdc1849a1fa36b ml25801141006793168129 (by decide +kernel)
  have s1 : Nat.Prime 0x5eb37e8b5426f6779a7af6430027d := verifyPoint 99 0x24eeb5f2cba7230b5868bc8c260e1 0x5985d39f10b14c2c885429dfbc282 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x87bac6d502a4cf3a0ae6557fda6c3d7637192c1d3 := verifyPoint 115 0x3bc74c9a0ff8c8bba1bb02f1ab8e0cb3398613bbc 0x573192756ce9eaab2e1924591497cc40813d257c5 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x8779085cb3778765aac90da2b770c15aaf9e36103afe5 := verifyPoint 164 0x2c0d2984d19e62856ef1a1b65ee605d0dbeba5de2f354 0x4e201ce7f202f77d8e5ac524bbb6a5a793f975139f643 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x353cd96d0f8c41e470951c112e76f9f6c193ae7fe4571785a8f3c4c3f := verifyPoint 180 0x0 0x2591e28409f56897ab0fbad781549c833d4b6547726c301e87d1dc8a4 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1bf839038a79ae27f6e7118df5951b1e8093e2ab48c3f5093f2281c08dd459 := verifyPoint 226 0x0 0x12ee310889c6cf5df5396ff0664f87e55a7a53de943a8e96f534f3a6a9b1a1 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xab2987c2074eb7630aaa6d1310a79ce4f5fb2bdf8f78ca3e5434b2ed5f85ecfd64d := verifyPoint 245 0x0 0x2ffced04e91e102efe409219d89a261f3e1bd239de03e459518dd259c3c216e2d72 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1b2e30007933317606bcc6e2c8db3ee5999aa546034a8d8ed453f29b7050e2bef1299193 := verifyPoint 268 0x0 0xac19cfcb4471e3ca58ce1ede93306a7d2df8ea9eba9c4d26fa5153d1e8bee64390fbc77 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x374185820d442bec979b16a0e27f077912ea2503e47b113cd13c22d99ecc16935b6283ec2c5437 := verifyPoint 285 0x310718e61be240ed8f5509e767c0e06009280f5dad69f4d90bc74ff9a4c82bec65290e9dcbd9a9 0x235295d41033abf66b624e200dfe03eccc6c05bea58c13e7e6945737479b5464ef561aff2e34a7 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x647a3c382a451a5a2e7722900a146af3fc71b65274bf462cdacbef3cab277215ce802e6c71493062d59 := verifyPoint 310 0x0 0x817dc3a82837d856388fbfbe3ff4993c8687da6624e99160f5230389ec9baee1c21d0120e9a5aeb40b s8 (by decide +kernel)
  have s10 : Nat.Prime 0x267807b0238b826b2180e3c05a2ab275165e3fc6f83abbe0f56d56c0efe79fc59c51dcc2ce8637ffda5624201d3 := verifyPoint 331 0x0 0xb18d5f9e28c0238a049316f011f148ce9ab7fc1e91cef945c28ff9a032b2bbeb9981adb23292b6c9c66f5e72d1 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x35513c27d043cbb21b5f73a908f84d76e81080c4f4eae784616377c214797c8f649b8f425bc2d39d35db3fa33b49d15 := verifyPoint 362 0x0 0x1afbfceb60f77abc38a45d19373f93fc5ac4dc14131f9546f26ee97a2f90210b9dceaea6a162985ccb9cd31bd2a9af3 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xa2602bd684722ce367be6d03e3432cf825a867b1d2d27f23fbd053412b86c339c03696bfb42bba1b8f7add4ae99a31df2a736eef := verifyPoint 378 0x0 0x6e0b2c3472c570b8a4d85041fd2fd3f217851efe6c4bf3e05e9f66f462c018a8c6319d4b80d230652485866b3aa133238542a123 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x3c4a6b42371dd308c71f69dd50ef2d253747e51abf05d8f989ff7c4c3bf1364b42c49395bbecac6489dbd098ac030069bb42b7bf4ad820975bab := verifyPoint 416 0x3154f713baa92e8fcf1e238f029bd94de1a6a5b731e55bf4c0bbc8b4dc61b33cd9e354967417631252c8cc8d425af9d56e274ef9039a05c3e3bb 0x38b1307b962aed3868404a1e9a457df2179a83383b5f77c5200389ab3eb4496b0e864ddadc54c50d3a213e651b60863e568433f5f141840e5565 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x5ec84f81aed03bc0788dbcbfe3356f134452733fc2ca564cfc8c95d12fabe376484d5788c869a87be2e8296f7a8630212d09d93f6c39f19b21b081a06f0d35e9 := verifyPoint 462 0x250e352e47bff5c0116bb66b49e51ff04e924240e0309a065edbad831e801734e173ac98c5f014e08694df7d12dc91c1ac2cd7f7082e731468f3cec7aee9d76e 0x38e86ef4c3206462b5a036999f03459f1526446315d8eb41813cbb442d94785d32b2fac830fb8b3be91c78fb633bcd20854a51bfce537992ac623093300b7a61 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x459b1a633c60ebe15888169ceadb3d92262c8ca2d30c976089773e059f023b0acf97bbc020beebd9077cad5a1178253ae8bdd5048a800000000000000000000067 := verifyPoint 511 0x289802def8959b52e68a5a04abd5c15f71e29d8a087acc702440ecfcf8b38a18ae73e78b9703087101c6662fdc9605fe4c4ce8ca213f30e3c3bf38830b27959187 0x3f6e75bcb672740c5fc31b0d0fbc037c0d98d528e59c51610ece7ef8971a7df9bc435d756afdd384eb0a50390b0cf25e246305c3a1d456e3813bd3602e6f1315df s14 (by decide +kernel)
  exact ⟨103, by decide, by decide, s15⟩

private theorem ml766091 : Nat.Prime 0xbb08b := certify 6 (factor 1 ml83 (factor 1 ml71 (factor 1 ml13 (factor 1 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml1532183 : Nat.Prime 0x176117 := certify 5 (factor 1 ml766091 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml4211 : Nat.Prime 0x1073 := certify 6 (factor 1 ml421 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml8423 : Nat.Prime 0x20e7 := certify 5 (factor 1 ml4211 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml19507669 : Nat.Prime 0x129a9d5 := certify 6 (factor 1 ml8423 (factor 1 ml193 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml8966795643428101 : Nat.Prime 0x1fdb40cd199d05 := certify 10 (factor 1 ml19507669 (factor 1 ml1532183 (factor 2 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift100 : ∃ r : ℕ, 1 ≤ r ∧ r < (100+1)^2 ∧ (Nat.factorial 100 + r).Prime := by
  have s0 : Nat.Prime 0x1b714277cafe18eb2234350d := verifyPoint 53 0x0 0x6f2d60b74f31baf7a430fc7 ml8966795643428101 (by decide +kernel)
  have s1 : Nat.Prime 0x4e601195a98ec02d85be76c2b93b5b3 := verifyPoint 93 0x0 0x19427e18916607d047a5e02a8b2ce29 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xd982910d2f3e10cadc30abf2ed94f725313 := verifyPoint 123 0x28344689653a4140051af63e1b4148728f 0x9b5183263653d03e46f5d6ebd217048cb4c s1 (by decide +kernel)
  have s3 : Nat.Prime 0x22f0cb6252161b784896460c2da1b608859f65059 := verifyPoint 140 0x1f7b6c8440d3a44635d08c9439f81d1c0b1d79cd7 0x186c6e0fbe68d32828ec481203810b9858f20dd26 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x45e196c4a42c36f0912c507714afc9c8bfc980899 := verifyPoint 162 0x351f0c256315d4e5dd18e3debc0a0a3ee562cd6fb 0x6a9c508baddb3d1abe0578090e2b8f998254ff8 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x31d63bd7c8dd10465c684c9c5bcf4387949069dcb4bbd := verifyPoint 163 0x147a7d493b20306010cfac67a83136377e4bd3ba12372 0x137ce0008859ab495a8e3730dabbffd06259224a5125a s4 (by decide +kernel)
  have s6 : Nat.Prime 0x1604556af9d04d571d85e1cc5c9ed3b2b2dad8e465778db775 := verifyPoint 178 0xeca90c436f7cf83743adf2d2aeab77790b360175cdf27cf 0x14f3efc8b0ef15f0646c5eec316237daa43a8ec13493ab6ab7 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x9d44b4a542af8a7265427404650bc9f64137568ff845b550f8de5 := verifyPoint 197 0x7e285c9459288f47d952ff274fe6bd5ecbd7147174ee032a6f74f 0x9c5ff414c179cb0043224471524e789b6e8d45b76e5f19b73671a s6 (by decide +kernel)
  have s8 : Nat.Prime 0x44da460cd8627de9ceec82d5b93b0dc4a262d406101cfc5b1dd31c39af6092bb4a49 := verifyPoint 212 0x29d16840b76a77ce712d6b13e17c799c3bacc4dace6d95d5af69fa4726fd00e229fd 0x62fef6f1f39ea2f8a6741bc9e1e6ac4ec1b9fd36f7c8b130686e67eed6adaf9baa s7 (by decide +kernel)
  have s9 : Nat.Prime 0x25e42b4e820db1552d70a1472a272d3d6141df2dcde39588113b1df2ab72759765a515497 := verifyPoint 271 0x0 0x1784fbd5fd5852946e9775e7a9de99d33862f31200b212300c75e4316d7533c5d6f97f52d s8 (by decide +kernel)
  have s10 : Nat.Prime 0x36f2c179f279318e9de93d681e5e54c879b56f76c1600714087f06ea1c45c6d634787e219b0f5b33 := verifyPoint 290 0x0 0xca4b21d3443c1218b550628fbfde5ff9423ad136fca2de91e19fa4808dcd0de58f3ced6e7b29a7e s9 (by decide +kernel)
  have s11 : Nat.Prime 0x481e9df00e3f110b2f422098a7dbcf471fbe224b9c6b87eec51d997b4de6f8ccfbe846279708ce895 := verifyPoint 318 0x0 0x3509fcc6f8d385f52129c5d4fa618bc9d97b1deb38f2ce355b6469104c91ce1fc17f44f33c47e33de s10 (by decide +kernel)
  have s12 : Nat.Prime 0x265043e78791810df11b2151192cc61dc8dd02382891dfd836596c2b7d0224f3008385f2ba3ae37f925 := verifyPoint 323 0x1d0131d969761bdde4408782dc68067c6786c56ed15c3b98e1cf4aaf9e1aba7ccb2371f5ba3f115c7ab 0x974606353346df5a7cb8861978e714b6fafbe7e6d8060ed3d13e8bb6120752b4a829e1320df7d15d34 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1bdb0a9b97bb5ea49a75c01d37da3286d0fca75c638600ac05b2a3b2bb3132777cfa94fd807cc28d1c08531f := verifyPoint 330 0x164c5397bdfb774e1a24e15702e0989a9af2312605aa87aaf26a62c4d033602072ba9a5b3c2c7436c7c14eaa 0x918f9ea2cc8ceadc3e9eaa16fc745bdab533b7ae4c0042d302db96e24f061902365253dce7f2597713cdb2a s12 (by decide +kernel)
  have s14 : Nat.Prime 0x8ebecf782b9075ae38ba907de9525225e1610d10d3d1358707b8c55a7caf318d2dee01aa21ff0692fc608e473b5a2fb1 := verifyPoint 349 0x0 0x2098d4f7cd3c237837c261798d1de1ad11579daeb5e3a5543f69949524d897b6c0d9cea4722a66b8db05cc2cf20c1363 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x47ac7e47a06dc19aa9b36aff7ca869c7cda57d31b83efe7eac1a56115a8deea9aa128d91534a6b27991f56aac6550bf8371f1 := verifyPoint 384 0x43e7555639ffee3f103e3d1d46a3a6e420838695c228742ae4f96df45f4a92107f75cef4bbeb9dd47f0f9471dace9bb9a5470 0x3412e14e2a278b00c4a8ae0895a710d8176e9e9e5f2d39951b25ba016a92592aa023e8156737a43506a224d3491438257f0c3 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x2ccbceecc4449900aa1022dfade9421ce0876e3f13275f0f2b97ebcfcc40d6029e18188fef381c70550dc4b3796e29686d57e5 := verifyPoint 403 0x1fec6075d5c24d50c55666451e9cdb0a39b4afcbd7f12d4ced6bb13fd8c163495887a94f38a2521ca40b988ba43654924856a9 0xc40fb3df61142a275bcec5122962b9167b05f35638d15a494e7314c8512523eb1d6add289d9bbb4b1ac7c874ad05b0b091c4a s15 (by decide +kernel)
  have s17 : Nat.Prime 0x5131670d23bc5551343d3f356b36c7d456f577d252b75c4b7f02669ac2a6e511aadfc3e0e06a05f84444a0662821ae5d1ae9ec19 := verifyPoint 406 0x265ba2bab9d62d2c964ac47303903a436c85562ed722334a90d18ef1251370730658ac3ec873fe9136fa4bf80a099f307e92848a 0xc40162bbf7e6d782f721f701fc0af311e5674d1379ab0d59c40780d12975ed304dda69333b78846c8110d709d431ae53d43c717 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x76f121f86ad08c8368f3ba8d9519302855a059deca0b3587ba5425536ea07cd2ecc5e086ac11739caa43003e9c1444bd6f0afc2fc2c3dc3561 := verifyPoint 415 0x6bbb809d2a4642800ba7edaf9a3c966ce7d4a73b519e27d50b320189e1611c1d617da7cb29d07e3a0a45015bc571cb08232cbfb8ebd5f9400b 0x1986ce107d8177e3bc1c8d030428bf8884befd4f6b7228a43a13917a43d5eb1f68a06c7028a6e03299eb5f272f9b238045943c07506e3b8de8 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x23d5655bf72e145516fe6d93e78b36a226cbef133e9ea080840299bec286faed26388263e999d845e70962cdcd3afe14b6e2af386927d7c036303 := verifyPoint 455 0x184ee027544813779f5101f0a750114c884503f7dc7ecdcd1ca562cb589058fc5814ddb818fc6789004cea6aaf76d68267a0a9b47e9d5c2cbdc49 0x174553452fe589b58beb127d1f942f6020cd9c433ea9f00d061edb3c8f3707cfd9881b9b09b4920f7dea7c05212918d2b3149ad3b6da39bcd88cc s18 (by decide +kernel)
  have s20 : Nat.Prime 0x1d5e55226f857409fce8662ec834c8b6c56c03e0f5c261eb543161a1a7ceb0b6a3b760c6071d1038e452f5547e2179aae7fd94fdd8c0aa235d78dcf7 := verifyPoint 466 0x0 0xa046560e748595ddabe57936a3d008b6b9d9518dbae3f524bb1ef749852e9177200edd25140d8a160ca5617b32adeee2999cd1bc4290b4059bb9ae4 s19 (by decide +kernel)
  have s21 : Nat.Prime 0xcd76f59bea36a6d1e05de2e14aa94836af2eaf22d75aeb0d62057a09f4ff00618a6c9fa3b516e749d467ebe9f45ac4d8e37d3e768619b1f313f222ce23 := verifyPoint 477 0x11f4d47ac39475ead2fd30709e3be18155f2ad2d30a0f796a323a9e3fb7727c1cb02cbb48103c6fb17f583be85e3d368573869daa9212f709e5e995c39 0x4ab34b540a6d02b38d9c74cb8326c004f48cb88b130cd0ac78d967cbab92ab9323cdb68868a17199068e8ac556198df1c4bd654cb30c60c9201b8cea8c s20 (by decide +kernel)
  have s22 : Nat.Prime 0x20e80d55f882c0b79cef095614f51c90c20e7a0c947d8fa524b2e08b983cd698bb2afc9a4d053317d0337e3f6036d393e9ae3013262d26e72975ccdf4679 := verifyPoint 488 0x1c827f91527e51446e98365521d8ccf6895d8c15d51dacc9a65e3aeadb126bafe5e3cfc1f21747c8c3224f58207cfedab5cafefa73d6cc63dfd74c6fb088 0xf3cd001b2aa059d2d510aa996a17ad70ba80f8cd5f90893f165522910b84473fe7ecf75b88a006fc2cb4103d8ac3deeb27bcf6f9c129dd3b419a165fa51 s21 (by decide +kernel)
  have s23 : Nat.Prime 0x1b30964ec395dc24069528d54bbda40d16e966ef9a70eb21b5b2943a321cdf10391745570cca9420c6ecb3b72ed2ee8b02ea2735c61a0000000000000000000000e5 := verifyPoint 494 0x1a04db9f84955b5f5a16a1c3682124968d26b565ca3e7a15e0101f86ffc81dad5ca9a140e0db1829fe5e168698957ef17df99e4dfd934790998180e764df7f9a62a3 0x1b0443f25ab5ee4fb2b829aff53bad93f589b56cc528003301c1507f3acb676a11bede20e5533ebe57526fd6967f3f85b8ff7b0ebf02148a41fe53205cbe37619791 s22 (by decide +kernel)
  exact ⟨229, by decide, by decide, s23⟩

private theorem ml8237 : Nat.Prime 0x202d := certify 2 (factor 1 ml71 (factor 1 ml29 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml38021993 : Nat.Prime 0x2442b69 := certify 3 (factor 1 ml8237 (factor 1 ml577 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml3126131 : Nat.Prime 0x2fb373 := certify 6 (factor 1 ml71 (factor 1 ml37 (factor 1 ml17 (factor 1 ml7 (factor 1 ml5 (factor 1 ml2 noFactors)))))) (by decide +kernel)

private theorem ml362631197 : Nat.Prime 0x159d501d := certify 2 (factor 1 ml3126131 (factor 1 ml29 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml92108324039 : Nat.Prime 0x1572157cc7 := certify 7 (factor 1 ml362631197 (factor 1 ml127 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml27174135801519280942813831 : Nat.Prime 0x167a58da83a3d4a6b51287 := certify 6 (factor 1 ml92108324039 (factor 1 ml38021993 (factor 1 ml3359 (factor 1 ml11 (factor 1 ml7 (factor 1 ml5 (factor 1 ml3 (factor 1 ml2 noFactors)))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift101 : ∃ r : ℕ, 1 ≤ r ∧ r < (101+1)^2 ∧ (Nat.factorial 101 + r).Prime := by
  have s0 : Nat.Prime 0x202d2895fe831643150362b08d4ff := verifyPoint 85 0x0 0xc284ccda57fb990104f310c32ea1 ml27174135801519280942813831 (by decide +kernel)
  have s1 : Nat.Prime 0x405a512bfd062c88965ff3893c2c67 := verifyPoint 114 0x185142e0e02fb0309c961463b83b7b 0x30b3b53fdf7871a2648025cca6c8d8 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x4f3f38756b55da575e3ac0fded65ba2df := verifyPoint 119 0x0 0x12c80381edaa9818b0ac726c3dbb24c40 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x7fb64ee3102926806cb07c3923c58a39894b511c4b333 := verifyPoint 131 0x0 0x79e538081ba1b5d1737432f3a7febd12ae9ad95d2d233 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x326483cf9c1267dd93a151a6094a629b34d767adb7a4411cea94569dad := verifyPoint 179 0x0 0x66ea1fe82cd37d5aca7f5424124227c8b08e342675e435e14b3b13721 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x259777cce7e8c1efac3023c8a827b78f71424eb7ab1fb17c6e371ab4c42ccf1 := verifyPoint 230 0xc8f63706673ecf927ce55331f7ea775c492131fcda9310e3f48030a7850e6c 0x1a1f5d0c237cb4d41a87b26ea77737892fe0fbd5587b3d9486f967ebb647c6c s4 (by decide +kernel)
  have s6 : Nat.Prime 0x96b9e3153d922fda6609687837a77875745c9fbbba154d70ffd2ef66cd25c850df89 := verifyPoint 250 0x2d7eb4264745ae0b3fd55dc585f5d114a89c57b955072bd5a78350b604fc5d4774ab 0x5b243472548573de20d6e819a621ea87aeb84a432b798a64af8b6065af870f017241 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2e009020829bb2ed715493e0f4e97b82c23b411a30c4c35702d4211e56cd787253947d9ee8761 := verifyPoint 272 0x12b2fc461776b8e9bc03d556d4a4167a7cfdeb2ea7e8800131336596238564c5706178a3d528b 0x1d5239eea5181c5cb91ef8b1fdb469d12c83a0636be549ffff4dbc1ab1cf2effadfe82ccb8c81 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x17a95daf412234d3e20dfaabebfa22f3738ebec4fddea74375b1a739777301255d80d8ad9fb243c155fb := verifyPoint 306 0xd81ea3d75d81c6a58cee73ae4795c9459c42436c99dca6ba3e35136c39ba63d96d8deee79c63fb26372 0x179591d01f10f8fd181c05ae53facbd800db4313de368718b18fcdf31bd3eb48045c264740d20704a3ec s7 (by decide +kernel)
  have s9 : Nat.Prime 0x117b1173c4b8932538d2cce2f6a0cbbd9d813928921bef8dcb41a9bae7b0898eb4741e51334a142e29b820e3d7 := verifyPoint 333 0x12d01a6b6ee72aadc925b68e51db0c023f3dac02052b346888e125807d215bbe8422c05ad05a9d40270032e41 0x73692fc0103fb27ca06873bc669762f37ef3930ef99380daf6cc2137b83931f6ba896707fcbf683eb855f1041 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x6cf17fa7435b0175424efe05d13462fc3144ca8b2fb8918d279b7cccd507edfb55dca5ee64cc079ec003be4720e1ddd51 := verifyPoint 357 0x26b2285b06859a300ba4c9388d9ff73d0ec09d3684f971098b2716a60a1e2067ed5ae78c17a1fad924ae013603f3be19b 0x2cb6b8f109bc7ba57aca7aba9d01e0f51f39c01e808038eee044d74b6c13334bbedafbdebc11ad2bc431140dd855219b1 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1dd7a717b1534dc63ec9e35557ee799d54fef7fb60726edeca620f763fbd66f2901480a400c4449dfb9f639092e124d5b02b := verifyPoint 387 0x92d66d91c91fc4177ea7d979fe50b2d21532e189c1591d757e59239ea868197643a3d8419f877c09b21b19e4b66b093a9bd 0xffc1c1d7c791ad7fe37c7f52fc684a7009cfd28543c598ae81e7fdafba4546675e4da9d8bd990ed197285cd91d74032a5d1 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x6a0b1e880657ae2b6087e7640c98e17b404050df3f6de856c753469ed04233c96003dafd3b43817a301be58a586bc2e4cac57cad5d := verifyPoint 397 0x28ca9bfef4995a50fdf1c117e3fe76b3af022c7dd3908e54c1ce426ccdc2c1499e91a2b1ff7860b32c29843c287b4c40a3677d6866 0xe5d49c3d84c7898c9768d9289355d245c822116230f0a545d843f5d4080ca88f7a49520271797256b76499f34b42b02ce58e0eae7 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x973e49e7bc9469b9f81dedb96b3467a62374a319092d7f6219e6c9579fa1170f638feed82b7162279303b11fb92c88afe48f495a5d6a00ddb := verifyPoint 423 0x45d701f4247833d3aae1e08962d1c24e3b87ce7f951e0fb6ddd95aa65dab2abe3291f62239fe3e4be82fd6957d10d7ca54e7daa303d055b3e 0x48d6b6fdcacd5c6db8d125ad88e04e1c5aa1d22c01b031a1bc43f610ae253ece36a92d5a49b55485603939af085fbfc927507fc7abdd4a9cd s12 (by decide +kernel)
  have s14 : Nat.Prime 0x31c7c6d5e3ea468a55ba038acfb8e211af3c3ec3bce78ad0481e91c960ce604ce4c3bde6f6753003d7b2291012f85f6d969f457c25cc6d3a057a8703b2ab59 := verifyPoint 452 0x641b9ba296294f14ebf059908c50bc27ff1f334e919709b842758a3dc993f610c10f5242ff6ca16e808a2e0bf1af91cd80fddc7d16d0723a00def65e15492 0x15208be076e40a3ec67d48c099f0be8064ba665ae1542a9fb8fdf791ba986eeeb66765c6e7297934bb334e895c0919cf627c062434b9b4213a52681debacfa s13 (by decide +kernel)
  have s15 : Nat.Prime 0xc71f1b578fa91a2956e80e2b3ee38846bcf0fb0ef39e2b41207a47258339811d9c5c2eb3d21f722590512f055853a9570784b97ce2801e34ba22f5503d716f := verifyPoint 502 0x7cb32890cffd60af368a47775abe837e9689c0a1a75a91e520d78a64463a2e6f44f634f1a120dd7ee6de13b918170cbb2b26aa062a0ec0a137ee3b9d8bad5a 0x5219d1b586800f540bb26fb63947c41365c20d2d97c7aa5789399eafe4f359398c2ead4eaab72ffc65412b1ecff1c721c41aa050f1ff9aceef8263f34d49df s14 (by decide +kernel)
  have s16 : Nat.Prime 0x2d58296df48af62121f6601a0116386c7bceb06beba228c198b1586b9eddfc53104c8c0be79fd423d612ffb760db374369deb6801dc24bd06e7cea14575f59c899 := verifyPoint 504 0xfeec980d26cac937227ab129e62174288977310dcce75f24b72184a9c68c7d67824ab453ce8bffd0a3da972f381539dbcbbf9421a43cfffbf20d2e0173a0c98b5 0x2b63b2d43fca06427d12624dc05f9fed3f1e70e6e8ce4570a3741b42697eea05be06aee6b3300c23ad8c8953e36785300154e19fb0bb11e6867131fb8fc0e6731a s15 (by decide +kernel)
  have s17 : Nat.Prime 0xaba2b4d132a1fda3698d91c26e1d1b92a0a159c87ee8cc44caf747af5c5640166862e5b580bec70ee7b62e74579381cd826617837284200000000000000000000008b := verifyPoint 518 0x5c4084aba9c178d6804c8337554559ddb8b081a2a9baea23c6cd1815251aea04183658bad757c959727501e2710239660ede48c98424d9587d8ba4702010e3721815c 0x5167dbb83e52ffea471bde3a5131a355df78b9066731707f26551f1bf9edfcac0dbd97f36fb39e7b88270698e255f99ae50b812fa5ff948b10b9a6be18144653d670c s16 (by decide +kernel)
  exact ⟨139, by decide, by decide, s17⟩

private theorem ml20173 : Nat.Prime 0x4ecd := certify 2 (factor 2 ml41 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml769 : Nat.Prime 0x301 := by norm_num

private theorem ml4679 : Nat.Prime 0x1247 := certify 11 (factor 1 ml2339 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml56149 : Nat.Prime 0xdb55 := certify 6 (factor 1 ml4679 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml21416576177 : Nat.Prime 0x4fc8704b1 := certify 3 (factor 1 ml56149 (factor 1 ml769 (factor 1 ml31 (factor 4 ml2 noFactors)))) (by decide +kernel)

private theorem ml864073182437243 : Nat.Prime 0x311deb7195f7b := certify 2 (factor 1 ml21416576177 (factor 1 ml20173 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1728146364874487 : Nat.Prime 0x623bd6e32bef7 := certify 5 (factor 1 ml864073182437243 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml65800900988960967013 : Nat.Prime 0x3912bc2d243ab0965 := certify 2 (factor 1 ml1728146364874487 (factor 1 ml167 (factor 1 ml19 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift102 : ∃ r : ℕ, 1 ≤ r ∧ r < (102+1)^2 ∧ (Nat.factorial 102 + r).Prime := by
  have s0 : Nat.Prime 0x7e4d6ef16962775528623c609ddfa54f := verifyPoint 66 0x5549193ac31ca8c868b1e43f8e5b74e3 0x4d924e3d65457d446a22019b8f457962 ml65800900988960967013 (by decide +kernel)
  have s1 : Nat.Prime 0x3741e0899e1b14352bc0bc05b8935835f := verifyPoint 127 0x0 0x49da1f83cfa209eb86f43d34b5aaf6db s0 (by decide +kernel)
  have s2 : Nat.Prime 0x263bd7c596fbc473f237db30e2f0cfe50bd3527 := verifyPoint 130 0x0 0xa0a2abee5742845dbe19fecff4260a4ff542d5 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x938cf3fa02c379ad68622ffa3670aa329072d21299ee711e5f := verifyPoint 154 0x491d26be91108f780430f0612067ba1cb587ef03cf302322fe 0x617b67d53a9018eebb966dd90b77a8db5bbfd7f4e4c2cdb0f7 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x115179c7184d577cc066d8349462687cb2d90dc9879a82e199d3b47594d := verifyPoint 200 0x0 0x10e7cbcaafc3e2836867be81aa5e8fdd321fb343babd196e48df13eb10 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x26e600862f95b7813426ff9e194908e1142a11a1c2c44f860a4412d0caec3 := verifyPoint 233 0x12e23d57b5437e634b569e82953f32a7e6c2a6ab6743dad6dededd34ba3f3 0x10a356cfe273dd273be33fe1e5635408699baa7d194d0af14efe1d9028d8c s4 (by decide +kernel)
  have s6 : Nat.Prime 0xe2573ed42c5d02b60eb52df1ea12d1c74d888f0470ed49385e36a291469f41a5479530af := verifyPoint 242 0x8a77fdc9778c5272a079ced68cf3469c2c618c18adf67d7cc46722eebc7ba8f6b79510c7 0xd9d7053aa5c4427805919836eb49586515816c54ad29d807ab06d9e267ed41bdc0e53c76 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2a705bc7c851708222c1f89d5be387555e89a193f1129bf48a07d4598d144d7e9d51813b1 := verifyPoint 288 0x776285aec18e88208ffb5385a163b24f8167eb3f25a8cceab44cf854936f92d053b52182 0x279732a3ba85c86d3ee2c9f6575cdef8fefe6dcffcfd1a958cb8f540de68e5e632863e041 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x8c65e521ad67b18b59a44c69dae68b8c35c162a21ecfe4d2e04d97934cf0bdebe015b94cf205e2b9bf := verifyPoint 290 0x841ecfc78f6e77e4ac5cd439262d76b38cfac5ed615c9b728314a5b607aaf5797642f607efe7ddba4 0x5e67cc6ea976a28cd607738f138c762b7361075436c0991055a2f847f66eb3374083b65b5a4ab5b77e s7 (by decide +kernel)
  have s9 : Nat.Prime 0xdb607ab040cfe66986a2f6b156bd044036b2666c8434eb383122f82c4472bc036680c32591bd24577260821 := verifyPoint 328 0x9fd11e309dcf23def4692235aecb9a076ffb9687d53e74adc798fb9ff7d2236304059d18d384e290f121d80 0x2cdcfbe8b50d97bc264f4c9e6c685de2825eb12765a40096ec3e94e7523567179d878b19cbae1743015db3 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x2824b4b39516ce47002711a454b70170aae9ba321c46305a10a41f6b25ec82d21c4e1112bcc2fc866f7d967292c3cf := verifyPoint 348 0xa929b4a502dc700956ec9380238c282f480863f2dd881e30535819e9447a46a86fb66598b7ad39966379be50efea4 0xf0f0621319aa432d6c87d6f7d73ebb01975c391e9c9489f5c45dce89682e5f9d8addf0c94be5f1d4be03b8ab84ea9 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x2b9a16645a6d658903f2db535a90bec79a0e0bb21343f216b4c507a81310319461ebea03661e79f1aaa8bb5c3af502e25bf3 := verifyPoint 374 0x1ad9d203dd5d81d95f911c319ef8c18f18ae2bf38868bd8ca9895e0dfad4a4532c8129264eb867c319c50998e291a138087f 0x1148a40f4a146c02366d1a357e3756ce0145e06eb74f1d98b55727dadf16c3b0495996036ffa11f521b637209924e6ddd2e7 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xbe2c404a12a7c42a6a48ecbabdb1f11973dbe2e2e027099328c9e4f29fb1eda8766b4b65531ad6633834c1462e51b8f1755528b := verifyPoint 398 0x4b1eb546db527c963449b2011c2b0d33d3427889f2e4774617f85ecf341ce2d3c98222be342ff8dc99ccf2ceb2e54a33e0c27b1 0x17f96d009114c155dcfc2fee3a4e4d7d540afb5bced60cce4b213c23cec95dc3da9219413e8b3570af61d33863fa99e2170c71c s11 (by decide +kernel)
  have s13 : Nat.Prime 0x96347a57e559b00c267e28d29b507fb34402732504ce3343f2500c53ea1904398e92f37025d6e26fb3934d584ae95315156a8fefcbbb := verifyPoint 412 0x862bd427b5ea106da105de7404a2997ef2bdda5f45297a11261f8b899ebc9d0f1d2ef6de57e68b9644bedb3c969673549d5e18bd6443 0x4615ce145064cd722de35e3815c5e5532c276bce2e6ec288a71262f21d8d7214b347bce3da32552c9ddf1b13329a25a22bc1017d09c1 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x4e9f780a020cf2265c26095e3d4c22d7d59948456083eed590d5e676e7fc51c4ec5655ff741672be484a27d5d8c312e2c526f71c51b2af := verifyPoint 432 0x18469275ff4e6f90fb54ffc10d23914a00781c4f6ded3c5715017a4404ee82460dd854f706ffad0b6450451abda583d4f6cb680d116de5 0x1c0f2744802501e9ab1cffd5fbe8ed62d9b1952944d93467eb2b7bd66644f1300449d377d095b82f51c6e03da9f79cf25e39b2277d3ef6 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x353c28c71f3ecfdc76064359747f274acdacd9fb95033eb04fb1db8c66ac389fcea5b5000a2d05584679ef37b5e600f338fd8acaa5b3bbead3d := verifyPoint 439 0x2bf2abc8e984cf0c1d55f5273b4d6b2761bba7aae7614d44b6045592cdda897639b86879cbbaa456b3577a6caa7fad6da6209d7a40f984f0903 0x2372f8642011de5e7f0293994cd32f1dbf2dd37e3d53b7b180eccd0a515e5e7361b3867c6567d579db9ef759358426be9f2cfc29f0216b46442 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x3be3ade00326a9d804c70bc4a30f0c342762753b07a3a68659a816fdf388f033b2b5ee1d343f2fa043d7d07c9c1bc4ccc1f89832e08ee45145f8b := verifyPoint 458 0x2cf88e8edf7e364eebc388b283bcd1878ad794504bd5340643758b1623e7f47351581cdd85a7b2067d828f93bd641bfb8d7fcbc90a59768cf0638 0x257e91253fb7d8824ad89c02fd31f8bb852d47941733486fd3db554ce9d90e702f3e85db81d27516ea00ea3acb7c4cceab3fd9564e4e33baa1cda s15 (by decide +kernel)
  have s17 : Nat.Prime 0x661023e73c6d4399d5534202bcacb1e3c44988fee863cabf1de08b758bd9c6a9f929ba1ab4be530d1053c88cf81aa512e0231b62e0eac433c868547eb7fdb1 := verifyPoint 466 0x489c043ddbe526be7cdd5f33504eea81d9c19dd0d001bd8aa0a8ad1bd04d150b6830202dbb31ea0454f79efbbaa688519d3b3979b55927058653968e695d85 0x1013f2ec5f81d2d7a6ab3b8c3bac39532214114f3a2f7631e447b61e96b97857b6f0404197d99a9391130fb9e42dc855b280da36d67f3fb8becd265c11250d s16 (by decide +kernel)
  have s18 : Nat.Prime 0xd11f42106287c06aca5fbf58aba5b7dcb6c6cb7a8b17b802e6af7cbeb0b40e5558ec6ae2313632a9768fece51b682dd515ef3d839d671c23bb514cdda39f3a19bd := verifyPoint 503 0x90251f07c678b495e8cb222c1122856a5c11c784d5f4e59cfc13f624ee2da78fbc218446bae5fe05e600764badefd50445987404614e4de0380ef0ae0d6d0ab639 0xa3303382206341fc77240367bf5d4c6ee7ce009ca9a2f51fe5c6398c01408beb95b0f573e0c1df7aa233fb1571d122036d1ee4f29ebe07ac1a56af088bcd7a31f9 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x67be81c620e15874fa657fecfd2736367eac9ef1cb00c44970710ee299a9531c55db15666dc02ac6cbd4eb3f49070782bec47be1d2c3f0d8d15807815f60c3437c5d := verifyPoint 520 0x3319c206b69b52e3e86591edc9bf70decc5c8e7f84ff3d5cdf40557f3f05028361feaf6ee443316c9dc1dede1027b50afc3bf43e1a09e64d6bb1255cd85b88b7c463 0x3047ef94de5c128ac44c0bf411f6b746c27af5398f921367010f7bc9810744d43bacff00c79353c8bbdb5f6874220cb4dcfb8a89bc057a1c678935919bd83c8cc0ca s18 (by decide +kernel)
  have s20 : Nat.Prime 0x4462d40b5a2c8b0f1c0e681377df98fc6c0049c5e290c16368de868fdeca5d88ed976786514c034ff05296825ae4c5b7e1f4ad5e5fa0a4c0000000000000000000001af := verifyPoint 527 0x181aa0091d782afa9039a8d0f3713d3a4b9c4ec0f5d6d79dcdcf2b1f1cc78738318952c77f35d14df6c5f833abf372bdcb27d30d748df5404d13749a751699434340d29 0x2680bb7b4fcee1967f342f9e0e8624856e7bc3900ec9bc01ce8291edab2bfeac2f2fe907f68b9f315368646443b4dbc6d786ff25b5e3787b6a86cbf8f83f4dc44931555 s19 (by decide +kernel)
  exact ⟨431, by decide, by decide, s20⟩

private theorem ml523 : Nat.Prime 0x20b := by norm_num

private theorem ml15643 : Nat.Prime 0x3d1b := certify 5 (factor 1 ml79 (factor 1 ml11 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml73951 : Nat.Prime 0x120df := certify 3 (factor 1 ml29 (factor 1 ml17 (factor 2 ml5 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml16860829 : Nat.Prime 0x101469d := certify 2 (factor 1 ml73951 (factor 1 ml19 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml1382587979 : Nat.Prime 0x52689e4b := certify 2 (factor 1 ml16860829 (factor 1 ml41 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml193562317061 : Nat.Prime 0x2d11369105 := certify 3 (factor 1 ml1382587979 (factor 1 ml7 (factor 1 ml5 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml820317099704519 : Nat.Prime 0x2ea12f554c0c7 := certify 7 (factor 1 ml193562317061 (factor 1 ml163 (factor 1 ml13 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml523477598617309794509299 : Nat.Prime 0x6ed9c709274240e7a1f3 := certify 2 (factor 1 ml820317099704519 (factor 1 ml15643 (factor 1 ml523 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift103 : ∃ r : ℕ, 1 ≤ r ∧ r < (103+1)^2 ∧ (Nat.factorial 103 + r).Prime := by
  have s0 : Nat.Prime 0x53169b8ffab852cdf8f13cd691f6693f := verifyPoint 79 0x0 0x1744ea7b1e0065ec95b2e3b162a471ad ml523477598617309794509299 (by decide +kernel)
  have s1 : Nat.Prime 0x901b35cdb6d7af9d52983b5f158b844589 := verifyPoint 127 0x0 0xc3b51f4ba7b0e63a20dd3148b1177fe5c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x1148dc8a63245a8be307cb0ea42d2d160574e80471 := verifyPoint 136 0x11306999ddba4e27ec41183bbbf7b9d9ff368ffc79 0xc9dd81ad5530bcb5c78b2e5e726fda52a521e9db6 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1463e2e2646a7facab474e891c3d27fb7faefa1b28af59 := verifyPoint 165 0x0 0xe7ddf7d7e569da19bc5a9c1f9052dd7c8ba007db5cb69 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x4dbcd0ff1ed606c24cffdb67783a7caeb58c202453b42c7 := verifyPoint 181 0x0 0x2e089c94e4bdc4fb0ae25d80d9a57f0cf105b5589ba898b s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2faccc2c75e942252938e98eaa6114ab8135adb2adb0e4a25 := verifyPoint 187 0x0 0x1ccbf4f49378d8132670f3cab21674c0e182d5a1442a9ff3c s4 (by decide +kernel)
  have s6 : Nat.Prime 0x3560f093f7fa177f46b15362c237305fa40ee8d79c5909efcde821152006789 := verifyPoint 194 0x646d57f56a39f38d05120729d5a7efb73e9f4496fddeb96f7c1c7bd530fa68 0x223d06a9e4e52d115b951c369ac91bb0429f4b277d2a2282032a798c165e291 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x49654acb74f7e04f0133d2a7cb0be283b359726836bc60af43c3ac137a1de479d := verifyPoint 250 0xf88aed72d330cfc4748e3bbbcb4a505ce669f519c6a138845ad9e712d3a6ec83 0x3dddef1d4e470c07f2e37028afef44c1c60dc168de5c3df8cf8e09e56623196cb s6 (by decide +kernel)
  have s8 : Nat.Prime 0x921f22fa32ac859809dad6418223774446ecb5b0fb1e2a27408ae0d5fd705f92c6405 := verifyPoint 259 0x89c17ee9a698db39a99441de17de98932d494106000bbd92ab7a362c935f5315dd1c0 0x853e73e174b856143f68b5f732af8e0269f42e932cf78a24fc983dcab36c14ba76a31 s7 (by decide +kernel)
  have s9 : Nat.Prime 0xb73eb0be5b00d617ca77898bd0eac66bd50226cfa2102b128be0464d53b17d6cb8594df2efcf9 := verifyPoint 276 0x70c7d7b1b3af20199993e3f616166703ae9eeff292a373c57e37fc5897c6872dfeb0cc55e686a 0xa0eab09fd08045f82a36b1d961d6edbdc92452852bf44bb7d3085afd04c1466855b249b74581f s8 (by decide +kernel)
  have s10 : Nat.Prime 0x79eca6fec3d25c3317df8da5668b39f22edc1cbd448c79b4dea50739ce917d7d07aab46a2a41c395e9 := verifyPoint 308 0x778e1ac9fea68a7eef1c5a3a374d86621484d5a94af61ab1d20bbedeb8ee991d58da9fa567f64cb0a9 0x5b5cec911d7977e42e63b9b2c550e43c038edc21e8b1cf5bd523f5a49c8f4b2a4cb673b5f822c97399 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x7124abb7ca97e5af29d763e1ccf892f5cd9c226b62bde541c3a7eeffeeb1e1921bba4cb7e49e6c7bb6919 := verifyPoint 327 0x0 0x321290b4c7068758f2954973fbe0834b9f01d9fc415f28c548eafddb04d4a76c1f4f45ef9c53680eea600 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xaa7e38e509bfcf7a68ee01d1d148831d76b5fa4aaeb0dd5cf4d459eaa96a1cfadf5492c2fe158f128d303a4fcf := verifyPoint 339 0x3c113a60d57535900f8423118622bda55f9084a982b36ecb9af7f376c6f4755005ae6ee61ac6195c8cb5556ff 0x3d51d9f8ba315b123fd6d66c7a2240487f1873993f349473154bd641d239bb090400454e2f3a11ceca24edc1bb s11 (by decide +kernel)
  have s13 : Nat.Prime 0x4debb000ad74a9d2f1f4c6d4e4a623ec77412b6421d6d605281b6b7f598092b94e35e265dee5e0da94bc50625217 := verifyPoint 360 0x0 0x26d20172bd229c86bb78c181d38850f1c1645632659b64afe041b60bc0491adcc8ab7c61f48d799bb1e9aa392ee2 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x2209b919e3253b9a02ed26cee0ff0cf293cfdcb6dbeef4f9203c27db345f2dc1f6791f1c3cdccc9ec8edfc3081538222df := verifyPoint 367 0x747c19becdc8da94a1bb8f14225c0ecf124755499dc4d553a51b782bc2b259120af66680d3219a978160584d64365782d 0x12d158679a3168b261fef79eab301d5a66b984132738cfa3dea021cfea8fb071551d23d287b94ea4348d50b1556309ea26 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x6ff709aec66bde60e87644f2ec9d178003f4f39e43cdb4336674be65436fe8314e47674859421a767318f89c63a9a106739273 := verifyPoint 390 0x552647b70cd4b14bf57ee40b55494b2673a68d7f7180e2b86fb96650b8e6d7d6ad5d9a5b95ff180b4dbe675570a5b636d42510 0x26a675e49fc8576f7d362fdade805efd944bad0287868d512d5d606aaf08723206e9bd2d56903e5d4cd5566252540496870863 s14 (by decide +kernel)
  have s16 : Nat.Prime 0xaa49559861dfd0d04ed2966a7e4e261c82fc96977e4709929bd138ced22e02698251164bcf7703f3a7c1641038cecbd596c6ea8582af := verifyPoint 407 0x91ca31c9a799bfb7eeccb8b464568f66f425e777e1de49cf3f0e911d4b60719cfbcf32b07ece220184021490e782af2425ba3fe2edf8 0x7d0865c630877dc54a582069126434defb6ee74b488058be6c884f37a843df13368edf5c2accd65713d8b1d7c375822a94056663c9bd s15 (by decide +kernel)
  have s17 : Nat.Prime 0x9dfe858bd2ecf191170efc275976e30b97752d475e85ad6b2048de9d7bbb6b240126c9a56fa2172bec0812ef71aab55923a7208800fc7cf3cfa19 := verifyPoint 432 0x0 0x343bbd6e309837ec917132a12c8c75124e8a690df8ffee81bced47ffc433fe5967085cc2d8839ad4a76eeca67590cbdd9aa2bfea506989490ede1 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x728217c3049841dbaf608879f898da214323d6966cbebba76afd847da72785363e4719c0da1b546e8a35d9fea48f6d9457b4e857119f6caebe922d765efe41 := verifyPoint 468 0x506323b55ef51315b8d4aeb6d7a152a0b739a1d40fa49ab5537914676980538970d77610d8f9f3e400510f47a346a350c495de19fd2d81a209259304e69f8 0x560b3cf2c25de5030bbf8b371693f7c318009b9809f7b989d7649060438f537376b9675e2a1ea8297ff200ab5a64a80ff7e0e1242827d2c4383e767227564 s17 (by decide +kernel)
  have s19 : Nat.Prime 0xf75b055444ece6438dd786cf7a022f31da086a8af0e8035ca61da3336e145ec12c44d9a75e15be1fdd3ff64289615ef54e7cd632d65db0a474035972738880b5 := verifyPoint 503 0x0 0x4dc9c3956ceb5bac3890b08ec7342dce1166846060d95ccfe4cb6a1e8ca065272d73faade7478fb01310d2d00de815cdbf8bf1fdd23a6ecca61ce4035223a0c3 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x465e70e01d2bb4f1afd61465fe21a7151a9aecef4ed0c114d771e6719d8ce384cbd6a5b882427d4c66d1d1923d08d931e1035200e9c630245f8d69d02345ff5e03b9 := verifyPoint 512 0x143e9abebfb7b78599f6eeaddf2af5e3c7b1b5b83e310f833c32400572c587ea87f272337812e2fa52781d0e599a28f9e6fd67c69cb7ad6bea29f822369c0f9eb1a 0xe332b9f9c4a4aa5b138661c04fce461d42d8fc9d961f4fe62d4553493c5287fa781d1ed0d02e28a6c110bc3d338ed938060701161096b1d0b33b7fa5a67eeb53109 s19 (by decide +kernel)
  have s21 : Nat.Prime 0x1b83c3509147ebf31449cbdfd53af68d8f741dae9e283dceff318823e2a36ba21797eaa70ab5955529b13a8e72920b8cfbe971c0f879a2494000000000000000000000191 := verifyPoint 527 0x13e6e9a386ae114915ebd2fe99460913d88692873ebbf580a161bb8a853a694050d4f0604966c1c93ac35995a63c0c6f3410a8aa716fee5c15053a87838f82282517be7fd 0xba53cc4d266352b61132de33691b486df59ab74ae09ee32f0b3901314d18deed2c98c52a2e7cf7b61ce465fcad08048438238ae3d57aedda282e431159f364837d3d6167 s20 (by decide +kernel)
  exact ⟨401, by decide, by decide, s21⟩

private theorem ml631 : Nat.Prime 0x277 := by norm_num

private theorem ml2054537 : Nat.Prime 0x1f5989 := certify 3 (factor 1 ml631 (factor 1 ml37 (factor 1 ml11 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml127277 : Nat.Prime 0x1f12d := certify 2 (factor 1 ml677 (factor 1 ml47 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml47601599 : Nat.Prime 0x2d657bf := certify 11 (factor 1 ml127277 (factor 1 ml17 (factor 1 ml11 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1173590956855957 : Nat.Prime 0x42b5ff0185295 := certify 2 (factor 1 ml47601599 (factor 1 ml2054537 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift104 : ∃ r : ℕ, 1 ≤ r ∧ r < (104+1)^2 ∧ (Nat.factorial 104 + r).Prime := by
  have s0 : Nat.Prime 0x195fdbb42fe9e755d70d7a99 := verifyPoint 51 0x0 0x186c191a6bc0fe18d733eb5 ml1173590956855957 (by decide +kernel)
  have s1 : Nat.Prime 0x560904eef275178aab7c77de299 := verifyPoint 93 0x0 0x4768df953cb3936290dd4d54dd0 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x15db74879d06206ef1c50ef4af4bee5365 := verifyPoint 107 0x0 0x1267476e053afb9870e2272d1b3bccd4d3 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xa8edab0d01936862bf6016670705a6d69227b6a9 := verifyPoint 133 0x6a02ed2e0346472ff96d6609f6249685c65e5f50 0xa5504c1cf395e1fb2ff20b24697810e36fd99d59 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x18a1221d4aea315fa29d8298b844952e7091b8a374c81eded1c35 := verifyPoint 160 0x84002e27c0adfcc0f1fb6739a3d596c47318e42c02acfa759962 0x4a5e0ebd038f01f234732112d348b33bfc8940d32cd3ed837a44 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x46351434020b33c579ed71b1b020096641b072ffb5b06213fe1570cb17ba14ff := verifyPoint 209 0x3cca7e3552950584bd03ed2b8193ccf6bd199d1366c5a64ac817dc1af14ff9c0 0x3f45279ee27c4488929f5106c7deb043ef91d2dff8be69c65b95a3547a8516db s4 (by decide +kernel)
  have s6 : Nat.Prime 0x73baacae7ec27135ebacfba2933fbf1e740237dd9416f153f0aa7d5437388ea8f58b := verifyPoint 255 0x1d0583b9359c0e0a1a138db9971461e93d9936c37ee9f2350f42fcc7836d159b5ff7 0x1b831d006899448c60473dfe25bc8d67d1ba0ccccd8ae909f43195ca98ab0d3cfcf0 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x20a70a7882e1907e2fe0e60bf4f2e4d451793f021a15ca93af532cdd487ac16a809534b5cf6c89b := verifyPoint 271 0xbc838bdc22fd15d97376adb6a9d79cbef0c9ee3cc99f7985fb9c4ea6c93561c7dc8d109de859e2 0x1a462a00a68c83e1fe666add5030072259466748db2ae8740d2a4603e1ad61e82bbbe038169b68c s6 (by decide +kernel)
  have s8 : Nat.Prime 0x3d0633dc59c7bb70f4bf1599fd709bc373aa09bde8f5c49c908241dff3d23bf192f96e8689b8758bef55b := verifyPoint 314 0x0 0xea69d980b0d53c7fcea15e008e08563c787b7f2947b211e1f8fe667fbf0721cbc6273ea24e0cb11ea971 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x4b54df189d30d10a989eae4c29f4fd384ccd3ca43738779e6d37913db863d1d4774252beec25a43ebb75ad51ac9d := verifyPoint 338 0x0 0x8029cdb1e1b7db9b57250bf1de688d489e0c2616f37898922d4c4fd5b57403fe8be6ea2cc2d5576b7dde0bf75c8 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x461d3f37742f3f39614dce6eb5039cfaa3f5add2125807b5350a91b68d892f16dd254a9d6284c1ead4d99c1ddc9fce6622d := verifyPoint 367 0x0 0x133a41e884610adbb096c30d39eba24396b664975351d3c0de4d66bb47a2ab269211bc141a9e6a19bbdbb9751866a82c8fb s9 (by decide +kernel)
  have s11 : Nat.Prime 0x5542ac15823cc31ed0619427cd2aa21da685ff1a80291fdee46c57b69f51f32b64e4603e450fe15579e57ffac7d05fb146aadc4941 := verifyPoint 395 0x0 0x1d5267c753b519e2111ddb080c0ad56b3a6f5bd52737484eacf2de7216fe5f1537b8be44bc18ec4ae2fa4f8b89d1ec49c39c08896 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x724bd02d4b6350f104023ac998626c0cac99ef2fc60a11ab72aa0a8670d67e2c507fd2e2b30a53835512bad95b2303f797de9976c41221e1 := verifyPoint 423 0x0 0x5be24de4eed966cf5e9ec3abf8559e4f32932c537cd8f6e044adbe896c5e0b83c53f1dae5e4a9f9ac6a82c039e654ec52483a6f127fab12c s11 (by decide +kernel)
  have s13 : Nat.Prime 0x2f488de22502cdee761dafbaf4808c9a5b60e25d2201a61d15095a55608e853aa62645d152038cf922448e761878f5a06f0fc6b2302e50d6630ada73a0ab := verifyPoint 447 0x2865efbdb1e4f371c121168161b57dd72f3960cb3cdea9d7fcf5ab9ea29a892099d4595e9dadcce86f4a09d321999fdda642eadb74f60dc0b1674f9e552c 0xd224af2c4f9f1190ce2a5fa91924efd029bbdb5fca66ec5bd9e624517f9b73f18886e902f9c4b0de73a25de2d8093d129e0a9377ac313f6d65cb2b86272 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x25400ee4db4bd2577f55f99fcf1c60a49f8296bcc269200b53c15f0618422f55d463d9c99c059b672069bd9a3cff7ef9cef7d13fe53083b2e334be7b2904825d7 := verifyPoint 494 0x1e0866a08549cfa0f397a670f65ac1e7ee819d0f7760fa5e0687c4842232e06ad96edeee5a143bde424e11509223423935e64406f46e5c4f603fa02513cbe4798 0x23042c677f6a71b957958d8557d4988184128ed71dcc542a936ed779dda2bc2f6363a49bf385812b51a6e799205e9fc0ba67c4192c5f881c9a7ef15c69f9d6cb8 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x29e368bf9a19e3282450ce149506092d1edef941831df6e8bccf12bafa876cfaa366e7a87115b26837f1df0d38fb59f48d9b18394a3d3df07d49c8ec14e63dca2525 := verifyPoint 514 0x239037ccb7beb69f8db851d090afe4da376ad3cef08de4682d147da2b80da73b0f4347ed4f6e9c06637e651b043f58853ca953495e0e769250b9c4e081a1ed4ed72e 0x1d10545ab5c12ff1d4931343802e4824ea5ab0cecb25138b70256b9c981208b34ac0c693073bd8f4d69d8d0bc9e68cf9115bc2567db13d736f1d255069729b4acd2f s14 (by decide +kernel)
  have s16 : Nat.Prime 0x27453233a07844f5a20bc1334bb5a89a4cf109ad6aec177a3102218f4adef62af955377906f9877a21dba8d10cc93f5c45782b1b1a319946f33555877ac099b99ec2d := verifyPoint 526 0x26771d049db27534c94724c9462a055f0feb8e8d5e123a492af8235f4a0457d3445749461a0c55610348a908a33ec3eae868544ac8c71141abae3da01b673771a4e24 0x2606e111e73de954c717242e8603c778830603c7f65e459410b4d3de6c8ed11ea2a86f833607c815c6f3fff64869d1f8466f7695d83a75b3026c99460d7816521a7dc s15 (by decide +kernel)
  have s17 : Nat.Prime 0xb2d8758bb0537dac03dfad2ee9ff42982472c0ef040591c17ac1f4e941263b9d995b753dc59c4aa98efffc9de8b54b14656d63664f169edc200000000000000000000001b1 := verifyPoint 530 0xab88511388fa1d435937e0aef70ddc34ffa0e201f3baf79fd12c86f61c64fcd9bda34bd8b9d239d67970ae2657a80da5a3825aca652386548b65b96c90e5a3c3ac0e6732c6 0x56a4f82419136e42ca8819da372b4a0b6310c94003535a7bfede71cc568d267f9ee92c8225120898f0d7f12d7651e2456ab776d48e0d0cc8c62837320241c271138624e649 s16 (by decide +kernel)
  exact ⟨433, by decide, by decide, s17⟩

private theorem ml842519 : Nat.Prime 0xcdb17 := certify 13 (factor 1 ml127 (factor 1 ml107 (factor 1 ml31 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml1737773 : Nat.Prime 0x1a842d := certify 2 (factor 1 ml2251 (factor 1 ml193 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml359 : Nat.Prime 0x167 := by norm_num

private theorem ml69178583 : Nat.Prime 0x41f94d7 := certify 5 (factor 1 ml461 (factor 1 ml359 (factor 1 ml19 (factor 1 ml11 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml27346904565005692355671 : Nat.Prime 0x5ca7a89ebc33892c457 := certify 6 (factor 1 ml69178583 (factor 1 ml1737773 (factor 1 ml842519 (factor 1 ml5 (factor 3 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift105 : ∃ r : ℕ, 1 ≤ r ∧ r < (105+1)^2 ∧ (Nat.factorial 105 + r).Prime := by
  have s0 : Nat.Prime 0x3029f29260019c053936dc52b04c8a3dd := verifyPoint 75 0x0 0x182370b216c312b4f4d1a9d6839eee317 ml27346904565005692355671 (by decide +kernel)
  have s1 : Nat.Prime 0x9f8bb42ca84ed4d7bd92cc9a2812a5ad4bab3 := verifyPoint 130 0x0 0x81221e2caf0d6e009f34c4fea14c753e72231 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x110d85ce1320a3dd1436c7ecacc689f72145fe2ede81d := verifyPoint 148 0x0 0x7d8166c8b3f2844ff87ad6eb4141748418964fb98344 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3328916a3961eb973ca457955429a782bcebfcbee530f := verifyPoint 177 0x23ba9aca5a0985ed1fc605a2e2f7d682a02c659aec20f 0x80896f5ae6b83fba6b19e23f341f0eba93ed9f2ee61c s2 (by decide +kernel)
  have s4 : Nat.Prime 0x72676c8fc7aa95d408c0934c68ee8e5e533535ddf53a77ff3 := verifyPoint 178 0x33aee0bb23cebe5a1fb30a0d7517df430548274ace5767770 0x6a34c28c20b4b5ff190e4c18b67dea7a2933a4ecb8ba8b9ea s3 (by decide +kernel)
  have s5 : Nat.Prime 0x10ac035a9e768358d2a2b5227ce738d9d4385720ec6c96cc4c6dd56dc1bf := verifyPoint 195 0x0 0xc14f1c43dd88cd4153957237e166f2e8e6ed8d027ab7b19430d51564aa s4 (by decide +kernel)
  have s6 : Nat.Prime 0xa0cafc58fa4d00c7a77b3cf59ea20765287e29b10406188e1a2ee9d6691e61 := verifyPoint 237 0x0 0x2e6434de35bd11b95589b8fc490171c807be05ff9155f72dda48e82d05ec42 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x9271df6469b731bdd6a155bd13c2420c43401e6e885d1dab11fc9b9113e1238fd5 := verifyPoint 248 0x2c9a664fb9d65bcd483b20a3538ec3927afce1530aefbd5be5b3b144abfdd4c248 0x2e492fcfb4db105ef062ce124602dcc473448100842ee10c18bbc7e7e33a6e2c94 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x595922b402f1a9849b4179cff65c9e8cfc4b391c798ad6e8746ce4008423ca3de17de27 := verifyPoint 264 0x257d5c862fa73f4a15545a93aec967b6130b6ef0c1442e83f486988c2832f931f409daf 0x395d54edf49fddb4043979986947e4df3852e928f033481c84515cb7bce86b225817c72 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x78a69f6cb7e6356f3e6c62b64fcc2ea53f03331387d65645bb0fb7828711666f3ac6c2bbb1cd4d261f := verifyPoint 283 0xb7652c902d168d5ef527545cc5044457077cf76a49277c3004b06f8099f33e67313ef6d5284326f8b 0xec201bc75ac2f99ee21dac53014baa017f40cbb60a29550fc4915f5657f3af6867dbc7392b6d1214e s8 (by decide +kernel)
  have s10 : Nat.Prime 0xc3523eb790f6bf21479e970e04cf1cc3a432bdffee90371996266726aed30e99b4380916c97f621aaaa7b := verifyPoint 327 0x0 0x950199195d43c87e480a43a3cf639feb541bdc17a000759c85ad9f6f8623f5e169a797730b2cc04383f3d s9 (by decide +kernel)
  have s11 : Nat.Prime 0x186c85988a5a11b8fa6595439c5311b8d9050a150bf1cc727285758723fd796f952470f361bbac5240f922c629 := verifyPoint 340 0x0 0xaf48b0bd91441a874372be118aae593142bb7e8b5dfacaf91273a51d89c47f416f72f57f87312ddfb1e470b30 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x17d491ef21e4d27cd7e14165894071a987505d8ae2210c8ec3f26b780973c5d64cf839a2965c5c8ad195d559500ad09 := verifyPoint 357 0x0 0x10b5e1c8b55bbc4e56b567372969b13c367b1f639c685cab36252fdc39052f3bfae98456d040e47f805f5c3628da758 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x5b39bea76dbff5c5ea6a4e58b16ab31cf9ffa617a9a684126c0d45773cd81806a66c46ce568001d3daee67f15d3f20b0f := verifyPoint 377 0x2a5d007d5c887d6e20a9e79b5d7adfbf30a46a4442b2ea1a8b617348883253d8fd73793e38aa1a0175aa0e4a0c872925e 0x6aee91213c672bdb209a3c6a12f89462590189281e169b4fd0cbd566ece802b7ba6af3fa12ae0f72fcb8a6d34ca63fd2 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x3f12ecd1c2e1b8edd713802b52aac5d708d9c1d65c4c2150be043dbc3539fb31e6e785626348c27edbe38ac722626504723 := verifyPoint 387 0x3ac6bdfae4c51b5ddb768f2d1da35f55a928b5a2c9456e5ab4adc0079b4e2a431b511301d4b7841cacca0dbb1f409a8e12f 0x10aa16f323a1e890a5d0a3699bfebdc36e143c0d834cc521cb014ce909bcd36da53c3884fe2855c41270ee252dd5f559e88 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x2a0eea91cee6eb83f80e2cd2e35b8773e712d3d4a40373a70af17ea95715f0bff2652ce6a61ccc0b917ea982767e93b7b620005 := verifyPoint 394 0x212dbd7d8ca45f46c92b7b76c1884ccef250923c2cbf745fbda5c047897a8a4f78fae83b2d5c6d58ed89010ae1e1c66578916db 0x23847624add632c6091dc59c5b2cf157c2f1e8dadd9a9e71f12920dc188083f61d1393ddc741de1b47c7cc5779024ba081acca3 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x5d8cfd516e548f45927e63239d84fa913daf86bf956879c502d955d2dc52c44f7867b1c4fed19268957ac77ed991572134265bfdf937 := verifyPoint 410 0x5aadaca1b4cf2fd5ca660a2278879e70842b351af755e786dc1cf89c967e242a4352364ba4208bdde02fd783fb351b4a45cae7e2170e 0x170b1217fb083b10e75c26baef62ae01f029ee31a9abcdf334c63fd536043c0c539a01a277b8d8f9e039ccd059178525c72af02970c5 s15 (by decide +kernel)
  have s17 : Nat.Prime 0xa425f184f8250bb33721c90a26143cfebbe2b8cc4d10ce150102ce76ec4e37487efefb849b04b55fc4b97b701da5ac467333c92af9529770df3 := verifyPoint 431 0x89d7deeccc0469ef95ec0f52a95ed1b251458daf6bfe8c34ccb2603a57e3adb1eacd35bcb889f2292b3a1d40ac0c574a9d4b9b8908641cbf34f 0x49d7276bfbbd8e90b39ebf1aca196249a134e9031b1131368a76b908359f5f5847fc5be58ac9808036598f6d2d28d36c081182798450dbaa835 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x6485a428fd7af335c3b90f4163c4f4eb10d10ef9132a7e5bcb6e439225b3c8404e64f38770972e68629323dee19472bd7757ad26914dcfc11cb2cf06fb3d9eda98d27 := verifyPoint 460 0x60ca67dd1041ebd855803b7b8787265099f0579f66579bf15b6044d2f8c46927d40d99d25656b0492e4fca2fed4f30898e1915559ceebe92cf5f05d357f10a7273dae 0x506e3678bec468b1137f0389e76348a5bfcff86f48a4e9f2940a781c4417742a8a9fb81e228dd203ef7fd9c36812c825971f9bcc9d6cd607e80a28f092a559c55e6e0 s17 (by decide +kernel)
  have s19 : Nat.Prime 0xbbc9ae9f79247727d0de0f71427f391fbfdee42e2a9f72a4c0e541281e01be98add33b6c056b7e02aee868959159e6b6411319a31bee409906aa63fd026805f07eaaa16e51 := verifyPoint 531 0x9a8728b6d7b9b12133b4a2b03373558d55c9f71aa2524694350d2cb927a81e16f1d9cfcb62146b2aef20ac35bd208a9330887ab30d6fad00a225edb83309379dbe06e61aea 0x999f0408f3ea07b516f61b3314a07e632edce84dbb59cf427ad7a7c3795e75418db9a108370a460c87a7c7db1e1ec7f561a42d0a193b2daef300a7276059f9a5b4efbd74a1 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x495ac8364b523e8b8d96be083df9b25066f3112208a648c85b598d73abb8ae73a3e68316560d1a9f8ba6fe9cc4725bcb5d99ddc4f67047284920000000000000000000000371 := verifyPoint 552 0x1df408167df1a03886be689d25d9c72acf47b27e7c468013415c6f5ca036b2fb26ffea6803f01ff352299afff90fb0a867b721ab90f3703d681589b163b9364319bde4b0c023 0x14125b697365f7009421ee126bb7d7de55819ae5f77f3eca8b4b09a1c49ef6c79c8e10c61520680618531c1f127b3c99076055572d2e0e9067d16d8da95eb5bf13185be3d1b0 s19 (by decide +kernel)
  exact ⟨881, by decide, by decide, s20⟩

private theorem ml373 : Nat.Prime 0x175 := by norm_num

private theorem ml2897 : Nat.Prime 0xb51 := certify 3 (factor 1 ml181 (factor 4 ml2 noFactors)) (by decide +kernel)

private theorem ml1575487099 : Nat.Prime 0x5de8067b := certify 2 (factor 1 ml2897 (factor 1 ml373 (factor 6 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml6301948397 : Nat.Prime 0x177a019ed := certify 2 (factor 1 ml1575487099 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml10337 : Nat.Prime 0x2861 := certify 3 (factor 1 ml19 (factor 1 ml17 (factor 5 ml2 noFactors))) (by decide +kernel)

private theorem ml2046727 : Nat.Prime 0x1f3b07 := certify 3 (factor 1 ml10337 (factor 1 ml11 (factor 2 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml91988098289 : Nat.Prime 0x156aeafcf1 := certify 3 (factor 1 ml2046727 (factor 2 ml53 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml69564509826653039127961 : Nat.Prime 0xebb19819ec590dc6d99 := certify 7 (factor 1 ml91988098289 (factor 1 ml6301948397 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift106 : ∃ r : ℕ, 1 ≤ r ∧ r < (106+1)^2 ∧ (Nat.factorial 106 + r).Prime := by
  have s0 : Nat.Prime 0x5e223944fa219c77909cbfb799d8e5 := verifyPoint 76 0x0 0x50a45909045e5c9ff6bb46531a203e ml69564509826653039127961 (by decide +kernel)
  have s1 : Nat.Prime 0x58e8f78cdb6af79cb8183395496c4f6ec56ea9 := verifyPoint 119 0x0 0x33da142a3adf7c52ba4ca6709f2e1febeec404 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x11b55e96290fbd1351d6ac0fc66b914fa6548eefaa9 := verifyPoint 151 0x0 0x3850a9d655a65e46147717c3243cdb519c06d29d59 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xdacbe7a94d55751db427603bbb54da68b052dbbc47289 := verifyPoint 169 0x0 0x2bf345f938fc7c2bb7d0210c8e899ed14eb0fd854cd48 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x158d719d5affca3978ccc457a9cb79d40ffa8371003f29d344d := verifyPoint 180 0x0 0x5f1a6bfcdb0d2af9cdd9a421da27f9478278b470d93cb8fab1 s3 (by decide +kernel)
  have s5 : Nat.Prime 0xd4a0fdd79fcbfbd8b21c0e0f96ad20fea1430649e291c0f5f4e3efdd := verifyPoint 201 0xcd60d1baa4b46b8e28c6e21d648b71abaa98d5fb1b43a29a303f2450 0x16e099258c6877f89d805360a139a6a42a5dd0788cef27aa089d3897 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x3238f03c6669f55f00aa2fedb25577783931d0d29ca20f4ffb3f3a6ad87279b73a9 := verifyPoint 224 0x19a2abbd3d294e47879fd09c52c00bf7846381bc3979b5d4e43f830520bade21485 0x16873dc3970071d799f25041cf42f8263b0040cc0b06fce9224b680807e321c3ee7 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3565a4160a0fca27994cd5e8df65b2f7492ca91c58442c901da855fa53bec04e6fcb9d325 := verifyPoint 266 0x0 0x142452ceb067cef0857d158b2c524030a968ce212b94d618bca34b24aa6c26c198501ae7d s6 (by decide +kernel)
  have s8 : Nat.Prime 0x3e2af324df4ca05970a7606b20a866b7ce9ff8abfb4dfc1fe908adb844ed69f045e82977b67e739 := verifyPoint 290 0x1f6aae0501cb53ca50fa35867d7b1f9f6e1d6c1788997f84c5f659508d6b4020d111ebf4888d28 0x17390fe235394e40263342933a25212615a35ce1bf113ff874f82fc57b9aef2848ec1d7ef1ad8dd s7 (by decide +kernel)
  have s9 : Nat.Prime 0x5eb951195e7cb112473607593a72970270449ed592535e68edfca19c46965693f82dce1ebc18dcabaf := verifyPoint 314 0x0 0x4f729c269621c3cc6ce24472ec57129218b820fb6790cba8e9165e80a18b0992c036a504847b6dbe50 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x882a649477d33e8a465daa904404b9138162a452ffca2181fb72e570ff6f965005590aaf7c6e3570773 := verifyPoint 327 0x2ca674b431ccfa520b696556e20fff55e5f4253dbd4bb28a06f60acc894d3a702f77932646541e19cd2 0x9858e5fc59553b92447729bba865d1729ba9a8cec0c303c3eb31645e828a61ab3b2d748e1ac99d33fe s9 (by decide +kernel)
  have s11 : Nat.Prime 0x12d43a33ed125d54a7c9d4abbf8c6f6bbc2805bcd324e91cd50403b8dc2f2dcfce9ad98e31370361efcfc70603a29 := verifyPoint 332 0x0 0xf239e9f23adf590e73b09d6749bf4882790712a09e2ff7f8f3b5a09ffa61bd00dfdaf35bd527f6d9168d6adc39a4 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x52abcf8bfce4a1c7b0b229c215049935061fb9310f0e0f826b0a60699db9c4d096f3cef614416f266c2fc26b4a2d76d1 := verifyPoint 369 0x358fb75089a2fa0222df7b277caa3a30b4a773fbf27d27e42a50771da2cb25978db48d89926d5688d2660d6f002d5808 0x9062a206ab86681b4646b24db9399fd5ae36ae6904232e6da8303852eade7a0feb542600f73227d8cd0bd90d739f498 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1265c7b92c5fc0dc2b41942c1e7e983a9fb8271cd9b05a8d55b0db5b0ae443ebfd6ecfb78cdd7847510a34deee5551aaa554e191 := verifyPoint 383 0x10a671753c099c942191bd558bad02d569ff4f29c33d129a048c2ed46c34ca37d0b03e49ee4445b51a6f69801fc9c4bb2a6163bc 0xee8f43dfe709f4f3962ed8f5abeb76fa18764bfec64500027dd4dc466e4f908e09f0feb794fd946404570b31493bb57ea7cc800 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x27bddc6f00dad79b9970a9134ddf76d6a304cc7d523df39b4e1afdc0960158e5295c1c52ee3ef3111ddd3677f14128f50b68822c9b := verifyPoint 413 0x142524c6bcfea2295a8fa803b8b38a90784f374a457918d4d1736f3e13bf928bd1e1914753cff4285d5736d3b4342545b140c4ce4a 0x29ad7f70ff4a1d68b11b9eb4636091a4c4414ed859252e7cfa47d53e4ed767341d9f3aef79643665cd6eb330e99a01a97748e9413 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x1a6ebd6881a095910ba1e251eefbcf52b37aff08affe9952ec338961919eaf57d4912cd33e33da4dc503b5d4b324e330fa6b46fbcdc4434a7 := verifyPoint 422 0x10f588664158682f18659ad73118f6d0ca9715e01c7f6a237aace1e62b4c0a3b73cd9f4d597d773cf622f4aa6ee2e4bf31238e4643cdb780f 0x599c4b4d629dff067b13c35bbaac547ce145aceffdf97057b2b564403f09baaf3993c39ba5856682332bbeb6ab3b97fe456177a65680d9c5 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x861a8c9ad08782509c901283c70331da87eca71d474524489fb187a22dcb554222440c4d1b79b8837dcb29839ebeffefc68fc705c8f179c3b706f := verifyPoint 449 0x284e22cedf469dedd8c60a8e9a20eebcb0ced5b9b80f4ea20f39af140b4f6af6b707969b14929c36cd65b02de55a7a27ea1b8c1ceb6eebc4bfc7e 0x7b927fbe5bacd2c52d3b03a7526bda7f5741e1026f259809c60761984fbde5837208b460002608316d6ff640563adaff012cd52e80b7a1084e0d2 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x597696bfc981929a9c0f3f15dd6c23ee5184a3281e9ecb6e424bb40b7a635131b65b47bd9c481002cc5cae804d8942ba5b6d0d6badfe2daaaba08d2df0ad4ef := verifyPoint 468 0x23929ded3e018c3d5e84e9eb723e68450555ad5b5bdc4d3f0d93e9905f596023fe738e50a4dd9646e54c91a33ec365f110fc832dfc02967b5727e543b7dd1bf 0x1c54a305bfb1c8d348484b216892f75e54a62ed1b84e39e9c6c736258529a8eff1fb9a1b91d944abd9c6280b5b935677b80fd78414255c5232b5bb25be30423 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x57fff6288665c404b4a1bf3db1dcef17db8f47bce69e927a649617098a52d14dc3add8011cfbd8134a502146d7fe5a983c91619d978ffe415332ec140af007d6ad := verifyPoint 507 0x1ce7ee7ed2b656bbd3a867dd931095c397c28b4137fba3c3cbffa65a2a5476b0d2c8673ab9e2bb13cff90bfb212c604b9d86a08c23478bf29530258d03ab5f3969 0x2accb8a717e6c07c5a3c0ca0464a640f6fe79c05a1bbe9e2087e6b01d14c554d1cb600af0b11ce2c44f138bf903170fc3395c43b04df11186cbb5bb180a91337cb s17 (by decide +kernel)
  have s19 : Nat.Prime 0x1451d0423dc16c7af5b3bc7d038dcc668380bc47a8013d8748addf7be726b1b95eca371f6a33e8ffcd1dcb9d74fc76142b037137a497b281c850f95921a122f71c691b0ed := verifyPoint 519 0x118f4c5bd95e45a7f9a7b0f0f1eb4163d37990689d12426c2fea8892edf5f0fd16bdb56c6ba2ec8a1a187db2dd923c71ad25817ff6dc82d11001277a745ec2db43f0cc5dc 0x7e921c96fe75f5e2e73b3612afbee2f0fac42bbf2c9c38c8c8263a873a6f37d526159a57696015dfe4dc72b7255792e712e632936c32c9efc81262e2b9583554fe17b4c9 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x1e5f96e67b300de5c8a06aaf69a963d54aa0a5181794da22f5d31491e51a783be1dd72473fa16d060fd3256ce9575a0234c1b5d38e0a7d76ae47400000000000000000000000e5 := verifyPoint 545 0x10c5191fa689bf6ee36640830d846e5115b79945f2801e5ef7a1c088e3189f0236022ab0cf6199f5b83307e1e24ff90b113c7a20505928a2ec044bc7c49b6383d389b3de44750b 0x2509924b1b91c5d0bd047e46219adf4e9dfa2a3b474cbdeab4856d8aa00ff89cce775e8fa340b0bcaa9c6d5a825ef7a60fb9a1a6eed2ee7b810747fec325e63f00ae4304fb973 s19 (by decide +kernel)
  exact ⟨229, by decide, by decide, s20⟩

private theorem ml1061 : Nat.Prime 0x425 := certify 2 (factor 1 ml53 (factor 1 ml5 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml641 : Nat.Prime 0x281 := by norm_num

private theorem ml1283 : Nat.Prime 0x503 := certify 2 (factor 1 ml641 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml7699 : Nat.Prime 0x1e13 := certify 3 (factor 1 ml1283 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml11533103 : Nat.Prime 0xaffb2f := certify 5 (factor 1 ml7699 (factor 1 ml107 (factor 1 ml7 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml661 : Nat.Prime 0x295 := by norm_num

private theorem ml7933 : Nat.Prime 0x1efd := certify 2 (factor 1 ml661 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml45553999087 : Nat.Prime 0xa9b3adcef := certify 7 (factor 1 ml7933 (factor 1 ml1213 (factor 1 ml263 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml113481856122971823577 : Nat.Prime 0x626e08ae425b91dd9 := certify 5 (factor 1 ml45553999087 (factor 1 ml11533103 (factor 3 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml722425496078838628891183 : Nat.Prime 0x98fac3bdd56211543a2f := certify 3 (factor 1 ml113481856122971823577 (factor 1 ml1061 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift107 : ∃ r : ℕ, 1 ≤ r ∧ r < (107+1)^2 ∧ (Nat.factorial 107 + r).Prime := by
  have s0 : Nat.Prime 0x7c2580594defe311bc4f0b3 := verifyPoint 80 0x0 0x6be90cfa75e665158ffbcfc ml722425496078838628891183 (by decide +kernel)
  have s1 : Nat.Prime 0x207dd0975f65d2cb53eb559a5 := verifyPoint 91 0x0 0xbc1850c3d288b83d6aba4653 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x67cf2f0a795f7d8484b1cc34f272bc5 := verifyPoint 98 0x0 0x2b3fdd2ed4f8a2bc875d5e4b7d65e18 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x171a8dee2ba5a9e46d043bed2d3d019d48ec5d2c2d55 := verifyPoint 123 0x0 0x76a16b3abf43bcbe91c8eae0910c829447260c299cd s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2e5b982823b8288e0a79d098061c466c39dcd2ec1d512f319 := verifyPoint 173 0x0 0x21e1605b0c8fb404fe5df4830c76c5f2460a934e6b04cbbab s3 (by decide +kernel)
  have s5 : Nat.Prime 0xaa04d0ce840f04fbff2586358283439be56be87615bac9d29444ab1 := verifyPoint 194 0x3fe495b133e651921390f316ed7987cd1479df6356a25df482fca3a 0x412a944f283936d7034ed5f96d2641579a49101eae6a367822c6c9c s4 (by decide +kernel)
  have s6 : Nat.Prime 0x1e3ace08b1572f6a4c5df6cd01d2d12202091bb2f35dd965576ca11dbc3d2b5b3 := verifyPoint 220 0x657757542df58ac438d7ef92d5c87ba82ffc6b274d7e41f8b64ad132d2ebf3d8 0x1ac8f3744929498fbc1acf6fb7ee9675d78d8d8f3320cfe845f29855311539f2b s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1aec5f7fbdf1a63aac03afce959fc24248a8ae11fa27fd1ed58fe0e4b7f605f9319 := verifyPoint 257 0x8479f6eaa4ab47c217b82fd3f0f919224edd7934a1b3f1c5b32b0c1525005176b1 0x127400e6a02ff959827d276a0b9ec1055291d5d28af8e4b1df025c6b642d7781ab s6 (by decide +kernel)
  have s8 : Nat.Prime 0x445c2a7a58479010f8c15c6287e7a33c4c3e2c3679f43b1b5fa60379d0de6fec0e6d1 := verifyPoint 265 0x2cb98c7fc8f46ad0f63496b71d642bd7e4a88966ef0759b6f6d1121897281be2f1cd 0x1a537a88ac9a212fbe7825f7bd3cf39d758f6bef80c30f129e7eb925943d49b3739e3 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1213eb8fb8a674be2cf88a616276a6afeb1d862fd7077debe1a9b5fbee4ef116c627ba185 := verifyPoint 275 0x4a3b1ebd348f7c8593a34e6158ef3cc980e5bf87d159671d3fa87fbd8c92a2a51887e0a6 0xfe1ba9ed8cc53690f39b2c287dfa05f81bda9c56114b542c926f1698e6f682657855a998 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x4993d5472557964eea54ba20dbdce539197f8353094870628d89d9dc81ad6e2e157d313d6fe62ac9 := verifyPoint 289 0x2952053d9a27fde06aa4e9e11378f1da191b7b96fac51df4fa97d882f56c482bb0fdb8b30bce3508 0x45d45f886d268c10c20124c98efe53324a3a1b9d109d2a449416f343d4c0f4ddca348e9fa5277ec2 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x653c7764ca37cd7c9e80d67bb98669ad85938e7678432984700136053cc35d623606ff54be181c95233e165c61 := verifyPoint 319 0x4d6a88b8c3b1e2fb3b55653679783730412308246c6d79146cb3b8ccadc776f2e6486345b6ddc20cb797fffec6 0x5004c1da5fa43f93ffddb486ac1989fce12a85dc2ced09fde08d093e3714494ecfe2e8bc443886790d5db4ddaa s10 (by decide +kernel)
  have s12 : Nat.Prime 0x2f367b6b0a0a172c061df648d4fdde9dbee072da7810dce26b1a74565d805c7af6f7a0868fd4a63e6836e3667f61e2b5d60ead := verifyPoint 359 0x18efe24342566869b2ca11d74cb227429740a555c194a02625abc59bb68101da5f0ea821d2b2fd90b6b0f8435bc201b812ffa8 0x15d7b5e4ec6212cffbbfc7d1f6d6d0c889969dfcdc693c036712f8b35530dc526006970f5268eeb51955b160dfa10aa0dd0f27 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x340dd192c3d1a00c49be88c9ccd4e6b16bb2f6a15ee09788a295e6758d1b42b3977cb81aa97e7b89cb7782316f738c9a621768ef9 := verifyPoint 406 0x947ef4f3ad4d76ccbdb872512f0f5b6650f378062cfff4c4babff943c96f4009dc5f793003b64fb1a4f44313ee05601a27fbc419 0x31ddf68fca4653e6c19406b2bdeed58743301487e9bcabac5327df215aea05a18f2c38472743c2b411f166a65841c3647f6b18390 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x1691fddea2e7e46553f99d4f7fd05006edb298eff82361b43e7f00d5d178940e67d532f68fea8f5d7e88411577712e74bae40d0066f := verifyPoint 418 0x0 0x10ff5b4026289ec72fe3b2f9cd4d158cf7360c4f163b6c725399c6ce2c70367be5aaf3308679a77b87b500fb2be9d61ee85b39bf11d s13 (by decide +kernel)
  have s15 : Nat.Prime 0x15cf2837c72d1d4387f7a59bb659908e6f576aba0b199b54f6c708d31d3d1f488354aab81d479a6f4439b2be304f7a08c3635b53a876266abb := verifyPoint 425 0xd3d9eb0c975b694b9b283bdb0f7547c25d1cee0a3163d88e44478bd74cd216cae10777aa82650bc64419d9f81ab776dace8853f937f3b0293 0xa25a09270e100087682d911ba828e2690742a6d61066493433b040823fb22075c9d8de38db2fe0b33f6a275e22d504cac8c7bea5de41c2fa4 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x1700695590e0c695bfcc19b1896a36e7daf19123ba52381d345b9360811fef0f801901d65c45897f1f65dce719c5dc90025ee5899e0dbf15329c487 := verifyPoint 453 0x151dfb9cf2f09925e5331b12fbeddbd4c8d98f988b428d2a73372d82eaab3fae476faf9e87f3d969228992cefafb010ee887123d0b2ce56ce66f638 0x828e7fd16fe187d3c9d88f7fefe25ce29ec73e1c4329194e0383d5d8414680f86a4e1149872c15ab2e6d04008c24133e958690f157febee6bc15dd s15 (by decide +kernel)
  have s17 : Nat.Prime 0xa102e156f6256e183e94b3dac1e78056fc9af7fa183f88cc6e8107a387de89d49b92ecf4df36f48269406fc10f6f54bd95da148d107fdde93419843 := verifyPoint 473 0x316074ad33be6cc11eedbe438b44ba6de6ed84d4b282d3b9a73fe08b18d26f927d63929457317487dc19a8310cd6a543ce0c66839fdbe35f887eed 0x98195b3f1a902982eb8563272570bcf59e04afe4991c1b2a9281c228f67f76b73eb6c14d402f07a93a01f238d4dbc96b9f9f8f1dee0746b98d726c7 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x134a66270d0575e5cafaed4097fa643903fb91d0dc60d82bf4a708de1a5cb403629a340629426a95b837400d0e2aeb7887c637f3f321624a94222f0d2d91 := verifyPoint 476 0x10b1ad69568e3ab707aad4eae96846f58d08d7f26e851d8b979badde34183a32e93764a9050dde826f311e3aeff911433107a13d075722360a0bde513b68 0x8d103058c90768f429e741381135425635eac13b81018965850a32c3d8a864606f43c8ddf64785ee8535e4980434e8bad3e7b3440ad5cfb64b5327f1e8 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x15b3b2ebeea624a2845a4ae8aaf9b0c0247b040af7ecf331733be9f9dda84a815e59f3e660d5f01a5d84bb32bb84a7c3b514cd00852c1ee9db3554ca5ec6c1 := verifyPoint 493 0xafa14cac223697a8ec266a92980b1c1b3c7ce0c3ae6ad708b0fd3491bad1a203530870aa336bd289ed3d1eff206e6c3211675e8ad03f0aa6365369ea9626f 0x1307600170064a78ef64346c7a04ba216953494c1fcd24036d49cefb94e23d028977e40aad09b016cbb3485e305869289b750a03a570a37c31ddc79d887ab8 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x196da04772df61e3c8ba107c6ad8c2968330b684fc208a939f21815cff1132eb85bcb570a57c6f4322527d250595b0e03d2183226ee00b02306df26c71e52fc9eec45a29 := verifyPoint 501 0x232e90b09dc0d95550bb8679ed8e4e37c368d238c7ca8d79d2ba593c352de88d4b41dcff765ff504774406bce609c5d655860ac77fd62027e684987526f2039a611413f 0xa747f65945e2222392b133a6cdbdc7ceac8fee0d453a9de26e510b656538f840b390b7ff0d3ddc135d022fa947ee8ecf4241032331b73493d88fc60c54e895e0c10211d s19 (by decide +kernel)
  have s21 : Nat.Prime 0xcb1f412557d15cf0adb0c975129ccba2631250111db372c9cbf3998fac2104107678ec3c7987891889d40a48587829eec0cf6ff6c5e62709ad7c7c000000000000000000000042d := verifyPoint 541 0x91908f381b5379cbd9830c8b3d5092fc7f8305a6561776c8037005d8ba41956a1bed9145108793064fdba3084231e099aa2f7dcece6b8a72d54c9b25e8df3402cc7b0051da83c5d 0x21ecf8884bb23bd9624d61cac18b564c31478eedc6d753cc6f3e5a9e36c42fe94f4cec05e7a032fe1c4131d024aaa40934a4655580bec0cd75ea0f5f8c91028660da66afed0e529 s20 (by decide +kernel)
  exact ⟨1069, by decide, by decide, s21⟩

private theorem ml1583 : Nat.Prime 0x62f := certify 5 (factor 1 ml113 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml3167 : Nat.Prime 0xc5f := certify 5 (factor 1 ml1583 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml6701 : Nat.Prime 0x1a2d := certify 2 (factor 1 ml67 (factor 2 ml5 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml1206181 : Nat.Prime 0x1267a5 := certify 6 (factor 1 ml6701 (factor 1 ml5 (factor 2 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml340143043 : Nat.Prime 0x14462bc3 := certify 2 (factor 1 ml1206181 (factor 1 ml47 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml349269106694561269 : Nat.Prime 0x4d8da66eb8c1df5 := certify 6 (factor 1 ml340143043 (factor 1 ml3167 (factor 1 ml659 (factor 1 ml41 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift108 : ∃ r : ℕ, 1 ≤ r ∧ r < (108+1)^2 ∧ (Nat.factorial 108 + r).Prime := by
  have s0 : Nat.Prime 0x77fc1ffa1a606ca1128e13 := verifyPoint 59 0x0 0x14d0155a84766e41075878 ml349269106694561269 (by decide +kernel)
  have s1 : Nat.Prime 0x6b53cf00b82161a6d4d4229f689b := verifyPoint 87 0x0 0x69296dc0253002b472ff28eaa1e9 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x17e5a91728ff6ec7eaef7595b7c4bb := verifyPoint 111 0x0 0x150e229e79cd69f8eb6463047dd763 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x11ce5fbe01cc53cb61dbb481b2ac2867b := verifyPoint 117 0x0 0x69311df44c8b3fdcf8828cc3c4e3bcf2 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x310440f458b285fbfc490ea7ce760b7c0e905be0c543 := verifyPoint 129 0x0 0x26cda7834e51491f2f9ee4e817ce11e7ddfb64fda381 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x74c8d53cdae2693ae7eb54ffeb0f273ec43b474166e9cb9e3 := verifyPoint 174 0x0 0x27ef76d486435ff35facb2119b843a01dce3f3940f1e74bc9 s4 (by decide +kernel)
  have s6 : Nat.Prime 0xf321d1636c46f8d541fb56daad36e7fd0e6a228304b36e85d9f66164ddd := verifyPoint 195 0x0 0xe2f2de4ff3b3b5fc7fc205a4f702aaa64ffd1458faa7b76d0fc81d29d95 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x115fd776a8452def5c5a7bfaac9e6c064874ece37e5d9b8fe0f4fc5201ca546d4d := verifyPoint 236 0x0 0x33d5a732d9a565fb97fd8407593dfd571d8932bc489ca6bad52883bfb7c91b380 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x1b9a7b42fd44b881ce89893e74867a092c7ec8c1ed603a24427564ac9686da9c8636853571 := verifyPoint 261 0x3caf5c2a95008eef2210166bbd85da2a88e790ceca8cbf4cb3fb973f7d6e7f9e32eb4a724 0x1485c60c41f1a489f8c6bb3e73d11aada75acae1d551287d966c90b155427261cabd65a1b3 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x4e7cb80af1f3ae3fd72bc164bd837e6ea5ac5f165ffbe5026f5b6ead648cc32d90e9602044dc05 := verifyPoint 293 0x304f92bb0d747b87439d1d097371977f974459cec4ea24d2c1ed4a4264be74ad549f3dfa0bad45 0x119bf18e78fcc72a748339b4d9babf2df8b01e6733a4796d16fa7da5b649865aa676c75b52c0fb s8 (by decide +kernel)
  have s10 : Nat.Prime 0x6185e44cf588494336d1924db154d0254fb69b01e3368a0d83ed43226c1d250e574057bc9d8860202037bb493cb1 := verifyPoint 311 0x4cb968ab522347d5fd143a0929f6a5ccc5b124f27ba8b339ed38b6786570b1b86f3c4e4a14cbbf82bae833b1a048 0x3a8f2331657c4e6c84a759634256af07663fb512cf80ec1f5adf7b6751735aa8519ec8929db18f93a8b041a219c0 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x5f94c0c42938a585bf2f1ffae347d6cc41834125b697490805647e008c22accb488bea532fe91351b029434f03c0d7b61 := verifyPoint 367 0x35a3b9a2839235b9e48cc555e42c952202ba33183932bc0e00b4f8132100b2c0fcbef28dac7925b20931500e51098a639 0x26e2ad50be68fdf89bb8bfcb138f08eb97cc0da3a10202bbec5496ae7cdf5156f01c5da55f8788284faa0253d20d0a3d7 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xbc76a164255a27fcfd9907bceaff45404d5299b611dff12a81411aae1a3c47773a452acdf4a7adb868c9d0cedcdfba67625c051f0ad := verifyPoint 387 0xb4b2007256b3da502fea1a294b68e0e4ec47048fbe3e1087495714eca4f485af0f2d46fbe549d02f2bde1ceedfc40c54b7ab79abfe9 0x9a38feda77df7e4df9cd2519a629762fcf6b6f81f91e471e2755dd337817c077014cb05d4f2c8774d0a9cbbeebdc92a0991d546fb19 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x5e3b50b212ad13fe7ecc83de757fa2a026a94cdb08eff89540a08e42936c0a757cdf577651ca16523c7c21ab1df90ea79c63768ca2ed := verifyPoint 428 0x33e19ea01ef100e0ee308ecb04f84ded2e637787bf200cf37c52061fa34b84ae44cdafadc840f3172bf5cdad05c72f7c6cb247ab58cf 0x81235cc933dbc3c6ab25e66c141e60dfba489190abb38177b045cbe6b7cb4962865784a55cb4f6f0eb9fb821fe39cd0980f2fff9a9e s12 (by decide +kernel)
  have s14 : Nat.Prime 0x2ccc8ba1af835cfc569ec94d789ce263caaf4ef1f6124b5e4f63f0900afdb377e0b3dfdd742a3be7850296fbf4d41966fcd98fd87e6ca24bb := verifyPoint 431 0x13c6c5102297a09c2eab9b239c2bacf17303f50db9f998336ba5544f614fc3653be48dcde9be53c49cafd8bb5dd7b3f08ba289fea5f80edc1 0x726be1f96774f1632480189f34c9e5637a9075d6066682bc0612ad6b9f56c9b737b54f2f76f0b7daa7d785f53883ef3d8c6361c8d3643ed1 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x89326b9f29824cc4c946487d416075519cb8e1c5019806d0d32210b90a90f43ed69b32b82939f5c9027d3c92d1b726b66d3d88d6fe713b50f1 := verifyPoint 450 0x4df039ffdeffc1ba094a1acad20d623419c96a7e4a3d7792110db37ce8db1e2850e08898310dae058e8e2a9ed1f9263fcd448c0ace40673077 0x5eb368e86cea7779833f54837d3767bf50af58a66d36ad70ad4aab7d51212f7eb5ce45b3d4d3f246cc9d7eb6139b2ad963c9e3d1cecb21a043 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x1c677047f397f9e4bdab8d01ee88f849e57246bdc95479693bb60d764f0dafdba01b494a9da2b1d173afe015a28d6f2b6b777d5c2b02c0404edc1 := verifyPoint 456 0xd08ebd305630e892d29a0007b3685a435c7e17388dfa36708a6a76d82ce79a6cd77d3affc3f6a65a89b577061a46d01e683240c6bbaf2ac15939 0xa45a53b6a8f0d6e6ba7a4179afd126ff816956037ff196cd00fa8a5097922fc7e7b2a24ae45bdc159ff9db305ab7abfbc96ea17be470c6fc2737 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x1e21bfb912c7689686786c0d3281e909e48a5007086b3dedeb3d752269422e207a8b3f9a30c47dfc3a985bb81ec1a0d33f4558564b27dc1f024456d859c9 := verifyPoint 465 0xb3c1339ee5a3a64d1f5203f3ac649ace69426dcb130c2a9919f35671e340a640515019e54754abf759cb82a6a42e7ef7d3927a429ad2d4653b743f099e 0x16ef4ea608a5a9d89b8a8e3a36a149a0642ee6b9679293b717784428e0780fa762a9d61f6b6d7136269f585833d447b652f328ca0512e0132c35e396f879 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x479027578c9998657f5e009f57f489777ec87e10b3feb3150eb1f631b9fd2db72a7b71fe64cda869fe8c0ceeaf7d7edda103d64a9293ec7f6e533befb41b3 := verifyPoint 493 0x36c1539895ac85e6d4119fd15151b19dba39e797aa9495265ebb123fbb75856cf39d2e774d86caf4ea39e05512248e0f118bf9704b84e59ced92562957532 0x214a0171f23ead0c3e72bd997e81cbe39528496c95b88276f5070e8cd23f58ae140d00a8d6cd1dc468e91eceb158eb27d92d2745facf3402a0ca6703d524b s17 (by decide +kernel)
  have s19 : Nat.Prime 0x50822c427e2ccb722f49c0b342f31aa66ea18dd2ca7e8977b08834f7f13cd3753852bdd0f04fc98cf87c9bec042dbb5e1f209f80b0c9ff8bd39c34b983f235 := verifyPoint 499 0x1d04ba50334960973d4cf44ed58f41967ec4e68775bd745ac390e0711cdd090735db7d731bc1944fede70efd0c9f32969e70611b399f371952ea93f763896 0x843ff7889f5bb6890ad09b69bbb2a30d3647332db0b4136f88b6a4d9bc5868a00f961cd10ff7111011d689adc0be2d188448444362c6a00a93db2295766b1 s18 (by decide +kernel)
  have s20 : Nat.Prime 0xaa1e1d738383af1efb3dcc153d0f62b1f70c85069136475e9c4b1de041c14a05a08b012bd08d2504218e4a3fa5ee79a8c85cfb381158c7365ab58b5d0b3c977aeebb20d139 := verifyPoint 503 0x7800714ee77efb1d6911fe942559a4e53ebf53128c55c4674bb0be3adfdbd833b73284538af16c7b626cec7e598906af9c18fa7660a52014f34a499a89a3359cdd64d28bda 0x8f880d7a2a417cb993bd6c517536314eb7678728915353bad3e0f5ba40eef500c6367260ae7ac72f7c96df77955549446866cd1477bd3121ab39e51d1b5eecfc6d65af46c3 s19 (by decide +kernel)
  have s21 : Nat.Prime 0x55b12f7bc10c5335894694fd63da25e881cbb9c73887b46d220ac4c89c9dedb6f1fb03a983452dd65a2574568552b1b0b957833c1b7d1878153084500000000000000000000000239 := verifyPoint 552 0xc8428361154332115b2cf3cbc5157a7be8483bccd2e1f97e24097d2db6a79cd23ad7c4bd73482ee53bc31df27bae383e49726cf93d2bfdd2a179473cf70a1ceefe70ba5c5f025a5a 0x208bdcea62f2c44c125e71fc472f782f2c814740e50ad7239c263c2f9a12d5dc3badf7d83b859be63dc3b237d9ca70b93dd594a61d5f5922dc7020962c5a66d78bbade780d3069b0b s20 (by decide +kernel)
  exact ⟨569, by decide, by decide, s21⟩

private theorem ml16001 : Nat.Prime 0x3e81 := certify 3 (factor 3 ml5 (factor 7 ml2 noFactors)) (by decide +kernel)

private theorem ml1013823361 : Nat.Prime 0x3c6db781 := certify 13 (factor 1 ml16001 (factor 1 ml11 (factor 1 ml5 (factor 2 ml3 (factor 7 ml2 noFactors))))) (by decide +kernel)

private theorem ml2909 : Nat.Prime 0xb5d := certify 2 (factor 1 ml727 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml9463 : Nat.Prime 0x24f7 := certify 3 (factor 1 ml83 (factor 1 ml19 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml56702297 : Nat.Prime 0x3613559 := certify 3 (factor 1 ml9463 (factor 1 ml107 (factor 1 ml7 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml21443107656491 : Nat.Prime 0x13809cd0932b := certify 2 (factor 1 ml56702297 (factor 1 ml2909 (factor 1 ml13 (factor 1 ml5 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml6130545619833968022322783 : Nat.Prime 0x512318b421839ead4fe5f := certify 5 (factor 1 ml21443107656491 (factor 1 ml1013823361 (factor 1 ml47 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift109 : ∃ r : ℕ, 1 ≤ r ∧ r < (109+1)^2 ∧ (Nat.factorial 109 + r).Prime := by
  have s0 : Nat.Prime 0x4426dff5e6f7a5a87e29eaa9dee1 := verifyPoint 83 0x0 0x1ffcf6ca065171ee256ed442f94e ml6130545619833968022322783 (by decide +kernel)
  have s1 : Nat.Prime 0x142fd4d7adcf99538692aaebb18c4c3f93d89 := verifyPoint 111 0x0 0xaf5c0601103222ff2778f1732a2ed753e329 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xe7de9a624121fd70b17732b1badd2b0488c16e536817 := verifyPoint 145 0x0 0xca89b55bac2ccdd9345bae7632334a54ea67b7122d46 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x4c150aa83d5f2728fa3b1cab7d7b1eee28b5d552aaacbd := verifyPoint 176 0x0 0x406c646d2370c2e9f4ddee09f6cd9dd9cec2d297c3e4ea s2 (by decide +kernel)
  have s4 : Nat.Prime 0x33b23b74bc82e1a08207492a60e22e1a4d8f08ffc8dd815bdd0d264d := verifyPoint 183 0x1b140cd16f1d3e4baa3a6a41acc4b361df30c063ca69717641c55864 0x170890b18aea9346126a02a9f5f46879279af37b9d5bb690849681db s3 (by decide +kernel)
  have s5 : Nat.Prime 0x60cc1a4c4eab982008d16c3bf911c3411de53ceccf64b695ee22cf55d2222a33ccd5261 := verifyPoint 222 0x0 0x1a29ac61d43ce3f46d91233adbca690d392e9ce756578528c9a9aa3e6030496d116d91d s4 (by decide +kernel)
  have s6 : Nat.Prime 0x440f827da750a6f68633401a2b207d49c904eec6521770f3924522a0d9f4be57303d1714d := verifyPoint 283 0x3c80870138fba9371814804a67dbefe0f6b79dd00dff44fbdd5770e34bed263002e77dd8d 0x13dfb9d10f326beca1ea52aae0e7c63ca7af6a3fb5f5441896e58186a7cb8ece0c532f002 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3a8d118a3540650eb80f0c28ac1d2ceae2348e291d591972ed32a170d598026c921221d53d7888f := verifyPoint 291 0x0 0x6e0cb831ee5158117ffa2f56760c2b7e1f54dfe165f475996c015605bb0f0693617882df19ec7f s6 (by decide +kernel)
  have s8 : Nat.Prime 0x9f06f497de29a5cd3c92ba991debf4b2cb85fb2657d104588e9b7d0eef04513391f6e8ae3a52278ea2afb := verifyPoint 314 0x5b5bdf67e6f7f6c066e78a6524539d5284a95f213a5aefe0cb715be96fdfa172ed955f3ccd84526c74151 0x189fa0dc822e6d0d38d6fee572bd0c498f8371161b18f9538b9de21540d0401111151d93f2b28246edcb6 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x137389cad35c7817aa78b272da78ec5e1e84d348209d3cd1df23864acfdf0269cc6633464916b135bebc178d := verifyPoint 340 0x525e5af9b8e50e51c18c4aa8dde2c4756b37f3e0ac7f0d33e4184f8508e2f2328249ea51c3f13f5b40de749 0x44de09a5d41047d4d27fd9c1a2bc6a69336dd6fd0adb171ad3f247d672d09fa7fd578f128d939ba44991b8e s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1804f4fad39877f5fccc3b53de53095c739ac3822705cedf561ab340c072ca9c0c0dfc877199e75f3dbfdd11c98481045 := verifyPoint 349 0x2a6aa88789e5bb876868027d6ea4c874c214294690ec211dcdd1f48138c66863c2ef44f9ce2e21c99ab99d26472e45b3 0x3e87bb0fbaf3373398b3a11bcdc76e4457fa04f4efc1780b9a0cc16a8785a298960922a11336b5327c1011efa6ffed7e s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1804f4fad39877f5fccc3b53de53095c739ac3822705cedf5f30b46264ac5dd29338bd8bcdaad4f0cd8d0d6285082d8bbb := verifyPoint 385 0x61d977c081ad88c3cc5544e70cf5f57e11ec67b42b1502353e7a00d6a76130d7052e1db3795a3590204072bc8eb2fec15 0x148f37de57f4585535bf65ff95b7f6e9ddf10b3f0df8fe1a6e1f2a3184e331da105e6a27a6d92eb87cd81eca3eb9288dec s10 (by decide +kernel)
  have s12 : Nat.Prime 0x64e2d1f6853e25dbf20cd030038e4511908fc9ac6a672527b4e12f6aaa96863b7f111025957d5e2c1d8765a8244ffa08b02ab := verifyPoint 389 0x12e45ee0037104691734f46349730852c6a4b729b338d9f36b567d97c4bb96e4f4f551c5cdb2ab65e0ef920ea342af4e11e79 0x5023024ee4a217aafb43f9fbbbd3702c49f13093c80916756690c83a9bd582920fae15eaef1ef75ceed715a00f7feaceba6c8 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1acc3fc57b64820e6c4b674cc0f1ca58aa663191cc4365de8c0ccce0e616d542b6ab6329a8a110e0f78aa48a94eec8d7dd21d47 := verifyPoint 403 0x7b21866776dd222c8f1094a915793b2cd073a84fd67e36d22dadfe6c58ebc32372f9a839b30faa28d260edcc39ca5216470da6 0x15918e5496875d590dc1025f73db6a70eff88ce29909db302b63d0dced75e740ad9ad63167daba6490308f1c798750c74cae403 s12 (by decide +kernel)
  have s14 : Nat.Prime 0xf437612ab582f53d70eb2c667a5b810a08e551bdb282375d22506ba101ab1ec96c1f37f840111b4bcba0ba118f7868bb293090537 := verifyPoint 409 0x5e026823565c170a238c55f84cca7165c2418e116fb5ba928fbe329dac95900939174466b10829d26a9f45bdff3a41c13a75fa356 0x2837ef1266f11cf17cac279955a076bc6cf4443904a298141ef1363897ca7784d44047efa9777bccb2dc58d68ca2cd4f3a53adcbe s13 (by decide +kernel)
  have s15 : Nat.Prime 0x57c3e6eb593b1022149483f4d3f8e25f9b3269602c26cbe57854e7c985f2c4c7fe0c3d0d4cfa4b531cfc736e1e546fa15ce12bcf7a87 := verifyPoint 420 0x21cdaddf0e14fed6e7cf9d2c50d1eee0c44742b5a6123c2353d1a5c4e3fc5ffd60be54a7e69fdba4c9c2d18c569f40ee724f6a06a437 0x366730ab456d595e8ce13b6c018d8d65ad42cd79267a955de7ab53c27129ad70c72848ffa7bedfcbef6f5659b59b98b84cc0489c2094 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x26ae7d96fa216bd79b8b1e410a2b4b15c08d1edb30cee1d44a6cfe1826d6585799f7c913e7885660174f450a611edd1f2adc7cc207d4f9759335 := verifyPoint 431 0xed86aad044ba5f1c3334f029f364758e59333d495a4233ab0caa9cf529b25fd4cc0fc821b59578c5c0d4729f2ad77fd77bd1b5df1d375d929b0 0x48d0e6d3fd7208025c629bbf834d02f330dce23c5e9b607621ac726b2b7a8b2761c5e85b08cc4391af486f0a62488580d51ab43fc8da513caf8 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x233fb0f75c45655db54cccbdf5f910a7f3501cf4a8fd2af382851a1ec6693e5003559d1ff35e5322000c36aad753797c9a162cc249383c8700dd2e421b9 := verifyPoint 462 0xa6ae084b65ce3197704da0af47bd2b835519215daed458a7068a94afefb9e975e7321edf5b1b0108f3f476a221a71982c57888f162ec628a7ee87a1871 0xc8ab0b0d64a573adc09bedb97e5dbbb20d55e410aae09626184d93d57b2ee7c3bfbe8a987d2598e0c9d8c28dfb67a196e9ab808684de49b35d30713ee2 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x26ade1c64f063e4d25f3b822eaab3fe0eba406e610775e639956e23b89247857bacbc68a2b651ca0a36931522407cda1cd97b68bf3683584f7570eb355d7819 := verifyPoint 490 0xfbdf18c3825dea976ba71d36bf77518d861878d2f61f7ec4303ac0d28ebf78a0f3d378cc1fcc86635306c544942fad361680057f967aeaf94a4b2d4e3b35ab 0xb549044c57ced0ccf8f1e6154a1b06c5faf2495e31a51f2612e543d3897cd0cd3772fd3e17dfd29da50c7b13c6dbbab5d5d98ec38cdf05e1ef5f9879a4bbda s17 (by decide +kernel)
  have s19 : Nat.Prime 0x7018b36ab5d67ac72c20fd6d8d7f3b13981b5ddb600ddd03149619cbc0e5dcd7b40c8e3a5244d573c6adf16d22e6fec1b3d73caa5ea4be23c8f09bb7ee9097126e130d9b := verifyPoint 506 0x5a893bcecfadf0040a4807f6d3bd2d1af1b65ee385f72e2360de37a6647ae4e0c67f8c76fc588ce4b7e2394d5d1f5a6cebe6ae5abf8bc39c183dd72e9ff1c6ed986398a1 0xd50c7bd0fccdda95b20e6e705492eb75d756888e27c7b5e29cfc4eb0b430e5daaccf4b40dccb259c59b454889d6426e2f9864430f0b5b94d2cd1b1fca29a84e7c5b825b s18 (by decide +kernel)
  have s20 : Nat.Prime 0x66e11778055b54463816d5fef1aeff24cb674bcb747fb13111fe8334412d264742894eae54266e3d1b2071ffbab42a7a0a2e828939c4d6edbf627db0b518454c022dfd45fdb91 := verifyPoint 543 0x3f6e8afcba681054fd01df2bd47d256250883526779a98f17403f1b5775d8edc756729d2e328fae3a3d474fbeeadf5309bf150115da20dffe57ecd894feca4b73016d4b33c969 0x37e2dd1f91823866fc2d74038258f8570814675c3e628fc09d90840fc2c01fae2bffae6cbf72338397a66334f81a3ead25fbcc13e403bbf150be9e314b887c22c4a0471d7453b s19 (by decide +kernel)
  have s21 : Nat.Prime 0x5396e311845a34790d928ddf245e2f4de543ed954ea7bff7de9eca9a74f4af19e60f8fe2da4839848de24657e28894716a6c31dbc0591bcf32da18836afa2340a0a4c711e1d3cb := verifyPoint 563 0x2f34cd162c5084726abf35b32286950dcfea0d9b2b3d72fa512cad00a13f3079e008f8c2e6a7833cee99694d56f81de5d4341a1e6aff0474f62c6d5d34be5606f422e46622c9d0 0x2c7b0c314dc17c62dd217e9b1b46979c1323b9895c64e7fcb109dae6cdaf3b6f30a695578082484afc70f237ddde548844a98cc7ada0cf5ec378388341a1ee69e420a05c13dc5a s20 (by decide +kernel)
  have s22 : Nat.Prime 0x247c7137b1323f6dcb730d6fe383e223ff43be19d311c7d2777e95c96aaf3e36e507e08f2ce474844461f288d6c435a83eea42e097b4436b2105a85610000000000000000000000016f := verifyPoint 567 0x1e0db6d3c70e20efffd271eb2ade02363565faa42362ccb8ef2d8b24618f6f7082b08251002c9b3c787c73853fb13bfd04e46ec92082c5d9e6ad75c76c16638366ff50532523df87d93 0x1a9404c6a68658c149ce160ecf579270ee3d093299536528dd9ce226ad956fdd67b0d52c82e242d8c2e54a4596002cd7efb8030bdb2257d538dcc330c066c28d5ec9d05143070f2186d s21 (by decide +kernel)
  exact ⟨367, by decide, by decide, s22⟩

private theorem ml7333 : Nat.Prime 0x1ca5 := certify 6 (factor 1 ml47 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml1489 : Nat.Prime 0x5d1 := certify 14 (factor 1 ml31 (factor 1 ml3 (factor 4 ml2 noFactors))) (by decide +kernel)

private theorem ml59561 : Nat.Prime 0xe8a9 := certify 3 (factor 1 ml1489 (factor 1 ml5 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml1129439 : Nat.Prime 0x113bdf := certify 11 (factor 1 ml571 (factor 1 ml43 (factor 1 ml23 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml9035513 : Nat.Prime 0x89def9 := certify 3 (factor 1 ml1129439 (factor 3 ml2 noFactors)) (by decide +kernel)

private theorem ml792540987283 : Nat.Prime 0xb8871fbf93 := certify 2 (factor 1 ml9035513 (factor 1 ml443 (factor 1 ml11 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml153690975598046309039077 : Nat.Prime 0x208b9abf50bc4af8bbe5 := certify 2 (factor 1 ml792540987283 (factor 1 ml59561 (factor 1 ml7333 (factor 1 ml37 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift110 : ∃ r : ℕ, 1 ≤ r ∧ r < (110+1)^2 ∧ (Nat.factorial 110 + r).Prime := by
  have s0 : Nat.Prime 0xf88917f9ca5d8d5ff561dd3a3b71 := verifyPoint 78 0x0 0x60e03a40bc27b3b7d0d6e9ca758b ml153690975598046309039077 (by decide +kernel)
  have s1 : Nat.Prime 0xfea8d55b805492f4a33002cb23ccb816622545b := verifyPoint 112 0x0 0x10977da586841d5bd082de7e040affa1c00662e s0 (by decide +kernel)
  have s2 : Nat.Prime 0xd09bdb599c9694e2e67530e553df916042a1bcf212caa3 := verifyPoint 156 0x0 0x35be9e60b79ca082d66ed13e103e1764691c1c417de3a7 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x3f06d9a1b0c827bb02f18c0bb103ba36f8080fd734cd8919fee1e1f := verifyPoint 184 0x1273f9e7ceaff205def72c739096f55a282faf69b2d600087929ae5 0x1ce13e23a8ee33060bfd59c89af1a9f99a6ae7b97bcf9a327780774 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x4a1b0de31cdb56b6e27601a9bf2164eed2d083b23f9c9a31fa8aae47d := verifyPoint 218 0x0 0x42f56b7a5151fcd2cefee2cfd377ad658cfd9caf0f76715da2be34ce5 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x17287456f9048b1926c4e0850bba709fd64f9b892b0bbf74a10cd413099 := verifyPoint 227 0x9c118b659da61c1fdc50ed2fca81949d79f214b69119e70468debb90f8 0x115242a4baea2d999cb6ddeeea3be9a8e4aa15af9f46c6a702f937680a8 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x18388fadf6f2807b8e4c69d327043f4d68f436df2defc44dd5fc29fb1aa32f := verifyPoint 233 0x658b9ed5f55684fdb8f9f8c7fec6fdc30449196390d35a59b9b7524ad4a 0x74e29b71d281c9ee09403f32887be16e18d194cf80f17ee4e869b81d64d45 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x1e8fc49f6d3e703d0ffa39e86d8470816649c8f86f68bf002bd86953294bffcb720fd46838b01c8227 := verifyPoint 245 0x684003569d401ad95dc616616b970c20986d658cbd47839e5340e9b2d14292a0229a351db4699eb01 0x1a8ed5b5eb6e04d26f00411302a5bd3bb9901d64e114db375604579d5c0689410cc3bde2527313f741 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x24d3ecce5c3da4000f71c38a1a83d46bbccd655a588ab53e677f041a995574074b85c3f87af243339d5addf9aa53f567 := verifyPoint 325 0x14603bc1408a6a84a425cf45aeaa1e887b61dc9c9eee1fa561f4ee7df956da103becaa77bfdde49dc777071c9ed99d14 0xe4421f7b60bbb1d5fc7397c06ebeb3a144f300a81ea9e7d1f76d8b05d8f31ac92a9a14cb673e6466161dfba14fe0730 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x117ce222bdad05304755756a4437398e68d74870b6ab5db0727641cf2286681358f7ec75577c8648953377a6388b712763f := verifyPoint 382 0x10d1e1714f1bb5cb5bef0650da5fac7a436680cb0ccf088e417214f499e8fba126967c605c532398b48ef1ed6e1e8efd5e7 0xe0afe83ee3a08f969d11421810a21ceb1b1b2174b0197c0dcd001168d39a67c9f3fa2a3192f698cc2849c855f1597948b2 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x9d63f338ab152eb2820120bc65f10601af918bf66c064b340262f4cddba333f0a33b1fe2158fe30f1b63ab60bd8b8195479 := verifyPoint 393 0x7b9c4e181d54d23082e2d9d7e8efea42f9c9ec8b3ea882c442c88e77ab87e95046b9affcded67872176ccbecc7ae5ea38a3 0x7743b8194dfb17f3972080c3eefe9b2c44872d5de687e491ae2a1160512e5c50a0c645c9e1e0ba5afba10da765f52a422dd s9 (by decide +kernel)
  have s11 : Nat.Prime 0xffb057bdaab80bd1088af5637c6c7f8a91f272bbe9b2d5a2784d57f34caa3a0aff25d1f9224f243eaa151a94faa629654eacb362bd := verifyPoint 396 0x840a18fedbeaa39d079b4cb96855c49b3c3b1ab3e1dc6c3d2baa18cd995ef5d217d5a90e935b3fd0b9d552f7851dbf1f01fad7ebb1 0xfa6c894bdeb86cdcb47b60264c998816a93ea94e5735ffedab68ca6483d571bc76ac4e4a7e700099e9b1427a196924cf1f013db04c s10 (by decide +kernel)
  have s12 : Nat.Prime 0x15c4e7d15eb9de480c94e23147ccf60a1889e301140f2d00ae9370420d4746fbb3b9637f79feb67919659dd4f92ada8c83c3c1db326786f := verifyPoint 424 0x0 0x3e3c3c38c24c32d614f0f0a17ae4a4c28d1f44dd45b1b82740b6086f6194154a8f1a246155988e4313ea5a5d9041317a7719ee182a102 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x1ba002ace01518c5ae90e421574595e7cbb8c2ece042a32c504861c50eb1914ab14a3afc5185aa5163650422917fda5df2da6ccfd9b306799a5c5 := verifyPoint 441 0x18b9398c7b65f0338d1ca5f501c7ce1ec49211cb22b26911ae31cf169d49e257ef2a43911623c4aa2496ff401b8463cf8a928f124c9e510d64e2e 0x6eb9ebbe2d9bb8af084e3fc122fc0430491fb28daf0f8a1192ba9f1e55f1b0f77351521cb0ccb40964da4597bae5042f9ef465e2f9e3b27f3e8e s12 (by decide +kernel)
  have s14 : Nat.Prime 0x52e00806a03f4a510bb2ac6405d0c1b7632a48c6a0c7e984f0d9254f2c5a925ab0d4de055e631d4bfc27442eafbe4f9c3c231e9272e77f9178ca5 := verifyPoint 465 0x1d0052c266d124b4ee9ca523f453dbdd6ee0dee9d09b51a3877330ea36362f52538c5451396a93f96720e7d4366fb746fd8e659e7523c915d790e 0x41057d15f1c850b91a70a493f55fbc50cb0d32d9419cbc50ac49a5236ba68fcd0d183fed290daabe4fe61d517bd60beef94f1f9b4c6b64a61a0a3 s13 (by decide +kernel)
  have s15 : Nat.Prime 0xa7c5162d8a76c5a1b49c3b9259bcb42cfeacf1ed58ea885d743d894944d05880bb31bac0bffa974730d6b76d9066df1718e0184a05b2114d9bfa7c09ed25 := verifyPoint 467 0x42f2da267c09581edb1c5d283916f8de73817f5a71d147e06038275da4f7276b07ac2a6f04f4bcae0a488555dc3faf488d5a6d27c78c2c689f6fbad79f7e 0x2b4951b8df9d0c844f7bb0a4fd03f408d2ae622570f7e831c7cf441bd2e92985cd0b5cf35bda93b407f293d6d7a5efbc271ba2b9f1d680133b4b32b40481 s14 (by decide +kernel)
  have s16 : Nat.Prime 0xc16e5359f1ac804c3864410ef446791c008115ce4e8c27c8ff8d12d0e1bed68be76d22026dc82980d022c53c19ae48d0ab93ad7cabd3cf29ecbd07c38961b62d := verifyPoint 496 0x7a525969420748132ac9e7c1c222a6cd2887f14eb0d2312a30f8d5379c50a3fedbfd47594a6f5de9c3a67a2619882d05fed016b3e58b4218a315fe9e564e91d7 0x27ab335cbefaca9286947c82a727ad24d8f5cf2cf003dbdb50d47929a027dfd947c4777be61f96393b708587ca319546947a16d382fe9a414d06e6721e42b4c1 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x31ce582862081b50e44838c3537055b83e3c6e6f6c4b8c7235fcb418b7da8821239888acb5468404ec147463b763667bbcdc6b64f445ccbd515c2696bd88110444d948886e4e0c903 := verifyPoint 512 0x2c37bae58430c4b56424ef570128116c01835948a2a83a4aece656c43f3c5314afbaf554a4670666d6582aee8c3ad284c9757d1230c16442bd2a2fff6338226f327c082617b64ce11 0x1747374a9180ad358ee9dd4ca52d0b5484267161956916418271f22114bdc51206c1984ea62fd854530f13baad539ff1fc8437f174cfcb8f6dce027feedda0619ddb31374e10c52cc s16 (by decide +kernel)
  have s18 : Nat.Prime 0xfad78a5ee2397412d6b6fc613c2ab2b77af1baf18b1a3dc6f58645c8bd74cbb9669627d854a2a10d5621636cc484f0e4b08a8bc812f74f808306e54fae000000000000000000000000b3 := verifyPoint 578 0x2cfbf87af13088da4e5e62220cc55c90e8b7287fb1a208e392744a799f9a084f710e2a128f8dee5e9181366b0edd8e1b89a175c4b7bb18ed0d35a15c4a90230a8446e7b468b04ad4095c 0x4ea7848e498fe7d1cca895014174dd15b2d0c96a87b8ea71ff5392f90baad4772861b3773e65edf4233ab79f6ba44191f4b8140e257929cf1fb6f6987e9fdd891998679cfd709f60a81a s17 (by decide +kernel)
  exact ⟨179, by decide, by decide, s18⟩

private theorem ml32077 : Nat.Prime 0x7d4d := certify 2 (factor 1 ml11 (factor 6 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml81869 : Nat.Prime 0x13fcd := certify 2 (factor 1 ml211 (factor 1 ml97 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml8831 : Nat.Prime 0x227f := certify 7 (factor 1 ml883 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml2677 : Nat.Prime 0xa75 := certify 2 (factor 1 ml223 (factor 1 ml3 (factor 2 ml2 noFactors))) (by decide +kernel)

private theorem ml10709 : Nat.Prime 0x29d5 := certify 2 (factor 1 ml2677 (factor 2 ml2 noFactors)) (by decide +kernel)

private theorem ml102515158037 : Nat.Prime 0x17de612c15 := certify 2 (factor 1 ml10709 (factor 1 ml8831 (factor 1 ml271 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml4845893000112781106059 : Nat.Prime 0x106b24658f60a479b8b := certify 2 (factor 1 ml102515158037 (factor 1 ml81869 (factor 1 ml32077 (factor 2 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift111 : ∃ r : ℕ, 1 ≤ r ∧ r < (111+1)^2 ∧ (Nat.factorial 111 + r).Prime := by
  have s0 : Nat.Prime 0xafc9a3a3673da96da55f0d5192d := verifyPoint 73 0x0 0x3ed678d3a105978fb4f1e897485 ml4845893000112781106059 (by decide +kernel)
  have s1 : Nat.Prime 0x1699f8bd34b88072c9d6007d15f541c9 := verifyPoint 108 0x168088407ef8fdf49044c2df52fd5e01 0x13f6a89cdf8c48d44e61431bd6fcd8b3 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xa7f904e0ebdd5fcd616d9f6529d197cf07f57055 := verifyPoint 125 0x33b5f74f8ad59aa9bf26f5d9adc92e83a95b8c6a 0x2715fcdc883e01b9dcf43204c64e21fd08d1b5ff s1 (by decide +kernel)
  have s3 : Nat.Prime 0x20852601cbaa0bdc332cc9c7fecaee7cfc41941f2049 := verifyPoint 160 0x0 0x1ffccbd51ef1ca85812361006b1bc1848f2f303250b3 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x12589d8d0b519268ddaec8652e8f6975a15b2622af76d8ed := verifyPoint 174 0x0 0x47b39258c44efd3f21995f172a482bda9ee2cc3c5a9fc8f s3 (by decide +kernel)
  have s5 : Nat.Prime 0x7a1568705bb701c4ebd76ebcd1b34b029021c03dd7df7f1b35db9 := verifyPoint 189 0x5947ffd43862ba64fa98c2d36480e0827a8ff6dd77385c816e73c 0x3fc886c14e2b5089ebf46279c9e3ed11b0eed91691379e4c1aa1d s4 (by decide +kernel)
  have s6 : Nat.Prime 0x16ad7ae54b2b3042ae23b6bd6c64407bdadef766bfdc045962491bebf0c6fcc5f := verifyPoint 211 0x401b21e9a0c2b7551c045d6bbe8d9fa84ef440e530577d2562d17df9320221ac 0xe225249f2339f928f0393d3f2097c56d546be5d82a7c01f996608bb59b6d4a85 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xe62ef2a5517d6a2eac7605c378b6dadbfb808fd7f271f98c9ad172ab2e0c320fdc3e2b23 := verifyPoint 257 0xcbc6d994f182e89f427c5ad634200494a335d8d2a2f283020e3721740be80bb0ccd648fa 0x608e9d5176f262fd3241d039c3b349dd706be10caf6e09ab0ed7f2a46784f54f821bf1fa s6 (by decide +kernel)
  have s8 : Nat.Prime 0x301acfb58c87b5b0c10aaa3459ba36bcf90f5d933577123d9455527e6d649661e3f5eb55b31d := verifyPoint 288 0x14da3d928de58be230735798726c9380cbf91a4c9b8984d14828dea31000a4d5355df1cc06c4 0xce78431c75bc746e62d94406850b8e05b520167afcd6c7e3033efeb1bc0ede2730873b609ce s7 (by decide +kernel)
  have s9 : Nat.Prime 0x2244594db726fbf0f4c2f4d6629aa1d604fa6e0c8a3b0f5752ba3b3d11eb3bed18738161f57418f7 := verifyPoint 302 0x11707e3440fdd85883ddfbda06dca01da2be89c8b612303d52eb9a5c3d004010763b44accf3b90aa 0x92d5a6c22fa2a4d1217b41c7ea40ea75c8ede9c17b083bdf06ef686385a33876ff62dfc1372b89c s8 (by decide +kernel)
  have s10 : Nat.Prime 0xc2b9e67a6088c82f82e2dcd144d43726f0ca18ddc968dfd7458a54f7bcf5320511b1b7fde2423dc37df := verifyPoint 318 0x67ea570ff8c293dedd45798e1d7c94eb5a08081a27e6ed3b2ab6f4396e0279ddcbf916e1c799cf859b8 0x11e16a1cc1e894c0d465b733d7e21152296243c8c7d42ee5fc9ed80fa625baedb839f461d38ad7b06fa s9 (by decide +kernel)
  have s11 : Nat.Prime 0x4da951d6c871aaaa85d246ae0d1bd98ae171d1c7ea6d28cea7e0204b66bda1fb95dbba87682e72d18f1ce2c027 := verifyPoint 332 0x0 0xb8a0cc5d1a266b766980491953e4eef03dc30063b05720c1b080cd190f404184d18e55806e282424143b558b3 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xa65f369e4bafe14906669402657d256d112ec114722891661b42fada52ee4de872d6b7bbda63ebf7af08771703b1c8bd := verifyPoint 359 0xa3fca97826304295b4a0e1770a93b12bcc2e3ad644f5241bd79652ab2edc801636d678a243da91fb2ca51589f6de1deb 0x85ae2921a0690e406c37d070fc4a26a15aca6b939b3c81f28895634c26c2eef01bd09c3fb14a639b767bd6bbb652c5e2 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x3e63b47b5c61f47b62667780e60eee08e6718867aacf36862e999a33e537704947c4298cbfa52fdef72dc50095bba56e7 := verifyPoint 384 0x17392f9ea04be2145faeeeafbc947890fd3185aaf374f03fe185412b491f56a042091629ab8457ff9d82894a1f619fa9f 0xca14f1bf3b520621a891533263d60e09ebe5e858d35f29d0a6e9b727c3c2e2c1dc3a5da9cb66a17de902e624012c1b4a s12 (by decide +kernel)
  have s14 : Nat.Prime 0x4d282d945c669b09f3d7c0f3ae6340340d3f3165567f1d09cee2fa764c5de19abfc0619d4796964300c1f5597a1169a65a844f := verifyPoint 386 0x457fd3b92d5639c21fcfd86b7d1867f02fb2b60af28829b05aaad4b8073d106889ec972953242496ab994ba0b473c63a88ee7 0x14609bdb641e1d12172e25a4c42c810e437ee653af6e67afd8024b7b9d90766f3bea0d9803fc88320230607016bec76109caf4 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x2dbc9104b1c5d267264b24a0729f554edada3587d205d97690631a9d4427e5d41263a3d6e80a037334c09f509486aa1a132ecac0b := verifyPoint 407 0x0 0x153d2e3ed4e69da635760f62a8c83cb24d77dc5c8a07199477c6374af0bf4de4e809c67a1cf9da0e31393daff9d4309904775b1c2 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x8340fefe4ea23c60ff9ea98c6f8e6e46fe7d1a95c940c37cbbdfd48b4d67408e5c00b40c1b2170b0a3981887744bdae73e937fb626c3290aa1b := verifyPoint 418 0x5720a60292828802d7e2cea288286010f6d1abeb835248274f0f7b6e7ee39ae252bd65baa1e3bd63b2920ce3a9d92887a99f1e77e8a5dae860a 0x62d2706136c8d27d2ebaa6c24f33f1277e2d52ed8f4ff96622c360450797126f20c0b6035e0d71680b1d3d3b79e3198bd9732cab9c62cfce85f s15 (by decide +kernel)
  have s17 : Nat.Prime 0x183ad65500d17a028c5efe221d5624dae39a78674c7da561ba4503bb900b914849c023d362361a8cc74d6710929340180f6b8a66536b366cc70854723037b33107 := verifyPoint 460 0x7cbdc2e9e5995c38e38d19b24c039c1deb70f1b1c3a603c1fbd0ca427be450bdb2675f1852e5796c68a6f67ad66ceda7a5f9a8444417a468e9dc7ba0aded3b445 0x1243f720fe8c437cf889f76252a5aad54a9e022ef720c0e21fcfbf085936587a033be4b2aeecbe66abd3ecf3fb407f260c167b6adeb95524516820a2ed5c337546 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x3340d09ed4d34071ff3c2287db321c28c143afceea3f17d1a0f6d7638526e286736dbb91bc0c63711c30149e38e4f5fcef02afe0b03944da5354fac9c66f9bd615452bfdf := verifyPoint 517 0x157391fa2d6760cfa0bd2ac674eed089a075ad33fbe99f7a68ac34d1fe18153febe42b5107d50d43f3088a8ffa0bad7c7f4f718456509e890f37bc5a12d95904c3365aff8 0x9bbf2c0807b2e45111f091d92360a1180799faff23401d3428d628429a144fb559cd367ba696627f7709f27e0476814694245ba0aa6073b2d526b4b01807d956d2755a s17 (by decide +kernel)
  have s19 : Nat.Prime 0xe9d7b7d4ab03d6081c825d8bd814a079f1c4d2200cbfdcac6e6636b60f8169856ea4c5ff0e6b908e4f4c806a259e8097a1bd32046e8f5f601f6b642ff0db53c4a8a205ade9 := verifyPoint 546 0x61acc3431fac2cdea8a381208b7a59c7586805f3548356dd886ac2636a5d1b9e184808b7199bdf66375d8c608631a214fe4e5910efcf4bcda302646bc2496746fc7ebdd62a 0xc7ee6f0ab087713581914f089235f26e179231801d507a1d2becd1a8d7eb56f0bdfad1346d432c39af3ba12f9eb36ee01f5c8c0b8cc76437b8683dfd0b41eb3c8fe1508064 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x180d8d4ba2fb2c02e396b4c94360d725ab0b43b105efb81dc877097ea8064aaf968a78d0796aec3ba9f1859ec63b5c7861c3779a1585a31cdf5140ec6fcb341b7764b237a2a8b9 := verifyPoint 552 0x2e470505ff8972e5fd923fb264457b43eec4251f3b78457a44f478f71dfefdf8e2a8ece4abc2ca8ccab4e7b5857003f96226f88beba2c75b5e0f70ed8c6727aed04016c3a4fc2 0x241ffbc04d92ed51fddf3cd2573316371aeb46317e5baf7a5070ead0d69136a468e9ebb00b485ad7da2bcb1ba65fed77724e7a675f09c0488a6d00a84730762a390c1dad36d1f s19 (by decide +kernel)
  have s21 : Nat.Prime 0x6cc374ff2416e9542b19576e2916837d8e4ed00ebb5060c9447538420a25a455637b1b46ccb283d4c8587a1c2935a473288c129bc0393b78b8cffd6d8c720000000000000000000000007f := verifyPoint 565 0x0 0x672dd062d6362668d5cd2221a4300237c19e72d69b8a3958dc5ce0a326f6baa474438fa9c5ea1cd210c8ba105cebaa957e02e3a42576934419d10601d7ffa752f52bc754f409b51478eabd s20 (by decide +kernel)
  exact ⟨127, by decide, by decide, s21⟩

private theorem ml11777 : Nat.Prime 0x2e01 := certify 3 (factor 1 ml23 (factor 9 ml2 noFactors)) (by decide +kernel)

private theorem ml863 : Nat.Prime 0x35f := by norm_num

private theorem ml3127513 : Nat.Prime 0x2fb8d9 := certify 5 (factor 1 ml863 (factor 1 ml151 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml294661764809 : Nat.Prime 0x449b35b6c9 := certify 3 (factor 1 ml3127513 (factor 1 ml11777 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml4125264707327 : Nat.Prime 0x3c07ceffeff := certify 5 (factor 1 ml294661764809 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1595338868676326749 : Nat.Prime 0x1623c83fa3d3755d := certify 10 (factor 1 ml4125264707327 (factor 1 ml67 (factor 1 ml37 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift112 : ∃ r : ℕ, 1 ≤ r ∧ r < (112+1)^2 ∧ (Nat.factorial 112 + r).Prime := by
  have s0 : Nat.Prime 0xecaf9318c5ea62e15d382b := verifyPoint 61 0x0 0x905e1fcadc2eea4a388920 ml1595338868676326749 (by decide +kernel)
  have s1 : Nat.Prime 0x9a1009a8299f7c426a20a11d7bd3f := verifyPoint 88 0x0 0x5f1ee43ce22f9bc4d2964f14d7fc4 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x68daf8b18f19a53c3bfab52a4681aa7dbf := verifyPoint 116 0xd399a507867bbadaec5a28dd29582abe1 0x4f46aafb9cb9286bf625a0a33a28a6dd75 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1a36be2c63c6694f0d714189d89c9b0cf55 := verifyPoint 135 0x112d1b96b200764b1c4afdc3fdc03c2e395 0x50779337354c462049699cd0bda0e8554b s2 (by decide +kernel)
  have s4 : Nat.Prime 0x30e13300dc59a0c22687979fc125112795d0ed8753d := verifyPoint 137 0x0 0x2bdc2e739980aa9140cbeb3e6d15f74297ea2ab569e s3 (by decide +kernel)
  have s5 : Nat.Prime 0x48d20f7b424b229834d967cc8dd623b9ad398653abbe9414269 := verifyPoint 170 0x1e38fe1b51d107fac2fa11a70738b0e8fd41ca23639239384ec 0x26c2dda0b5489721d83e4e41ecb1c06cc0f329be01dabd572cf s4 (by decide +kernel)
  have s6 : Nat.Prime 0x3067b50352c25373307fbc24af0fdff6e00f4cc4c94f22fe167f72e3 := verifyPoint 203 0x2e3897c8947113c8191eef79f102d8be6dac06cb8d0c8ca4983700eb 0xd93ce52b01c275eb62538e78187d5f8123f8f878265b7616aa6940a s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3d62952dcd102e9972ed1379fba2c87476094ad86bf330ff302d8a2d5984f550f1 := verifyPoint 222 0x0 0x19f314b54c929eb78d1b85721606962e7a7ffe82e55a448a49a34bd9f4fb230a51 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xa48c7d87bb9a075d28004df5fe374eb038bbfcce5915c5de75354d21b3a13c25039fb7f792db := verifyPoint 262 0x8730cea75a72f896beec1afd6eecb5094cf245d3e9b2f6324814af73139bb88676304d1912b6 0x5c76f957b0dcee61a1ac036a3c8402ae6d41a941593281d7f878eff4ba6abd2e4a5a4f2b9991 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1a91b6ab357498d63334f22b8e79051cd1351ae7fbc46013ec2aab4d2dfdea2fe16476a457dbf06d19b := verifyPoint 304 0xe7f8e0551afb3b72545e72ab6ca38f97dcd595707e385501d241edccc254782b1e92f6a2ed1736a0a4 0x1058d355795b9247edbbd3db1f11674da2f6e57d7d31b9aeb3b1517dcdfb5d08160bffd536fd5fd58e5 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x133c116b9ee3fe1d9c5237239a615472e5993371e69757f942a72dc7782bcf5790af0b398ae65a65564d8913b19017fc3d := verifyPoint 329 0x0 0x5562c68d37a415c09c0969550491f419a9437f627d2b488773cce1773884a0bae259f1032166d06d90dc432d06d78e1dc s9 (by decide +kernel)
  have s11 : Nat.Prime 0x5808fcfb41ca202026678abdc3a558339f399fa56014cf75a70ec122be501729cf190aceaf0a266b9c5fc932aa7a3370d9ce9 := verifyPoint 389 0x34077c6d3fbc7dd20733e2059d5366e1b82b7167a5747666bd1ccc2ab5e7dfc32e5af9b0f01fe1ccf67654992e1a1b253f34 0x111b99088e7ccb31e350567b7c548ff6f8b6c89313dfff31753b4533e3fe1fd4dec3866bf7611563b84f219749984c4dd2fa5 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xcfc036006ea11d0fdea11849115290c4d21fdbde235d1c1384daf24f1f89f4abd51b4f14c1e8572f3a0da6bece7a9832c9df1d1b := verifyPoint 403 0x2399b9db5a1ebbcd13dac71a11fee4caf7c3fc0c3e5192a7d29b3dfe71872ddb9bd21d47e4a82016f632de3f7e007acca5f769bb 0x56ebb80ed580ab25dbaaa8193cd1469763610ec1e3134070e028bf05383a367626e8ae5b07bafb62550dffb7d94900723a53df9b s11 (by decide +kernel)
  have s13 : Nat.Prime 0x2dfb65a3cbfc625fef712d514a18c3814416e3a8b4593f7314f77a9c7be5e62f7c676d6fd83d1889f99a93743c5796d644b0615e93e0f := verifyPoint 416 0x1f8c3d6c2699b48f8e8dc0279438c393ed816d1b8a69387ee5ac1bb796366de2bfa6421bed95a7efdf1654f5a5ca8442c6d19c659e2fb 0x16fb3abb7ab1ad3567ec345e66cf1d8676872890890b5372390cec4a27bf3686d52d39f63e0e34d7dd46a69604b7c134b380b5b2bc3d0 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x227c8c3ad8fd49c7f394e1fcf79292a0f3112abe8742ef964fb99bfe99ff69c40c53ef1ddfbe15ee9c7ebda83fe7ce7d3ceade06a70de1 := verifyPoint 434 0x147ee34ff9e3bf000ba8dfcec2dc133db9cf9b235715201d359206a04fa1780a6a11a3458d799676341625c166fb5f399854067da25295 0x562d65d66873e70f50d6be8422bea1f90734b59572d1940b87c6cd21c6248b90a1ed71fdf72cd06407e17fa55030ce026ac29b5d40777 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x505ef00bed90cceba8b993923663c315d0d4a9389b96fb57883e56aadf39fc164fa4c2f10c910a906ed1bee92c4ec18a8d41979478d9970db8565 := verifyPoint 438 0x7df7e7e4734ec99b8b3d86bbef048dc8e226b1cb84cabbd58cc8b84ad18533b0f1d0e97524aac561ac62b30a198c0a1a4af9ec660ad6ab173184 0xb2d7d5cdcd70a7883c4db99bf12ede0d606a395330afa0433af4beca4afd9997ec55c95db9db0c15110eaf11c429713accbab0b9b86d1db04b97 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x1f6515c4a8cc900c0de87da51d3ef8348593121a1cc6fa2e313859dabf303ffb265620e1fa2ef402822e29d94b30213bf8b10e221506ef24e1eb961 := verifyPoint 467 0x1950153676094a0168ec279dc8b49ff2281412378fb7572eacb577d7d1eb4b69e96587d90715a0926893957b629951732b3eabffc6fe429b91039bf 0x192b4786ff03017040035509b0132d84125644b4c3f2d89753e65f1db9429ab7f12f11295c2de5952a1f5cf429ec46ff336b9baf7a96b68e68e86df s15 (by decide +kernel)
  have s17 : Nat.Prime 0x191047bcdafc7f2a28e34363b244e932f175fbb5c4d54c7ce74e93b7ac32afb462d5ecb57cb90c85a24e54c83514f35db1ba57e73e135108c51563cd0eb8949d := verifyPoint 473 0x160417aa374ea7fd6c68d0c7aa34873fa47b035ca21f4b8a781ae41c16621a84a8d00b046c43f6ffd72e6439ff9aee1bb08dba40545a6e497bad517a5aa82670 0xf30cbe7f0f56f432d12efc786d14531231c56357580a3a9542dd5978257773b6807a4cb9ae037cb33e8d21c59e701b1470739bf921f71a710bee7cd90243818 s16 (by decide +kernel)
  have s18 : Nat.Prime 0xf8d4122dd9904684a994db1b7995c331d8e532b4e96f47795c5e7363d876256c102468be1269d62053d97dd15c9584fd53273e5e58f167cb7bb510b48a2bcc19a6c2d32bd := verifyPoint 509 0x9422165373b045b0d20a003408b1df90bcdfee78f1d388361901fe7de24e91012565a77a5de069126dc5ad7d145dd25427904d428989922063a1c58d5d208b889793b380e 0xa45fdcc5242e8c4a9b4f91148119b79baee4622a5c75e44305cdd81cbca6409daf3a0b5883728bbd17fb689097b09997feb0d1c35734e98d9cf3ee5cd0f1f2c97907476a0 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x91e2e9938ad9bfddbc1bdbfa777ec5d4dd89e78cdc96bc128ff18a4f61ebf98c97d4a55a5dadda643205e49ff4741439f0f1dfbf1e50a68d50e26644104725da29f9d4981b771cf7cdbab := verifyPoint 548 0x5c44906ad1befca6e9c46fa6185b2a94d64c8d0772ffcb61868a67a63e4a5aa1b3664f04a7409e976cbb164739a7b8d42498f51501e13ab4fd2b18365c1d059dc8eac431b9270b83a79dc 0xe45c3283d752600e70715972ac6a55d2bbdbc2aefce4f3a680a633f3752721dffc141641336abb50139a37913176c58da80ef383f4a986cd069eaf67a710c897be0771602abd7be7571f s18 (by decide +kernel)
  have s20 : Nat.Prime 0x2f95832f9fca0614d2db164031f9d986ee427b0671f32a580df3489ce47077e55b85dbeef98e19ad17a6b56c520777f261bd482424190a04d0dafedfed71e0000000000000000000000003ad := verifyPoint 596 0x7d2c6eab0551c965161464df1275babfd289629e939fdb7404fcb1d0f9b31b3aa32241970cbc31063b7886f752c6706aba0d2d264fb0f89bdef5b90e33dfc331b018a52df6adbdf0f8224ed 0x2c8a16ea60e82b9613ae9ffc3053a0a601b634f8f1cf04d1f0c72e424c8d5a71cb9785ab8aac8c97af37e15717436474d47785dc9f18403a12bcfde7c8e3912170fb6925738d4a71bca49764 s19 (by decide +kernel)
  exact ⟨941, by decide, by decide, s20⟩

private theorem ml179 : Nat.Prime 0xb3 := by norm_num

private theorem ml3929797 : Nat.Prime 0x3bf6c5 := certify 2 (factor 1 ml311 (factor 1 ml13 (factor 5 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml4071269693 : Nat.Prime 0xf2aaa53d := certify 2 (factor 1 ml3929797 (factor 1 ml37 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml3403581463349 : Nat.Prime 0x31875439b35 := certify 2 (factor 1 ml4071269693 (factor 1 ml19 (factor 1 ml11 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml3426630517018799429 : Nat.Prime 0x2f8dd64cd76b2d45 := certify 2 (factor 1 ml3403581463349 (factor 1 ml1019 (factor 1 ml19 (factor 1 ml13 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml5067637018358068437949243 : Nat.Prime 0x4311d273a5105d0b59b3b := certify 2 (factor 1 ml3426630517018799429 (factor 1 ml179 (factor 1 ml17 (factor 5 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift113 : ∃ r : ℕ, 1 ≤ r ∧ r < (113+1)^2 ∧ (Nat.factorial 113 + r).Prime := by
  have s0 : Nat.Prime 0x2aa3948b05301cfdecb726ec9 := verifyPoint 83 0x0 0x1a6a393d424074b4429682768 ml5067637018358068437949243 (by decide +kernel)
  have s1 : Nat.Prime 0x28b5b698643836570a93050eb41e99f7b1bc5 := verifyPoint 98 0x0 0x1f0831e3204e471e6950cc1ecb4363fb621bc s0 (by decide +kernel)
  have s2 : Nat.Prime 0x534738f6dd83bda92e72a4c54eb3d47043e7e403 := verifyPoint 146 0x0 0x3fb395b82ab1edd1bb0ddf9fc3bcb49af481a419 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x98dcf3e7e38b19dad36a202d45665f4976d3d34bc667 := verifyPoint 159 0x69fd307d85f3b40780700391bdae8e82ab454a0910b4 0x65d2651cf87373188599e734d084ef3cc4d41ae04426 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x35ca33f1fa90201b3e40938dd8e92f288c0f2cb13ca0bf4f72b1 := verifyPoint 176 0x1306bb9a5c225e51f4f92f20a6f823ba8618d6c6bd63d8cbf2a1 0x5a4b8bcbb05cf3c5ee8565fa0d2f46ebc3668657c23567012d9 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x3c1cab70c372a2691896c168ced861f6521a9708fe430a5de019a19bb1 := verifyPoint 206 0x1e4e71f1d1caf030f971149ed7515ba152fb88eb1d723f42f1cf54f909 0x2ae6c23161c72b95e6726d9db319263b787ad1238bdbdfec2ebd3b32a1 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x2d519d4003596c713b89a7d003f1210402829bd5f1da52a9b5d9a6fb243d := verifyPoint 230 0x0 0xa32d08793d6b1e2b0c2091917de6e9747eeda8aabbdbeba71cd0873b843 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xa64c094bbf2d4f391e5d3fee301dbdbcc81f128fa9bf0ad01f7d76b0acdcd9e307 := verifyPoint 238 0x8b55dd5f8b92156d55e4eda4965f401c1546dd3ba7839995c24c15c9ef6bca3a89 0x701e39f8343b8ed9773fe00598fa2e68d3cb107eba770a7abd66f10f0ebff24691 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x269e834669fe9efe8bb70b51babf67161b0b2e0e4461a90a4a433799e00b8bce96db1f6259 := verifyPoint 264 0x25b1edf7ce502d40660daf6a1c8e286385317e83aaa3389613ce96b3d1035b04f486a44f05 0x219eefb86dbbcb531bb91ac32971d33a519d81e626eeac37940398603ea299223c50fefe40 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x12a1542b06e244afbaf2208eb5e3fcc7b4baf7c13afd99ad7701c8631f411d6807eb1b10dd282aaea9 := verifyPoint 294 0x6befa219e412e0098f67bf1b19c7eceb9b80c54b5c07303891e332e70f738a0003a1e0e8eb21cf4cc 0xabee21ff58731e22bf26e2bb703220236ef23f6032583a0851e32dc834289d1dc3638f8276feab560 s8 (by decide +kernel)
  have s10 : Nat.Prime 0xedf12c51d2331a8240f00453a1fa238db4d993a7ec55e472896d066d2decb646ac1174df7f9267d49fd136be1d97a3 := verifyPoint 325 0x499278988c7e926764bee74157bafbdda433afdf8c869855321d2f78c85a5197fe38b7483b8b9a5ac377463f314c09 0x966c3fd240128d3cf810da61646bcafeeef8e8d58a994808ed0ea62250525ce8095c67768aa2edfbe2f626fc30a68c s9 (by decide +kernel)
  have s11 : Nat.Prime 0x1aff9647ccc14d5135750b72a25bb71baf8ab369d7aba31b16b5478c239a33078471e1110aa79701c75bd765ab55cc9fa18e81 := verifyPoint 376 0xc25e44da4952cd6446672884c25120089a19fbd52982de4a3760f46ddf2bdb35ce7d207d6d6b298d993c3f49dc498ed490dee 0x13ec86ef98cad9395676ff821f23b3e68de1b8cdec5c0cf0c99877e50adbddd6682e920d191d357b488cb4da598bbbd30b96b1 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x5fb3a890eb4d5af85f0b9fcbf902b6cc9cee89fdec725f80846dcb2536c4a24ab268c2ba69ca69b37fbad09be71ddd28f880364d51b := verifyPoint 405 0x41e085956f0903ba478e49f653f05dbdb21b38817fb6327b3f0c60d1f1269b7b4d66e927134c151d0c49b15df87c1f55231f3853f80 0x2d1ad4a566bb3eb5c2e178ae1b92e878bce31819f2802960481199a70bdf60e4358a7b8b583ead56ba3503c69678e6f9d2a706726ac s11 (by decide +kernel)
  have s13 : Nat.Prime 0x188a87d742d30d7bcdce04b4ce4cae9870b43f228f51568e223d79ab55d181a81ec6274763002b6bc2366688956738e9184ba6ed5a1d38d9e76569 := verifyPoint 427 0x17104d29445ccabe1b5eff967eca79a22d4a06e42ae1b75de89bca869875cac6a8c6b6c9b66ff4cfe82f357a5256edf9943259db3389ab708cbabb 0x14102e01f0d78837ac51f3d959d1bd4239b099dfd9489e47346f0aff9dae3594d6b64b656d918bbf315321494219fecb6817b88ab3c40daf167a4e s12 (by decide +kernel)
  have s14 : Nat.Prime 0x19193f85829bc67f25cd542c5c989ea1d021058dc2c3737235e943d60cfaffefe3c0fa99a1b4611a0e96ea3d4333cbc7522ae7bcd0f1b604f3fc69f58483f1 := verifyPoint 469 0x12a1df7ce3d170fe47ccdea1710d6a0cb5e4fc79650a6c134ea7e7932b9d5fe1712b13ffd5069d947a0e50a9068f3d2d16f6f5ecfaa67ae59f9599f1f6c215 0x574e0c1222df310507a6d7da10031e1d057c67d85a4496588467def10b67a04b63bd0dd8ab1a202572640fc0fffe9c33bdbf081266458ba432d39621dad3b s13 (by decide +kernel)
  have s15 : Nat.Prime 0x4923931b0e99f06e8428574945d4be4388803a2f198d8e6ad119bfadc1d36dd2159063f377ddda16c27023dbc263dca336d88f9b5e9a70c3e6e8b5627d1ec761 := verifyPoint 501 0x28536f59505fb96d77b750911ae435b7e705abde445d09f14753b3a1c4a5e45a84acbf839a051c069e2caff7acadf0e288d9a7efcd40fa1a67b74901f5851dde 0x472380b3a16a9d63e716cb5ca9c4906a57838171061b41d54ee81b7c3e3906fd7791dea00fc9ec66f5937a8f1fdc8bdec17c88e4fdf438d140bc21d3e1b6af68 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x20784394b7c560ccf60d3109a802e3843173b8b8ecd45c634dda72e482bae04bb1154012f1a27aee319eeeccc9daad5bb47a8927555b059ada535a4face1dfd775143287 := verifyPoint 511 0x8c782189dd538ff9c418412df1de2ec46489a33d773fdc756e7b090c55779696eaf11d43c19ad401347b2dd8d8ab22f1bb590d7dd69f85762a9218ae37831a9d71df048 0x1e5e38454a570ee855f5fd0ad4a9eb5df72e2d2ce83ac452e942193539714350340bc2d1c6cf237ef0e1d3d415a72e766103210222faa9c0af529e0b57c6875d8513e88c s15 (by decide +kernel)
  have s17 : Nat.Prime 0x951c812c1f97ec2418d37e4ea4d428f8dc51cd1a2813896da8666879ccd781f90dec7a9a3bffc7fef752b9feabd5a8f9bd05b1c9f04dd251ba57eb959fbc5e6b34f3c40e1deb625fae9b := verifyPoint 542 0x832017388aa175302ff13144a3d0b140ea0b02a9b0bfd8fbfdeed1dff90f3fd75ec01987d6784d0bd91014a4429acec9247c91d8958a795897912fd18204c9416829f5d6913ab61725e6 0x630dcc4547d535a90a55a5e220408cb73fea71315417db4eb228af5ae8fae11b0a1059584c2dc7a5ebd2831ed015f6d9597966ebbae1b9957821beba857817097117b0cd0f7747c39a57 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x1500fee805882caf3112b4d2560f49048f2b584dd84c55b0de28630d40d5a4ec3d6616147c27b95567709614d0354bf1fd248cd7f3ef0d6c2030aa80d7cf43e0000000000000000000000000e3 := verifyPoint 592 0xd71f5c49132caadd4e66d1289d4503849ba1a0df59bd3cd3c345302716537b1913349a503cf83c1cfc701f527a83383a5f9676f1922e411210342c735f0fba9c1049131824e1e7a4dccd113f3 0x4dc4d6389af4f1e21021c5105a0e96e10a46dcec92c5ab6d2a1ea0acec2576772e0f71c2bc5e2cad46fcc97e95b5268b2810949fbbcb372ce80793eb2701a5b0e6846c9de957f3e4e93c0a357 s17 (by decide +kernel)
  exact ⟨227, by decide, by decide, s18⟩

private theorem ml3137 : Nat.Prime 0xc41 := certify 3 (factor 2 ml7 (factor 6 ml2 noFactors)) (by decide +kernel)

private theorem ml24971 : Nat.Prime 0x618b := certify 2 (factor 1 ml227 (factor 1 ml11 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml16530803 : Nat.Prime 0xfc3d73 := certify 2 (factor 1 ml24971 (factor 1 ml331 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml33061607 : Nat.Prime 0x1f87ae7 := certify 5 (factor 1 ml16530803 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml1037142611591 : Nat.Prime 0xf17a845687 := certify 7 (factor 1 ml33061607 (factor 1 ml3137 (factor 1 ml5 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml74867176560307927 : Nat.Prime 0x109fb4ce836aed7 := certify 3 (factor 1 ml1037142611591 (factor 1 ml227 (factor 1 ml53 (factor 1 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift114 : ∃ r : ℕ, 1 ≤ r ∧ r < (114+1)^2 ∧ (Nat.factorial 114 + r).Prime := by
  have s0 : Nat.Prime 0xbf27103207b853753c32491 := verifyPoint 57 0x0 0x54fb6584a4e670c647716da ml74867176560307927 (by decide +kernel)
  have s1 : Nat.Prime 0x4520feb964504df4a4911b00117310ca65 := verifyPoint 92 0x0 0xd46642e7dba420c3d459aaa6ccea29938 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x20bda1866e2d4193cbc3966c89dcf11e90c53378241 := verifyPoint 135 0x0 0xa954dc2d009433c74d8b8fe2770c42a4c3229dcabc s1 (by decide +kernel)
  have s3 : Nat.Prime 0x18ef1c4e20015afb37bf5ccb5d45be43ee1efaf355757dd35 := verifyPoint 170 0x0 0xaf37bf5651786d9ae1b9e8fa37823e38346d3f51b7b2b355 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2a218643c1f44a4b1b62483b5efa802e928dd0745b564f69bb89 := verifyPoint 193 0x0 0x82de3b582568ba52adc4f6293d700808c793c0640847a1a9ab3 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x55a09b7660acfed4129c5d225d5cd5bcd76a019ed1bbc7867e933632b0bd43 := verifyPoint 206 0x227ace6e0ec089960da685a45f2c1ab82050733eb74e7c732110d8723bf20e 0x28cf32b88d29ef2a66c2c7fd7974a3cb9195952f42aef720cd271f85105c09 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x6c5f44c1d25af284678de5df7e297e839e039e5655a1421c23be75349e967291 := verifyPoint 247 0x2c42ad119985ecb8838574615e5b36f6e9537c2088ecfa2f2d2c47a3b4e1c1b4 0x39bffb9df52d2a531a0527947e87135f3552430e7994b7a37a7b648146d610a8 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x2588074efde3a21a7ab78531c40c1f02a2a37f2e338c4edc5d4f1289e2195b8e8bef48eed3 := verifyPoint 255 0x0 0x13f04f675a4f2740ab6cadc69ea602503f80f633483ec457d9105aedb49076b3d602a563b6 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x36bd55ee0bacfa445d19d20e03cc46767427b75513e7d70293f351e0a3d37f1bb2383c35b9c6d03a0bf := verifyPoint 294 0x0 0x339a4fb2b247f3636efe44c45351a23ea8b0a822cdae8493ede466627de9f4d9caae0690bb79f41dafe s7 (by decide +kernel)
  have s9 : Nat.Prime 0xfe69a33317b5d73de1b0347bf0f8d5712344629b6346d98135b142be5612d759dd3362c94d06e69120df0e3 := verifyPoint 330 0x28140332d2b125876540bda11cb28bfd9e9605800153d286fbcb6dc946f67cbef87dede76a50e7ac098b5d7 0xd4e0ca0b468c91aa47d932219969ece65c92dcd81545b3d7ac1980589d00002066bc7a2121ca48f77998ae6 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1ececac32fdf05107e54565b022e21d8b34547f0d10570f85fb06c1887088f684c0f525e76ae3a02521d00d4b := verifyPoint 348 0x10bc3d9e3184bfe80bd464c41706bbd33725e8a7c084316c9bd3c358aa36575edc7c962cde3afa7fc16f1e1f7 0xb5830ea6ff29ada908e5b90c84591feb6e815de078abcb550cf1325c311c8102430138bc1d8c13837a6b215 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x24e974cadb572d1c1cf4dcbc34a419b89f70d72a7e42fcedc1d82789706fa4cfa5f1cdf8c9bb0a376bfa40691753c76a1 := verifyPoint 353 0x1922ca37599201b89aaa51f0429fa6097134b3617e8b43e07a5577e319354a7763a4600b0f1ba49a7f40fe75fc350a0b1 0xaad0a781e6ade69d682d45b5399f156938b337724d54421e54be22b6e3df00876ee53b91a5a5d102f81444cbe718ea72 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xa78a0098bd43fc63f75be25a7655185f6d338eebef9e81085264956cfc69fc28930daacdaad494e9c84efec2e796c979e17dfdd1d4d := verifyPoint 386 0x32185be511216db8e4bbf62eed7ef4cf75dc8be01783734cccb3bcd46f2967c4dc5e93253cedb13d9cccbe6f916f2957960823ad81a 0x14952ce2e33242f4a22d70d4116cacd86885261ea4d17d205a61743e069087e47dc4b7b16dc229d49ed0be3070c11f0d9490a722996 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x13cc0e920c5d4892cffa9b7f307b8e2146a757a361107abf3bbc62b01194dc93a22a11c9bbb713dd74e4553cab0a01ce50e78a0ee2eec9 := verifyPoint 428 0x25f8236e15c465378d4df1a1d01a9841c83684b5cf31c7067140643029b92f64399636ecd355c72c0e2bae28103fd93e44d3806bfd15a 0xe10684f22e2e38584b1f7319e29714b94981d882a0a787fc39409d13f510518077468c7adaef8a10df7f44c5acfc5952a33898cefc981 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x4870b2ecbf0832375ccfd48dd62a8ae198e501f90e82e9f5d197e2e8ab485c6341256e76df7f969bb7d4ce5989205188f366f3a350617293fb := verifyPoint 437 0x40b48531ac7aef861db1b80eea2f4dafac53a25fc85d88d8fa5cfd1e94f1f49f093329b8a1612bd72a9a6f60b223d37fef4c9f7f4fd05d6ade 0x1a23498bf4dbc2655eecc1c0b44e39d06c342f0158de8caff52ad56d83c5a98f9c391dbceea0d677355bea4f3a655d09d6954af52250606c24 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x280e802127030e1b59d21929a4eddb86e140f3bce1baf53d475e34ce83939706e06aab40797dae38c8488f59c5a0468c0d807edd068f981d6d97a057bc0923b2a5 := verifyPoint 455 0x646da331f016978f5396411e5d99415d7058b6466a9e309059b3461f9ef849c20553cf105c7de42d2d768c3b30934a3199053f466068a30f8d8d06f069a134606 0xa9e1b07a78f74639429baf694cae5847f45c6cf6c98fe9fc89a2ca5cfcf3f462bfb64f593c4ec3a1e834ec5a3b45d95e6dbea8ff2d90167684339c1b9b18aa4d2 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x15febf74b63838c07a4b6c25039efb5c1460cd9f234683f13dd3b056dca8422686b172925a505b7f6e49c7e6261ca2344ac52350d45a5cc5480a66ba5d2828127e5a12d5 := verifyPoint 518 0x1068c45bd686365d1c4d0749c2f88268e5e88ffc54546bca0aeb994080c853f81da19bac2c2379bf30701a7a99d74efe32afd47b87d954e4ae3e5fa6a6a0176caf1a40df 0x78cb49a12e06d338594c93fd65b5962322f134409e3337fa947155d02cccb052615f846a004b912acbf3eab9634b9ce8519aafdedcb8579ecc835c623c2fff57b018dd9 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x18d5cecdb51170e13fce478b30c624dc4dea994f3dcd6d471d26ae15e932b824d7683bca2cb5dc6b1359e0160ac1118e77ff61571f264222e0ff08157541bd57e383d20ac2f3ebd := verifyPoint 541 0xaf4287c87510d58456de551649dbd9da56c3eaa35fd79a480e789b894a3d88c4292ffbe026e07d88de6fea8bbe4c7411a1b9c647a017e11e6194860b4b0d2437340db7ebde59d 0x355adcd8ad11ac38cb429da14dba73399b362e26d09c56b08ef6c28d77a1eabb8724f6c5e503f11f9d8cc7eb7d561c054f34ed57dc9706aa9cb15a2c455439555c23e855ece38b s16 (by decide +kernel)
  have s18 : Nat.Prime 0x8c957855cb942f59c89261f78d6df1811e2ec41d3bda56f99cf8de62e7da1f93812d3e864a2c5f84c208f9637df868d6fe36dd7ff2457f47da1df5759c747e4c2c167d46b410cb727f8f81 := verifyPoint 569 0x6255696025d0f0b168548d057a903e1e0d672cbc531bd9d98aba60d4648a3d0eee11a405cd005a94a1b3601bac62f248913a3bb0e2452dd1d64c6c40d7e0a201f93998eb0f945404c7dc2 0x919045556305438684de1690636e784a549435b7832f2e5b8cfc74d2d486671d12714f01dbabcd3f3c8b7e5f3137e67829c256c9c12ebebe8ae3107041b5eea4e5d810a8b16a9ab0f8f48 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x95a71835276a3e603da5485aa52ce8407c14d52aa51fe28c2edfc1be6df2371335775d51f49b088081022d544b7bbd1c2ba46b82aa073fa2655abed601a4c39c00000000000000000000000013d := verifyPoint 600 0x946d4ab8679cf8fb9e89a90a932e0dfe6ccced799d513f867786ea17dfd3b121c74928945c6fc63333d9a9b77737634b3eb57e9165af0c3174743b6a66701ae4753fa2108fd8a172d5938385bab 0x8fc1616edf1df932ba0cf1f394a6bd8d3001fc7c505c37dffcf5301a9c192ad71e9c1ce442beaa949e846ae14409fd521dc448f9e2857b9ed94a9fb3607a5dc6e9ace219e29553b2302e083f27a s18 (by decide +kernel)
  exact ⟨317, by decide, by decide, s19⟩

private theorem ml10663 : Nat.Prime 0x29a7 := certify 3 (factor 1 ml1777 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml234587 : Nat.Prime 0x3945b := certify 2 (factor 1 ml10663 (factor 1 ml11 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml62473 : Nat.Prime 0xf409 := certify 5 (factor 1 ml137 (factor 1 ml19 (factor 1 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

private theorem ml9745789 : Nat.Prime 0x94b57d := certify 2 (factor 1 ml62473 (factor 1 ml13 (factor 1 ml3 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml193840754975668399 : Nat.Prime 0x2b0a923bf5178af := certify 3 (factor 1 ml9745789 (factor 1 ml234587 (factor 1 ml1087 (factor 1 ml13 (factor 1 ml3 (factor 1 ml2 noFactors)))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift115 : ∃ r : ℕ, 1 ≤ r ∧ r < (115+1)^2 ∧ (Nat.factorial 115 + r).Prime := by
  have s0 : Nat.Prime 0x571beb972f180eee78144f9 := verifyPoint 58 0x0 0x1b978a7c52c4643af02d788 ml193840754975668399 (by decide +kernel)
  have s1 : Nat.Prime 0x24a48eaa289f7adac603426d4d := verifyPoint 91 0x0 0x15147725d43775e7962277c35c s0 (by decide +kernel)
  have s2 : Nat.Prime 0x1e41d6d04f2d74fbf8df912d00fd043c7dc9fb := verifyPoint 102 0x0 0x1a7fb113badc8b2a37a35149ea595ce26652de s1 (by decide +kernel)
  have s3 : Nat.Prime 0x102373e1c5efb14294c494a003afe64360a124fc06fcfdab := verifyPoint 149 0x0 0x100021cac9101c8f91e9a8f1a56c65f14a6b8fbe7f3eee4c s2 (by decide +kernel)
  have s4 : Nat.Prime 0xd919cee2f422a3ae3c8c453a3879e247e9e684455f73e2eee5063d := verifyPoint 189 0x0 0x3259e1706096c0604c258b8fc0c8315ff5a9511831d24860197fd8 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x13ce3c762b61a1966b24b7dea5f283cbc7305c0101f4e9764163b79069a3 := verifyPoint 216 0x66eec95872735a6dc2a923f3287f7418f22af9d4612af9f2a6c52931748 0xcbaaef6882390b077c8ac0271572e82ecd7f7d17a8178e7773b8e417f23 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x38a1b4e1e40b2a0a1a5cfdc0a28170d65691f429cb5b4a785f71a39c382081 := verifyPoint 237 0x0 0x1483990007765654625a7568d3bc65638edbcf0ad9ad8c6a6ea6f01d6ad60e s5 (by decide +kernel)
  have s7 : Nat.Prime 0x20ede4b948e496efc7f00528cee050fe789fd49c2da45ee46fd568d0aef9eb5c38bf07 := verifyPoint 246 0x0 0x105a785bf0fe6a29176f15a9fc23be61ca88631927f2cba6ab511b60436786f743b3e1 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x31020d67c17c34a2dc9037adbbe3d88ab9853df8afdc9bdc7e083075cdca8d0a741a37cd := verifyPoint 278 0x0 0x2e82c29618d39e7cdcc2f949aad6adfcc913872635cd0cf06efbbf307ce6472d0238139b s7 (by decide +kernel)
  have s9 : Nat.Prime 0x2efc813c7b0ac62ccabc49afb1ce6ff7d8b3e3aae1e773b6eea78ef88b405e456e2b67f909c6a0d1 := verifyPoint 286 0x2981f85809b4dfd291867a81825eb652be1b2e9e31ea0d84a493f800e97ba6b9adbfa6695e406d33 0x1316de5c8072824b7b34a9d2dc6dcb5bce0298f0c5952ea70406665094616f8d3d47334f3f2de1d8 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x2486487603a5600cd1985d4793377909a973d5f9d868179896394458b50b73edd3a1e007a611ab51401 := verifyPoint 318 0x0 0xad9a9bd2f927b38efa70b0447a33b46d3a32ef246c78de04ecc5ae67d8ac6f6789c7b4b4c87e5933a0 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x198182f4c82da477e7a4791ed608b655241f22876e1ad01ea43ddb223641456026d2f418d20d939786b544a5d1 := verifyPoint 330 0xb593ce2245651f4b399b2f088e7ef5699dfbf128514861775a6a5ad5a470f84bfb15eec6d05bcf81ec4842277 0x1762de5ab1761bcd98d5c85f0e76ca5b336bff96f1d0a966ba08a964e44ee22290d43af5f7ccf9d6639ce02528 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x8124bec7d9e45e5e2d42f60f6c00a395e15f60862c372db5311b6902606b567b41ffab3ef78f0aad06fd9986e3fec3a2f := verifyPoint 357 0x0 0x664427dd793562fdda69c8f872d167a8d038dd4df9b8169a003b683f741d65c182c0bf11fc5bb912ec2d038a5354879a3 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x20aa0b410c5c82de51f2afbc6691296028c0dfa9efaef4cf93f92a1f1e2568a7ff8b94ecf260f4dcdb4fc1647bcab1b5c5f9 := verifyPoint 388 0x0 0x482066369ae3878e00e381221a11c64c63960e2b407fddd7020fea01a9dc272e23cd3c167141ef2b6c8addeddb2b748e5d3 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x87401699572f0de08b50dfa818b10f5228be9e1ba4706dab80a0c1fa11ec88dbaa049374918894cc0b2c6d0d3306ea6fb76cbf := verifyPoint 398 0x52082483c42a43ff174b6745db631f43a3a0a1b90a35fa505e125757069f23ab82e71a2c164a73229dab76134daa65597f2d13 0x629d38d89435337343682417d5b51fb269a5f3716ea3bb6d491e107ed2bca03bcb69d7ae8ef630e68c1d56667c46b411caad63 s13 (by decide +kernel)
  have s15 : Nat.Prime 0x2891279a5ac8d2bb06c0f4da32f68079c2d741499a3fef6fa27618cf74d89863a1a0608c414048dfcb0ccca36a8e0f9b294be1a78cc055 := verifyPoint 408 0x0 0x87eae6f3190379bc8785ded8999441b97d8056a455346c7c52147425a49adcf78a018e941d23d5e6a4c2eec747d44e06998a7b1d591fb s14 (by decide +kernel)
  have s16 : Nat.Prime 0xb90aa319eb927f8993cac5f027fbdb8cfa9cb403cf7aef07e1cbbb5bf1390dc850a0c50117f43fb0a73cb41f3a1c8812a9b9fbe88b84fa9e614cdb049 := verifyPoint 438 0x3a4190ee6d9f4487234809882646f435b78c6ba81c7ce59616fd9b76b52f5bd98a59040dcce97fd6bd8756b21ba95feeaf28e607bb95f9e286cc96cf4 0x37f20dc322c31b751afe70bb2e6cbd8ec355151feeeb757de482e839c70bfe1524732c7a5e20baa7efbe33dba41f3e012419a354c888543e397c2dc53 s15 (by decide +kernel)
  have s17 : Nat.Prime 0xd02bf77d2904cf7ac6441eae2cfb56fe99f04a84496a4ce8de0532c76f6018f3b31306e5b8c6c0b23fdfd91b988669cabcf38f1191a07b710dc6d26d59 := verifyPoint 484 0x98378a4b430d099de3503780f95ec87375e89c2dd354828ca81682970418a229163b8eb62a889d96019a476ba803b0117785336f33ac6d5859733b0219 0x6b8c70958ff8e6d3a1b9c0b1d7ae0d7c3bedce9728712d6456df9c7d2874162dfa70c8bcd710dbfbde485f142b9a57ed79761ad8498d260df77094bf7c s16 (by decide +kernel)
  have s18 : Nat.Prime 0x64d54be09fde547f7808fedc5dc9be2352906418138f7d40cb8a849899f28ce2aeedabd2382ed00295a74f2a8fcf005fce2443f5795d6996474a13954715 := verifyPoint 488 0x1d75ea35d15e9cd70d8b416f1a9c77ceac669d207ab7720b40fccddc131370fd619372f9e33ae1dbed40b361988d8e3c28be6e0d9be99ec15ce482a7c514 0x4ca98eade5f8488c32ff54ca0460b2e48a7a068b618523b13d6a1c02ac5b6bca63b44187c74b1c92a27d3cee074727be63ada010168ab5940982ced7afd4 s17 (by decide +kernel)
  have s19 : Nat.Prime 0xa3f3d09ffbf140e442eca065cf7f4768eeff46c025ce0f689af3fa192050a196fd5f9faf3beb28fb92ec0a89ddddc14bddbb84f7e1f508b939f68cf9bd6a7c9 := verifyPoint 495 0x611b7742762a1856e2abad1fcf35315088a28f50be557abf0467b1533a69ca58f8b03d1629ee4330c64301801e38cbef5533d4da986bc076ec442ee6621d19b 0x1fc6e3a025e138dd51f704db31ba9096685c6b572712e7cc3510c4dde0b1ac2ba1fc62bbf77e290205cfc3b878d93838f78c796d5434bcdb3c74bfe623172c1 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x7fd809a107e606501d5960307354e8d04840690cab5a960edab79777e0ad2f886bbd3201452adde78418b5b68a79f58c5b769beee02caf0f3071efdff7f29e4108c5 := verifyPoint 508 0x5b4e246c2676e8c024dee097511edb59fedc0ab53809869d6339985f68d34a6a16e260bcb0acde2ba80571d113ab02bcb7e0f4317f40a3038cc8e7b6dc5ea315ad5b 0x727ab7c85e9d5de3beb2bfd31c9d193b4da588a5259f1c942fd19ae140faaddace67027ea4afaa3c5d19747dab2f475dcc1bf0aa7094937c35c2626040b57a3bec47 s19 (by decide +kernel)
  have s21 : Nat.Prime 0x1889b0f8b7b217d90644febde73b111a7ef634a356e6155a8fc99976fa98a61cc4dbd274ccc599472ec524e8a2077435e631f89fae7b20f99677f0e84b9ff60e4a96dcb4d5ec1f3f9 := verifyPoint 527 0x1786428e105541e06109e97f4e44c582e6e6124f50728235d96a93afe606774b8d8ae5d770181df52bbf7ac272977d56a005395927947c8788510c72bfc80d9a3d41051bf4c5efb0 0x129b9ea7999b5352f9174ed57e0580c71150bbac87f56194dfdbef20bf88f669eec92d3ee95774fadc0d1578ff521077f0827e6fe77f7774ac9bceb7fcb5ace8500a7b18a9d6b0a8f s20 (by decide +kernel)
  have s22 : Nat.Prime 0x1d2382275a237c51b771ee818296244f76c45e81f731395b8abf663d4995454229c509eaa92efdc87517377c1c2a5d39b7ef8d303f0c534e5d2567f193ea623e02a72998e5e9223833 := verifyPoint 577 0x58a2cf676f96f0aa404346762c5aac7346912e1a17c86f11aa912b947d77d64999d9e33296834a1089cb3dd01d909c6268ab7a91f48abd76577157fcbc2e8c40ff5e470c768b9931 0x151f7ba8ab767cac6b68090a5448a0ce518cb385d9f58e235a4a9c9e46ee77ee03f186e3db59483e346fcafc261ded3c20a4c71d432f390ba0b6dcbbd87183bcc00cded68fb331cf21 s21 (by decide +kernel)
  have s23 : Nat.Prime 0x79ad467e53662e213b06c0f2ce4cf59fd2f1fea4b5388c8342613dedec445235486bca68e4f61e28aa2f743592b0b9234a16ac5ae8de5afd005fbd12f97c8d3bfc8f55f3068f59de37eb := verifyPoint 581 0x312be0a47659b41a5e258295d52ec705838704d1835cb1a2038c61b7411751879cd8f997e394451dc77ad7d0977260abb57b25391de3db48790039570f882cacc4299d4936e6677fab45 0x2305aafc152d7acc5bd01db64655be00cd5479bb56bfdf6d34e48a65eee1944edf8e0e9b8d75df74f0f7a3edb04d4384ec748d7165efc8e7d28d80b6d65304860a26b839cd1693264eb s22 (by decide +kernel)
  have s24 : Nat.Prime 0x199c36cf3107e55753b13cc3525ca32c8f2390ab7d0513573a4eac340456c8a9c36f797e67f46f573fc0ed3278146f53519ce0c8903e4eb3d5d331ac95fd53e5e87699ce4ded80e0a96df1200fb := verifyPoint 591 0x17dd7cad2ab1e45fd6b254da4f03ccf53ae0a01428ab79cef3c016b3212e77d89a93f2f01f8446d9c2952e4eff3aff56e9635b39d21d43fd0cb0123b5499e4c87b4ce10ca8222dd3e5334579a71 0x1783d4861a300132287e019697c6d08ade2cc6dfb2d84c314d357636d4734060e48d15039fbbc2061074d623b0be2ae4bad6368b8bfe978dac313e9d0182791c82a0690aa6819f3547f66b40f25 s23 (by decide +kernel)
  have s25 : Nat.Prime 0x86741fbfc169740a77627f01706658a9ef7ab784505aa589f21d081116c79d7b42093dd7a1c349f005dfc520444d22ae447b35d08a98cf7a899e90bedc04865740f36d1e00f34c87f025f2335e4b := verifyPoint 617 0x0 0x20a5074242bc0e985f9be150bbe99fe38ca77c4ba57c5a93b7ef963838a67199c6ab286cab0dbc6a8e433d4143a56a6c2bc353918028bd6a61e54eae168d1f44b7fb31cd264f23e8ab9a0b097811 s24 (by decide +kernel)
  have s26 : Nat.Prime 0x433a0fdfe0b4ba053bb13f80b8332c54f7bd5bc2282d52c4f90e84088b63cebda1049eebd0e1a4d1b9f3fa5cdde895f3a79adc4bb2614195f387c3ba22bd03df140000000000000000000000000e3 := verifyPoint 624 0x35f45913045b8876f73486fb2d084cce8dca303e7864d0ee4f55df35fc03cee1ecf7ddd2f5b6cf8a5c1384a6ad0936844d4806ca6773aa5ddbea684fd80f4cf35bbd7581ab7f6229700302ed51d6 0x1f33c01588d5b96b86f6a4799f9a70ae1b6719f57ef23866da04e2c04fbdee4215684093b5cc50d3007abe68bbe941ac1a443235c1b11674e712706005f564ef338bd137e756b0448eace13a734c1 s25 (by decide +kernel)
  exact ⟨227, by decide, by decide, s26⟩

private theorem ml7417 : Nat.Prime 0x1cf9 := certify 5 (factor 1 ml103 (factor 2 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml11579 : Nat.Prime 0x2d3b := certify 2 (factor 1 ml827 (factor 1 ml7 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml23159 : Nat.Prime 0x5a77 := certify 11 (factor 1 ml11579 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml412183883 : Nat.Prime 0x18916d4b := certify 2 (factor 1 ml23159 (factor 1 ml809 (factor 1 ml11 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml2473103299 : Nat.Prime 0x93688fc3 := certify 2 (factor 1 ml412183883 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml1100580430120981 : Nat.Prime 0x3e8f8d9958815 := certify 2 (factor 1 ml2473103299 (factor 1 ml7417 (factor 1 ml5 (factor 1 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift116 : ∃ r : ℕ, 1 ≤ r ∧ r < (116+1)^2 ∧ (Nat.factorial 116 + r).Prime := by
  have s0 : Nat.Prime 0xba0296902907b13fe416c7 := verifyPoint 50 0x0 0x6c9a856b08b92e29a97346 ml1100580430120981 (by decide +kernel)
  have s1 : Nat.Prime 0x7a8d7759f756dd0ab6e4ccd226dbeee9 := verifyPoint 88 0x0 0x487057903dbc42f0d067edb9db1601cd s0 (by decide +kernel)
  have s2 : Nat.Prime 0x16fa8660de6049720ba849282b48ea6a05 := verifyPoint 127 0x0 0xe275be971d308d69e08ecf31932b5cbd6 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x1d6f01637c08203debc5bc50ec654abad6ff927c4c565 := verifyPoint 133 0x0 0xa4ccde8d68d5dbb026225b474796e11d3abdb3e020d6 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x5cdbe3f3e855809b61d68d89bf455a924bd64ff8365858914e607b := verifyPoint 177 0x0 0x21a0d6f7bf35b636280d21c5b577c6a05c5bdcd37e6df8bd10fa99 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x6da86ba0f84d786f7df9ae04baaf8ae266e5b2b17280411859a18bbd25 := verifyPoint 215 0x0 0x5015a3d3abe909461657d1ef23a42da622fac8aa58654d116837d5245a s4 (by decide +kernel)
  have s6 : Nat.Prime 0x52b08b0c314c633c17ffbd904501be21a2f4511520f568f97191244e54baacbd01 := verifyPoint 231 0x0 0x396292e024ee7383d62e7f67c7f316790d30f50bda24340dfabfed99fa44bf3f83 s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3e04684924f94a6d11ffce2c33c14e993a1c3aa8095c745b8ed8ee786fd7ff0347601 := verifyPoint 263 0x0 0x35c98ffe0ee5da8620f298921e2c7c9aa823d483a34fc8274f31f62c8d5768aa61b44 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x90c1d31573d345924faaec2972b4b411cb221d8eb8c79c56a4bede92185a5ceeccac118f6cce1fd85 := verifyPoint 274 0x3079ddce03d1404e6a7ae0771ee5adbff293a74fbe4ea346b63968c6f36f2a2e2c4f480dee51264c3 0x5c9dcc327b84ae0dfb77762b1d0d3c1aa48141516013255da36997ceff8de253fc2537b543a03b2b3 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x17a160a570ba9745162cfe90bfd189cf7b35fd1131d45478028d22f349adcd8dc88beb9c8fc2d41c9eb6a6f4f := verifyPoint 324 0x0 0x867935f9d98cf3836f0772f88a8119a02b7e2b7a016427f1612dd946887af9671af8ce1646a952670d77c67a s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1a85f509ed276bce7028606a4e2068b1cf689baf7f7a51bd9f349e9de7771ba0b7901a93c7f490ba3e81f0ea4ba628d := verifyPoint 353 0x15816e7daa3a19217884ba367093f0d83123a203719c1a79576f175b15e691adc3e0dfbac1a7318a39ee24d652f279d 0x1123e996388172075809033f6c37a5f728cca621437cc82f02ffce3ce6a1b19c43df45134d47aacb005eefb30bf4e1c s9 (by decide +kernel)
  have s11 : Nat.Prime 0x30cfb5961396d05909180e95c5434a9f77c17aa455bd8e03bb6787bf5e325ab153fe553ea94970705ae08106a77239c2e976b := verifyPoint 377 0x0 0x92c176a1acc064231fb31946734c2c7e30ad5022a349bb4a64233c2f63368a7ab0e1f448cc79679234d9099974125af56ab s10 (by decide +kernel)
  have s12 : Nat.Prime 0x431a9a574e82128ef13324c3ab13b604253195f67271ed12b77f56fc4eab33d1e0c9afb412295268aa4381c09a99facf5f4d0775610bf := verifyPoint 402 0x0 0x649f59c454210e679b0c797d968f048fc43b796255052b69852c3baf5dac04a4d71aec44b402f5334d7cf317e97c945155438e445d71 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x13e3c5993abc1bc2304bf9b8a31822a6308a37840121f695d935956743c2f6a807aa7dfc5ca2457225984e44537763ae5ab01560304a0b92d := verifyPoint 435 0x0 0x10f4a6871720cb80e76b2f89ad8abe83cd73253dd4c36ce9e01686f53fc9497ed00ae45fa2d28d92759d96a9688654a189f15f0756be4f946 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x431cc086f2ec8a0c5b3eb33b276b896704c2b5d6b7a248bb6c5e4018a044e704463271d692c1e09b1d2669a34af63bfa63a7e4599d0ebf7b0695af0f := verifyPoint 449 0x167dedfb48e828063416a83412d980a5ec3c41887007b22da56076f0daa4fb9c29fe0509ef307de27a523cf4e79222f224e68f370ac67a63eb548b34 0x2107111c8110cdfc615ed7260cf8eaffc9c5710c24af1de8da36cb3ded9c46d72353258df37aee8d223b0a44287af28fe92fd3eb8415a921d3b3a943 s13 (by decide +kernel)
  have s15 : Nat.Prime 0xf658200c201b81ba946d44c84eb4185100b55731eae37ccbb13bc60f325e2f90f395ae50b1dee5fa3c46c0586741dc432406625cdb2b26929c7c28d2a7bc4b := verifyPoint 479 0x16f6a401e9e7fc0cd4c0470daa2a02ee9b84f9295448b6f4b5dbc10598c60f3645cf115fef93df081e59187456df602d6f661d2ccdbbdbb0526fee89593e05 0xa2c0ba3b8b5252d78323d88cc5b7fa16de2fadd8d8b801c5cae78240aa8472edafd9e43ca2bf81930ce70dab1f67e4c1e6d1fb5bd66ad14e847a7e12b98c11 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x158ff6c8c86c5ba4ce47467ac90c267f03a256f97891a53d25c7c56a12e6832f958f812ac56358981dba64673a9adf5ff5ce2d28037487915b45fabc561b0a53bfda93cd := verifyPoint 504 0x343a63ce88b63e96a285e220adf5a86fd6a0788ec83e355757e0e18bc139c240c67c25717e97d51f67ffc4e85c9c335e68d607801e571c3f81118042faa3bfc60133cbd 0x5c3bd2974392d611f63e6dee976c65529f0f112283f83ec1fc72ee8b1f24616eb78440e2196063fa92872eeb706f460bceba341a7cec033fac1468c40d142283791c13f s15 (by decide +kernel)
  have s17 : Nat.Prime 0x10392b3d868136d5ef7127483781434418e06f5673211695fb620151bd9f9c00546c592078c3d12d397b812ba8aa3d34aee275f18c026cd44c56c4ff8a1b5ddf3356ec7f25d3bb1 := verifyPoint 541 0x8c49ec7f30dfa984863e8e72401ee18fdc2498c19c3526f4c55e350d55b7d12565e91371051ac91d4bd586edd7c60f632e4b7046ab9f92bf9fd9f9c0ea5e2c888077549235feaf 0xc598172f850484627d142ed2cb173536f0d1bb4c95f26790b13ac831dd2714f7bd0d95bd1a1c636df9b394ad943c554eb80d93d3f57b48e0864fccedc5bc1e5c3d285861fd7cc3 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x426ec9c389a76056dce45ef625616e3d7aca118a85a32f279b09db1d0337f4640db4489b08463fc4281f446c179b040fb465b5def7dbebe006e166b58b7f070c77d01ae861b4e84c385 := verifyPoint 569 0x2cfd51777f64d8c9637b42bcf49e638e74944e836ded1ccb9c33bc68fbcbea7598f819c5f453bac0c40da4ede6020ba56b77c9926ecbad15d1552d5a8fd281ba4f46ed7a1e5c9637507 0x17714ad57660b78f55af28f8b7bb83e5b1589f3bf532e82865ea56987ab3b563f7e6eaac1e72c5cf4e4e1466fb35c6148bf0ca50565fdddc7b4bb7cc78c0b7609eec3345ee62277be57 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x218e53dbcbb4d232801d3e5356cba19dffd8b7323716781e8258cf743c93306ad5c813388700a5410858b11504d8618c87f6d98b26b3339ce2a9dceb8d8040a5bb43d302ca7e76007cf7435 := verifyPoint 587 0x1deb83fd6956509e17df718492ade988fc576e6fcb9dc1573dfaf4cdbfdea461ad64af24981fc64d95d42e1315c775215b7c73b73f3e19d1e5968a42b9f27888baae7d22367a6dca820311e 0x1180142f76a91b3e3d9802de352941cad687cb7de06328408197e16cb722dc39b2d9ce4a6c2641dd2733fe51faa3a34ef11e3f643a7cf6e2953120f6e2af695e0ae71cd75511d053d83bff4 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x1e9e7f386bdf7999f9234f1e2b0fb4b3ac13a75fa7c0b670b4c7da222c02fd9ac81cbdbbe13ddfe6299ce14fd47b3e6a2c648b28c6d5e4db4e73ee5a8211c3e436d325b8cdad67f0aa7f05d5398d := verifyPoint 602 0x9ec9e82283aa79aeba18fa6e22011f8fcfee522e529937c1b4f2c4cbca23a28c4b5ccaa995433747c3b04ec2d527f548afb0629cf20ddd30c7a3fa1945481a2806b43306c19778b2f1692261cfe 0x37718e443de5f3c02edfa2f2c28c8f2530e45d235f2d08d5e1c6d810435192a7272cef1366901225d3d5630798a74216b003090b4bad1daa5962f5650def24601d349ad074d44c5224fe4e0f70a s19 (by decide +kernel)
  have s21 : Nat.Prime 0x1e764f3171d1e44a5f0c50c6537730168041cd93fa34898140da93d3df2939adecf61802daa63eaf08428d72148d63f267f22bd24cd411b7f25984b057bda5c11510000000000000000000000000001 := verifyPoint 621 0x12fb0451e17e78012e67fad3c73425b946c2d32c3db3cc643e1778c6e925a3b14d0b783aa124e10446f0c0f1aacfbf15fed8a32bf4a5d06ff828c49c5e803bcb2c20d4619794c809dcc43dfb7ebcd27 0x6812479c6dd6a8ccdeac2c3faa27c76567349206567576ba2c0898c1d3900ed8197e219c793b87bee60c0ab58c76b124b49542be8a00d1010dc6c483abe7144c7384ad07e1b714ce8c251aafacf882 s20 (by decide +kernel)
  exact ⟨1, by decide, by decide, s21⟩

private theorem ml14051 : Nat.Prime 0x36e3 := certify 2 (factor 1 ml281 (factor 2 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml4277714543 : Nat.Prime 0xfef8be6f := certify 5 (factor 1 ml14051 (factor 1 ml181 (factor 2 ml29 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml8555429087 : Nat.Prime 0x1fdf17cdf := certify 5 (factor 1 ml4277714543 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml1645619674026277 : Nat.Prime 0x5d8aeb01b1125 := certify 2 (factor 1 ml8555429087 (factor 1 ml137 (factor 1 ml13 (factor 3 ml3 (factor 2 ml2 noFactors))))) (by decide +kernel)

private theorem ml3909992345486434153 : Nat.Prime 0x364315527b371f69 := certify 5 (factor 1 ml1645619674026277 (factor 1 ml11 (factor 3 ml3 (factor 3 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift117 : ∃ r : ℕ, 1 ≤ r ∧ r < (117+1)^2 ∧ (Nat.factorial 117 + r).Prime := by
  have s0 : Nat.Prime 0x3194eb25171752d9fb9879d99 := verifyPoint 62 0x0 0x1fdce10295ec345a820e61598 ml3909992345486434153 (by decide +kernel)
  have s1 : Nat.Prime 0x7749cdef16ab392af923be7b11a693747 := verifyPoint 98 0x0 0x1cccf3fb095c11a30d3bc773de3d599db s0 (by decide +kernel)
  have s2 : Nat.Prime 0x5d65d92ce24faf92946e4df109e2e1707999 := verifyPoint 131 0x0 0x3dd17ad246119fb4b5d4867730c6cf2510b0 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x560ae49744f57c37b05efe4d9340691c762d8441c220b50d := verifyPoint 143 0x0 0x5258f006fceea086962ebb87369595217e097f0553d78af6 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x12392205c27092fd2c4458c2de5d63ff2cbe2454ef0fec3fb2d026e15b61 := verifyPoint 191 0xf89b71e8950f4fb0343aa652ba87d71409dca458d55251d8330025431c8 0xf2e781afe9afc37841d79c8c8d23061f80fe7564673e0bcb33bd1fab093 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x5cf44b7f65d1a526fda2a82c6efc9b01cf415cd2948c54c134017657a1bdd5871 := verifyPoint 237 0x2cd5a39cf811f0b4a815eee8951ddb3c1a36707e548c59b0550e87c88cbb94b97 0x3b2423fecc9b4aed615eb4835754aa445fc53e87cd89e26b5de050c368e8c3343 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x44db79db5221b852a21d452b62b2d477ab1b8ad69ddc404790e12a4451eff76be61b229 := verifyPoint 259 0x28282d330bda2f1349d3fd5b4aaa2d6b744b8640b07c0013419bc70e5ab56f927b23027 0x3270acf482e1fc53aaa38958b9b32afa05e4d362a837ee7fa96a02eb74f3af921766a4c s5 (by decide +kernel)
  have s7 : Nat.Prime 0x3d537887552608299862119aa3e7453a94646d8ee7801b4e75ffefc44cf21cd738e655e81 := verifyPoint 283 0x114690312ce0cc449e2b96674001cf394a79ef06a9dd1c3e0bc9b4bb69253f33a098dd542 0x1b46b574e1cd72de32efe8950316fb8c857527a243c3b24b511a321807672f761af3e0783 s6 (by decide +kernel)
  have s8 : Nat.Prime 0x6e112ae7ac93c5505f8dab2672c1d9a1364b0b1b2105b7858c529edb4eb17c24e0e4ca5d42a2c01 := verifyPoint 290 0x67106e3d92ec8e863cd2e27a3a685f64ff898939dd1a0f0fd1a7bf733b58eb66baaca695a3bc5df 0x38bdfe1de534d7a1c267156d891429112a22cca2b596b16fe3f08c9eba63f0eb56127a4c8746d5a s7 (by decide +kernel)
  have s9 : Nat.Prime 0x1b844ab9eb24f15417e36ac99cb076684d92c2c6438da2a42e6449901142c65029644039afedaaf5 := verifyPoint 315 0xc19d987ece8393664c884b3a55f7a3d65270ae867258e0a593f55211ce56906a07f219300b45223 0xc8d81ad5b89021c9c7d4f69e1ee1a0212893659084a256eb7f49ff8bf6a2e775ac80e061e4f8bd6 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x22ec5e770617dae92271793ff10555c750b40b8371c927d6996466caba00662d0e99600f9f199fa351fd := verifyPoint 317 0xccf37fe3b3d226513a8412335bb1f29c54feb56aa489f525cdb99bcf30cdbf8aa618e21489b6fa746e2 0x15ebb245349337a05201129728e5461c0f61ba92d8f134c3db218308eb69bd3ff055b41f4eeae125ba13 s9 (by decide +kernel)
  have s11 : Nat.Prime 0xc6e16591eebebb699eb2ada516fe07986563ac543dd4696f1cb89911544ad40910ed578b952c0d6cb891203c83fe6a7e0b := verifyPoint 334 0x0 0xae29f12dc1c2752e5f99a8b45f055a100fff57fde8065fd0bf535498e73d295d1b35938970349264589d1e89fc5b368a9 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x260249a119911dce35d7a1c2131eecd0d82d194f43b6ddedb87c14fb12d32d120179d72a449ef6a4afd07b3788e2bda323bfbc8d := verifyPoint 392 0xa4d5c68c6fda992e3b4001767d9b7f7cf6e8d9af53013ff6e682d3c773ce4e2d7a17aa5109aba250d6d11e814aa5488a631a382 0x2314346e5609df86f321932594d73ce8610a3bba0dda3a01544ff182e8896f996cd6b52ef6ba74810db54801479929fa30ad5ac6 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x518c6878e41a9932ad04e3cda386199713cec28d500817a648103b56affc8517ec16abbbac05737ce55b982b32032d96c823bfa208f := verifyPoint 414 0x0 0x140f96b7ca1e3a6ddb8ae34a0a74eb9803e8cf5462ea09e5060ddf52016d9a02fac4c2528bc5196eb305a86c5e6fa163189085d3919 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x7754c959e11f0d04bb6b20cf0568cdf6078ef7cecf094ba461d9e4c3d533cb559a79e4a91cdabf47aa8460224983fd73992cf29e0c98b7e6b9fbf := verifyPoint 427 0x0 0x13f127245d8b6a09b26b0379498f544fffdcd79793bcbf90515031612919811cda7ceea38b4de0b5b10dad12d74a8d5fe73649fa91cea2b845d6f s13 (by decide +kernel)
  have s15 : Nat.Prime 0x1fdcba15b2b9319bb183ea23b108257daa553830ae408bc64dda887fc0b10c9fa28268708e1db54873b24cfe62a9d81ce34a2ca6faf6baa956b8f220139 := verifyPoint 467 0x0 0x1d98b009030d4475b204c016726a22c5365a4d7f8e313562baa4994166240437aa5c57b886e32d0c37001a98be87a72c9b6215118068045e77e4333184e s14 (by decide +kernel)
  have s16 : Nat.Prime 0x30c9fcf139ab93f667d1fe86a71479686cd27e0a8ad2d607a736a1039f0f1b42e78c85433ab045ab131923f172ce56a454e5b5678827323b52aacbf9bea03 := verifyPoint 489 0x2708437b846320f7bc66157bdda98b7094e8109cb8ca6389ce71a102c6754d4ab8cbd8aa6d7884175cde60f12fe075d51acc2b64d6b1d6005846d076f23f7 0xdc8aa4a1bc86635fb8d341415e73940790d4cf8e7e07a429d5d602f59363341f47a544877ff7e2edcc0e3d7aeca3125ccb7e413ef95a9afb7dd6ff9a2f70 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x2a9e3ba3fa308d4b246d8dffe80362c257c74a3b6021c7cc821103aa0ec1f58eea80876bf6d5764f80404ad44c9a9b5a6b479994bc226458a5eec206c78801e7f09e0a4317b9 := verifyPoint 498 0x0 0x1ed908d5132944ac9b3b404c1aab729e91190ccaba70831b0e831d8e8353612a7229d32f5c192c1e2285195838ebc091bc6fd1ba88ef8aea641862996137b1e87eae706a6f80 s16 (by decide +kernel)
  have s18 : Nat.Prime 0xc5f3b3b8aa07d1d2d418e6c870bec88cc0d70e19e335baafc499676bc0025a2d0ee7ef43bb6dbd7dc8fb5d88e14ede7259d354b0dabcd276c5cf4f61d7bb6d04b031fd0b1e1b1a4133d := verifyPoint 558 0x0 0xc42684af353bb85b8fa39d16c26c5bb65318cfc6375a403e00d1ecb3739b1777c3da9c84415e4624aeba4cbb1f687b6d99012d1404ba89ac937f27c18b3c65658694c8e4f3ffa6effa8 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x42a4fc11bbbe81f42ac822329b753b24e32c670f572ea6ca0d00658196b4cabc0b74b5dd9d9bad4d3f148b06cd6dfd2737353653837c8a0037f788e4a59b5cdc011e9e661d9450248c5ec5 := verifyPoint 588 0x2cda6c1b9c6d6daa0d7a1295c1939e4c285c4918ba1bf2b3008838cf4d9207ca63fb924471656741c5352c084fb52ad58181d6f8848aeeff2825e031500d4722e850698d402b04f9a96042 0x1ef23abfbc447402a9fde4a243af051b921a40a0d73507b15ec3a9eb3db8f959e4d1aa02f22fe677fd6bc79686dba12143be459f56166078db04323b8f0562c881646de8a74442d527abb1 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x7146acf1a43c2ea223376b20447ba22712a0d8abf30f2b3e2d594c87e3480b16def8bf9e4e836f59975a8c8c493ee54aa19fe730a81e32c7187a582612d47ead757fd96bd2e9be68bdf7be7cd := verifyPoint 599 0x13956b256a3636ac3257696ab9092082c45364f3def91cecaa4418ea78f74e252fc3b26eeba554452d28a2b06d43543eecd55703e362b808bffcccf69834f146cb877d0c23e29bd32d27cb149 0xe23bfc705be9cd8aabf670b56e61b2713efe722227d69d6b73b1b70f18c4dba4e2384524720b1a0d284b3b489e1953616051218d14dfeab7fb3456457923f0787f1b2460561a661316f8f5d6 s19 (by decide +kernel)
  have s21 : Nat.Prime 0xdec12319904ed55fd70a0eaa42578fa489e12f4a15a02d812a3e58fd4fdd75c7d4c78f94dedfaa5fec66aa523649eadc981ae071d1cec1911c2e9a49819acc13ea0500000000000000000000000000e5 := verifyPoint 611 0x289b4bac6fb97dfce3454d4b14cb83ef9c05eee33a614ad33e9ac0f97bfa79f28109134777177c4f3e9ee2bd33171ffeb8a7076c11b9d76265ae9c8d6370012f19c5aed4828a5339242ca82807f23da2 0x3e54506f3e24d56b17500beacf38820c44a961bbfe3c90297f214cad86656a68328a5f476d4eb633f2eb03063494bbe618536a43c5be028046d1af444b754e2d33b39ae1a232c4f1ced4da7b7a8bf728 s20 (by decide +kernel)
  exact ⟨229, by decide, by decide, s21⟩

private theorem ml1033 : Nat.Prime 0x409 := certify 5 (factor 1 ml43 (factor 1 ml3 (factor 3 ml2 noFactors))) (by decide +kernel)

private theorem ml229081 : Nat.Prime 0x37ed9 := certify 14 (factor 1 ml83 (factor 1 ml23 (factor 1 ml5 (factor 1 ml3 (factor 3 ml2 noFactors))))) (by decide +kernel)

private theorem ml4970873977039 : Nat.Prime 0x4855f2d78cf := certify 3 (factor 1 ml229081 (factor 1 ml1033 (factor 1 ml389 (factor 3 ml3 (factor 1 ml2 noFactors))))) (by decide +kernel)

private theorem ml218231309339966179 : Nat.Prime 0x30750383813bae3 := certify 2 (factor 1 ml4970873977039 (factor 1 ml271 (factor 4 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift118 : ∃ r : ℕ, 1 ≤ r ∧ r < (118+1)^2 ∧ (Nat.factorial 118 + r).Prime := by
  have s0 : Nat.Prime 0x511d350850801b98ff45dc9 := verifyPoint 58 0x0 0x24c20fa0f7ea5c0de1947d8 ml218231309339966179 (by decide +kernel)
  have s1 : Nat.Prime 0xa5d004788f0ef3894d9bd5d3f9 := verifyPoint 91 0x0 0x8a89e080f2a20420c7ced50006 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x170a013f0850a1cca3bb87be26d48d := verifyPoint 104 0x85108aa6fd9ff909945718450515a 0x8971d50e2433436f932537b0d12b3 s1 (by decide +kernel)
  have s3 : Nat.Prime 0x19a904a35422ce34e758914425895ad55 := verifyPoint 117 0x314eadfd0df6dfd03954366328d56275 0x1e636706e17fb827072aee9e7b02c5ee s2 (by decide +kernel)
  have s4 : Nat.Prime 0x4e876f48216396450a3a4eba4ce7a3c45a82dd := verifyPoint 129 0x476531e5d2beb957611b02122e4af8e2ab7ff2 0x462a104327b58d4841e4206fd6041118189ae0 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1ddf06c7c479ad591edcbaf623e434b3a2096a544335f2ae824bf := verifyPoint 151 0x1975ea3e6e5718f1b7164fd3f42f05e596d8b1842a6bee03619a2 0xe665db157503bfb251b01c943102713fd8a05755fd1edb716e s4 (by decide +kernel)
  have s6 : Nat.Prime 0xd72a7cd6f33c74a5f24df2b4fa846ed07107b81f8590cd4cab44c2d := verifyPoint 209 0xcbfbef92545f3aea704e498d2a3ff569de2d5046cc924b0d19a754d 0x8e4ed7016ad619915b681f6d10c2304bfc8446b247993f49d03afeb s5 (by decide +kernel)
  have s7 : Nat.Prime 0x6a129e13276129b15ef7954a601011b9857f2b1d3183005724851d95025 := verifyPoint 220 0x3e4cae797e846d6642ac4d9c7e037f2057224bca60049d42741c22bc152 0x1f8d0c1efd69f2bd0ec426bd989e1b91bc8795fff3313152934b3db043c s6 (by decide +kernel)
  have s8 : Nat.Prime 0xd4253c264ec25362bdef2a94c0201e972937421e73fcb05217eb439aec1 := verifyPoint 235 0xa9ed62383fed5bb0a6250351d15fdd128a72e3acefcfee98c6a1dd8c67b 0x39d665582b456d4d55bc574fbc8a457adfa66434601d6b031a42c857ccf s7 (by decide +kernel)
  have s9 : Nat.Prime 0x66f7127197b9d0f8acaf546ab23f96e9c8f4e21388ffdda459ae49f7737ced := verifyPoint 236 0xc29124f19c1c3c1d4e2efed77a76d51dcad32f3ad9533ae95035137b263ae 0x4e8a8d67316b7c6bab38aeed8f4478ac676ea559e8b693c6e3b3cb4bc83d68 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x6904f5584ae43e837ac54de65930fab114426a09852910695253d0b6c3e918d213f := verifyPoint 247 0x3b1e1728b80f54641e68ac586cc321da456ed5c79381bac2fe033c2927213534946 0x18e99945a24ffe2a8d71a93eb4a4e1c1fd6febb6bcd05a582676d1ebdae9218950d s9 (by decide +kernel)
  have s11 : Nat.Prime 0x3ed2a32020a19832c474e20226beba28cc3bbdc550eadfe8d82fd3ffd4415966335ec4dbd := verifyPoint 267 0x22662e45298aa3e2803d2ddc85d0ebd9beab82014b14b081d0c2a850b52a1f12b02387d38 0x9f91f3a2eb4bc92b448a4e4bc2d9fd83f4ce42100c1aad28ab0c473924e8789a27cb763a s10 (by decide +kernel)
  have s12 : Nat.Prime 0x2ce8929bf75383cc4a6f8d8f89b2571329feb3edaa291f55a3dec10a91299d5ec34ed365e7b1 := verifyPoint 290 0x0 0x2becd350c394202a85c6be978a9a25a35fc01c41c146737a1c7d61ca4c76119a50c4f93cdd53 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x32eab039552a702e5f64fa3ffdde73397a5d077ed4a72a258b534db463913efd237a885da908491 := verifyPoint 302 0x0 0x18ee02b39f75b956b4458662b7c4acc898958e7e020f773f5c86dd59823e5b29012a39e32bfa727 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x7d279259afc174b2ed9fc10f7e86bf447a0c369fc3531993ac456f109fc062e3e23aee60227d8ef6e98691b := verifyPoint 314 0x0 0x2c5abbe4d20d4660bc4f2dbcd6f04257d7441eb0d00828f5b9dc20ae1a0c29f4498ebf2185d40d0fb245b5e s13 (by decide +kernel)
  have s15 : Nat.Prime 0xea9a104e4bfb12df727ae8652a3d5741bd032ad883a39ab719be5078594cba9938e301c7e314678106d5fa1c92b := verifyPoint 347 0xe0ef76412fe410ae6c284bb990e569e803dc7eedbfde82ae5217f48eb5374167964053580576ddd7c2879ea892b 0x4ce7cc98e50512bcc4aa5b1ba154cd688e8e28dba660365d36b8cd38e42eaf891e465b2241dbfb26e8ca471aba s14 (by decide +kernel)
  have s16 : Nat.Prime 0x12df838174bd0a07e409663100e9efc34608e9a327703c96d3e6c9a6f6441bd58aa0a7338110c06fdb78c0dedb54fd43eca57 := verifyPoint 364 0xf3e65a0bb7c6f9fa316fa777c5ccbcb86368cc83334d1ea165dd26271c76956a83f012cf6d3b54ee50545e737b92307d060b 0xd70d0ad259447a1e88d69e636e15a48eccc9f500f3eb0f560d0a11479a5db2c552617adad8e4a7f489c86d2757e93c9f99ce s15 (by decide +kernel)
  have s17 : Nat.Prime 0x446bf6064f94ce3d49c3fdb17c283b66171a1201af50b6c2b4abe72ae0bf627b4cc004f25c47e97ce3588fdc9740338343b8a3aa63cdb := verifyPoint 401 0x173b3b61896da14753479d6479eca5e47572dd807f33ca6aa90f9e2069b8fbce9051301cb2760abf80c066b86ee792c390341f26db4d9 0x3dbd18116b17904e0882eed18228abc9679a1a8bed6f48b7fc7641be2169da27c675054f1c10148805e45070cff78a3f8950908e795b9 s16 (by decide +kernel)
  have s18 : Nat.Prime 0xa5f7417ec69fb512ffaf89c5882b9a817ebd10f4520cdacde8d7ccc4afe86cf7b4e33ea1be8b5cde1a1ee229ad509313fb415630c47c604aee6bed30f1 := verifyPoint 435 0x39bf010a09b76b8120f01e1cd3c3689e6d310b1b92ec46b7c983b9ed3add5fc0f30e88e6bc9e47db194297f31c3d19d7b69278fec588d7caa56071142f 0x4f59d67f342004ac2cf836507fca5add51b6acac28d8beda6d1a398ea790c54bb8750b9f67922b37ddece358a14f126f5d57fd20f9a87e18eaf69d0ff6 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x48c3b7ef00c6371ec928b9d0f3afcf5adfe6f72d8aa4f8ba223bf29d42e5424e82eac8f4c7c21bd3328a435aaeac121eafc1efc07c6e2c5540c94478d03a9dbffedb2ab1 := verifyPoint 488 0x474c49d49cca23c3b85fadd360e444f6d2b1e40231ae74f97b62b73b2190b3fc381394a1fcfd2194726eef5f1720aaab29a13148c2ffc2f334dfebe6f9627b9503ea409c 0xd55611ba21881d80f2d48dae93d036f269864b4606019be5bcbf50d914354a018f782e18620aabf591aaa5661100d09c62e49ee1e9af3ee35b6f9c04ac3f634f1e1f07 s18 (by decide +kernel)
  have s20 : Nat.Prime 0xfde5490b92dd50d853bdc261ca2b721a95e7ebd6cc6fe6d7fe67f939e818d9695954c50bc1d1a89a2ddba7f16768946a9863e1ec2151ba24feb9440ed1153c2737f79fb428b9f := verifyPoint 543 0x0 0x57b3d145435d1e0895bc3ff7dbfaf1eee3aff67f3eb20cbed0cc3253b6f53a5d01dcbc88ced5ad7abef30c96c21aa6d452174de320a8f727e168d963ee1c25be93a29b405329b s19 (by decide +kernel)
  have s21 : Nat.Prime 0x1a2827d0687ebf1a50ad0c836d15ddd36064f915afc47e022683935a191fc5852813f42c07bafbbb411572d817c7f26714597c5e7bc0b4f2cad63781324b49318802fb82d5682d11fd9f9 := verifyPoint 564 0x16a24333a07ba7989fd4b39cad45fb63d5ffe822a55a3198cd372ba076e5e2b6c135dd9e5434184f7d007b40c2353fa98add697852104a881c6b2b1db6dcb6059afafe501c59e13d21bac 0x8d46af400b9e05a10cdc63b180ce48cc6ba06a32cbca9f2ad715c6e4f62de5cdbc2368abfdad1dd2cd5ac57366aff847140ef43632ea00e576e16f475dbb37e7323c40c5d0be1eba3cbe s20 (by decide +kernel)
  have s22 : Nat.Prime 0x3e4010c0bcafa44d607fd607c75c4a2b4d284dcadc8e60e29e28a26e2c4adcd325a17cd9c965918b195107600e34caaa5f67782ee90ef1f772d7575a27ccc45219aa889a0a071db8166e107b := verifyPoint 593 0x1840ff83391ebb630dff904ea5f95e14722e2eb487399164230ec2cee8922003f6c116463b5f828fde713908df9839fc20cca20d34e6248ecf7dd296fd9da0e4f75f9e50eaefabb2f8a42b8e 0xcfb7b408d3b9249285cf8fece8927809ce64123b8ec2505a7b801db3abb8eea59018ccb9b1c88923e7612cac9746f68738dc43c4011c69127c8c18c2f2d98d57dc37abb113a327872808f94 s21 (by decide +kernel)
  have s23 : Nat.Prime 0x44bc619b904c3534a604d1a061751f3fc37387f336645899d46cdc57f4a956c84783f9adb25f95ea1f7aeecd09337e8039887fdda7c15f258d036321277b964146e4b83cf1cf5feb42fca67977dfbf := verifyPoint 606 0x9149809b51e545f543e9922c74b694ae6e242e71b99f8f467afbbf1de3ee17df08544d1d5d27b71dbf0a31a52e3daafd9fe268f04eac216fd2a1f11d0e82f999e0aab4e5f9a5f6e9e85eb8caae656 0x33c3ac16f4bfa9079dbe70aaca26a1c32509277b4c14596e726ba3d7dca0549dd070f50b257e82224153f339178b0dab875431b80be51c8d9ee0082acb0a424701f20003f2a8fed9f910d8718e23f9 s22 (by decide +kernel)
  have s24 : Nat.Prime 0x66ad062dc884565a2d1ea2c27a945c35d78dcbcc25f7d4f98978bd04c2d0144a1c13fc2e9ebb188836f75281e5061241ae1c637476b54d38e2fd7b1de1bd5a112dde4e0000000000000000000000000137 := verifyPoint 631 0x5ee491a84e4e782cc6547b7340a5a87aaebd5dd70c117c7a4e3df85f247a66fc6af21e9a23b59581911a96e2d9cd2dff275756a195e707a1f9d83afc2397332767869dbcdd1ab03a4e91e1f010e077b41a 0x457d37e097a36ff0f972d0ed699f1897ad8f715da2bc805e4ad5f20708dede9863d0e0cbfafc0ca99541ec374ebfec7f468de3988e342455f9d5ea15fd0037b730ab6c4b5902da7ac45f2fe220c9836b75 s23 (by decide +kernel)
  exact ⟨311, by decide, by decide, s24⟩

private theorem ml1091 : Nat.Prime 0x443 := certify 2 (factor 1 ml109 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml6547 : Nat.Prime 0x1993 := certify 2 (factor 1 ml1091 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml13469 : Nat.Prime 0x349d := certify 2 (factor 1 ml37 (factor 1 ml13 (factor 1 ml7 (factor 2 ml2 noFactors)))) (by decide +kernel)

private theorem ml19183 : Nat.Prime 0x4aef := certify 3 (factor 1 ml139 (factor 1 ml23 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml95143 : Nat.Prime 0x173a7 := certify 3 (factor 1 ml157 (factor 1 ml101 (factor 1 ml3 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml570859 : Nat.Prime 0x8b5eb := certify 3 (factor 1 ml95143 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml687922119275232953 : Nat.Prime 0x98bfd85d088beb9 := certify 3 (factor 1 ml570859 (factor 1 ml19183 (factor 1 ml13469 (factor 1 ml53 (factor 1 ml11 (factor 3 ml2 noFactors)))))) (by decide +kernel)

private theorem ml10809182675747880343898401 : Nat.Prime 0x8f0eef78cc86bc0570921 := certify 14 (factor 1 ml687922119275232953 (factor 1 ml6547 (factor 2 ml5 (factor 1 ml3 (factor 5 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift119 : ∃ r : ℕ, 1 ≤ r ∧ r < (119+1)^2 ∧ (Nat.factorial 119 + r).Prime := by
  have s0 : Nat.Prime 0x4d30970a36d40b47e9929225577af3 := verifyPoint 84 0x0 0x495f0e800daef6f5a02cbe3d3f0dbc ml10809182675747880343898401 (by decide +kernel)
  have s1 : Nat.Prime 0x82206d092f1992c5d2520ede57594cf6935c80ffd := verifyPoint 119 0x0 0x42941c95ff55d6ccf40f72c4e3be244f9fd5e5413 s0 (by decide +kernel)
  have s2 : Nat.Prime 0xc5392541eb62c273d2c464f84dd036ff15f3cea4ab3 := verifyPoint 164 0x0 0xa9470e81ad163a750484c486d186a44f8b81ca22165 s1 (by decide +kernel)
  have s3 : Nat.Prime 0xe34cf0c6fd72f5a071a07566783f07cfc486144711737f7f := verifyPoint 172 0x67845da95c81752850a288cd3c0eb88ae6cb85cba4e1acf8 0xd1a6597c2f9322c73fdec21b88ec46fe5ed442158ce4cc97 s2 (by decide +kernel)
  have s4 : Nat.Prime 0x2a9e6d254f858e0e154e160316bdc51dd003ee5ac6e5f9227 := verifyPoint 192 0xdf8a6132f8c928c7c37464cc2a0622ae728aba6b522caf17 0x2a4fc2bcb6769a05bfea8b4ce9ec56486ab7ef524551ca3bc s3 (by decide +kernel)
  have s5 : Nat.Prime 0x1902d1157156e4898bc8bf32f7f53f01072704e12ee94b32ca653 := verifyPoint 194 0x164640d70c3d8c5c818e86115b932c9a7a1bfb45b166568dd788 0x90630902b59f907d608c613f0021297bd81ecabb887cd2eab83c s4 (by decide +kernel)
  have s6 : Nat.Prime 0xd8c6b9cda966eea964dadbaaf1bb45adbcb1c2a79638a558f0b4d53d := verifyPoint 209 0x1e73986d82e17c644a03965a9a777eeccbd065173984fa717e406248 0x715ddc09893439db43d05ad25dd527f51cbc07641756ea9e1ed265e5 s5 (by decide +kernel)
  have s7 : Nat.Prime 0xb4145bd9f42de77af00f2cde7b6db96e19ede84ab322d09d569873dc02c4fd4fe5 := verifyPoint 224 0x3d33823f8675f07b4be12e4f359238efe21403c9d08c349a2d995ed322efdba21a 0x98834f99f3867b04dd59dbd0b483238f4ccd95d095a528d1855a892f58a8918875 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xd378685cd25e67f4be27d210c3b1b9e0eb4ac48aec615d2b3653852deba84749eae3d := verifyPoint 264 0xb6bb7261ea568308d02c5825c289941df4516423215092f84806ee37de2f667a94400 0xc713600eb9cb5a67d1989339b2760470cbeae9fed6c919e73cfe4f93b846bb86aad65 s7 (by decide +kernel)
  have s9 : Nat.Prime 0x6cf564123d502ad9022cc69652bdb6bc213bf0da2052986aa74aab5f9f229f3ad7c4b98103d217 := verifyPoint 276 0x157981b050c784ed149943df9c6d495791edf37dd16f1862c8f7ab6c4d011b3fc26cbae4b02839 0x13b3eb9e568037cd7d7bdfbff2ba491c3c0be27199b85ec025d2cde9020413108a115b111a3997 s8 (by decide +kernel)
  have s10 : Nat.Prime 0x130a9e5e04010b8cee964d307333b1783e9ad6a6570718482aedb07b921cd554cee18cfd3a8ff5e405 := verifyPoint 311 0xf7e83862529034bd8f6afa467a1d3a531eabf3f50d94d23fede89ef6d0494839aa907ddebaf1c3cbe 0xa424d489eac23636d5764ae2745eae4a4ce66f008c459486ca78ad4a1dc3cffff16fa37776b840a50 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x4c2a797810042e33ba5934c1cccec5e0fa6b5a9963bb7e494da14ffb7dfdf2ae01721b8c4d2a3d43fd := verifyPoint 325 0x1ea8fce163494ada8ea8067862fe2a4020cd9cd8ad26dc2d556bb03fda0747aabdc107898fc879ff8e 0x3476d00fd3270c9fa08e72d30be5116c4ccf2f0765e83269e4119400989a703d6d5e5c6edd167b9a89 s10 (by decide +kernel)
  have s12 : Nat.Prime 0xa628ca64fa1119f1871de42f151cc50d4c4e8c4ba597c0a7f7c3df5e8821a97f9a03abd10d883775dcf703b7 := verifyPoint 327 0x9fb8a032f28799597da11aa7dece3df38365c64c47ee5ead87d4aae9d124a7d1a7997fcef6afdaeab4049bf6 0x6d8ca594c17061b7dc3098ed90e90fc24e19d73c1c6c3a329824a0f7cfedac7299cf7e4bac5f5ff0e8ea1002 s11 (by decide +kernel)
  have s13 : Nat.Prime 0x6e8cf5a0accc6ec5cd08a8383f48f32eb7fbe6a1b87d7597d0be81ee3c75970ac7644a002a1f6360a5f1cedfed01 := verifyPoint 352 0x0 0x6a303849fec39ce596a96bef43afa87554f71e95017011a00496e806f743f83ff605bdea8ee040354c8eccefb649 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x7c5e9454c265fc9e86a9bd3f473211948efb6375ef8d246da2f65796d09dc515da6d1579a3e227622392992375c0f := verifyPoint 367 0x7b524b2663a2e51504fccae24d16e52ec3067bdb6ee1434983744a5271a6ec03f40709c7d6037d08e411fd8efbda5 0x54f3a156afb963667594259cb07fbcba237758898c06bbb872894fad3efb3693da0b6eb1961aa1ae4e25cdf000e1c s13 (by decide +kernel)
  have s15 : Nat.Prime 0x84a0dc2e634ec2650d9b02d07aec64bf6c7a1510c47583d3c28bd4b8032677eb7191f5da7b6b4c6407309e3ec903fcd := verifyPoint 371 0x0 0xe3142b37f0c1e8675b573ae57503991c1bb756532bd82fd25d0c5692a78e97ee5d5e8662f9d08d52026d1317c2b96c s14 (by decide +kernel)
  have s16 : Nat.Prime 0x372a10545e4e7f524954d0278d1eda273d2357285a94f021a81b9451988adf678e4c7c8378981de3815eb2e86e74cdd6df4e2d := verifyPoint 380 0x3623cd16edf3c91fdbd683f6ffee6a4191460d7fc4c71fde0abacf3033a2e3f14409b0af62e3c234fba7a9f7ff5b856423eb44 0x28f5c29557207ac018ccd84adbfa3194dca9bcb9ce47d65bea6d99cdffa26b94cd0026d1123e6bd952e227bbe5d92502b3cdd0 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x157f12310067d2b94eb75ec5098bdfbe7e60ff7ca79c3dbafd84124bbe3a8690deaf84b6a8a426c1a06ddd2191d8e8f4cfb9f0d2a9 := verifyPoint 406 0x14b8a6f2bf5e9946eadd977476eca1a688ab887820193f142a535ff0555685571a1e38883ab25ec123a72db6d28c69dbd6ff64eda6 0x120f2030a01adc085f3ca86cc44fa70e03d85012e81b9ba303df963031afb0fe626280247584b275d92170ad5d68ca1953122b9787 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x1a9a51b344507c77f3ba4df837e069d4eec66a2d742d0b24f8dd01f9c89d58e32983708d8c3d3beb2f3a5790e84e68d39b855cfbd670b := verifyPoint 421 0x375373703f6f8808c9681a14a96c9ff414b5a66ea8461678cca6054bd3980c172d8a22c95b638eb222a8e4c151a1e239d242478c06ce 0x1615fcad266548f19a9078cf3a3e4b59f0871b88d64c26c7c3c882461fe63d555c2117ee9153ab8d1a9b5e81e29894585548330afcac9 s17 (by decide +kernel)
  have s19 : Nat.Prime 0x442b715b5f0e3ef3608d67cc0f2f0f31a3dc701479b36c8ebdb655126780bedf9f7e2d921157172a13fc26354143cd4c6299ab2e356241d := verifyPoint 433 0x232d9827de73fc4a1fe5f678cc0bae2fb48e0a2caeb871dd8e1fef864c2b0168c32a09a9230802291e6db4fad3dabeaac92f77fdfa5d8dd 0x9168653321699206b852b97322117e01c82fde0a07569be046392d821594c76ffd21eac92919fdb4cfeda79d4ef97b0815a9fcfe3cef91 s18 (by decide +kernel)
  have s20 : Nat.Prime 0x38ba9be2dea409a445a0e478c8c1b41799e194f815ffaf0e70010f9ee3f8a4b897a2b9382108d9faa50945ef3ea7e53bf2dd54e8cfd71f33079f := verifyPoint 443 0x8ef89e62775ee22327c8edf99634d584ff3d3159a497cea5c787ef0555ec90af934968a4ac14ac07e36fed843d917825eefda6b3553eef1eeda 0xc35d9b4efb050100ffb70f2e762848a0d7c32204d1b10ae7d4f9893ab5351f0017e199bcb00afdaaa73113add7473188714dfb467a02d357a8e s19 (by decide +kernel)
  have s21 : Nat.Prime 0x1a81e18ba33346f5952d2aaba861e33114661c082722fa8d9371bdeb18d2cfd0c2816d956151a5c6bbf26e70147928c8b7d2a4c33a6fe9f91ac4e823f := verifyPoint 462 0xbe3e74022123f462eac8df518eb5d1ef74e13e019d87593e63cfbd6e8c245a8c0568f40fd8dc0cee321bdb64fbb97452da4e295f85485d888faf9ced 0x18ac2ab602b87fa1460b7ebbd1c756c972faf4a9c99ba637620419752a00aad79dfa8f85936eae0b4b54de492fd1f843a31369fa2b9dcc25fa90707d5 s20 (by decide +kernel)
  have s22 : Nat.Prime 0x70771f199c250708e534ea12df219115b4345adef74c805bbd9b8d71000a2e8bbf2a13c6096568752f6a9f52e185bd84c74fc13b60c55e625b046b83fb60f := verifyPoint 481 0x24d2fb41fe8aee7bb71bcff2a4a4e7a062f1bfdac03d71b27232c4cf03866808a8a4f206af2df8842e26aead321efbdda1ad5c60098f99acb37a292bd297c 0x5ca67e3ebd496ea6356ebdec216a7f3db8f021aa804a34b39c72f986857b2b283d2ae8ddbfac671ccbc97195d798af219304418e1bccf95dbeac535337be3 s21 (by decide +kernel)
  have s23 : Nat.Prime 0x22da98ac3dad1520bc9970a91274acf0a2096827e0938e38fe602a9ad4a747ca0509049c30fb2f12b928162ccdf8b801bc05501250290378be3ed784b9cb00e197 := verifyPoint 499 0x18098ddb094605fae6048b6791dc62f5b2ec68fdac42ab558b17059f62e677244a860d543324bbac72cb50a4d1b63d85f66960c3f717dc608f3521be32933bbc37 0x7e1ee97ea9595a803cb1d2c652457e0dfa9056717933bf4e9de7ca943bce70c198b159c16a372aa0e27b7c32ce3dbacac917b6bc8fddc7d3da56bbeb24ca08316 s22 (by decide +kernel)
  have s24 : Nat.Prime 0x7971abf826e7159e1126a48d1c4e8a967498c6eaf282238e965714737cf6de23ead0b7477ebdb47efa515340c8fc88f1e8aa5a2369b6cbaf0fdb05c2105ab9492a69 := verifyPoint 518 0x413265df74be2ff388f4e144e32710894607bb487c6e912d534e1c72ed73cd8e99f25bccedc2ea2339667c366d0c5afd552a5f8ca6d9c76d55f918e9b61be61eb9d9 0x5568a29e6d0e0570c577540887a2015623a7e515b135e2f1030597e8f516ba6d6b4a0dbaeaf82fbf991618a0ee08810b087978f533c3d10a6534ba4cf35c8cd6580a s23 (by decide +kernel)
  have s25 : Nat.Prime 0x1a4237c837265edc466253c3903b4b6cdf8442257d0401325014ce9569b45b214002b82ae60d8765a4e3adce997e0f1c96bf2b41656d3e27b386333c9f3552b802d1bc370083 := verifyPoint 527 0x1a125f25caca316bedc57fa95ff44a8decedbb2e6aed6b85981f4da3efd3e0f0edac38d4115cd88a92c9beab85b797c92e67f4ebb7295f7da9cd9fd86aa61434967f7ea1135d 0x55788e5a61a88abba095148bdffb4f5406b79b672959b197259658222b8f300221af81e31fbe48513bfd691f12cba8060fe1f656a081f49315d294489745142332fe51a9ce5 s24 (by decide +kernel)
  have s26 : Nat.Prime 0xb536bb26e3dadb4734551ddbe7f3f7ce7f32c1cf07a30e8d259ad85008996b1fda3748537bd4879c502969d66114dfa0950b7f793939218aa325229c1ae31ce6babd52527aa21a3d3 := verifyPoint 557 0x54c1ee5ef2c9252f1fca86f8290944c2aadb6e61a5911c6a2ff407eb827dca993356a434d492ca6dd33762ece2afc0f1dd964db67bde91c88aa17402938a7e85d6379974ea998082d 0x7531135ea77ef64da3b4c24ba4b87a1e3e7f36aa0d1f120048baadd00151e14809c5ff44f81a32a61e983c7932b0644d75129466fb69adf4a0ffce48b46ff43a2bb1c490e2ff3d975 s25 (by decide +kernel)
  have s27 : Nat.Prime 0x660844f831a3261ee3733cc3e565d9b300967027b568cb1d71006373701781d4fb39c875214ef5776d502037155066ec2cba368e38a2534a4ef7bb4161d18441be70e35b639fbc285edbb := verifyPoint 580 0x342eadeafef257e8e38db41a401176e44fbf291fc91a2d77692cd33bbd422ec813145f4b42db683a2383ceb4f6706b5f5107cf83b2948ce005c57227ed2d21fd0013a1aed94f50a035521 0x4c474a6cab98e1905f934cbe318b1e6b3e925f3da6fbfd780256466cf79cfe2558488fb0902a41d6aca0824a89b5df7db27506dbef39561a614152bbcabad47541836f4b0bf32bb6527f5 s26 (by decide +kernel)
  have s28 : Nat.Prime 0x8c4b5ed54440546a78be738d5b6c0b5620ceda36997017487b6088beba205284d96f73a10db6b536a03997bae9455b5ecce299c44f06199d0ad10dd049c89c6127abd8d15ddcf3cc2ebeaf := verifyPoint 595 0x894abe5ea575b80246c54533a253aeebf976f8c4157cb872366440ca53da8a8681642b5676857ee084c8eef7717ed37fa7a923b9a728406eb6048e2c64a2cec10dab7c0612c5068aa19fb4 0x47fd1ce9658cd44be7eb3368bcd83e4c00c87eaf4c2f60753abcebe022db2eafb2ba0638d4c906ba1074b99c8ca28f0f0e1a9f1bc87f6b5650f113b0c28350dcabee70a03a2b1f090546a3 s27 (by decide +kernel)
  have s29 : Nat.Prime 0x7a85cdaab3ca4748f9016175a624985980886e41b959cc9170a193044317fcd8ddcd4da519b43fbc329c0eef4ab18ff20b1e5123754410be8f2754dc8803bb7b1fb18d5e6a2d0ac55215a421759 := verifyPoint 600 0x54aace35c12389bcb4b19dbc95a29221c5ae6afd8bb5ff14d62376458adfb8135d3497d7ac86bb66fa2e6619d8b2b1e0380e6a5c651c39f078390a9d555dd40221f1aa5e6e07b2137d3b72f0b37 0x2024ec9412d95e7a27cc065910f87a60698019c2abc9908c4ff2157153eacce459fcc8310468bb47142d74bade4f869d2092ae86a3926578679226c3db1de0d5cb2cefb855103092f5599651d40 s28 (by decide +kernel)
  have s30 : Nat.Prime 0xb3064c6a156a06271397e0b58d85f61c3cc2b8ac27f1c21c1da491c6a901c77aa71c481cc5fe036438514b4ce85255397a309201c60eb520b42fc2acbbbe4e71c97a2a9f6fbf122e2ec0107e3a23dea1 := verifyPoint 619 0xa53b6d8508a760716f2e863584f660c2df63a4b3f9bbb31cfdf1d9516d1aead9012e7bafdb56efe24f3f3a813b8b54d9cfb1c244a184b6282b8d6a86406460c0d80bf29b19c6ef5c56494151d8098dc2 0x2c85634182b7d16fe8c3d8473f9fede55fb5da156774b1475cdaa487f783ac8b47c47c4455a6ad6c87a67e9cd3568c1daa0e26ba121a6479e46f1f40d4d6bceabfc81e3faf5a0cfbb3b7df6a921bccae s29 (by decide +kernel)
  have s31 : Nat.Prime 0x2cc1931a855a8189c4e5f82d63617d870f30ae2b09fc708707692471aa4071dea9c71207317f80d8e4ee634816ec9fb3dea5562ea2cb35369efb05f1c9dd3bcd93e27ab69fccd07078597989f06922831 := verifyPoint 640 0x2cb4bc7e8e52cd1abd02d93623a3175103402bb5eb760d2949aebaef8485830cbbab254fab1d57dfcecc8325b71fa253393102e3437fae38d52d4bd52872ef304e214ebeb9f6407bba81b883cce54f5f2 0x17abbf2fd70796d01a898d5d71af3109294f9627ad3a2fab7facdb39f9234837a65fced0db27a6316c86f4505e303ee207509d09ba78fbe1008a55e794fe6f4d118a0ed4f920a3a2d168eed547b394c02 s30 (by decide +kernel)
  have s32 : Nat.Prime 0x2fba6ddf48358423eaf93da866faf6dd0732e9bbe5a633fffee71fdd368eb96e730d4a39abc8f8674efd0b8868e640e724582b21e3e7d66d82461485005968dc4e2708c87eeabe67953bb652fac50037415 := verifyPoint 642 0x0 0x1d4df3d5ad340f6d4deabb49e7b28a81e234f3bb5eac5a195f2ca20fb908ada1932121fdb03a5b489e9de718a3a9660c430581807be841ec11fc23262d35e3864920c82c6dfc71c087ed361e3b6b1f3987 s31 (by decide +kernel)
  have s33 : Nat.Prime 0xbee9b77d20d6108fabe4f6a19bebdb741ccba6ef9698cffffb9c7f74da3ae5b9cc3528e6af23e19d42d90791b5ce48c08a3a8cdc124d16b34e07cca8619a491f77738bd789eff15c45e25e846d11451f079 := verifyPoint 650 0x5fa2e61e921c4fbc949583c55a40c3f7c21bf1f53905ba1c4c46edc83196d0c638380e12bcee2c41c50f31cdacdcc4305b3438da9f3b06a9951ace2d864234e0b26c7016d609beed0224b95046507bf21b9 0x9600efb4fdfd0b3491cc9c5ebdb8c385112640ca29d139b16a5d9b8cf633060fb3c1fefb63bf14a29f10187a38cc138c0c630d3f648052db59ae11b41bbb06bd58d5268f8e510ad11b9db479584aed12fb5 s32 (by decide +kernel)
  have s34 : Nat.Prime 0x2fba6ddf48358423eaf93da866faf6dd0732e9bbe5a633fffee71fdd368eb96e730d4a39abc8f867518cf75a6175d27c87ef323b232e46e57183d43ae3ef04ddfc525642000000000000000000000000007f := verifyPoint 652 0x1f7dab98e19fcb39a76ad0e9bddfec3be102bd75a2bf5be8191123cf2e2ded9fcebf8eaaf6a132714931034d06bdccaeb8d276ebb0ee88c0d829b6b2d1940f47b1de97c01e67db2b829287d0f5299da15c5f 0x27965a32fabf5d23907932e009c8d9f960367117621598dbd18a9ff9178eb2383ba42f4a7b6ab7a368d80ea416d8321b86dbfc975aef50c5b256bd2c9ef459bebbd9e49f7aeef9f10fc4a2e97229af8272f5 s33 (by decide +kernel)
  exact ⟨127, by decide, by decide, s34⟩

private theorem ml28027 : Nat.Prime 0x6d7b := certify 2 (factor 1 ml173 (factor 4 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml109303 : Nat.Prime 0x1aaf7 := certify 3 (factor 1 ml18217 (factor 1 ml3 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml22273 : Nat.Prime 0x5701 := certify 5 (factor 1 ml29 (factor 1 ml3 (factor 8 ml2 noFactors))) (by decide +kernel)

private theorem ml222731 : Nat.Prime 0x3660b := certify 6 (factor 1 ml22273 (factor 1 ml5 (factor 1 ml2 noFactors))) (by decide +kernel)

private theorem ml445463 : Nat.Prime 0x6cc17 := certify 5 (factor 1 ml222731 (factor 1 ml2 noFactors)) (by decide +kernel)

private theorem ml2729294052067607 : Nat.Prime 0x9b2474a760917 := certify 5 (factor 1 ml445463 (factor 1 ml109303 (factor 1 ml28027 (factor 1 ml2 noFactors)))) (by decide +kernel)

private theorem ml76638576982058404561 : Nat.Prime 0x42792ebb773050ad1 := certify 14 (factor 1 ml2729294052067607 (factor 1 ml13 (factor 1 ml5 (factor 3 ml3 (factor 4 ml2 noFactors))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
private theorem shift120 : ∃ r : ℕ, 1 ≤ r ∧ r < (120+1)^2 ∧ (Nat.factorial 120 + r).Prime := by
  have s0 : Nat.Prime 0x4ab9c62b6872b96bb3fa4f3565bd := verifyPoint 67 0x0 0x2f0a62ef22326b98ac06432ef126 ml76638576982058404561 (by decide +kernel)
  have s1 : Nat.Prime 0x8a6d8abfb4e2d27c4d1b5d4f793cf287935 := verifyPoint 111 0x0 0x4c1bcde2099bfecac7825cbca380b263351 s0 (by decide +kernel)
  have s2 : Nat.Prime 0x6c29e7d21b4edb87b0227619920bed935d8bb5d := verifyPoint 140 0x55273d3d7abd26d4c494d38036d0595ddcdbb 0x4ccd6873c6c4ba20a7fda8aca173e8292107bed s1 (by decide +kernel)
  have s3 : Nat.Prime 0x6a6080717fe7937d64c6da25b6d1765ba24a6fdc57641df31 := verifyPoint 155 0x182b609ac4b37e5cf9f0560a86944f7b5174a3b0e80d675f6 0x44dd6b41e9ba1952abec46709668adbd72e6ba53c0b08108d s2 (by decide +kernel)
  have s4 : Nat.Prime 0x38fa09c334ac69159646acb991bfd28d87cbf06140326331022ea41 := verifyPoint 195 0x0 0x2ab79f9025b7d32c0f846dedb92a46b94322fc0ac7e41206b920d91 s3 (by decide +kernel)
  have s5 : Nat.Prime 0x2647fe8f2763d69a80f77c0cadecb44054bda7ad2792772a8ee6428fb := verifyPoint 218 0x0 0x1d3a37c20691e6e4a41c162dac3c9f44c4fb48cd13d8bc056b75a6f66 s4 (by decide +kernel)
  have s6 : Nat.Prime 0x323e7e1be3b309aac944d2d0a446b834bd4f6b5c2be454bc22392efcb7 := verifyPoint 226 0x0 0x17bc170b23d33eeb99a1ce1d7f41558725ce25760f88602fcfd0fb1f4a s5 (by decide +kernel)
  have s7 : Nat.Prime 0x49fd1fecc68bffcb8ecd77f2c15f9f6b830fb4d3792ed467e7bb16c820207c679 := verifyPoint 230 0x1afea75a357ec19adee7408577dc0fd7e5480b859670a41405ceb5702f30ad364 0xaa76d347d0deba98c3534159dbb1a634cd10b0f6740e3d99aa3dab49745b53c6 s6 (by decide +kernel)
  have s8 : Nat.Prime 0xc59fc28b92adaa022a4c61b954eb095ae79d7f87b4e47f695f49d72e1a23b8b665999d361723 := verifyPoint 259 0x5edf8f766319d37b4d8217d2382b629753d98c85dd19c06c744b88410872f6a41bf9ecc2b7a8 0x53d1cf11a6c8f76062a69b053c4476b2fa345c68604e0d04e3308e78324e0f33b715b4a7a9f s7 (by decide +kernel)
  have s9 : Nat.Prime 0x83593b7f9f7c340141e875a87b7859defef63e29563f837becbbf5f4976ebff6adf24b5e46ef7c0a7 := verifyPoint 304 0x815c20df945989d8fff2fa0b00bd0975798e3d153597bc55dbfd62fedfb122a2419ae7498a89fe87c 0x50445c39650c2b091262a1c752a7ed4fc0055bded782d92443bf6fff19be922a41092cd5d40eecda s8 (by decide +kernel)
  have s10 : Nat.Prime 0x1e6a4f5265a54d440367cec30b39db5629631c31a91d39798257004ccf313bfbc85c65daae353a86f0e728f54d := verifyPoint 324 0x27c4f30602f241a7ff145e0d4ed7372cc0e00b2c7fbc1849efe3881a16238e74e14bc563a48dc983101a3d31d 0x14a02b498bc8b6dc5f01ee5de7e99af619ef7624e0e70ac97438ef4f9ad029462a60dae904aabbffa0ea8e82e2 s9 (by decide +kernel)
  have s11 : Nat.Prime 0x79a93d49969535100d9f3b0c2ce76d58a58c70c6a474fbdc31a386823ce882851380cf8e23f95588d7f88a7347 := verifyPoint 357 0x0 0x48342c19290543d3b7ab41bd85c176ea305ae59142b49e75271935bd3d3a41233643ee77aa5c3e56229042be84 s10 (by decide +kernel)
  have s12 : Nat.Prime 0x27fce0bd6266edaf55423093e9f856e02d75af874248d54f02a32600d6a315eb972869551bd38b3f1f673addc3e6ffd := verifyPoint 359 0x2360fd4d18f937a746a703742702ceb77e81263f0b278aeccf61ff46e77fd8c40ffdae5bb39a0c7f09177d1a1749a16 0x18fd36636e24702131257799ac7016acf6d03d2ae53b7e4e80339ba6240223ba86aab26f2e804e9d8aa8452ccfb9f78 s11 (by decide +kernel)
  have s13 : Nat.Prime 0xc5849417748d69088ca170f29d2f291e508bcd839ae8c1a0ccb048fd7c20e6bfe46da5bf400e032fe54b52c7a5e97aa6a3 := verifyPoint 378 0x55b78644884abe74bbaa248583909653342a4b2725134a00896ed25038334aab6d3f729daa029ffd81ce0fae8b31090c64 0xb9aab2584fc6b088c7cc96aa76b13696ce4f87f884e29d4285584f88886deae181b34202aefbabce054e3c5176e5a9eab2 s12 (by decide +kernel)
  have s14 : Nat.Prime 0x539fc8f4046d9ade016c9d660a7be285446f4963e1f49f32b26da7b39f7b80fc40f4a37497ff276a33f9c5354800019ae6da13d := verifyPoint 392 0x0 0x27da2a078909fd8117e13a9b0f3cbff519c47b0f73fe5ac35adb47a9250ea585221dd30d3ad14410e778a348a836faeb8c0ab68 s13 (by decide +kernel)
  have s15 : Nat.Prime 0xa44ef3d774b35b4a34cc69437e996a13d976a93340f7a4cc9c95c533fbf67bf50a4761900d739cceb0490fec67c5ca5a00eff3ee3 := verifyPoint 411 0x718f2f6a6a64c82fe462893f581926654e04ef9c3721a1fc0a3631b0cc5e6dfbeaed5eb08d4fd066109fe52e063e8442ff7e2398d 0x61e57fad1f308bcc15cbf0c2cb5daf79dc9bb69cdf33b0e864b8bc1b0783a200d3a146da554b035718e8e97759c83cd9057843605 s14 (by decide +kernel)
  have s16 : Nat.Prime 0x8ce91de41ffafe1fefcf46bce028f241df7ac07f7694f4fcd1c03d0d506cdc64f2595e97df6b8c637e5fc8d204709c2bd2568e7fa06c6d := verifyPoint 420 0x51796cbbb4ccfec6ff5d059c8983555f40732acce4fdabfacbe87c23f0b3c26e6d36fe51f4af85d4c73088b6951c9046c829870af14cec 0x3080760cb95343109c431e0039fb93dfb15070bf398e38a4de9e90af37462604e24447aa1b206b75bddbc1b1bf76823dc8bec867579138 s15 (by decide +kernel)
  have s17 : Nat.Prime 0x32350097334efeba44690f539a8f8d8b7f0c6eb19d930926e97c159209de136fe50f14866496749bf9faecb00d868c076032362ead33e4a8efe2ccc0ef008b6cdd := verifyPoint 440 0x2ac4220c0a752b4ceffc4f0fc733ebca3ee5e8a576ffe91e983a80bef4744f6d9d75d7316c00bd57e63e8492358d68a07060d3f2c5ea26f5229c684783a0af6989 0x2fe416f08c6f9638eb40e8c911aa2f8aa6eeecbc4047517226e25b9627b8be9ac53d187c411eb012ccd33b20ad6e57e8ea7c603bbddf4f15438a8434355caa9f19 s16 (by decide +kernel)
  have s18 : Nat.Prime 0x1f3f5e41c10fede0dc35f4f1236959a73469504d67589eee8c130f3c5c3c6ce9dd4658abd519d46821aa11e63f72c9a8080924fc41049b1a15a7b7fe378ab5d3f59f543d6d55 := verifyPoint 518 0x1cbdc585eb460ec5eb0a5e98a6296dc9a5a59e5ec622003dfbdb002b350b8e8ae515679a0d48abb2af4c39819f9aff9f8565cefca6d62a08b40ec4345ef7ba7a623247b3a0b3 0x512aa22274cc37b5f1bc01f5422a7e944f2410e083441b2332291ba447be4f8be3e64006c24b8e4dded172b75022fcd2a4872fb4da5d0ffe888b406458700a2d34f12c68f7f s17 (by decide +kernel)
  have s19 : Nat.Prime 0x4140b279524d4f534e850827927f6c7f16968ba83a7007d844286152ff79f23d9c630994e231aec60784fe016fae89517318685c878215653835a11580788294e0ebcc17246deadb5 := verifyPoint 557 0x19782e8fdca9503edd6aaa8efd31522381b62fa18b86d0381d72a56343f3041f6f9de0682a34c955809e4a8becd56414fe9abaf39ff2da986485a908e810618383e158a2e1c5332dd 0x7865f3276db3466d165c96f2b825b776c655049fbea10485bc326ad1a512630b853ec1c8ce975c3a1df2bc92a4815523b102df2e2da9b127feba27276b17cafd30a9aebc3d9c360a s18 (by decide +kernel)
  have s20 : Nat.Prime 0x165f6380a9d915f0d624d4e6f045a3b79b5fdd9013a5e85fff7c56efb192e6ebc5ee3acb088634706e3a13f25daf3aaa5fb81f8bb87db13b8d35cb7b9ad80a480e46986ef00000000000000000000000000083 := verifyPoint 579 0xae675fb18aadc59babec896729c0a4698f0a2daf2f12dc4bc98752de81513a0a6763ff5b6f4ba72604d07ce4108080cbf5d72a2f634a5f16f0d9b18b940a824d20b4f0d3f8d59ff82031256de488d3ce52310 0x66a147e57bb89486ee3067820dac18bcb410e012531a0989be7e5cd040024e8d22f3947d7c0f18936e3c164719c3dbe01bfa3347b925294f598df6465cdb64e551f1752220d2c0424a3f13ad617ff2494f824 s19 (by decide +kernel)
  exact ⟨131, by decide, by decide, s20⟩

private theorem block1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 10) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift1 | exact shift2 | exact shift3 | exact shift4 | exact shift5 | exact shift6 | exact shift7 | exact shift8 | exact shift9 | exact shift10

private theorem block11 (n : ℕ) (hlo : 11 ≤ n) (hhi : n ≤ 20) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift11 | exact shift12 | exact shift13 | exact shift14 | exact shift15 | exact shift16 | exact shift17 | exact shift18 | exact shift19 | exact shift20

private theorem block21 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 30) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift21 | exact shift22 | exact shift23 | exact shift24 | exact shift25 | exact shift26 | exact shift27 | exact shift28 | exact shift29 | exact shift30

private theorem block31 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 40) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift31 | exact shift32 | exact shift33 | exact shift34 | exact shift35 | exact shift36 | exact shift37 | exact shift38 | exact shift39 | exact shift40

private theorem block41 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 50) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift41 | exact shift42 | exact shift43 | exact shift44 | exact shift45 | exact shift46 | exact shift47 | exact shift48 | exact shift49 | exact shift50

private theorem block51 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 60) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift51 | exact shift52 | exact shift53 | exact shift54 | exact shift55 | exact shift56 | exact shift57 | exact shift58 | exact shift59 | exact shift60

private theorem block61 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 70) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift61 | exact shift62 | exact shift63 | exact shift64 | exact shift65 | exact shift66 | exact shift67 | exact shift68 | exact shift69 | exact shift70

private theorem block71 (n : ℕ) (hlo : 71 ≤ n) (hhi : n ≤ 80) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift71 | exact shift72 | exact shift73 | exact shift74 | exact shift75 | exact shift76 | exact shift77 | exact shift78 | exact shift79 | exact shift80

private theorem block81 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 90) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift81 | exact shift82 | exact shift83 | exact shift84 | exact shift85 | exact shift86 | exact shift87 | exact shift88 | exact shift89 | exact shift90

private theorem block91 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 100) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift91 | exact shift92 | exact shift93 | exact shift94 | exact shift95 | exact shift96 | exact shift97 | exact shift98 | exact shift99 | exact shift100

private theorem block101 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 110) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift101 | exact shift102 | exact shift103 | exact shift104 | exact shift105 | exact shift106 | exact shift107 | exact shift108 | exact shift109 | exact shift110

private theorem block111 (n : ℕ) (hlo : 111 ≤ n) (hhi : n ≤ 120) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  interval_cases n <;> first | exact shift111 | exact shift112 | exact shift113 | exact shift114 | exact shift115 | exact shift116 | exact shift117 | exact shift118 | exact shift119 | exact shift120

theorem initial (n : ℕ) (h : 1 ≤ n) (hh : n ≤ 120) :
    ∃ r : ℕ, 1 ≤ r ∧ r < (n+1)^2 ∧ (n.factorial + r).Prime := by
  by_cases h1 : n ≤ 10
  · exact block1 n (by omega) h1
  by_cases h11 : n ≤ 20
  · exact block11 n (by omega) h11
  by_cases h21 : n ≤ 30
  · exact block21 n (by omega) h21
  by_cases h31 : n ≤ 40
  · exact block31 n (by omega) h31
  by_cases h41 : n ≤ 50
  · exact block41 n (by omega) h41
  by_cases h51 : n ≤ 60
  · exact block51 n (by omega) h51
  by_cases h61 : n ≤ 70
  · exact block61 n (by omega) h61
  by_cases h71 : n ≤ 80
  · exact block71 n (by omega) h71
  by_cases h81 : n ≤ 90
  · exact block81 n (by omega) h81
  by_cases h91 : n ≤ 100
  · exact block91 n (by omega) h91
  by_cases h101 : n ≤ 110
  · exact block101 n (by omega) h101
  exact block111 n (by omega) hh

end FactorialIntervals
theorem tail_bound (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 120 < n) :
    a n < (n+1)^2 := by
  let N := n.factorial
  let L := (n+1)^2 - 1
  let K := max L (99 * N.sqrt / 100)
  have h := window_lower_bound N L K n (Nat.factorial_pos n) (le_max_left _ _)
    (h₁ n hn) (h₂ n hn)
  let P := (Icc 1 L).filter fun r => (N+r).Prime
  have hP : 0 < P.card := by
    by_contra! hc
    change Nat.primeCounting L < 4*n*P.card at h
    rw [Nat.eq_zero_of_le_zero hc, mul_zero] at h
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hP
  obtain ⟨hr,hp⟩ := mem_filter.mp hr
  obtain ⟨hr1,hrL⟩ := mem_Icc.mp hr
  apply below_of_shift hr1 _ hp
  unfold L at hrL
  omega

theorem main : H1 → H2 → OMA.R_oeis_a033932_R1.H2 := by
  intro h₁ h₂ n ha hsq _
  by_cases ht : 120 < n
  · exact False.elim ((tail_bound h₁ h₂ n ht).not_ge hsq)
  by_cases hzero : n = 0
  · subst n
    have h : a 0 ≤ 1 := Nat.sInf_le
      (s := {m : ℕ | 1 ≤ m ∧ ((0 : ℕ).factorial+m).Prime})
      (show 1 ∈ {m : ℕ | 1 ≤ m ∧ ((0 : ℕ).factorial+m).Prime} from ⟨le_rfl, by decide⟩)
    omega
  obtain ⟨r,hr,hs,hp⟩ := FactorialIntervals.initial n (by omega) (by omega)
  exact False.elim ((below_of_shift hr hs hp).not_ge hsq)

end OMA.R_oeis_a033932_R1_H2_R1
