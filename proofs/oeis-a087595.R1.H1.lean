import OMAReductions.R_oeis_a087595_R1

/-!
## A087595, n = 9..100

Witness for each n: p = A * 10^k + 1 with a small A. Its digits are 1, k-1 zeros, then the digits of A,
so dd p = C * 10^(k-1) + 1 as well. Both are certified prime by a Pocklington/BLS check with the
fully factored part 2^i * 5^j of N - 1 (here F^3 > N, in fact F^2 > N).

The kernel certificate verifier (powMod, factor lists, certify) is copied from the accepted
proofs/oeis-a103795.R1.H2.R1.H1.lean, which credits reductions/oeis-a103795.R1.H2.R1.lean,
reductions/oeis-a033919.R1.H1.R1.lean and proofs/oeis-a380475.lean.
-/

namespace A087595W
open OMA.S_oeis_a087595

theorem factor_dvd_prime_sub_one {n f a : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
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
theorem prime_of_factor_bound {n f : ℕ} (hn : 2 ≤ n) (hfpos : 0 < f)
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
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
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

def powMod (a n e : ℕ) : ℕ := powModAux 1152 a n e

theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 1152) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 1152 e he

def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qe => qe.1 ^ qe.2).prod

def PrimeFactors (factors : List (ℕ × ℕ)) : Prop :=
  ∀ qe ∈ factors, (qe : ℕ × ℕ).1.Prime

theorem noFactors : PrimeFactors [] := by simp [PrimeFactors]

theorem factor (e : ℕ) {q : ℕ} {fs : List (ℕ × ℕ)}
    (hq : q.Prime) (hf : PrimeFactors fs) : PrimeFactors ((q, e) :: fs) := by
  intro qe hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hq
  · exact hf _ hm

theorem factor_mem_of_prime_dvd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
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

def checkCertificate (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let f := factorProduct fs
  let r := (n - 1) / f
  let d := (r % f) ^ 2 - 4 * (r / f)
  decide (2 ≤ n ∧ n < 2 ^ 1152 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 1152 := (Nat.sub_le n 1).trans_lt hbound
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
theorem p2 : Nat.Prime 2 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num

theorem good (n : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, x < 10) (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (hlen : L.length = n) (hp : (Nat.ofDigits 10 L).Prime)
    (hd : (Nat.ofDigits 10
      (List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) L L.tail)).Prime) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime := by
  refine ⟨Nat.ofDigits 10 L, hp, ?_, ?_⟩
  · rw [Nat.digits_ofDigits 10 (by norm_num) L hL hlast, hlen]
  · unfold dd
    rw [Nat.digits_ofDigits 10 (by norm_num) L hL hlast]
    exact hd

theorem w9 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 9 ∧ (dd p).Prime :=
  good 9 ([1] ++ List.replicate 5 0 ++ [4, 2, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 8 p2 (factor 6 p5 noFactors)) (by decide +kernel))
    (certify 15 (factor 7 p2 (factor 5 p5 noFactors)) (by decide +kernel))

theorem w10 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 10 ∧ (dd p).Prime :=
  good 10 ([1] ++ List.replicate 8 0 ++ [6]) (by decide) (by decide) rfl
    (certify 19 (factor 10 p2 (factor 9 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 9 p2 (factor 8 p5 noFactors)) (by decide +kernel))

theorem w11 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 11 ∧ (dd p).Prime :=
  good 11 ([1] ++ List.replicate 8 0 ++ [5, 7]) (by decide) (by decide) rfl
    (certify 7 (factor 9 p2 (factor 11 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 8 p2 (factor 10 p5 noFactors)) (by decide +kernel))

theorem w12 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 12 ∧ (dd p).Prime :=
  good 12 ([1] ++ List.replicate 8 0 ++ [3, 1, 2]) (by decide) (by decide) rfl
    (certify 11 (factor 9 p2 (factor 9 p5 noFactors)) (by decide +kernel))
    (certify 23 (factor 8 p2 (factor 8 p5 noFactors)) (by decide +kernel))

theorem w13 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 13 ∧ (dd p).Prime :=
  good 13 ([1] ++ List.replicate 9 0 ++ [8, 9, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 11 p2 (factor 10 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 10 p2 (factor 9 p5 noFactors)) (by decide +kernel))

theorem w14 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 14 ∧ (dd p).Prime :=
  good 14 ([1] ++ List.replicate 10 0 ++ [1, 7, 1]) (by decide) (by decide) rfl
    (certify 11 (factor 11 p2 (factor 11 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 10 p2 (factor 10 p5 noFactors)) (by decide +kernel))

theorem w15 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 15 ∧ (dd p).Prime :=
  good 15 ([1] ++ List.replicate 11 0 ++ [4, 9, 2]) (by decide) (by decide) rfl
    (certify 23 (factor 13 p2 (factor 12 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 12 p2 (factor 11 p5 noFactors)) (by decide +kernel))

theorem w16 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 16 ∧ (dd p).Prime :=
  good 16 ([1] ++ List.replicate 12 0 ++ [4, 7, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 14 p2 (factor 13 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 13 p2 (factor 12 p5 noFactors)) (by decide +kernel))

theorem w17 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 17 ∧ (dd p).Prime :=
  good 17 ([1] ++ List.replicate 14 0 ++ [9, 6]) (by decide) (by decide) rfl
    (certify 19 (factor 15 p2 (factor 15 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 14 p2 (factor 14 p5 noFactors)) (by decide +kernel))

theorem w18 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 18 ∧ (dd p).Prime :=
  good 18 ([1] ++ List.replicate 14 0 ++ [8, 4, 4]) (by decide) (by decide) rfl
    (certify 3 (factor 21 p2 (factor 15 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 18 p2 (factor 14 p5 noFactors)) (by decide +kernel))

theorem w19 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 19 ∧ (dd p).Prime :=
  good 19 ([1] ++ List.replicate 15 0 ++ [2, 3, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 19 p2 (factor 16 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 19 p2 (factor 15 p5 noFactors)) (by decide +kernel))

theorem w20 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 20 ∧ (dd p).Prime :=
  good 20 ([1] ++ List.replicate 17 0 ++ [9, 3]) (by decide) (by decide) rfl
    (certify 7 (factor 18 p2 (factor 18 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 17 p2 (factor 17 p5 noFactors)) (by decide +kernel))

theorem w21 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 21 ∧ (dd p).Prime :=
  good 21 ([1] ++ List.replicate 17 0 ++ [4, 4, 1]) (by decide) (by decide) rfl
    (certify 7 (factor 22 p2 (factor 18 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 21 p2 (factor 17 p5 noFactors)) (by decide +kernel))

theorem w22 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 22 ∧ (dd p).Prime :=
  good 22 ([1] ++ List.replicate 18 0 ++ [9, 1, 3]) (by decide) (by decide) rfl
    (certify 3 (factor 19 p2 (factor 19 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 18 p2 (factor 18 p5 noFactors)) (by decide +kernel))

theorem w23 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 23 ∧ (dd p).Prime :=
  good 23 ([1] ++ List.replicate 18 0 ++ [8, 6, 9, 1]) (by decide) (by decide) rfl
    (certify 22 (factor 23 p2 (factor 19 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 21 p2 (factor 18 p5 noFactors)) (by decide +kernel))

theorem w24 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 24 ∧ (dd p).Prime :=
  good 24 ([1] ++ List.replicate 21 0 ++ [8, 7]) (by decide) (by decide) rfl
    (certify 7 (factor 23 p2 (factor 22 p5 noFactors)) (by decide +kernel))
    (certify 17 (factor 22 p2 (factor 21 p5 noFactors)) (by decide +kernel))

theorem w25 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 25 ∧ (dd p).Prime :=
  good 25 ([1] ++ List.replicate 21 0 ++ [6, 2, 5]) (by decide) (by decide) rfl
    (certify 3 (factor 23 p2 (factor 22 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 22 p2 (factor 21 p5 noFactors)) (by decide +kernel))

theorem w26 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 26 ∧ (dd p).Prime :=
  good 26 ([1] ++ List.replicate 22 0 ++ [1, 7, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 23 p2 (factor 23 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 22 p2 (factor 22 p5 noFactors)) (by decide +kernel))

theorem w27 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 27 ∧ (dd p).Prime :=
  good 27 ([1] ++ List.replicate 23 0 ++ [4, 3, 2]) (by decide) (by decide) rfl
    (certify 17 (factor 25 p2 (factor 24 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 24 p2 (factor 23 p5 noFactors)) (by decide +kernel))

theorem w28 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 28 ∧ (dd p).Prime :=
  good 28 ([1] ++ List.replicate 24 0 ++ [2, 7, 1]) (by decide) (by decide) rfl
    (certify 6 (factor 27 p2 (factor 25 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 26 p2 (factor 24 p5 noFactors)) (by decide +kernel))

theorem w29 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 29 ∧ (dd p).Prime :=
  good 29 ([1] ++ List.replicate 25 0 ++ [9, 4, 6]) (by decide) (by decide) rfl
    (certify 3 (factor 26 p2 (factor 26 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 25 p2 (factor 25 p5 noFactors)) (by decide +kernel))

theorem w30 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 30 ∧ (dd p).Prime :=
  good 30 ([1] ++ List.replicate 26 0 ++ [6, 0, 3]) (by decide) (by decide) rfl
    (certify 7 (factor 28 p2 (factor 27 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 27 p2 (factor 26 p5 noFactors)) (by decide +kernel))

theorem w31 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 31 ∧ (dd p).Prime :=
  good 31 ([1] ++ List.replicate 28 0 ++ [3, 3]) (by decide) (by decide) rfl
    (certify 14 (factor 29 p2 (factor 29 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 28 p2 (factor 28 p5 noFactors)) (by decide +kernel))

theorem w32 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 32 ∧ (dd p).Prime :=
  good 32 ([1] ++ List.replicate 29 0 ++ [3, 6]) (by decide) (by decide) rfl
    (certify 17 (factor 30 p2 (factor 30 p5 noFactors)) (by decide +kernel))
    (certify 14 (factor 29 p2 (factor 29 p5 noFactors)) (by decide +kernel))

theorem w33 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 33 ∧ (dd p).Prime :=
  good 33 ([1] ++ List.replicate 29 0 ++ [8, 4, 3]) (by decide) (by decide) rfl
    (certify 7 (factor 32 p2 (factor 30 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 31 p2 (factor 29 p5 noFactors)) (by decide +kernel))

theorem w34 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 34 ∧ (dd p).Prime :=
  good 34 ([1] ++ List.replicate 30 0 ++ [8, 4, 7]) (by decide) (by decide) rfl
    (certify 3 (factor 33 p2 (factor 31 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 32 p2 (factor 30 p5 noFactors)) (by decide +kernel))

theorem w35 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 35 ∧ (dd p).Prime :=
  good 35 ([1] ++ List.replicate 31 0 ++ [8, 6, 1]) (by decide) (by decide) rfl
    (certify 19 (factor 35 p2 (factor 32 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 35 p2 (factor 31 p5 noFactors)) (by decide +kernel))

theorem w36 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 36 ∧ (dd p).Prime :=
  good 36 ([1] ++ List.replicate 32 0 ++ [1, 0, 2]) (by decide) (by decide) rfl
    (certify 7 (factor 33 p2 (factor 33 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 32 p2 (factor 32 p5 noFactors)) (by decide +kernel))

theorem w37 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 37 ∧ (dd p).Prime :=
  good 37 ([1] ++ List.replicate 32 0 ++ [2, 9, 3, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 36 p2 (factor 33 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 35 p2 (factor 32 p5 noFactors)) (by decide +kernel))

theorem w38 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 38 ∧ (dd p).Prime :=
  good 38 ([1] ++ List.replicate 33 0 ++ [3, 4, 5, 1]) (by decide) (by decide) rfl
    (certify 6 (factor 34 p2 (factor 34 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 33 p2 (factor 33 p5 noFactors)) (by decide +kernel))

theorem w39 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 39 ∧ (dd p).Prime :=
  good 39 ([1] ++ List.replicate 34 0 ++ [1, 3, 2, 4]) (by decide) (by decide) rfl
    (certify 3 (factor 35 p2 (factor 35 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 34 p2 (factor 34 p5 noFactors)) (by decide +kernel))

theorem w40 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 40 ∧ (dd p).Prime :=
  good 40 ([1] ++ List.replicate 35 0 ++ [3, 9, 5, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 36 p2 (factor 36 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 35 p2 (factor 35 p5 noFactors)) (by decide +kernel))

theorem w41 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 41 ∧ (dd p).Prime :=
  good 41 ([1] ++ List.replicate 36 0 ++ [9, 5, 5, 3]) (by decide) (by decide) rfl
    (certify 6 (factor 37 p2 (factor 37 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 36 p2 (factor 36 p5 noFactors)) (by decide +kernel))

theorem w42 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 42 ∧ (dd p).Prime :=
  good 42 ([1] ++ List.replicate 37 0 ++ [2, 6, 2, 2]) (by decide) (by decide) rfl
    (certify 7 (factor 39 p2 (factor 38 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 38 p2 (factor 37 p5 noFactors)) (by decide +kernel))

theorem w43 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 43 ∧ (dd p).Prime :=
  good 43 ([1] ++ List.replicate 38 0 ++ [8, 8, 4, 1]) (by decide) (by decide) rfl
    (certify 23 (factor 43 p2 (factor 39 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 42 p2 (factor 38 p5 noFactors)) (by decide +kernel))

theorem w44 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 44 ∧ (dd p).Prime :=
  good 44 ([1] ++ List.replicate 39 0 ++ [2, 9, 0, 1]) (by decide) (by decide) rfl
    (certify 17 (factor 42 p2 (factor 40 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 41 p2 (factor 39 p5 noFactors)) (by decide +kernel))

theorem w45 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 45 ∧ (dd p).Prime :=
  good 45 ([1] ++ List.replicate 41 0 ++ [4, 4, 7]) (by decide) (by decide) rfl
    (certify 7 (factor 45 p2 (factor 42 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 45 p2 (factor 41 p5 noFactors)) (by decide +kernel))

theorem w46 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 46 ∧ (dd p).Prime :=
  good 46 ([1] ++ List.replicate 42 0 ++ [8, 8, 9]) (by decide) (by decide) rfl
    (certify 3 (factor 45 p2 (factor 43 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 44 p2 (factor 42 p5 noFactors)) (by decide +kernel))

theorem w47 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 47 ∧ (dd p).Prime :=
  good 47 ([1] ++ List.replicate 42 0 ++ [3, 2, 5, 2]) (by decide) (by decide) rfl
    (certify 7 (factor 43 p2 (factor 43 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 42 p2 (factor 42 p5 noFactors)) (by decide +kernel))

theorem w48 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 48 ∧ (dd p).Prime :=
  good 48 ([1] ++ List.replicate 43 0 ++ [3, 6, 9, 6]) (by decide) (by decide) rfl
    (certify 13 (factor 44 p2 (factor 44 p5 noFactors)) (by decide +kernel))
    (certify 23 (factor 43 p2 (factor 43 p5 noFactors)) (by decide +kernel))

theorem w49 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 49 ∧ (dd p).Prime :=
  good 49 ([1] ++ List.replicate 45 0 ++ [7, 0, 8]) (by decide) (by decide) rfl
    (certify 23 (factor 46 p2 (factor 46 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 45 p2 (factor 45 p5 noFactors)) (by decide +kernel))

theorem w50 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 50 ∧ (dd p).Prime :=
  good 50 ([1] ++ List.replicate 45 0 ++ [7, 3, 9, 2]) (by decide) (by decide) rfl
    (certify 13 (factor 46 p2 (factor 46 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 45 p2 (factor 45 p5 noFactors)) (by decide +kernel))

theorem w51 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 51 ∧ (dd p).Prime :=
  good 51 ([1] ++ List.replicate 46 0 ++ [8, 8, 3, 5]) (by decide) (by decide) rfl
    (certify 7 (factor 49 p2 (factor 47 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 48 p2 (factor 46 p5 noFactors)) (by decide +kernel))

theorem w52 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 52 ∧ (dd p).Prime :=
  good 52 ([1] ++ List.replicate 47 0 ++ [5, 8, 8, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 48 p2 (factor 49 p5 noFactors)) (by decide +kernel))
    (certify 19 (factor 47 p2 (factor 48 p5 noFactors)) (by decide +kernel))

theorem w53 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 53 ∧ (dd p).Prime :=
  good 53 ([1] ++ List.replicate 48 0 ++ [1, 7, 6, 2]) (by decide) (by decide) rfl
    (certify 6 (factor 49 p2 (factor 49 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 48 p2 (factor 48 p5 noFactors)) (by decide +kernel))

theorem w54 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 54 ∧ (dd p).Prime :=
  good 54 ([1] ++ List.replicate 50 0 ++ [5, 1, 4]) (by decide) (by decide) rfl
    (certify 3 (factor 51 p2 (factor 52 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 50 p2 (factor 51 p5 noFactors)) (by decide +kernel))

theorem w55 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 55 ∧ (dd p).Prime :=
  good 55 ([1] ++ List.replicate 51 0 ++ [9, 4, 2]) (by decide) (by decide) rfl
    (certify 7 (factor 52 p2 (factor 52 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 51 p2 (factor 51 p5 noFactors)) (by decide +kernel))

theorem w56 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 56 ∧ (dd p).Prime :=
  good 56 ([1] ++ List.replicate 52 0 ++ [7, 5, 6]) (by decide) (by decide) rfl
    (certify 7 (factor 53 p2 (factor 53 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 52 p2 (factor 52 p5 noFactors)) (by decide +kernel))

theorem w57 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 57 ∧ (dd p).Prime :=
  good 57 ([1] ++ List.replicate 53 0 ++ [6, 2, 8]) (by decide) (by decide) rfl
    (certify 3 (factor 55 p2 (factor 54 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 54 p2 (factor 53 p5 noFactors)) (by decide +kernel))

theorem w58 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 58 ∧ (dd p).Prime :=
  good 58 ([1] ++ List.replicate 53 0 ++ [8, 2, 7, 4]) (by decide) (by decide) rfl
    (certify 11 (factor 57 p2 (factor 54 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 57 p2 (factor 53 p5 noFactors)) (by decide +kernel))

theorem w59 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 59 ∧ (dd p).Prime :=
  good 59 ([1] ++ List.replicate 55 0 ++ [4, 6, 2]) (by decide) (by decide) rfl
    (certify 13 (factor 59 p2 (factor 56 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 58 p2 (factor 55 p5 noFactors)) (by decide +kernel))

theorem w60 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 60 ∧ (dd p).Prime :=
  good 60 ([1] ++ List.replicate 55 0 ++ [4, 7, 7, 4]) (by decide) (by decide) rfl
    (certify 13 (factor 57 p2 (factor 56 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 56 p2 (factor 55 p5 noFactors)) (by decide +kernel))

theorem w61 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 61 ∧ (dd p).Prime :=
  good 61 ([1] ++ List.replicate 56 0 ++ [5, 7, 5, 1]) (by decide) (by decide) rfl
    (certify 17 (factor 57 p2 (factor 59 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 56 p2 (factor 58 p5 noFactors)) (by decide +kernel))

theorem w62 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 62 ∧ (dd p).Prime :=
  good 62 ([1] ++ List.replicate 58 0 ++ [3, 1, 2]) (by decide) (by decide) rfl
    (certify 11 (factor 59 p2 (factor 59 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 58 p2 (factor 58 p5 noFactors)) (by decide +kernel))

theorem w63 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 63 ∧ (dd p).Prime :=
  good 63 ([1] ++ List.replicate 59 0 ++ [3, 2, 4]) (by decide) (by decide) rfl
    (certify 11 (factor 60 p2 (factor 60 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 59 p2 (factor 59 p5 noFactors)) (by decide +kernel))

theorem w64 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 64 ∧ (dd p).Prime :=
  good 64 ([1] ++ List.replicate 59 0 ++ [6, 6, 2, 4]) (by decide) (by decide) rfl
    (certify 11 (factor 61 p2 (factor 60 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 60 p2 (factor 59 p5 noFactors)) (by decide +kernel))

theorem w65 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 65 ∧ (dd p).Prime :=
  good 65 ([1] ++ List.replicate 60 0 ++ [8, 4, 5, 5]) (by decide) (by decide) rfl
    (certify 6 (factor 63 p2 (factor 61 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 62 p2 (factor 60 p5 noFactors)) (by decide +kernel))

theorem w66 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 66 ∧ (dd p).Prime :=
  good 66 ([1] ++ List.replicate 61 0 ++ [8, 1, 9, 4]) (by decide) (by decide) rfl
    (certify 3 (factor 63 p2 (factor 62 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 62 p2 (factor 61 p5 noFactors)) (by decide +kernel))

theorem w67 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 67 ∧ (dd p).Prime :=
  good 67 ([1] ++ List.replicate 62 0 ++ [4, 3, 7, 1]) (by decide) (by decide) rfl
    (certify 7 (factor 64 p2 (factor 63 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 63 p2 (factor 62 p5 noFactors)) (by decide +kernel))

theorem w68 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 68 ∧ (dd p).Prime :=
  good 68 ([1] ++ List.replicate 64 0 ++ [1, 2, 3]) (by decide) (by decide) rfl
    (certify 7 (factor 65 p2 (factor 65 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 64 p2 (factor 64 p5 noFactors)) (by decide +kernel))

theorem w69 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 69 ∧ (dd p).Prime :=
  good 69 ([1] ++ List.replicate 64 0 ++ [1, 7, 4, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 65 p2 (factor 65 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 64 p2 (factor 64 p5 noFactors)) (by decide +kernel))

theorem w70 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 70 ∧ (dd p).Prime :=
  good 70 ([1] ++ List.replicate 65 0 ++ [5, 5, 0, 5]) (by decide) (by decide) rfl
    (certify 19 (factor 66 p2 (factor 67 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 65 p2 (factor 66 p5 noFactors)) (by decide +kernel))

theorem w71 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 71 ∧ (dd p).Prime :=
  good 71 ([1] ++ List.replicate 65 0 ++ [6, 0, 7, 4, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 67 p2 (factor 66 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 66 p2 (factor 65 p5 noFactors)) (by decide +kernel))

theorem w72 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 72 ∧ (dd p).Prime :=
  good 72 ([1] ++ List.replicate 67 0 ++ [8, 7, 0, 6]) (by decide) (by decide) rfl
    (certify 7 (factor 69 p2 (factor 68 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 68 p2 (factor 67 p5 noFactors)) (by decide +kernel))

theorem w73 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 73 ∧ (dd p).Prime :=
  good 73 ([1] ++ List.replicate 68 0 ++ [7, 4, 3, 1]) (by decide) (by decide) rfl
    (certify 7 (factor 69 p2 (factor 69 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 68 p2 (factor 68 p5 noFactors)) (by decide +kernel))

theorem w74 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 74 ∧ (dd p).Prime :=
  good 74 ([1] ++ List.replicate 70 0 ++ [1, 0, 8]) (by decide) (by decide) rfl
    (certify 13 (factor 71 p2 (factor 71 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 70 p2 (factor 70 p5 noFactors)) (by decide +kernel))

theorem w75 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 75 ∧ (dd p).Prime :=
  good 75 ([1] ++ List.replicate 71 0 ++ [2, 9, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 74 p2 (factor 72 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 73 p2 (factor 71 p5 noFactors)) (by decide +kernel))

theorem w76 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 76 ∧ (dd p).Prime :=
  good 76 ([1] ++ List.replicate 70 0 ++ [3, 9, 2, 3, 1]) (by decide) (by decide) rfl
    (certify 23 (factor 71 p2 (factor 71 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 70 p2 (factor 70 p5 noFactors)) (by decide +kernel))

theorem w77 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 77 ∧ (dd p).Prime :=
  good 77 ([1] ++ List.replicate 73 0 ++ [1, 5, 6]) (by decide) (by decide) rfl
    (certify 17 (factor 74 p2 (factor 74 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 73 p2 (factor 73 p5 noFactors)) (by decide +kernel))

theorem w78 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 78 ∧ (dd p).Prime :=
  good 78 ([1] ++ List.replicate 74 0 ++ [7, 3, 2]) (by decide) (by decide) rfl
    (certify 11 (factor 75 p2 (factor 75 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 74 p2 (factor 74 p5 noFactors)) (by decide +kernel))

theorem w79 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 79 ∧ (dd p).Prime :=
  good 79 ([1] ++ List.replicate 75 0 ++ [1, 6, 2]) (by decide) (by decide) rfl
    (certify 17 (factor 76 p2 (factor 76 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 75 p2 (factor 75 p5 noFactors)) (by decide +kernel))

theorem w80 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 80 ∧ (dd p).Prime :=
  good 80 ([1] ++ List.replicate 76 0 ++ [3, 9, 9]) (by decide) (by decide) rfl
    (certify 7 (factor 77 p2 (factor 77 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 76 p2 (factor 76 p5 noFactors)) (by decide +kernel))

theorem w81 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 81 ∧ (dd p).Prime :=
  good 81 ([1] ++ List.replicate 75 0 ++ [9, 0, 8, 7, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 76 p2 (factor 76 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 75 p2 (factor 75 p5 noFactors)) (by decide +kernel))

theorem w82 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 82 ∧ (dd p).Prime :=
  good 82 ([1] ++ List.replicate 77 0 ++ [7, 6, 8, 6]) (by decide) (by decide) rfl
    (certify 17 (factor 78 p2 (factor 78 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 77 p2 (factor 77 p5 noFactors)) (by decide +kernel))

theorem w83 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 83 ∧ (dd p).Prime :=
  good 83 ([1] ++ List.replicate 78 0 ++ [2, 1, 1, 2]) (by decide) (by decide) rfl
    (certify 19 (factor 85 p2 (factor 79 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 80 p2 (factor 78 p5 noFactors)) (by decide +kernel))

theorem w84 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 84 ∧ (dd p).Prime :=
  good 84 ([1] ++ List.replicate 79 0 ++ [4, 7, 3, 4]) (by decide) (by decide) rfl
    (certify 7 (factor 81 p2 (factor 80 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 80 p2 (factor 79 p5 noFactors)) (by decide +kernel))

theorem w85 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 85 ∧ (dd p).Prime :=
  good 85 ([1] ++ List.replicate 80 0 ++ [8, 5, 2, 3]) (by decide) (by decide) rfl
    (certify 7 (factor 82 p2 (factor 81 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 81 p2 (factor 80 p5 noFactors)) (by decide +kernel))

theorem w86 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 86 ∧ (dd p).Prime :=
  good 86 ([1] ++ List.replicate 81 0 ++ [9, 9, 9, 6]) (by decide) (by decide) rfl
    (certify 17 (factor 82 p2 (factor 82 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 81 p2 (factor 81 p5 noFactors)) (by decide +kernel))

theorem w87 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 87 ∧ (dd p).Prime :=
  good 87 ([1] ++ List.replicate 83 0 ++ [9, 7, 3]) (by decide) (by decide) rfl
    (certify 3 (factor 84 p2 (factor 84 p5 noFactors)) (by decide +kernel))
    (certify 17 (factor 83 p2 (factor 83 p5 noFactors)) (by decide +kernel))

theorem w88 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 88 ∧ (dd p).Prime :=
  good 88 ([1] ++ List.replicate 82 0 ++ [3, 0, 0, 0, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 83 p2 (factor 83 p5 noFactors)) (by decide +kernel))
    (certify 6 (factor 82 p2 (factor 82 p5 noFactors)) (by decide +kernel))

theorem w89 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 89 ∧ (dd p).Prime :=
  good 89 ([1] ++ List.replicate 83 0 ++ [8, 9, 4, 0, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 85 p2 (factor 84 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 84 p2 (factor 83 p5 noFactors)) (by decide +kernel))

theorem w90 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 90 ∧ (dd p).Prime :=
  good 90 ([1] ++ List.replicate 85 0 ++ [8, 4, 6, 4]) (by decide) (by decide) rfl
    (certify 6 (factor 89 p2 (factor 86 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 88 p2 (factor 85 p5 noFactors)) (by decide +kernel))

theorem w91 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 91 ∧ (dd p).Prime :=
  good 91 ([1] ++ List.replicate 86 0 ++ [2, 2, 6, 3]) (by decide) (by decide) rfl
    (certify 3 (factor 88 p2 (factor 87 p5 noFactors)) (by decide +kernel))
    (certify 29 (factor 87 p2 (factor 86 p5 noFactors)) (by decide +kernel))

theorem w92 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 92 ∧ (dd p).Prime :=
  good 92 ([1] ++ List.replicate 87 0 ++ [2, 8, 8, 1]) (by decide) (by decide) rfl
    (certify 6 (factor 89 p2 (factor 88 p5 noFactors)) (by decide +kernel))
    (certify 13 (factor 88 p2 (factor 87 p5 noFactors)) (by decide +kernel))

theorem w93 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 93 ∧ (dd p).Prime :=
  good 93 ([1] ++ List.replicate 88 0 ++ [6, 1, 1, 2]) (by decide) (by decide) rfl
    (certify 3 (factor 91 p2 (factor 89 p5 noFactors)) (by decide +kernel))
    (certify 23 (factor 93 p2 (factor 88 p5 noFactors)) (by decide +kernel))

theorem w94 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 94 ∧ (dd p).Prime :=
  good 94 ([1] ++ List.replicate 89 0 ++ [8, 5, 3, 5]) (by decide) (by decide) rfl
    (certify 11 (factor 91 p2 (factor 90 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 90 p2 (factor 89 p5 noFactors)) (by decide +kernel))

theorem w95 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 95 ∧ (dd p).Prime :=
  good 95 ([1] ++ List.replicate 90 0 ++ [6, 4, 3, 3]) (by decide) (by decide) rfl
    (certify 6 (factor 92 p2 (factor 91 p5 noFactors)) (by decide +kernel))
    (certify 11 (factor 91 p2 (factor 90 p5 noFactors)) (by decide +kernel))

theorem w96 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 96 ∧ (dd p).Prime :=
  good 96 ([1] ++ List.replicate 92 0 ++ [4, 5, 3]) (by decide) (by decide) rfl
    (certify 11 (factor 94 p2 (factor 93 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 93 p2 (factor 92 p5 noFactors)) (by decide +kernel))

theorem w97 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 97 ∧ (dd p).Prime :=
  good 97 ([1] ++ List.replicate 91 0 ++ [5, 8, 2, 1, 2]) (by decide) (by decide) rfl
    (certify 13 (factor 92 p2 (factor 93 p5 noFactors)) (by decide +kernel))
    (certify 15 (factor 91 p2 (factor 92 p5 noFactors)) (by decide +kernel))

theorem w98 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 98 ∧ (dd p).Prime :=
  good 98 ([1] ++ List.replicate 94 0 ++ [2, 1, 4]) (by decide) (by decide) rfl
    (certify 3 (factor 97 p2 (factor 95 p5 noFactors)) (by decide +kernel))
    (certify 7 (factor 97 p2 (factor 94 p5 noFactors)) (by decide +kernel))

theorem w99 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 99 ∧ (dd p).Prime :=
  good 99 ([1] ++ List.replicate 93 0 ++ [3, 5, 4, 3, 1]) (by decide) (by decide) rfl
    (certify 6 (factor 94 p2 (factor 94 p5 noFactors)) (by decide +kernel))
    (certify 23 (factor 93 p2 (factor 93 p5 noFactors)) (by decide +kernel))

theorem w100 : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 100 ∧ (dd p).Prime :=
  good 100 ([1] ++ List.replicate 94 0 ++ [1, 1, 6, 7, 1]) (by decide) (by decide) rfl
    (certify 3 (factor 95 p2 (factor 95 p5 noFactors)) (by decide +kernel))
    (certify 3 (factor 94 p2 (factor 94 p5 noFactors)) (by decide +kernel))

end A087595W

theorem OMA.solution : OMA.R_oeis_a087595_R1.H1 := by
  unfold OMA.R_oeis_a087595_R1.H1
  intro n h1 h2
  interval_cases n
  · exact A087595W.w9
  · exact A087595W.w10
  · exact A087595W.w11
  · exact A087595W.w12
  · exact A087595W.w13
  · exact A087595W.w14
  · exact A087595W.w15
  · exact A087595W.w16
  · exact A087595W.w17
  · exact A087595W.w18
  · exact A087595W.w19
  · exact A087595W.w20
  · exact A087595W.w21
  · exact A087595W.w22
  · exact A087595W.w23
  · exact A087595W.w24
  · exact A087595W.w25
  · exact A087595W.w26
  · exact A087595W.w27
  · exact A087595W.w28
  · exact A087595W.w29
  · exact A087595W.w30
  · exact A087595W.w31
  · exact A087595W.w32
  · exact A087595W.w33
  · exact A087595W.w34
  · exact A087595W.w35
  · exact A087595W.w36
  · exact A087595W.w37
  · exact A087595W.w38
  · exact A087595W.w39
  · exact A087595W.w40
  · exact A087595W.w41
  · exact A087595W.w42
  · exact A087595W.w43
  · exact A087595W.w44
  · exact A087595W.w45
  · exact A087595W.w46
  · exact A087595W.w47
  · exact A087595W.w48
  · exact A087595W.w49
  · exact A087595W.w50
  · exact A087595W.w51
  · exact A087595W.w52
  · exact A087595W.w53
  · exact A087595W.w54
  · exact A087595W.w55
  · exact A087595W.w56
  · exact A087595W.w57
  · exact A087595W.w58
  · exact A087595W.w59
  · exact A087595W.w60
  · exact A087595W.w61
  · exact A087595W.w62
  · exact A087595W.w63
  · exact A087595W.w64
  · exact A087595W.w65
  · exact A087595W.w66
  · exact A087595W.w67
  · exact A087595W.w68
  · exact A087595W.w69
  · exact A087595W.w70
  · exact A087595W.w71
  · exact A087595W.w72
  · exact A087595W.w73
  · exact A087595W.w74
  · exact A087595W.w75
  · exact A087595W.w76
  · exact A087595W.w77
  · exact A087595W.w78
  · exact A087595W.w79
  · exact A087595W.w80
  · exact A087595W.w81
  · exact A087595W.w82
  · exact A087595W.w83
  · exact A087595W.w84
  · exact A087595W.w85
  · exact A087595W.w86
  · exact A087595W.w87
  · exact A087595W.w88
  · exact A087595W.w89
  · exact A087595W.w90
  · exact A087595W.w91
  · exact A087595W.w92
  · exact A087595W.w93
  · exact A087595W.w94
  · exact A087595W.w95
  · exact A087595W.w96
  · exact A087595W.w97
  · exact A087595W.w98
  · exact A087595W.w99
  · exact A087595W.w100
