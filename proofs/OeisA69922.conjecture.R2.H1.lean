import OMAReductions.R_OeisA69922_conjecture_R2

-- Step OeisA69922.conjecture.R2.H1: hypothesis H1 of reduction OeisA69922.conjecture.R2
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 0<n → n≤40 → 1 ≤ OeisA69922.a n

/-!
For every 1 ≤ n ≤ 40 an explicit prime in `[n^n, n^n + n^2]` is exhibited. Small primes are
checked by `norm_num`; the others by recursive Brillhart–Lehmer–Selfridge (F^3 > N)
certificates (factored part of p - 1 found by trial division, Pollard rho and ECM).
The kernel certificate verifier (`certify`, `checkCertificate`) is copied from
proofs/oeis-a103795.R1.H2.R1.H1.lean (which credits reductions/oeis-a033919.R1.H1.R1.lean and
proofs/oeis-a380475.lean). The `q` wrapper follows proofs/OeisA69922.conjecture.R1.H1.lean.
-/

namespace A69922Cert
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

private def powMod (a n e : ℕ) : ℕ := powModAux 1152 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 1152) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 1152 e he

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
  decide (2 ≤ n ∧ n < 2 ^ 1152 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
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
private lemma p1 : Nat.Prime 2 := by norm_num
private lemma p2 : Nat.Prime 5 := by norm_num
private lemma p3 : Nat.Prime 29 := by norm_num
private lemma p4 : Nat.Prime 257 := by norm_num
private lemma p5 : Nat.Prime 3137 := by norm_num
private lemma p6 : Nat.Prime 46663 := by norm_num
private lemma p7 : Nat.Prime 823547 := by norm_num
private lemma c7 : Nat.Prime 23 := by norm_num
private lemma c8 : Nat.Prime 103 := by norm_num
private lemma p8 : Nat.Prime 16777259 :=
  certify 2 (factor 1 p1 (factor 1 c7 (factor 1 c8 noFactors))) (by decide +kernel)
private lemma c10 : Nat.Prime 3 := by norm_num
private lemma c11 : Nat.Prime 7 := by norm_num
private lemma p9 : Nat.Prime 387420559 :=
  certify 7 (factor 1 p1 (factor 1 c10 (factor 4 c11 noFactors))) (by decide +kernel)
private lemma c13 : Nat.Prime 131 := by norm_num
private lemma c14 : Nat.Prime 521 := by norm_num
private lemma p10 : Nat.Prime 10000000019 :=
  certify 2 (factor 1 p1 (factor 1 c13 (factor 1 c14 noFactors))) (by decide +kernel)
private lemma c16 : Nat.Prime 317 := by norm_num
private lemma p11 : Nat.Prime 285311670673 :=
  certify 10 (factor 4 p1 (factor 1 c10 (factor 1 c11 (factor 1 c16 noFactors)))) (by decide +kernel)
private lemma c18 : Nat.Prime 137 := by norm_num
private lemma p12 : Nat.Prime 8916100448291 :=
  certify 2 (factor 1 p1 (factor 1 p2 (factor 1 c11 (factor 1 c7 (factor 1 c18 noFactors))))) (by decide +kernel)
private lemma c20 : Nat.Prime 11 := by norm_num
private lemma c21 : Nat.Prime 31 := by norm_num
private lemma p13 : Nat.Prime 302875106592367 :=
  certify 7 (factor 1 p1 (factor 3 c10 (factor 2 c11 (factor 1 c20 (factor 1 c21 noFactors))))) (by decide +kernel)
private lemma c23 : Nat.Prime 17 := by norm_num
private lemma c24 : Nat.Prime 41 := by norm_num
private lemma c25 : Nat.Prime 59 := by norm_num
private lemma p14 : Nat.Prime 11112006825558049 :=
  certify 7 (factor 5 p1 (factor 1 c10 (factor 1 c23 (factor 1 c24 (factor 2 c25 noFactors))))) (by decide +kernel)
private lemma c27 : Nat.Prime 67 := by norm_num
private lemma c28 : Nat.Prime 1889 := by norm_num
private lemma p15 : Nat.Prime 437893890380859403 :=
  certify 3 (factor 1 p1 (factor 3 c10 (factor 1 c11 (factor 1 c27 (factor 1 c28 noFactors))))) (by decide +kernel)
private lemma c30 : Nat.Prime 13 := by norm_num
private lemma c31 : Nat.Prime 97 := by norm_num
private lemma c32 : Nat.Prime 997 := by norm_num
private lemma p16 : Nat.Prime 18446744073709551653 :=
  certify 3 (factor 2 p1 (factor 1 c30 (factor 1 c31 (factor 1 c32 noFactors)))) (by decide +kernel)
private lemma c34 : Nat.Prime 1031 := by norm_num
private lemma c35 : Nat.Prime 2543 := by norm_num
private lemma p17 : Nat.Prime 827240261886336764293 :=
  certify 5 (factor 2 p1 (factor 1 c10 (factor 1 c34 (factor 1 c35 noFactors)))) (by decide +kernel)
private lemma c37 : Nat.Prime 71 := by norm_num
private lemma c38 : Nat.Prime 503 := by norm_num
private lemma c39 : Nat.Prime 697387 := by norm_num
private lemma p18 : Nat.Prime 39346408075296537575531 :=
  certify 2 (factor 1 p1 (factor 1 p2 (factor 1 c37 (factor 1 c38 (factor 1 c39 noFactors))))) (by decide +kernel)
private lemma c41 : Nat.Prime 2459 := by norm_num
private lemma p19 : Nat.Prime 1978419655660313589124001 :=
  certify 6 (factor 5 p1 (factor 3 p2 (factor 2 p3 (factor 1 c41 noFactors)))) (by decide +kernel)
private lemma c43 : Nat.Prime 83 := by norm_num
private lemma c44 : Nat.Prime 2027 := by norm_num
private lemma c45 : Nat.Prime 8783 := by norm_num
private lemma p20 : Nat.Prime 104857600000000000000000103 :=
  certify 5 (factor 1 p1 (factor 1 c43 (factor 1 c44 (factor 1 c45 noFactors)))) (by decide +kernel)
private lemma c47 : Nat.Prime 857 := by norm_num
private lemma c48 : Nat.Prime 8803 := by norm_num
private lemma p21 : Nat.Prime 5842587018385982521381124753 :=
  certify 5 (factor 4 p1 (factor 1 c20 (factor 2 p3 (factor 1 c47 (factor 1 c48 noFactors))))) (by decide +kernel)
private lemma c50 : Nat.Prime 139 := by norm_num
private lemma c51 : Nat.Prime 1973 := by norm_num
private lemma c52 : Nat.Prime 4051 := by norm_num
private lemma c53 : Nat.Prime 8297 := by norm_num
private lemma p22 : Nat.Prime 341427877364219557396646724019 :=
  certify 2 (factor 1 p1 (factor 1 c10 (factor 1 c50 (factor 1 c51 (factor 1 c52 (factor 1 c53 noFactors)))))) (by decide +kernel)
private lemma c55 : Nat.Prime 607 := by norm_num
private lemma c56 : Nat.Prime 1301 := by norm_num
private lemma c57 : Nat.Prime 3833 := by norm_num
private lemma p23 : Nat.Prime 20880467999847912034355032910581 :=
  certify 6 (factor 2 p1 (factor 1 c10 (factor 1 p2 (factor 1 c55 (factor 1 c56 (factor 1 c57 noFactors)))))) (by decide +kernel)
private lemma c59 : Nat.Prime 43 := by norm_num
private lemma c60 : Nat.Prime 47 := by norm_num
private lemma c61 : Nat.Prime 390327857 :=
  certify 3 (factor 4 p1 (factor 1 c59 (factor 1 c60 noFactors))) (by decide +kernel)
private lemma p24 : Nat.Prime 1333735776850284124449081472844033 :=
  certify 3 (factor 8 p1 (factor 1 c23 (factor 1 c61 noFactors))) (by decide +kernel)
private lemma c63 : Nat.Prime 380797 := by norm_num
private lemma c64 : Nat.Prime 823 := by norm_num
private lemma c65 : Nat.Prime 58977827 :=
  certify 2 (factor 1 p1 (factor 1 c64 noFactors)) (by decide +kernel)
private lemma p25 : Nat.Prime 88817841970012523233890533447265881 :=
  certify 3 (factor 3 p1 (factor 1 p2 (factor 1 c11 (factor 1 c63 (factor 1 c65 noFactors))))) (by decide +kernel)
private lemma c67 : Nat.Prime 157 := by norm_num
private lemma c68 : Nat.Prime 659 := by norm_num
private lemma c69 : Nat.Prime 1619 := by norm_num
private lemma c70 : Nat.Prime 48809 := by norm_num
private lemma c71 : Nat.Prime 3078059790103578655398337144200102209 :=
  certify 3 (factor 6 p1 (factor 2 c11 (factor 1 c67 (factor 1 c68 (factor 1 c69 (factor 1 c70 noFactors)))))) (by decide +kernel)
private lemma p26 : Nat.Prime 6156119580207157310796674288400204419 :=
  certify 2 (factor 1 p1 (factor 1 c71 noFactors)) (by decide +kernel)
private lemma c73 : Nat.Prime 37 := by norm_num
private lemma c74 : Nat.Prime 1103 := by norm_num
private lemma c75 : Nat.Prime 73517 := by norm_num
private lemma c76 : Nat.Prime 851863 := by norm_num
private lemma p27 : Nat.Prime 443426488243037769948249630619149893027 :=
  certify 2 (factor 1 p1 (factor 1 c73 (factor 1 c60 (factor 1 c74 (factor 1 c75 (factor 1 c76 noFactors)))))) (by decide +kernel)
private lemma c78 : Nat.Prime 571 := by norm_num
private lemma c79 : Nat.Prime 63541 := by norm_num
private lemma c80 : Nat.Prime 582563 := by norm_num
private lemma c81 : Nat.Prime 1165127 :=
  certify 5 (factor 1 p1 (factor 1 c80 noFactors)) (by decide +kernel)
private lemma c82 : Nat.Prime 809 := by norm_num
private lemma c83 : Nat.Prime 23929 := by norm_num
private lemma c84 : Nat.Prime 698825269273677236893 :=
  certify 6 (factor 2 p1 (factor 2 c10 (factor 1 c82 (factor 1 c83 noFactors)))) (by decide +kernel)
private lemma c85 : Nat.Prime 237600591553050260543621 :=
  certify 3 (factor 2 p1 (factor 1 p2 (factor 1 c23 (factor 1 c84 noFactors)))) (by decide +kernel)
private lemma c86 : Nat.Prime 1661009186606584745498445029203 :=
  certify 3 (factor 1 p1 (factor 1 c10 (factor 1 c81 (factor 1 c85 noFactors)))) (by decide +kernel)
private lemma p28 : Nat.Prime 33145523113253374862572728253364605813151 :=
  certify 7 (factor 1 p1 (factor 2 p2 (factor 1 c20 (factor 1 c78 (factor 1 c79 (factor 1 c86 noFactors)))))) (by decide +kernel)
private lemma c88 : Nat.Prime 19 := by norm_num
private lemma c89 : Nat.Prime 173 := by norm_num
private lemma c90 : Nat.Prime 197 := by norm_num
private lemma c91 : Nat.Prime 239567 := by norm_num
private lemma p29 : Nat.Prime 2567686153161211134561828214731016126484197 :=
  certify 2 (factor 2 p1 (factor 1 c10 (factor 1 c11 (factor 1 c88 (factor 1 c24 (factor 1 c89 (factor 1 c90 (factor 1 c91 noFactors)))))))) (by decide +kernel)
private lemma c93 : Nat.Prime 152899 := by norm_num
private lemma c94 : Nat.Prime 61 := by norm_num
private lemma c95 : Nat.Prime 1811 := by norm_num
private lemma c96 : Nat.Prime 12757 := by norm_num
private lemma c97 : Nat.Prime 79 := by norm_num
private lemma c98 : Nat.Prime 9270809 :=
  certify 3 (factor 3 p1 (factor 1 c97 noFactors)) (by decide +kernel)
private lemma c99 : Nat.Prime 231610353346642536665526203714032313 :=
  certify 3 (factor 3 p1 (factor 1 c94 (factor 1 c95 (factor 1 c96 (factor 1 c98 noFactors))))) (by decide +kernel)
private lemma p30 : Nat.Prime 205891132094649000000000000000000000000000019 :=
  certify 10 (factor 1 p1 (factor 2 c10 (factor 1 c23 (factor 1 c88 (factor 1 c93 (factor 1 c99 noFactors)))))) (by decide +kernel)
private lemma c101 : Nat.Prime 107 := by norm_num
private lemma c102 : Nat.Prime 283 := by norm_num
private lemma c103 : Nat.Prime 1171 := by norm_num
private lemma c104 : Nat.Prime 27073 := by norm_num
private lemma c105 : Nat.Prime 3248761 :=
  certify 7 (factor 3 p1 (factor 1 c10 (factor 1 p2 (factor 1 c104 noFactors)))) (by decide +kernel)
private lemma p31 : Nat.Prime 17069174130723235958610643029059314756044734489 :=
  certify 3 (factor 3 p1 (factor 1 c20 (factor 1 c30 (factor 1 c23 (factor 1 c101 (factor 1 c102 (factor 1 c103 (factor 1 c105 noFactors)))))))) (by decide +kernel)
private lemma c107 : Nat.Prime 15451 := by norm_num
private lemma c108 : Nat.Prime 25183 := by norm_num
private lemma c109 : Nat.Prime 850373 := by norm_num
private lemma p32 : Nat.Prime 1461501637330902918203684832716283019655932543837 :=
  certify 2 (factor 2 p1 (factor 1 c10 (factor 1 c24 (factor 1 c107 (factor 1 c108 (factor 1 c109 noFactors)))))) (by decide +kernel)
private lemma c111 : Nat.Prime 61493 := by norm_num
private lemma c112 : Nat.Prime 64871 := by norm_num
private lemma c113 : Nat.Prime 1040581 :=
  certify 6 (factor 2 p1 (factor 3 c10 noFactors)) (by decide +kernel)
private lemma c114 : Nat.Prime 1844429144110871826280228999066636221990531191161 :=
  certify 7 (factor 3 p1 (factor 1 c10 (factor 1 p2 (factor 1 p3 (factor 1 c111 (factor 1 c112 (factor 1 c113 noFactors))))))) (by decide +kernel)
private lemma p33 : Nat.Prime 129110040087761027839616029934664535539337183381271 :=
  certify 7 (factor 1 p1 (factor 1 p2 (factor 1 c11 (factor 1 c114 noFactors)))) (by decide +kernel)
private lemma c116 : Nat.Prime 2803 := by norm_num
private lemma c117 : Nat.Prime 191 := by norm_num
private lemma c118 : Nat.Prime 22117037 :=
  certify 2 (factor 2 p1 (factor 1 c117 noFactors)) (by decide +kernel)
private lemma c119 : Nat.Prime 13120111 :=
  certify 3 (factor 1 p1 (factor 3 c10 (factor 1 p2 noFactors))) (by decide +kernel)
private lemma c120 : Nat.Prime 11783 := by norm_num
private lemma c121 : Nat.Prime 1135009259 :=
  certify 2 (factor 1 p1 (factor 1 c120 noFactors)) (by decide +kernel)
private lemma c122 : Nat.Prime 12932446344633267982789652339021703427 :=
  certify 2 (factor 1 p1 (factor 1 c10 (factor 1 c119 (factor 1 c121 noFactors)))) (by decide +kernel)
private lemma p34 : Nat.Prime 11756638905368616011414050501310355554617941909570409 :=
  certify 17 (factor 3 p1 (factor 1 c10 (factor 1 c30 (factor 1 c60 (factor 1 c116 (factor 1 c118 (factor 1 c122 noFactors))))))) (by decide +kernel)
private lemma c124 : Nat.Prime 239 := by norm_num
private lemma c125 : Nat.Prime 269 := by norm_num
private lemma c126 : Nat.Prime 334651 := by norm_num
private lemma c127 : Nat.Prime 118227869 :=
  certify 2 (factor 2 p1 (factor 1 c20 (factor 1 c31 noFactors))) (by decide +kernel)
private lemma p35 : Nat.Prime 1102507499354148695951786433413508348166942596435547243 :=
  certify 5 (factor 1 p1 (factor 1 c10 (factor 1 c124 (factor 1 c125 (factor 1 c126 (factor 1 c127 noFactors)))))) (by decide +kernel)
private lemma c129 : Nat.Prime 17827 := by norm_num
private lemma c130 : Nat.Prime 111103 := by norm_num
private lemma c131 : Nat.Prime 1111031 :=
  certify 19 (factor 1 p1 (factor 1 p2 (factor 1 c130 noFactors))) (by decide +kernel)
private lemma c132 : Nat.Prime 40283 := by norm_num
private lemma c133 : Nat.Prime 6848111 :=
  certify 19 (factor 1 p1 (factor 1 p2 (factor 1 c23 (factor 1 c132 noFactors)))) (by decide +kernel)
private lemma p36 : Nat.Prime 106387358923716524807713475752456393740167855629859291251 :=
  certify 2 (factor 1 p1 (factor 1 c10 (factor 4 p2 (factor 1 c129 (factor 1 c131 (factor 1 c133 noFactors)))))) (by decide +kernel)
private lemma c135 : Nat.Prime 89 := by norm_num
private lemma c136 : Nat.Prime 1408031 :=
  certify 7 (factor 1 p1 (factor 1 p2 (factor 1 c30 noFactors))) (by decide +kernel)
private lemma c137 : Nat.Prime 501259037 :=
  certify 2 (factor 2 p1 (factor 1 c135 (factor 1 c136 noFactors))) (by decide +kernel)
private lemma c138 : Nat.Prime 6203293237 :=
  certify 5 (factor 2 p1 (factor 2 c10 (factor 1 c11 (factor 1 c135 noFactors)))) (by decide +kernel)
private lemma p37 : Nat.Prime 10555134955777783414078330085995832946127396083370199442559 :=
  certify 7 (factor 1 p1 (factor 1 c10 (factor 1 c30 (factor 1 c137 (factor 1 c138 noFactors))))) (by decide +kernel)
private lemma c140 : Nat.Prime 971 := by norm_num
private lemma c141 : Nat.Prime 1439 := by norm_num
private lemma c142 : Nat.Prime 102121 := by norm_num
private lemma c143 : Nat.Prime 619681 := by norm_num
private lemma c144 : Nat.Prime 682583798950866707 :=
  certify 2 (factor 1 p1 (factor 1 c142 (factor 1 c143 noFactors))) (by decide +kernel)
private lemma p38 : Nat.Prime 1075911801979993982060429252856123779115487368830416064611003 :=
  certify 2 (factor 1 p1 (factor 2 c10 (factor 1 c11 (factor 1 c23 (factor 1 c140 (factor 1 c141 (factor 1 c144 noFactors))))))) (by decide +kernel)
private lemma c146 : Nat.Prime 401689 := by norm_num
private lemma c147 : Nat.Prime 69653 := by norm_num
private lemma c148 : Nat.Prime 16636216096645870429 :=
  certify 6 (factor 2 p1 (factor 2 c10 (factor 2 c20 (factor 1 c21 (factor 1 c147 noFactors))))) (by decide +kernel)
private lemma p39 : Nat.Prime 112595147462071192539789448988889059930192105219196517009952083 :=
  certify 2 (factor 1 p1 (factor 1 c10 (factor 1 c43 (factor 1 c146 (factor 1 c148 noFactors))))) (by decide +kernel)
private lemma c150 : Nat.Prime 233 := by norm_num
private lemma c151 : Nat.Prime 1063 := by norm_num
private lemma c152 : Nat.Prime 238463 := by norm_num
private lemma c153 : Nat.Prime 381523 := by norm_num
private lemma c154 : Nat.Prime 1526093 :=
  certify 2 (factor 2 p1 (factor 1 c153 noFactors)) (by decide +kernel)
private lemma c155 : Nat.Prime 27295207 :=
  certify 6 (factor 1 p1 (factor 1 c10 (factor 1 p3 (factor 1 c8 noFactors)))) (by decide +kernel)
private lemma p40 : Nat.Prime 12089258196146291747061760000000000000000000000000000000000000583 :=
  certify 5 (factor 1 p1 (factor 1 c20 (factor 1 c150 (factor 1 c151 (factor 1 c152 (factor 1 c154 (factor 1 c155 noFactors))))))) (by decide +kernel)

theorem q {n : ℕ} (m : ℕ) (hp : m.Prime) (h1 : n ^ n ≤ m := by norm_num)
    (h2 : m ≤ n ^ n + n ^ 2 := by norm_num) :
    1 ≤ OeisA69922.a n := by
  unfold OeisA69922.a
  apply Finset.card_pos.2
  exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩⟩

end A69922Cert

open A69922Cert in
theorem OMA.solution : OMA.R_OeisA69922_conjecture_R2.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact q 2 p1
  · exact q 5 p2
  · exact q 29 p3
  · exact q 257 p4
  · exact q 3137 p5
  · exact q 46663 p6
  · exact q 823547 p7
  · exact q 16777259 p8
  · exact q 387420559 p9
  · exact q 10000000019 p10
  · exact q 285311670673 p11
  · exact q 8916100448291 p12
  · exact q 302875106592367 p13
  · exact q 11112006825558049 p14
  · exact q 437893890380859403 p15
  · exact q 18446744073709551653 p16
  · exact q 827240261886336764293 p17
  · exact q 39346408075296537575531 p18
  · exact q 1978419655660313589124001 p19
  · exact q 104857600000000000000000103 p20
  · exact q 5842587018385982521381124753 p21
  · exact q 341427877364219557396646724019 p22
  · exact q 20880467999847912034355032910581 p23
  · exact q 1333735776850284124449081472844033 p24
  · exact q 88817841970012523233890533447265881 p25
  · exact q 6156119580207157310796674288400204419 p26
  · exact q 443426488243037769948249630619149893027 p27
  · exact q 33145523113253374862572728253364605813151 p28
  · exact q 2567686153161211134561828214731016126484197 p29
  · exact q 205891132094649000000000000000000000000000019 p30
  · exact q 17069174130723235958610643029059314756044734489 p31
  · exact q 1461501637330902918203684832716283019655932543837 p32
  · exact q 129110040087761027839616029934664535539337183381271 p33
  · exact q 11756638905368616011414050501310355554617941909570409 p34
  · exact q 1102507499354148695951786433413508348166942596435547243 p35
  · exact q 106387358923716524807713475752456393740167855629859291251 p36
  · exact q 10555134955777783414078330085995832946127396083370199442559 p37
  · exact q 1075911801979993982060429252856123779115487368830416064611003 p38
  · exact q 112595147462071192539789448988889059930192105219196517009952083 p39
  · exact q 12089258196146291747061760000000000000000000000000000000000000583 p40
