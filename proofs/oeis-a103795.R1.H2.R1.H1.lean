import OMAReductions.R_oeis_a103795_R1_H2_R1

/-!
## A103795, the four remaining indices through 39

Use bases 6, 96, 89 and 30 for prime exponents 107, 131, 137 and 139.
The partial factorizations for the Brillhart–Lehmer–Selfridge certificates
come from splitting b * (b^(p-1) - 1) / (b+1) into cyclotomic factors
and finding prime divisors by trial division and Pollard rho.

The kernel certificate verifier is taken from the parent reduction
reductions/oeis-a103795.R1.H2.R1.lean, which credits
reductions/oeis-a033919.R1.H1.R1.lean and proofs/oeis-a380475.lean.
All certificate data for the four indices are new.
-/

namespace A103795Four
open OMA.S_oeis_a103795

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

private lemma c0 : Nat.Prime 2141 :=
  by norm_num

private lemma c1 : Nat.Prime 44104601 :=
  certify 2 (factor 1 c0 noFactors) (by decide +kernel)

private lemma c2 : Nat.Prime 88209203 :=
  certify 2 (factor 1 c1 noFactors) (by decide +kernel)

private lemma c3 : Nat.Prime 59453002823 :=
  certify 2 (factor 1 c2 noFactors) (by decide +kernel)

private lemma c4 : Nat.Prime 71080464397105403 :=
  certify 2 (factor 1 c3 noFactors) (by decide +kernel)

private lemma c5 : Nat.Prime 619 :=
  by norm_num

private lemma c6 : Nat.Prime 1499219 :=
  certify 2 (factor 1 c5 noFactors) (by decide +kernel)

private lemma c7 : Nat.Prime 137928149 :=
  certify 2 (factor 1 c6 noFactors) (by decide +kernel)

private lemma c8 : Nat.Prime 275856299 :=
  certify 2 (factor 1 c7 noFactors) (by decide +kernel)

private lemma c9 : Nat.Prime 13241102353 :=
  certify 2 (factor 1 c8 noFactors) (by decide +kernel)

private lemma c10 : Nat.Prime 33685364386033 :=
  certify 2 (factor 1 c9 noFactors) (by decide +kernel)

private lemma c11 : Nat.Prime 26126771741159407024154726661022582007126551676422442131468770568230221685230103991 :=
  certify 2 (factor 1 c10 (factor 1 c4 noFactors)) (by decide +kernel)

private lemma c12 : Nat.Prime 8179 :=
  by norm_num

private lemma c13 : Nat.Prime 595365769 :=
  certify 2 (factor 1 c12 noFactors) (by decide +kernel)

private lemma c14 : Nat.Prime 330570920300433680401 :=
  certify 2 (factor 1 c13 noFactors) (by decide +kernel)

private lemma c15 : Nat.Prime 127 :=
  by norm_num

private lemma c16 : Nat.Prime 388621 :=
  certify 2 (factor 1 c15 noFactors) (by decide +kernel)

private lemma c17 : Nat.Prime 776028725239 :=
  certify 2 (factor 1 c16 noFactors) (by decide +kernel)

private lemma c18 : Nat.Prime 2 :=
  by norm_num

private lemma c19 : Nat.Prime 4046849 :=
  certify 3 (factor 14 c18 noFactors) (by decide +kernel)

private lemma c20 : Nat.Prime 8093699 :=
  certify 2 (factor 1 c19 noFactors) (by decide +kernel)

private lemma c21 : Nat.Prime 189392556601 :=
  certify 2 (factor 1 c20 noFactors) (by decide +kernel)

private lemma c22 : Nat.Prime 673 :=
  by norm_num

private lemma c23 : Nat.Prime 75377 :=
  certify 2 (factor 1 c22 noFactors) (by decide +kernel)

private lemma c24 : Nat.Prime 15786205111 :=
  certify 2 (factor 1 c23 noFactors) (by decide +kernel)

private lemma c25 : Nat.Prime 29 :=
  by norm_num

private lemma c26 : Nat.Prime 11311 :=
  certify 2 (factor 1 c25 noFactors) (by decide +kernel)

private lemma c27 : Nat.Prime 441129001 :=
  certify 2 (factor 1 c26 noFactors) (by decide +kernel)

private lemma c28 : Nat.Prime 491 :=
  by norm_num

private lemma c29 : Nat.Prime 421279 :=
  certify 2 (factor 1 c28 noFactors) (by decide +kernel)

private lemma c30 : Nat.Prime 8059 :=
  by norm_num

private lemma c31 : Nat.Prime 241771 :=
  certify 2 (factor 1 c30 noFactors) (by decide +kernel)

private lemma c32 : Nat.Prime 49531 :=
  certify 2 (factor 1 c15 noFactors) (by decide +kernel)

private lemma c33 : Nat.Prime 7411 :=
  by norm_num

private lemma c34 : Nat.Prime 2861 :=
  by norm_num

private lemma c35 : Nat.Prime 2671 :=
  by norm_num

private lemma c36 : Nat.Prime 490636432561574576535243424333273254270006448436471604788034778448274883599889582008891700087280732137275908943724325177228716128739769958758718811445619902092184863389017161513987069522390419216634136644724995241353349173614742805690342588742316710523216801 :=
  certify 2 (factor 1 c35 (factor 1 c34 (factor 1 c33 (factor 1 c32 (factor 1 c31 (factor 1 c29 (factor 1 c27 (factor 1 c24 (factor 1 c21 (factor 1 c17 (factor 1 c14 noFactors))))))))))) (by decide +kernel)

private lemma c37 : Nat.Prime 3137 :=
  by norm_num

private lemma c38 : Nat.Prime 1392829 :=
  certify 2 (factor 1 c37 noFactors) (by decide +kernel)

private lemma c39 : Nat.Prime 1395614659 :=
  certify 2 (factor 1 c38 noFactors) (by decide +kernel)

private lemma c40 : Nat.Prime 787894255738451 :=
  certify 2 (factor 1 c39 noFactors) (by decide +kernel)

private lemma c41 : Nat.Prime 1270153299156376518787 :=
  certify 2 (factor 1 c40 noFactors) (by decide +kernel)

private lemma c42 : Nat.Prime 210845447659958502118643 :=
  certify 2 (factor 1 c41 noFactors) (by decide +kernel)

private lemma c43 : Nat.Prime 89980654562212138538847396579989449413750314954831461 :=
  certify 2 (factor 1 c42 noFactors) (by decide +kernel)

private lemma c44 : Nat.Prime 809 :=
  by norm_num

private lemma c45 : Nat.Prime 2122817 :=
  certify 2 (factor 1 c44 noFactors) (by decide +kernel)

private lemma c46 : Nat.Prime 106140851 :=
  certify 2 (factor 1 c45 noFactors) (by decide +kernel)

private lemma c47 : Nat.Prime 87377275181290637 :=
  certify 2 (factor 1 c46 noFactors) (by decide +kernel)

private lemma c48 : Nat.Prime 22679 :=
  certify 2 (factor 1 c25 noFactors) (by decide +kernel)

private lemma c49 : Nat.Prime 1592065801 :=
  certify 2 (factor 1 c48 noFactors) (by decide +kernel)

private lemma c50 : Nat.Prime 13995372836850701 :=
  certify 2 (factor 1 c49 noFactors) (by decide +kernel)

private lemma c51 : Nat.Prime 577 :=
  by norm_num

private lemma c52 : Nat.Prime 20773 :=
  certify 2 (factor 1 c51 noFactors) (by decide +kernel)

private lemma c53 : Nat.Prime 2738039191709 :=
  certify 2 (factor 1 c52 noFactors) (by decide +kernel)

private lemma c54 : Nat.Prime 12947573972242786986401818471975473609388778586888516677637836152424034970294344050190221485369175588168362207473183334694828438832189717384690699050263911998733609557366291154618108166495008349400620375944996074035601203710625831025561134906809414254552279152633697 :=
  certify 2 (factor 1 c53 (factor 1 c50 (factor 1 c47 (factor 1 c43 noFactors)))) (by decide +kernel)

private lemma c55 : Nat.Prime 163 :=
  by norm_num

private lemma c56 : Nat.Prime 30319 :=
  certify 2 (factor 1 c55 noFactors) (by decide +kernel)

private lemma c57 : Nat.Prime 77616641 :=
  certify 2 (factor 1 c56 noFactors) (by decide +kernel)

private lemma c58 : Nat.Prime 155233283 :=
  certify 2 (factor 1 c57 noFactors) (by decide +kernel)

private lemma c59 : Nat.Prime 1699 :=
  by norm_num

private lemma c60 : Nat.Prime 71359 :=
  certify 2 (factor 1 c59 noFactors) (by decide +kernel)

private lemma c61 : Nat.Prime 7135901 :=
  certify 2 (factor 1 c60 noFactors) (by decide +kernel)

private lemma c62 : Nat.Prime 5050597001635213403786731 :=
  certify 2 (factor 1 c61 (factor 1 c58 noFactors)) (by decide +kernel)

private lemma c63 : Nat.Prime 39031013628636929184463857169 :=
  certify 2 (factor 1 c62 noFactors) (by decide +kernel)

private lemma c64 : Nat.Prime 5119 :=
  by norm_num

private lemma c65 : Nat.Prime 174047 :=
  certify 2 (factor 1 c64 noFactors) (by decide +kernel)

private lemma c66 : Nat.Prime 21956442933767 :=
  certify 2 (factor 1 c65 noFactors) (by decide +kernel)

private lemma c67 : Nat.Prime 199 :=
  by norm_num

private lemma c68 : Nat.Prime 16319 :=
  certify 2 (factor 1 c67 noFactors) (by decide +kernel)

private lemma c69 : Nat.Prime 283 :=
  by norm_num

private lemma c70 : Nat.Prime 6785569740223 :=
  certify 2 (factor 1 c69 (factor 1 c68 noFactors)) (by decide +kernel)

private lemma c71 : Nat.Prime 1013 :=
  by norm_num

private lemma c72 : Nat.Prime 324161 :=
  certify 2 (factor 1 c71 noFactors) (by decide +kernel)

private lemma c73 : Nat.Prime 1377813914401 :=
  certify 2 (factor 1 c72 noFactors) (by decide +kernel)

private lemma c74 : Nat.Prime 2749 :=
  by norm_num

private lemma c75 : Nat.Prime 214059133 :=
  certify 2 (factor 1 c74 noFactors) (by decide +kernel)

private lemma c76 : Nat.Prime 9846720119 :=
  certify 2 (factor 1 c75 noFactors) (by decide +kernel)

private lemma c77 : Nat.Prime 673740589481502191317873569284078530344805854495770459662322371053870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483871 :=
  certify 2 (factor 1 c76 (factor 1 c73 (factor 1 c70 (factor 1 c66 (factor 1 c63 noFactors))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private lemma case28 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 28 + 1) ∧
    Nat.Prime ((b ^ nthPrime 28 + 1) / (b + 1)) := by
  have hx : nthPrime 28 = 107 := by
    unfold nthPrime
    rw [show 28 - 1 = Nat.count Nat.Prime 107 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨6, by decide, by decide +kernel, c11⟩

set_option maxRecDepth 8192 in
private lemma case32 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 32 + 1) ∧
    Nat.Prime ((b ^ nthPrime 32 + 1) / (b + 1)) := by
  have hx : nthPrime 32 = 131 := by
    unfold nthPrime
    rw [show 32 - 1 = Nat.count Nat.Prime 131 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨96, by decide, by decide +kernel, c36⟩

set_option maxRecDepth 8192 in
private lemma case33 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 33 + 1) ∧
    Nat.Prime ((b ^ nthPrime 33 + 1) / (b + 1)) := by
  have hx : nthPrime 33 = 137 := by
    unfold nthPrime
    rw [show 33 - 1 = Nat.count Nat.Prime 137 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨89, by decide, by decide +kernel, c54⟩

set_option maxRecDepth 8192 in
private lemma case34 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 34 + 1) ∧
    Nat.Prime ((b ^ nthPrime 34 + 1) / (b + 1)) := by
  have hx : nthPrime 34 = 139 := by
    unfold nthPrime
    rw [show 34 - 1 = Nat.count Nat.Prime 139 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨30, by decide, by decide +kernel, c77⟩

end A103795Four

theorem OMA.solution : OMA.R_oeis_a103795_R1_H2_R1.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact A103795Four.case28
  · exact A103795Four.case32
  · exact A103795Four.case33
  · exact A103795Four.case34
