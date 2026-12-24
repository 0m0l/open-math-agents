import OMAReductions.R_arxiv_2511_19744_R1

-- Reduction arxiv-2511.19744.R1.H2.R3 of step arxiv-2511.19744.R1.H2
-- Credit: @TexanJimBo

/-!
# Toda primes of multiples of 273 via exponent-test moduli

An admissible modulus m is odd and fixes every residue under the power
4m+1. Given r in the finite set of Toda primes of 273, ask only for
arbitrarily large admissible moduli omitting r. Split off r = 5, since
all the other cases follow simultaneously from unbounded admissible
moduli omitting 3, as shown by other_roots_of_omit_three.

In a failure above any seed, every admissible modulus avoiding one
particular Toda prime of the seed divides the failure. This follows
by intersecting witnesses in root_omission. The converse is constructive
on each finite interval via finite_converse. Both unboundedness inputs
remain open.

The basic exponent, least-prime and extension arguments are shared
with our parallel reduction for multiples of 55, arxiv-2511.19744.R1.H1.R3.
-/

namespace OMA.R_arxiv_2511_19744_R1_H2_R3

open OMA.S_arxiv_2511_19744 ArithmeticFunction

/-- The exponent congruence already precludes repeated prime factors.
   If m = p²t, the residue pt has square zero and must be zero. -/
lemma automatic_squarefree (m : ℕ) (hm : 0 < m)
    (h : ∀ a : ZMod m, a ^ (4*m+1) = a) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  obtain ⟨t, rfl⟩ := hpp
  have ht : 0 < t := Nat.pos_of_mul_pos_left hm
  let x : ZMod (p*p*t) := ↑(p*t : ℕ)
  have hz : x ^ 2 = 0 := by
    dsimp [x]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨t, by ring⟩
  have he : x = 0 := by
    have hpow := h x
    have e : 4*(p*p*t)+1 = 2 + (4*(p*p*t)-1) := by omega
    rw [e, pow_add, hz, zero_mul] at hpow
    exact hpow.symm
  have hlt := Nat.le_of_dvd (Nat.mul_pos hp.pos ht)
    ((ZMod.natCast_eq_zero_iff (p*t) (p*p*t)).mp he)
  rw [mul_assoc] at hlt
  exact (not_le_of_gt (lt_mul_of_one_lt_left (Nat.mul_pos hp.pos ht) hp.one_lt)) hlt

lemma dvd_of_prime_test {m n : ℕ} (hs : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : m ∣ n := by
  by_cases hn : n = 0
  · exact hn ▸ dvd_zero _
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp, h p pp hd, hn⟩
  have := (Nat.prod_primeFactors_dvd_iff (n := m) hn).mpr hsub
  rwa [Nat.prod_primeFactors_of_squarefree hs] at this

lemma exponent_test (m : ℕ) (hm : 0 < m) (hs : Squarefree m) :
    (∀ a : ZMod m, a ^ (4*m+1) = a) ↔ ∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m := by
  constructor
  · intro h p hp hpm
    have he : carmichael m ∣ 4*m := by
      rw [carmichael_eq_exponent hm.ne']
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro a
      apply mul_right_cancel (b := a)
      rw [one_mul, ← pow_succ]
      exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using h (a : ZMod m))
    rcases eq_or_ne p 2 with rfl | h2
    · simp
    have hp' : carmichael p = p-1 := by
      simpa only [pow_one, Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2
    rw [← hp']
    exact (carmichael_dvd hpm).trans he
  · intro h a
    have : NeZero m := ⟨hm.ne'⟩
    let b := a.val
    have hle : b ≤ b^(4*m+1) := Nat.le_self_pow (by omega) _
    have hdiv : m ∣ b^(4*m+1) - b := by
      apply dvd_of_prime_test hs
      intro p hp hd
      have : Fact p.Prime := ⟨hp⟩
      rw [← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_succ]
      by_cases hb : (b : ZMod p) = 0
      · simp [hb]
      obtain ⟨k, hk⟩ := h p hp hd
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, one_mul]
    have hx := (ZMod.natCast_eq_natCast_iff _ _ m).mpr ((Nat.modEq_iff_dvd' hle).mpr hdiv)
    simpa only [Nat.cast_pow, b, ZMod.natCast_zmod_val] using hx.symm

lemma toda_iff {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p-1 ∣ 4*n) :
    IsTodaPrime n p ↔ ¬ p ∣ n := by
  constructor
  · intro ht hpn
    have he : p ∣ (p-1) * (4*n / (p-1)) := by
      rw [Nat.mul_div_cancel' hd]
      exact dvd_mul_of_dvd_right hpn _
    rcases hp.dvd_mul.mp he with h | h
    · have h2 := hp.two_le
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
      omega
    · exact hp.coprime_iff_not_dvd.mp ht.2.2.2 h
  · intro hpn
    refine ⟨hp, ho, hd, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro he
    have h4 : p ∣ 4*n := he.trans (Nat.div_dvd_of_dvd hd)
    have hd4 := (hp.dvd_mul.mp h4).resolve_right hpn
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) hd4
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hp.two_le
    exact ho.not_two_dvd_nat (by omega)

/- The least prime missing from n can use all smaller prime divisors of m.
   It suffices to transfer gcd(m,p-1), avoiding any assumption that n is
   itself squarefree or satisfies an exponent identity. -/
lemma escape (n m : ℕ) (hm : Odd m) (hs : Squarefree m)
    (h : ∀ a : ZMod m, a ^ (4*m+1) = a) (hb : ¬ m ∣ n) :
    ∃ p : ℕ, p ∣ m ∧ IsTodaPrime n p := by
  classical
  have hmiss : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬p ∣ n := by
    by_contra! hall
    exact hb (dvd_of_prime_test hs hall)
  let p := Nat.find hmiss
  obtain ⟨hp, hpm, hpn⟩ : p.Prime ∧ p ∣ m ∧ ¬p ∣ n := Nat.find_spec hmiss
  have ho := hp.odd_of_ne_two (fun e => hm.not_two_dvd_nat (e ▸ hpm))
  have hfac := (exponent_test m (Nat.pos_of_ne_zero hs.ne_zero) hs).mp h p hp hpm
  have hg : Nat.gcd m (p-1) ∣ n := by
    apply dvd_of_prime_test (hs.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    intro q hq hqd
    have hqm := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqp := hqd.trans (Nat.gcd_dvd_right _ _)
    have hlt : q < p := by
      have := hp.two_le
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) hqp
      omega
    exact Classical.byContradiction (fun hqn => Nat.find_min hmiss hlt ⟨hq, hqm, hqn⟩)
  have hd : p-1 ∣ 4*n := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left 4 hg)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hfac (dvd_mul_left _ _)
  exact ⟨p, hpm, (toda_iff hp ho hd).mpr hpn⟩

lemma extend (n q : ℕ) (hn : 0 < n) (hs : Squarefree n)
    (h : ∀ a : ZMod n, a ^ (4*n+1) = a) (hq : IsTodaPrime n q) :
    Squarefree (n*q) ∧ ∀ a : ZMod (n*q), a ^ (4*(n*q)+1) = a := by
  have hp := hq.1
  have hnq := (toda_iff hp hq.2.1 hq.2.2.1).mp hq
  have hsf := Nat.squarefree_mul_iff.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr hnq).symm, hs, hp.prime.squarefree⟩
  refine ⟨hsf, (exponent_test _ (Nat.mul_pos hn hp.pos) hsf).mpr ?_⟩
  intro p hp' hpm
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  rcases hp'.dvd_mul.mp hpm with hpn | hpq
  · exact (exponent_test n hn hs).mp h p hp' hpn
  · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hpq]
    exact hq.2.2.1

/-- Exponent-test moduli avoiding 5 are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬5 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

/-- Omit any one other Toda prime of the seed. The modulus can depend on
    the prime, and need not be divisible by the seed. -/
def H2 : Prop :=
  ∀ r : ℕ, IsTodaPrime 273 r → r ≠ 5 →
    ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬r ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

lemma intersection {m t : ℕ} (hm : ∀ a : ZMod m, a ^ (4*m+1) = a)
    (ht : ∀ a : ZMod t, a ^ (4*t+1) = a) (hmp : 0 < m) (htp : 0 < t) :
    ∀ a : ZMod (m.gcd t), a ^ (4*m.gcd t+1) = a := by
  have sm := automatic_squarefree m hmp hm
  have st := automatic_squarefree t htp ht
  have dg := Nat.gcd_dvd_left m t
  have sg := sm.squarefree_of_dvd dg
  apply (exponent_test _ (Nat.pos_of_ne_zero sg.ne_zero) sg).mpr
  intro p hp hg
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((exponent_test m hmp sm).mp hm p hp (hg.trans dg))
    ((exponent_test t htp st).mp ht p hp (hg.trans (Nat.gcd_dvd_right _ _)))

/-- For ANY seed with a Toda prime, every failure above the seed contains
    the entire family avoiding some Toda prime of the seed.

    If there is a nondividing admissible modulus, take the least such m.
    Its escaping prime is also the escaping prime of every other witness t,
    since n is a failure. The gcd is therefore itself a witness and minimality
    gives m ∣ t. A prime escaping from m at the seed divides every witness. -/
lemma root_omission {s n : ℕ} (hseed : ∃ p, IsTodaPrime s p) (hsn : s ∣ n)
    (hbad : ¬ ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) :
    ∃ r, IsTodaPrime s r ∧ ∀ m, Odd m → ¬ r ∣ m →
      (∀ a : ZMod m, a ^ (4*m+1) = a) → m ∣ n := by
  classical
  by_cases he : ∃ m : ℕ, Odd m ∧ (∀ a : ZMod m, a ^ (4*m+1) = a) ∧ ¬ m ∣ n
  · let m := Nat.find he
    obtain ⟨ho,hm,hmn⟩ : Odd m ∧ (∀ a : ZMod m, a ^ (4*m+1) = a) ∧ ¬ m ∣ n :=
      Nat.find_spec he
    have mp := Nat.pos_of_ne_zero (show m ≠ 0 from fun e => ho.not_two_dvd_nat (e.symm ▸ dvd_zero _))
    have sm := automatic_squarefree _ mp hm
    obtain ⟨r,hrm,hr⟩ := escape s m ho sm hm (fun h => hmn (h.trans hsn))
    refine ⟨r,hr,?_⟩
    intro t hot hrt ht
    by_contra htn
    have tp := Nat.pos_of_ne_zero (show t ≠ 0 from fun e => hrt (e.symm ▸ dvd_zero _))
    obtain ⟨p,hpm,hp⟩ := escape n m ho sm hm hmn
    obtain ⟨q,hqt,hq⟩ := escape n t hot (automatic_squarefree _ tp ht) ht htn
    have e : p = q := by
      by_contra hne
      exact hbad ⟨p,q,hne,hp,hq⟩
    have hpt : p ∣ t := e.symm ▸ hqt
    have hgn : ¬ m.gcd t ∣ n := fun h =>
      (toda_iff hp.1 hp.2.1 hp.2.2.1).mp hp ((Nat.dvd_gcd hpm hpt).trans h)
    have og : Odd (m.gcd t) := Nat.not_even_iff_odd.mp (fun hv =>
      ho.not_two_dvd_nat ((even_iff_two_dvd.mp hv).trans (Nat.gcd_dvd_left _ _)))
    have hle : m ≤ m.gcd t := Nat.find_min' he ⟨og,intersection hm ht mp tp,hgn⟩
    have hge := Nat.le_of_dvd mp (Nat.gcd_dvd_left m t)
    have hd : m ∣ t := by
      rw [le_antisymm hle hge]
      exact Nat.gcd_dvd_right _ _
    exact hrt (hrm.trans hd)
  · obtain ⟨r,hr⟩ := hseed
    exact ⟨r,hr,fun t ho _ ht => Classical.byContradiction (fun h => he ⟨t,ho,ht,h⟩)⟩

lemma seed : ∀ a : ZMod 273, a ^ (4*273+1) = a := by
  have h1 : ∀ a : ZMod 1, a ^ (4*1+1) = a := fun a => Subsingleton.elim _ _
  have h3 := extend 1 3 (by decide) squarefree_one h1 (by unfold IsTodaPrime; decide)
  have h21 := extend 3 7 (by decide) h3.1 h3.2 (by unfold IsTodaPrime; decide)
  exact (extend 21 13 (by decide) h21.1 h21.2 (by unfold IsTodaPrime; decide)).2

/-- The converse works at every finite threshold B. Start from the seed and
    keep adjoining a Toda prime different from r until the threshold is passed. -/
lemma finite_converse (B : ℕ)
    (h : ∀ n : ℕ, 0 < n → 273 ∣ n → n ≤ B →
      ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q)
    (r : ℕ) (hr : IsTodaPrime 273 r) :
    ∃ m : ℕ, B < m ∧ 273 ∣ m ∧ Odd m ∧ ¬r ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a := by
  induction B with
  | zero =>
    exact ⟨273, by decide, dvd_refl _, by decide,
      (toda_iff hr.1 hr.2.1 hr.2.2.1).mp hr, seed⟩
  | succ B ih =>
    obtain ⟨n,hB,hs,ho,hnr,he⟩ := ih (fun n hn hd hl => h n hn hd (Nat.le_succ_of_le hl))
    by_cases hl : B+1 < n
    · exact ⟨n,hl,hs,ho,hnr,he⟩
    have hn : 0 < n := by omega
    obtain ⟨p,q,hpq,hp,hq⟩ := h n hn hs (by omega)
    have good : ∃ t, t ≠ r ∧ IsTodaPrime n t := by
      by_cases e : p = r
      · exact ⟨q,fun hqr => hpq (e.trans hqr.symm),hq⟩
      exact ⟨p,e,hp⟩
    obtain ⟨t,ht,htoda⟩ := good
    have hlt : n < n*t := lt_mul_of_one_lt_right hn htoda.1.one_lt
    have hrt : ¬ r ∣ t := fun e => ht ((Nat.prime_dvd_prime_iff_eq hr.1 htoda.1).mp e).symm
    exact ⟨n*t,by omega,dvd_mul_of_dvd_left hs _,ho.mul htoda.2.1,
      fun e => hrt ((hr.1.dvd_mul.mp e).resolve_left hnr),
      (extend n t hn (automatic_squarefree n hn he) he htoda).2⟩

lemma five : IsTodaPrime 273 5 := by unfold IsTodaPrime; decide

lemma necessity (h : OMA.R_arxiv_2511_19744_R1.H2) : H1 ∧ H2 := by
  have grow (r : ℕ) (hr : IsTodaPrime 273 r) (B : ℕ) :
      ∃ m, B < m ∧ Odd m ∧ ¬r ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a := by
    obtain ⟨m,hm,_,ho,hd,he⟩ := finite_converse B (fun n hn hs _ => h n hn hs) r hr
    exact ⟨m,hm,ho,hd,he⟩
  exact ⟨grow 5 five,fun r hr _ => grow r hr⟩

/-- The first omission hypothesis in the parallel 55 argument suffices for
    all the non-5 roots here. A modulus omitting 3 cannot contain 7 or 13.
    Its gcd with 273 is therefore 1. -/
lemma other_roots_of_omit_three
    (h : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a) :
    H2 := by
  intro r hr hr5 B
  obtain ⟨m,hB,ho,h3,he⟩ := h B
  have mp : 0 < m := by omega
  have pred := (exponent_test m mp (automatic_squarefree m mp he)).mp he
  have hcop : Nat.Coprime 273 m := by
    change Nat.Coprime (3 * 7 * 13) m
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    refine ⟨⟨Nat.prime_three.coprime_iff_not_dvd.mpr h3,
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr ?_⟩,
      (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr ?_⟩
    · intro hd
      have hx := pred 7 (by decide) hd
      exact h3 ((Nat.prime_three.dvd_mul.mp ((by decide : 3 ∣ 7-1).trans hx)).resolve_left (by decide))
    · intro hd
      have hx := pred 13 (by decide) hd
      exact h3 ((Nat.prime_three.dvd_mul.mp ((by decide : 3 ∣ 13-1).trans hx)).resolve_left (by decide))
  refine ⟨m,hB,ho,?_,he⟩
  intro hdiv
  have hd := Nat.dvd_gcd hr.2.2.1 (pred r hr.1 hdiv)
  rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < 4) hd
  have := hr.1.two_le
  have := Nat.odd_iff.mp hr.2.1
  have nr : r ≠ 3 := fun e => h3 (e ▸ hdiv)
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H2 := by
  intro h1 h2 n hn hs
  by_contra hbad
  obtain ⟨r,hr,all_dvd⟩ := root_omission ⟨5,five⟩ hs hbad
  have grow : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬r ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a := by
    by_cases e : r = 5
    · subst r
      exact h1
    exact h2 r hr e
  obtain ⟨m,hm,ho,hrm,he⟩ := grow n
  exact (not_le_of_gt hm) (Nat.le_of_dvd hn (all_dvd m ho hrm he))

end OMA.R_arxiv_2511_19744_R1_H2_R3
