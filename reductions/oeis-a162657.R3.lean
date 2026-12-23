import OMAStatements.S_oeis_a162657

/-!
# A162657. An explicit obstruction to adjoining a prime power

Credit: @yaosio

Write n = N q^a with q prime to N. Split sigma(q^a) = t w with t supported
on N and w prime to N. By induction on the number of primes, N t has
a witness M = N t k. We can use M q^a unless q divides sigma(M).

Here is a size obstruction to that divisibility. For ANY representation
t v = L q + s with v prime to N and L,s nonnegative, a collision requires

  q < 2 k   or   q <= max(L,s) N^2 k.

In particular take L = s = 1 for a = 1. Thus for N >= 2, even when t is
as large as q+1, a multiplier k < q/N^2 suffices. A uniform multiplier
bound for a fixed support gives all sufficiently large prime extensions.
More generally L = 0 and s = t always work by taking v = 1. The bound
then rules out collisions for large q even at higher multiplicities when
t and the multiplier stay small.

Indeed q must divide a geometric sum at some p^e exactly dividing M.
For p outside N we have p^e dividing k. Otherwise p^(e+1) = 1 mod q.
Writing c = (M/p^e) v and D = p N k gives
    c p^(e+1) = D (L q + s).
Thus c = D s mod q, and c <= D max(L,s). Equality c = D s is
impossible since p does not divide c. This is the source of the bound.

H1 concerns powerful numbers only. H2 concerns numbers with at least one
prime of multiplicity one. Both require a collision for EVERY deletion
and EVERY lower-support witness, with the indicated size constraints.
-/

namespace OMA.R_oeis_a162657_R3

open ArithmeticFunction

theorem geom_bound (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range (e+1), p^i) < 2 * p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p^e) hp
    omega

theorem source_factor {q M : ℕ} (hq : q.Prime) (hM : 0 < M) (hd : q ∣ sigma 1 M) :
    ∃ p e r : ℕ, p.Prime ∧ M = p^e*r ∧ ¬ p ∣ r ∧
      q ∣ ∑ i ∈ Finset.range (e+1), p^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hM.ne'] at hd
  simp only [mul_one, hq.prime.dvd_finsetProd_iff] at hd
  obtain ⟨p,hp,h⟩ := hd
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact ⟨p,M.factorization p,M / p ^ M.factorization p,hp',
    (Nat.ordProj_mul_ordCompl_eq_self M p).symm,Nat.not_dvd_ordCompl hp' hM.ne',h⟩

theorem residue_bound {p e c D q L s : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ c) (hd : p ∣ D) (hq : 0 < q)
    (hg : q ∣ ∑ i ∈ Finset.range (e+1), p^i)
    (he : c * p^(e+1) = D * (L*q+s)) : q ≤ D * max L s := by
  obtain ⟨j,hj⟩ := hg
  have hgeom := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le, hj, mul_assoc] at hgeom
  have hbig : q+1 ≤ p^(e+1) := by
    have hpos : 0 < j*(p-1) := by
      by_contra! hz
      rw [show j*(p-1) = 0 by omega, mul_zero, zero_add] at hgeom
      have h := Nat.le_self_pow (show e+1 ≠ 0 by omega) p
      have := hp.two_le
      omega
    rw [← hgeom]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hpos) _
  have hc : c ≤ D * max L s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q+1 by omega)
    calc
      c*(q+1) ≤ c*p^(e+1) := Nat.mul_le_mul_left c hbig
      _ = D*(L*q+s) := he
      _ ≤ D*(max L s*q + max L s) := Nat.mul_le_mul_left D
        (Nat.add_le_add (Nat.mul_le_mul_right q (le_max_left _ _)) (le_max_right _ _))
      _ = D * max L s * (q+1) := by ring
  by_contra! hlt
  have heq : q * (c * (j*(p-1))) + c = q * (D*L) + D*s := by
    rw [← hgeom] at he
    calc
      _ = c * (q * (j*(p-1)) + 1) := by ring
      _ = D * (L*q+s) := he
      _ = _ := by ring
  have hmod := congrArg (fun x : ℕ => x % q) heq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt hc hlt),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left D (le_max_right L s)) hlt)] at hmod
  exact hn (hmod.symm ▸ dvd_mul_of_dvd_left hd s)

theorem collision {N t k q L s v : ℕ} (hN : 0 < N) (ht : 0 < t) (hk : 0 < k)
    (hq : q.Prime) (hsupp : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N)
    (hv : Nat.Coprime v N) (he : t*v = L*q+s)
    (h : q ∣ sigma 1 (N*t*k)) : q < 2*k ∨ q ≤ max L s * N^2 * k := by
  obtain ⟨p,e,r,hp,hm,hr,hg⟩ := source_factor hq (by positivity) h
  by_cases hpn : p ∣ N
  · right
    have hn : ¬ p ∣ r*v := by
      intro hd
      rcases hp.dvd_mul.mp hd with h1|h1
      · exact hr h1
      · exact hp.not_dvd_one (show p ∣ 1 from hv.gcd_eq_one ▸ Nat.dvd_gcd h1 hpn)
    have eq : r*v*p^(e+1) = (p*N*k)*(L*q+s) := by
      rw [← he, pow_succ]
      calc
        _ = p * (p^e*r) * v := by ring
        _ = _ := by rw [← hm]; ring
    have hq' := residue_bound hp hn (dvd_mul_of_dvd_left (dvd_mul_right p N) k) hq.pos hg eq
    calc
      q ≤ p*N*k*max L s := hq'
      _ ≤ N*N*k*max L s := by gcongr; exact Nat.le_of_dvd hN hpn
      _ = _ := by ring
  · left
    have hpc : Nat.Coprime p (N*t) := by
      rw [hp.coprime_iff_not_dvd]
      exact fun hd => (hp.dvd_mul.mp hd).elim hpn (fun hpt => hpn (hsupp p hp hpt))
    have hpk : p^e ∣ k := (hpc.pow_left e).dvd_of_dvd_mul_left ⟨r,hm⟩
    have hpos : 0 < ∑ i ∈ Finset.range (e+1), p^i := by
      rw [← sigma_one_apply_prime_pow hp]
      exact sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)
    exact lt_of_le_of_lt (Nat.le_of_dvd hpos hg) (lt_of_lt_of_le (geom_bound p e hp.two_le)
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hk hpk)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27372216853668a7e6a30ba4643e64e848147300/reductions/oeis-a162657.R1.lean#L157-L182 (via LTS Wiki)
-- Credit to @notswizz for den_of, sum_split and not_dvd_S.
theorem den_of (m n A : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (∑ d ∈ m.divisors, d) * n = A * m) (hc : Nat.Coprime A n) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  have e : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = ((A:ℤ):ℚ) / ((n:ℤ):ℚ) := by
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * n = A * m := by exact_mod_cast h
    push_cast
    rw [div_eq_div_iff hm' hn']
    push_cast at h'
    linarith
  rw [e]
  have := Rat.den_div_eq_of_coprime (a := (A:ℤ)) (b := (n:ℤ)) (by exact_mod_cast hn)
    (by simpa using hc)
  exact_mod_cast this

theorem sum_split (p k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p^i = 1 + p * ∑ i ∈ Finset.range k, p^i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem not_dvd_S (p k : ℕ) (hp : p.Prime) : ¬ p ∣ ∑ i ∈ Finset.range (k+1), p^i := by
  rw [sum_split]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem split_support (N A : ℕ) (ha : 0 < A) :
    ∃ t w : ℕ, 0 < t ∧ A = t*w ∧ Nat.Coprime w N ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases hc : Nat.Coprime A N
    · exact ⟨1,A,one_pos,(one_mul _).symm,hc,fun p hp hd => (hp.not_dvd_one hd).elim⟩
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show A.gcd N ≠ 1 from hc)
    have hN := hg.trans (Nat.gcd_dvd_right A N)
    obtain ⟨b,rfl⟩ := hg.trans (Nat.gcd_dvd_left A N)
    have hb : 0 < b := Nat.pos_of_dvd_of_pos (dvd_mul_left b p) ha
    obtain ⟨t,w,ht,he,hw,hs⟩ := ih b (by nlinarith [hp.two_le]) hb
    refine ⟨p*t,w,Nat.mul_pos hp.pos ht,by rw [he, mul_assoc],hw,?_⟩
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
    · exact hs r hr h

theorem join_witness {N q a t w k u : ℕ}
    (hq : q.Prime) (hNq : ¬ q ∣ N) (hsupp : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N)
    (he : sigma 1 (q^a) = t*w) (hw : Nat.Coprime w N)
    (hk : 0 < k) (hs : sigma 1 (N*t*k) = k*u) (hu : Nat.Coprime u (N*t))
    (hqu : ¬ q ∣ k*u) :
    0 < t*k ∧ sigma 1 (N*q^a*(t*k)) = t*k*(u*w) ∧ Nat.Coprime (u*w) (N*q^a) := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos (show t ∣ sigma 1 (q^a) from ⟨w,he⟩)
    (sigma_pos _ _ (pow_ne_zero _ hq.ne_zero))
  have hqt : ¬ q ∣ t := fun hd => hNq (hsupp q hq hd)
  have hqku := hq.coprime_iff_not_dvd.mpr hqu
  have hqk := Nat.Coprime.of_dvd_right (dvd_mul_right k u) hqku
  have hqu' := Nat.Coprime.of_dvd_right (dvd_mul_left u k) hqku
  have hcop : Nat.Coprime (N*t*k) (q^a) :=
    (((hq.coprime_iff_not_dvd.mpr hNq).mul_right
      (hq.coprime_iff_not_dvd.mpr hqt)).mul_right hqk).symm.pow_right a
  have hqw : ¬ q ∣ w := by
    intro hd
    apply not_dvd_S q a hq
    rw [← sigma_one_apply_prime_pow hq, he]
    exact dvd_mul_of_dvd_right hd t
  refine ⟨Nat.mul_pos ht hk,?_,?_⟩
  · rw [show N*q^a*(t*k) = N*t*k*q^a by ring,
      isMultiplicative_sigma.map_mul_of_coprime hcop, hs, he]
    ring
  · exact ((Nat.Coprime.of_dvd_right (dvd_mul_right N t) hu).mul_right
      (hqu'.symm.pow_right a)).mul_left
        (hw.mul_right ((hq.coprime_iff_not_dvd.mpr hqw).symm.pow_right a))

/-- No assumption about how the lower witness was obtained. -/
theorem extend_prime {N q t w k u : ℕ}
    (hN : 2 ≤ N) (hq : q.Prime) (ht : 0 < t) (hk : 0 < k)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ N)
    (he : q+1 = t*w) (hw : Nat.Coprime w N)
    (hs : sigma 1 (N*t*k) = k*u) (hu : Nat.Coprime u (N*t))
    (hlarge : N^2*k < q) :
    (((∑ d ∈ (N*t*k*q).divisors, d : ℕ) : ℚ) / ((N*t*k*q : ℕ) : ℚ)).den = N*q := by
  have hN' : 0 < N := by omega
  have hbound : 2*k ≤ N^2*k := Nat.mul_le_mul_right k (by nlinarith)
  have hnq : ¬ q ∣ N := by
    intro hd
    have : N ≤ N^2*k := le_trans (by nlinarith : N ≤ N^2) (Nat.le_mul_of_pos_right _ hk)
    exact (not_lt_of_ge (Nat.le_of_dvd hN' hd)) (this.trans_lt hlarge)
  have hqu : ¬ q ∣ k*u := by
    intro hd
    rw [← hs] at hd
    rcases collision (L := 1) (s := 1) hN' ht hk hq hsupp hw
      (by rw [← he, one_mul]) hd with h|h
    · omega
    · simp only [max_self,one_mul] at h
      omega
  have he' : sigma 1 (q^1) = t*w := by
    rw [sigma_one_apply_prime_pow hq, ← he]
    simp [Finset.sum_range_succ, add_comm]
  obtain ⟨_,hm,hc⟩ := join_witness hq hnq hsupp he' hw hk hs hu hqu
  rw [pow_one] at hm hc
  refine den_of _ _ (u*w) (by have := hq.pos; positivity) (Nat.mul_pos hN' hq.pos) ?_ hc
  rw [← sigma_one_apply, show N*t*k*q = N*q*(t*k) by ring, hm]
  ring

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Nat.Coprime (sigma 1 n) n →
    ¬ (∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q) →
    (∀ N q a : ℕ, 0 < N → q.Prime → 0 < a → ¬ q ∣ N → n = N*q^a →
      ∃ t w : ℕ, 0 < t ∧ sigma 1 (q^a) = t*w ∧ Nat.Coprime w N ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ k u : ℕ, 0 < k ∧ sigma 1 (N*t*k) = k*u ∧ Nat.Coprime u (N*t)) ∧
        ∀ k u : ℕ, 0 < k → sigma 1 (N*t*k) = k*u → Nat.Coprime u (N*t) →
          q ∣ k*u ∧ ∀ v L s : ℕ, Nat.Coprime v N → t*v = L*q+s →
            q < 2*k ∨ q ≤ max L s * N^2 * k) →
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Nat.Coprime (sigma 1 n) n →
    (∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q) →
    (∀ N q a : ℕ, 0 < N → q.Prime → 0 < a → ¬ q ∣ N → n = N*q^a →
      ∃ t w : ℕ, 0 < t ∧ sigma 1 (q^a) = t*w ∧ Nat.Coprime w N ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ k u : ℕ, 0 < k ∧ sigma 1 (N*t*k) = k*u ∧ Nat.Coprime u (N*t)) ∧
        ∀ k u : ℕ, 0 < k → sigma 1 (N*t*k) = k*u → Nat.Coprime u (N*t) →
          q ∣ k*u ∧ ∀ v L s : ℕ, Nat.Coprime v N → t*v = L*q+s →
            q < 2*k ∨ q ≤ max L s * N^2 * k) →
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n

theorem build (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n := by
  induction n using WellFounded.induction (measure (fun x : ℕ => x.primeFactors.card)).wf with
  | h n ih =>
    by_cases hc : Nat.Coprime (sigma 1 n) n
    · exact ⟨1,sigma 1 n,one_pos,by simp,hc⟩
    by_contra hbad
    have obstruction : (∀ N q a : ℕ, 0 < N → q.Prime → 0 < a → ¬ q ∣ N → n = N*q^a →
      ∃ t w : ℕ, 0 < t ∧ sigma 1 (q^a) = t*w ∧ Nat.Coprime w N ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ k u : ℕ, 0 < k ∧ sigma 1 (N*t*k) = k*u ∧ Nat.Coprime u (N*t)) ∧
        ∀ k u : ℕ, 0 < k → sigma 1 (N*t*k) = k*u → Nat.Coprime u (N*t) →
          q ∣ k*u ∧ ∀ v L s : ℕ, Nat.Coprime v N → t*v = L*q+s →
            q < 2*k ∨ q ≤ max L s * N^2 * k) := by
      intro N q a hN hq ha hqn he
      obtain ⟨t,w,ht,hs,hw,hsupp⟩ := split_support N _ (sigma_pos 1 (q^a) (pow_ne_zero _ hq.ne_zero))
      have hsub : (N*t).primeFactors ⊂ n.primeFactors := by
        have hdiv : N ∣ n := ⟨q^a,he⟩
        constructor
        · intro p hp
          obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
          have hpn : p ∣ N := (hp'.dvd_mul.mp hd).elim id (hsupp p hp')
          exact Nat.mem_primeFactors.mpr ⟨hp',hpn.trans hdiv,hn.ne'⟩
        · intro hinc
          have hqq : q ∣ n := by
            rw [he]
            exact dvd_mul_of_dvd_right (dvd_pow_self q ha.ne') _
          have hqt := hinc (Nat.mem_primeFactors.mpr ⟨hq,hqq,hn.ne'⟩)
          exact hqn ((hq.dvd_mul.mp (Nat.mem_primeFactors.mp hqt).2.1).elim id (hsupp q hq))
      refine ⟨t,w,ht,hs,hw,hsupp,ih (N*t) (Finset.card_lt_card hsub) (Nat.mul_pos hN ht),?_⟩
      intro k u hk hku hu
      have hd : q ∣ k*u := by
        by_contra hqku
        apply hbad
        rw [he]
        exact ⟨t*k,u*w,join_witness hq hqn hsupp hs hw hk hku hu hqku⟩
      exact ⟨hd,fun v L s hv hv' => collision hN ht hk hq hsupp hv hv' (by rw [hku]; exact hd)⟩
    apply hbad
    by_cases hsingle : ∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q
    · exact h2 n hn hc hsingle obstruction
    · exact h1 n hn hc hsingle obstruction

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162657.main := by
  intro h1 h2 n hn
  obtain ⟨k,u,hk,hs,hc⟩ := build h1 h2 n hn
  refine ⟨n*k,Nat.mul_pos hn hk,den_of _ _ u (Nat.mul_pos hn hk) hn ?_ hc⟩
  rw [← sigma_one_apply,hs]
  ring

end OMA.R_oeis_a162657_R3
