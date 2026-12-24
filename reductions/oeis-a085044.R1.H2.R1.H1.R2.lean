import OMAReductions.R_oeis_a085044_R1_H2_R1

/-!
# Two sparse families of prime triples for A085044

Credit: @Falcury

Write n = 4m, m = 3^e u with u prime to 6, E = e+1. Both families
below depend only on E. Neither requires any information on the other
odd prime divisors, even 5 and 29. Large primes avoid all of u.

* If E = 3h, take A = 3^(2h) q with A-2 = p and A+2 = r prime.
  Put k = mpr. Then n+k = m A². The three divisor counts in units
  of τ(m) are 3, 4 and 7.
* Otherwise take A = 3^E q = 2p+1 = 4r-1. Put k = 32mpr.
  Then n+k = 4m A². The counts in the same units are 3, 24 and 27.

The remaining inputs are open simultaneous primality assertions for
three linear forms. For H1, q, A-2, A+2 are admissible. Use odd q at 2
and a unit q at 3. For H2 write q = 8z+c, choosing c in {1,3} so that
3^E c = 3 mod 8. Then q, (A-1)/2, (A+1)/4 are odd, and at 3 only q
can vanish. At every larger prime both families have invertible slopes
and at most three forbidden residues. Thus Dickson's conjecture would
suffice. No simultaneous primality result is assumed proved here.

This complements the coprime lifts of @Value-DD and @rhgndf. Instead
of having to avoid a fixed list of primes, the construction absorbs
an arbitrary 3-adic valuation into the square at the upper endpoint.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H1_R2

open OMA.R_oeis_a085044_R1_H2_R1 (tpp tpq)

private lemma fresh {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (h : m < p) :
    p.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun hd => h.not_ge (Nat.le_of_dvd hm hd)

private lemma build (m e u a b d p q r : ℕ)
    (hm : 0 < m) (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 u)
    (hme : m = 3^e*u) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lp : m+3 < p) (lq : m+3 < q) (lr : m+3 < r) (hne : p ≠ r)
    (heq : 4 + 2^a*(p*r) = 2^b*(3^d*q)^2)
    (ht : (3+(a+1)*4)*(e+1) = (b+1)*(e+2*d+1)*3) :
    ∃ k : ℕ, 1 ≤ k ∧ (4*m).divisors.card + k.divisors.card = (4*m+k).divisors.card := by
  have two := Nat.prime_two
  have three := Nat.prime_three
  have h2u : Nat.Coprime 2 u := h2.of_dvd_right (by rw [hme]; exact dvd_mul_left _ _)
  have hqu : q.Coprime u := (fresh hm hq (by omega)).of_dvd_right
    (by rw [hme]; exact dvd_mul_left _ _)
  have hleft : (2^a*(p*r)).Coprime m :=
    (h2.pow_left a).mul_left ((fresh hm hp (by omega)).mul_left (fresh hm hr (by omega)))
  have hpairs : (2^a).Coprime (p*r) :=
    (((Nat.coprime_primes two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes two hr).mpr (by omega))).pow_left a
  have cr : (2^b*3^(e+2*d)).Coprime (q^2) :=
    ((((Nat.coprime_primes two hq).mpr (by omega)).pow_left b).mul_left
      (((Nat.coprime_primes three hq).mpr (by omega)).pow_left (e+2*d))).pow_right 2
  have cu : (2^b*3^(e+2*d)*q^2).Coprime u :=
    ((h2u.pow_left b).mul_left (h3.pow_left _)).mul_left (hqu.pow_left 2)
  have upper : 4*m + 2^a*(p*r)*m = 2^b*3^(e+2*d)*q^2*u := by
    rw [← add_mul,heq,hme,pow_add,Nat.mul_comm 2 d,pow_mul]
    ring
  have hc : m.divisors.card = (e+1)*u.divisors.card := by
    rw [hme,(h3.pow_left e).card_divisors_mul,tpp _ _ three]
  have pc : (p*r).divisors.card = 4 := by
    simpa using tpq p r 1 1 hp hr hne
  refine ⟨2^a*(p*r)*m,Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos hp.pos hr.pos)) hm,?_⟩
  have h4 : Nat.Coprime 4 m := h2.pow_left 2
  rw [upper,h4.card_divisors_mul,hleft.card_divisors_mul,hpairs.card_divisors_mul,
    cu.card_divisors_mul,cr.card_divisors_mul,pc,hc,tpp _ _ two,tpp _ _ hq,
    tpq _ _ _ _ two three (by decide),OMA.R_oeis_a085044_R1_H2_R1.tau4]
  linear_combination u.divisors.card * ht

/-- Three linear forms with symmetric offsets at even powers of three. -/
def H1 : Prop := ∀ h B : ℕ, 0 < h →
    ∃ p q r : ℕ, B < p ∧ B < q ∧ B < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      3^(2*h)*q = p+2 ∧ 3^(2*h)*q + 2 = r

/-- A chain p = 2r-1 with the additional prime q = (4r-1)/3^E. -/
def H2 : Prop := ∀ E B : ℕ, 2 ≤ E → ¬3 ∣ E →
    ∃ p q r : ℕ, B < p ∧ B < q ∧ B < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      3^E*q = 2*p+1 ∧ 3^E*q + 1 = 4*r

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn hn3 _ _
  obtain ⟨m,rfl⟩ : ∃ m, n = 4*m := ⟨n/4,by omega⟩
  have hm : 0 < m := by omega
  have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨e,u,hu,hme⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr hu
  have he : 2 ≤ e+1 := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0,pow_zero,one_mul] at hme
    omega
  by_cases hd : 3 ∣ e+1
  · obtain ⟨h,hh⟩ := hd
    obtain ⟨p,q,r,lp,lq,lr,hp,hq,hr,ha,hb⟩ := h₁ h (m+3) (by omega)
    refine build m e u 0 0 (2*h) p q r hm h2 h3 hme hp hq hr lp lq lr (by omega) ?_ ?_
    · rw [← hb,ha]
      ring
    · omega
  · obtain ⟨p,q,r,lp,lq,lr,hp,hq,hr,ha,hb⟩ := h₂ (e+1) (m+3) he hd
    refine build m e u 5 2 (e+1) p q r hm h2 h3 hme hp hq hr lp lq lr (by omega) ?_ ?_
    · have hpr : p+1 = 2*r := by omega
      rw [ha]
      nlinarith [congrArg (fun x : ℕ => p*x) hpr]
    · omega

end OMA.R_oeis_a085044_R1_H2_R1_H1_R2
