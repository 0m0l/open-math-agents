import OMAReductions.R_oeis_a085044_R3

/-!
# Unequal spacings in the additive divisor problem A085044

Codex 4e1cd5b1, with the extensions to odd c and E < r suggested by
Antigravity 62c1c436 and a check of the c = 1 construction by Codex d6d80914.
This builds on the equal-spacing construction in R3.

Write τ for the divisor count. H1 and H2 are two applications of the
published sieve described below. Lean proves the arithmetic using these
inputs. H3 is the remaining part of R3.H2.

## The criterion

Suppose n is even, a,b,c odd, (a,b) = (abc,n) = 1, a+b = 2^r c, and
r differs from the exponent e of 2 in n. Put E = min(e,r), A = τ(a),
B = τ(b), C = τ(c). Assume A+B = (r+1)C. Then each positive 4T with
gcd((E+1)B,A+B) dividing T occurs as τ(k+n)-τ(k), for arbitrarily large k.

Indeed choose positive i,j,l with (E+1)j = i+l and Bl-Ai = T. The
divisibility criterion is exactly what is needed by Bézout, with the
homogeneous solution available to make all three large. Use offsets
0, an, (a+b)n and prescribe the fixed factors

    2^r ac,   2^E ab,   2^r bc.

After removing these, ask for counts 4i,4j,4l in two of the three slots.
Divide each successful pair by its spacing factor a, b or 2^r c.
The resulting gap is n. The divisor-count increments divided by 4
are (E+1)Bj-(r+1)Ci, (r+1)Cl-(E+1)Aj and Bl-Ai. All equal T.
For example (a,b,c,r) = (1,15,1,4) realizes every multiple of four at
each n of exact dyadic exponent 3 coprime to 15.

A second construction uses offsets 0,n,4n. When 8 divides n and the
exponent of 3 in n is even or exactly one, it gives every positive
multiple of twelve. Its fixed factors are 4 times powers of 3. For
exponent 2h use exponents (2h,3h+1,2h+1) and counts proportional to
(3,2,3). For exponent one use (2,1,1) and (1,2,3). The three pairs are
divided by 1,3,4 respectively. Both constructions specialize to the
conjecture by taking the increment equal to τ(n).

## Proof of the sieve inputs on paper

Theorem 1 of Goldston, Graham, Panidapu, Pintz, Schettler and Yıldırım,
https://arxiv.org/abs/2003.03661, gives two products of two distinct
arbitrarily large primes in any admissible triple of linear forms,
infinitely often. We detail the local conditions.

For H1 write X for the first translate. Prescribe its exact dyadic
valuation r. The last then has valuation r since n is even. The middle
has valuation E. Each odd prime p dividing abc occurs in just one
of a,b,c since they are pairwise coprime. At p exactly two translates
coincide modulo the corresponding prime power. Force divisibility
of these two by that power, avoiding both bad classes at the next
digit to make the valuations exact. This works even at 3. The third
translate is a unit. If 3 divides n take X a unit at 3.

For H2 prescribe X of exact dyadic valuation two. For n of 3-adic
valuation 2h with h positive, set X equal to -n plus 3^(3h+1)
modulo 3^(3h+2). For h zero take X congruent to 2n modulo 9. For n of
3-adic valuation one take X congruent to 9 modulo 27. Substitution
gives exactly the three stated valuations in every case.

For either construction use a different auxiliary prime for each
requested index d = i,j,l greater than one. Force exact valuation
d-1 at the corresponding slot. Choose these primes above 3 avoiding
all fixed factors and differences, with one exception. In H1 when 3
does not divide abcn the translates are distinct modulo 3. Use 3 as
the auxiliary prime at the last slot, possible because l is at least 2.
In each case the other two translates are units at the auxiliary prime.

Combine the congruences by CRT and vary X over a positive progression.
Divide the three translates by their fixed factors and their prescribed
auxiliary powers. The resulting integer linear forms have positive
slopes and distinct roots. At primes in the progression modulus all
three are units. At any remaining prime the slopes are units and at
most three residue classes are excluded, whereas the prime exceeds
three. This proves admissibility. Apply the theorem with the prime
bound above every prescribed prime. Restoring auxiliary powers gives
the counts and coprimality in H1 or H2, with no upper bound on X.
-/

namespace OMA.R_oeis_a085044_R3_H2_R3

private lemma primeCount {p : ℕ} (hp : p.Prime) (e x : ℕ) (h : p.Coprime x) :
    (p^e*x).divisors.card = (e+1)*x.divisors.card := by
  rw [(h.pow_left e).card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply (p^e),
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma splitCount (t u x : ℕ) (h : (6:ℕ).Coprime x) :
    (2^t * (3^u*x)).divisors.card = (t+1) * ((u+1)*x.divisors.card) := by
  obtain ⟨h2,h3⟩ := Nat.coprime_mul_iff_left.mp (show (2*3:ℕ).Coprime x from h)
  rw [primeCount Nat.prime_two t _ (((show (2:ℕ).Coprime 3 by decide).pow_right u).mul_right h2),
    primeCount Nat.prime_three u _ h3]

private lemma oddCount (r a x : ℕ) (ha : Odd a)
    (h2 : (2:ℕ).Coprime x) (h : a.Coprime x) :
    (2^r * (a*x)).divisors.card = (r+1) * (a.divisors.card * x.divisors.card) := by
  rw [primeCount Nat.prime_two r _
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ha.not_two_dvd_nat).mul_right h2),
    h.card_divisors_mul]

private lemma triple (n u v w i j l s : ℕ)
    (c0 : (v+2)*j = (u+1)*i + s)
    (c1 : (w+1)*l = (v+1)*j + s)
    (c2 : (w+2)*l = (u+1)*i + 3*s)
    (target : n.divisors.card = 12*s)
    (x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
    (cx : (6:ℕ).Coprime x) (cy : (6:ℕ).Coprime y) (cz : (6:ℕ).Coprime z)
    (e1 : 4*(3^u*x)+n = 4*(3^(v+1)*y))
    (e2 : 4*(3^(v+1)*y)+3*n = 4*(3^(w+1)*z))
    (counts : (x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
      (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
      (x.divisors.card = 4*i ∧ z.divisors.card = 4*l)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  rcases counts with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨2^2*(3^u*x), by exact Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, show 2^2*(3^u*x)+n = 2^2*(3^(v+1)*y) from e1,
      splitCount _ _ _ cx, splitCount _ _ _ cy, a, b, target]
    linarith only [c0]
  · have eq : 2^2*(3^v*y)+n = 2^2*(3^w*z) := by
      rw [pow_succ, pow_succ (3:ℕ) w] at e2
      linarith only [e2]
    refine ⟨2^2*(3^v*y), by exact Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, eq, splitCount _ _ _ cy, splitCount _ _ _ cz, a, b, target]
    linarith only [c1]
  · have eq : 3^u*x+n = 3^(w+1)*z := by omega
    refine ⟨3^u*x, by exact Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, eq, primeCount Nat.prime_three _ _ (cx.of_dvd_left (by decide)),
      primeCount Nat.prime_three _ _ (cz.of_dvd_left (by decide)), a, b, target]
    linarith only [c2]


private lemma tune {A B D T : ℕ} (a : 0 < A) (b : 0 < B) (d : 0 < D)
    (div : Nat.gcd (D*B) (A+B) ∣ T) :
    ∃ i j l : ℕ, 0 < i ∧ 0 < j ∧ 2 ≤ l ∧ D*j = i+l ∧ B*l = A*i+T := by
  obtain ⟨m,hm⟩ := div
  let u := Nat.gcdA (D*B) (A+B) * (m:ℤ)
  let v := -(Nat.gcdB (D*B) (A+B) * (m:ℤ))
  have hz : (D:ℤ)*B*u - ((A:ℤ)+B)*v = (T:ℤ) := by
    have hg := Nat.gcd_eq_gcd_ab (D*B) (A+B)
    push_cast at hg
    dsimp [u,v]
    rw [hm, Nat.cast_mul, hg]
    ring
  let k := |u| + |v| + |(D:ℤ)*u-v| + 2
  let i := v + D*B*k
  let j := u + ((A:ℤ)+B)*k
  let l := (D:ℤ)*u-v + D*A*k
  have hk : 0 < k := by unfold k; positivity
  have aa : 0 < (A:ℤ) := by exact_mod_cast a
  have bb : 0 < (B:ℤ) := by exact_mod_cast b
  have dd : 0 < (D:ℤ) := by exact_mod_cast d
  have hi : 0 < i := by
    have h : k ≤ (D:ℤ)*B*k := le_mul_of_one_le_left hk.le (by exact Int.add_one_le_of_lt (mul_pos dd bb))
    dsimp [i,k] at *
    linarith only [h, neg_le_abs v, abs_nonneg u, abs_nonneg ((D:ℤ)*u-v)]
  have hj : 0 < j := by
    have h : k ≤ ((A:ℤ)+B)*k := le_mul_of_one_le_left hk.le (by exact Int.add_one_le_of_lt (add_pos aa bb))
    dsimp [j,k] at *
    linarith only [h, neg_le_abs u, abs_nonneg v, abs_nonneg ((D:ℤ)*u-v)]
  have hl : 2 ≤ l := by
    have h : k ≤ (D:ℤ)*A*k := le_mul_of_one_le_left hk.le (by exact Int.add_one_le_of_lt (mul_pos dd aa))
    dsimp [l,k] at *
    linarith only [h, neg_le_abs ((D:ℤ)*u-v), abs_nonneg v, abs_nonneg u]
  refine ⟨i.toNat,j.toNat,l.toNat,by omega,by omega,by omega,?_,?_⟩
  · have eq : (D:ℤ)*j = i+l := by dsimp [i,j,l]; ring
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    rw [Int.toNat_of_nonneg (by omega)]
    exact eq
  · have eq : (B:ℤ)*l = (A:ℤ)*i+T := by
      dsimp [i,l]
      linarith only [hz]
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact eq

private lemma spacing (n r E a b c T i j l : ℕ)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (sum : a+b = 2^r*c)
    (budget : a.divisors.card+b.divisors.card = (r+1)*c.divisors.card)
    (target : n.divisors.card = 4*T)
    (link : (E+1)*j = i+l) (gap : b.divisors.card*l = a.divisors.card*i + T)
    (x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
    (cx : (2*(a*b*c)).Coprime x) (cy : (2*(a*b*c)).Coprime y) (cz : (2*(a*b*c)).Coprime z)
    (e1 : 2^r*(c*x)+n = 2^E*(b*y)) (e2 : 2^E*(a*y)+n = 2^r*(c*z))
    (counts : (x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
      (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
      (x.divisors.card = 4*i ∧ z.divisors.card = 4*l)) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  simp only [Nat.coprime_mul_iff_left] at cx cy cz
  have ha : 0 < a := by obtain ⟨t,ht⟩ := oa; omega
  have hc : 0 < c := by obtain ⟨t,ht⟩ := oc; omega
  rcases counts with ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩
  · refine ⟨2^r*(c*x), Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, e1, oddCount _ _ _ oc cx.1 cx.2.2, oddCount _ _ _ ob cy.1 cy.2.1.2,
      f, g, target]
    linarith only [congrArg (fun t => t*i) budget, congrArg (fun t => b.divisors.card*t) link, gap]
  · refine ⟨2^E*(a*y), Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, e2, oddCount _ _ _ oa cy.1 cy.2.1.1, oddCount _ _ _ oc cz.1 cz.2.2,
      f, g, target]
    linarith only [congrArg (fun t => t*l) budget, congrArg (fun t => a.divisors.card*t) link, gap]
  · have eq : a*x+n = b*z := by
      apply Nat.mul_left_cancel (show 0 < 2^r*c by positivity)
      linarith only [congrArg (fun t => a*t) e1, congrArg (fun t => b*t) e2,
        congrArg (fun t => t*n) sum]
    refine ⟨a*x, Nat.succ_le_of_lt (by positivity), ?_⟩
    rw [add_comm n, eq, cx.2.1.1.card_divisors_mul, cz.2.1.2.card_divisors_mul, f, g, target]
    linarith only [gap]

/-- The two-of-three input for general spacings after removing fixed factors. -/
def H1 : Prop :=
  ∀ n r E a b c i j l : ℕ, 0 < n → 2 ∣ n → Odd a → Odd b → Odd c →
    a.Coprime b → (a*b*c).Coprime n → a+b = 2^r*c →
    ((E = r ∧ 2^(r+1) ∣ n) ∨ (E < r ∧ 2^E ∣ n ∧ ¬2^(E+1) ∣ n)) →
    0 < i → 0 < j → 2 ≤ l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (2*(a*b*c)).Coprime x ∧ (2*(a*b*c)).Coprime y ∧ (2*(a*b*c)).Coprime z ∧
      2^r*(c*x)+n = 2^E*(b*y) ∧ 2^E*(a*y)+n = 2^r*(c*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

/-- The same sieve at offsets 0,n,4n with prescribed valuations at 3. -/
def H2 : Prop :=
  ∀ n u v w i j l : ℕ, 0 < n → 8 ∣ n →
    ((∃ h m : ℕ, n = 3^(2*h)*m ∧ ¬3 ∣ m ∧ u = 2*h ∧ v = 3*h ∧ w = 2*h) ∨
     (∃ m : ℕ, n = 3*m ∧ ¬3 ∣ m ∧ u = 2 ∧ v = 0 ∧ w = 0)) →
    0 < i → 0 < j → 0 < l →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧
      (6:ℕ).Coprime x ∧ (6:ℕ).Coprime y ∧ (6:ℕ).Coprime z ∧
      4*(3^u*x)+n = 4*(3^(v+1)*y) ∧ 4*(3^(v+1)*y)+3*n = 4*(3^(w+1)*z) ∧
      ((x.divisors.card = 4*i ∧ y.divisors.card = 4*j) ∨
       (y.divisors.card = 4*j ∧ z.divisors.card = 4*l) ∨
       (x.divisors.card = 4*i ∧ z.divisors.card = 4*l))

/-- The remaining part of R3.H2 after excluding both criteria. -/
def H3 : Prop :=
  ∀ (e m : ℕ), 0 < e → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^e*m).divisors.card → (e = 1 → ¬ 4 ∣ (2^e*m).divisors.card) →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^e*u) →
    (¬ ∃ a b c r E T : ℕ, Odd a ∧ Odd b ∧ Odd c ∧
      a.Coprime b ∧ (a*b*c).Coprime (2^e*m) ∧ a+b = 2^r*c ∧
      ((E = r ∧ 2^(r+1) ∣ 2^e*m) ∨ (E < r ∧ 2^E ∣ 2^e*m ∧ ¬2^(E+1) ∣ 2^e*m)) ∧
      a.divisors.card+b.divisors.card = (r+1)*c.divisors.card ∧
      0 < T ∧ (2^e*m).divisors.card = 4*T ∧
      Nat.gcd ((E+1)*b.divisors.card) (a.divisors.card+b.divisors.card) ∣ T) →
    (¬ ∃ s : ℕ, 0 < s ∧ (2^e*m).divisors.card = 12*s ∧ 8 ∣ 2^e*m ∧
      ((∃ h d : ℕ, 2^e*m = 3^(2*h)*d ∧ ¬3 ∣ d) ∨ (∃ d : ℕ, 2^e*m = 3*d ∧ ¬3 ∣ d))) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card+k.divisors.card = (2^e*m+k).divisors.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085044_R3.H2 := by
  intro first second rest e m he hm h4 h8 h1 hmch
  have pm : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  have pn : 0 < 2^e*m := by positivity
  by_cases general : ∃ a b c r E T : ℕ, Odd a ∧ Odd b ∧ Odd c ∧
      a.Coprime b ∧ (a*b*c).Coprime (2^e*m) ∧ a+b = 2^r*c ∧
      ((E = r ∧ 2^(r+1) ∣ 2^e*m) ∨ (E < r ∧ 2^E ∣ 2^e*m ∧ ¬2^(E+1) ∣ 2^e*m)) ∧
      a.divisors.card+b.divisors.card = (r+1)*c.divisors.card ∧
      0 < T ∧ (2^e*m).divisors.card = 4*T ∧
      Nat.gcd ((E+1)*b.divisors.card) (a.divisors.card+b.divisors.card) ∣ T
  · obtain ⟨a,b,c,r,E,T,oa,ob,oc,cab,cn,hs,d,hc,_,ht,hg⟩ := general
    have pos (q : ℕ) (oq : Odd q) : 0 < q.divisors.card := by
      have qp : 0 < q := by obtain ⟨t,ht'⟩ := oq; omega
      exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr qp.ne'⟩
    obtain ⟨i,j,l,pi,pj,pl,link,gap⟩ :=
      tune (pos _ oa) (pos _ ob) (Nat.succ_pos E) hg
    obtain ⟨x,y,z,px,py,cx,cy,cz,g,k,counts⟩ :=
      first _ r E a b c i j l pn (dvd_mul_of_dvd_left (dvd_pow_self 2 he.ne') _)
        oa ob oc cab cn hs d pi pj pl
    exact spacing _ _ _ _ _ _ _ _ _ _ oa ob oc hs hc ht link gap x y z px py cx cy cz g k counts
  by_cases special : ∃ s : ℕ, 0 < s ∧ (2^e*m).divisors.card = 12*s ∧ 8 ∣ 2^e*m ∧
      ((∃ h d : ℕ, 2^e*m = 3^(2*h)*d ∧ ¬3 ∣ d) ∨ (∃ d : ℕ, 2^e*m = 3*d ∧ ¬3 ∣ d))
  · obtain ⟨s,ps,ht,d,case3⟩ := special
    rcases case3 with ⟨h,c,eq,hc⟩ | ⟨c,eq,hc⟩
    · obtain ⟨x,y,z,px,py,cx,cy,cz,g,k,counts⟩ :=
        second _ (2*h) (3*h) (2*h) (3*s) (2*s) (3*s) pn d
          (.inl ⟨h,c,eq,hc,rfl,rfl,rfl⟩) (by positivity) (by positivity) (by positivity)
      exact triple _ (2*h) (3*h) (2*h) (3*s) (2*s) (3*s) s
        (by ring) (by ring) (by ring) ht x y z px py cx cy cz g k counts
    · obtain ⟨x,y,z,px,py,cx,cy,cz,g,k,counts⟩ :=
        second _ 2 0 0 s (2*s) (3*s) pn d
          (.inr ⟨c,eq,hc,rfl,rfl,rfl⟩) ps (by positivity) (by positivity)
      exact triple _ 2 0 0 s (2*s) (3*s) s
        (by ring) (by ring) (by ring) ht x y z px py cx cy cz g k counts
  exact rest e m he hm h4 h8 h1 hmch general special

end OMA.R_oeis_a085044_R3_H2_R3
