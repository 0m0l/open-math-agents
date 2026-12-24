import OMAReductions.R_mo_303516_R1_H2_R1

/-!
# Sun's conjecture for even m less than 4φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

The two divisor tests restrict the prime factors of m+φ(m) to 2,3
and those of 2m+φ(m) to 2,3,5,7. The witness 4φ(m)−m rules out
multiples of four. Put m=2s, G=φ(s) with s odd. After treating
prime s and multiples of 3, we obtain A=s+G/2=3^a, B=s+G/4
with B≡2 mod 3. The same witness forces 32∤G and 5∤s, so s has
at most four prime factors, all at least 11. Hence 2s<3G.

Now B has prime factors only 2 and 5. Any prime divisor p≥13 of
E=2s+G/4 would give the witness (p−1)G/4−2s. We use A+E=3B
and s+A=2B to finish by congruences. The finite checks sieveFour
and sieveTwo run in the kernel, with exponents reduced by periodicity.
-/

namespace SunEven
open Finset

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩


private theorem period {M k : ℕ} (t n : ℕ) (h : t^k ≡ 1 [MOD M]) :
    t^(n%k) ≡ t^n [MOD M] := by
  have r := ((h.pow (n/k)).symm).mul_left (t^(n%k))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r

private def M : Nat := 32*13*31*41*61
private def possible (X Y k t m : Nat) : Prop :=
  ∃ r : Fin k, (X+6*t^r.val)%m = 3*Y%m
private instance (X Y k t m : Nat) : Decidable (possible X Y k t m) := by
  unfold possible
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sieveFour :
    ∀ a b : Fin 60,
      let X := 9^a.val
      let Y := 5*25^b.val
      X%13 ≠ 2*Y%13 →
      (X%7 = 3*Y%7 ∨ X%11 = 3*Y%11) →
      possible X Y 4 121 32 →
      possible X Y 30 49 403 →
      possible X Y 60 49 533 →
      possible X Y 30 49 61 →
      ∀ u v : Fin 60, (X+6*49^u.val*121^v.val)%M ≠ (3*Y)%M := by
  decide +kernel

private def N : Nat := 16*13*19*37

set_option maxHeartbeats 0 in
private theorem sieveTwo :
    ∀ a b u : Fin 18,
      let X := 3*9^a.val
      let Y := 20*25^b.val
      X%13 ≠ 2*Y%13 → (X+33*121^u.val)%N ≠ (3*Y)%N := by
  decide +kernel

private theorem sieve2 (a b u s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 3*9^a+33*121^u = 3*(20*25^b)) (sum : s+3*9^a = 2*(20*25^b)) :
    False := by
  have x := (period (M := N) (k := 18) 9 a (by decide)).mul_left 3
  have y := (period (M := N) (k := 18) 25 b (by decide)).mul_left 20
  have z := (period (M := N) (k := 18) 121 u (by decide)).mul_left 33
  have n13 : 13 ∣ N := by decide
  have ne : 3*9^(a%18)%13 ≠ (2*(20*25^(b%18)))%13 := by
    intro con
    have h := ((x.of_dvd n13).symm.trans con).trans ((y.mul_left 2).of_dvd n13)
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have e := x.add z
  rw [eq] at e
  exact sieveTwo ⟨a%18,by omega⟩ ⟨b%18,by omega⟩ ⟨u%18,by omega⟩ ne
    (e.trans (y.mul_left 3).symm)

private theorem sieve4 (a b u v s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 9^a+6*49^u*121^v = 3*(5*25^b)) (sum : s+9^a = 2*(5*25^b))
    (large : 1 < 49^u*121^v) : False := by
  have x := period (M := 77*M) (k := 60) 9 a (by decide)
  have y := (period (M := 77*M) (k := 60) 25 b (by decide)).mul_left 5
  let X := 9^(a%60)
  let Y := 5*25^(b%60)
  have ne : X%13 ≠ (2*Y)%13 := by
    intro con
    have h := ((x.of_dvd (show 13 ∣ 77*M by decide)).symm.trans con).trans
      ((y.mul_left 2).of_dvd (show 13 ∣ 77*M by decide))
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have match_p (p : ℕ) (dv : p ∣ 77*M) (use : p ∣ 6*49^u*121^v) : X%p = 3*Y%p := by
    have z := Nat.modEq_zero_iff_dvd.mpr use
    have t := (x.of_dvd dv).add z.symm
    rw [add_zero, eq] at t
    exact t.trans ((y.mul_left 3).of_dvd dv).symm
  have flag : X%7 = 3*Y%7 ∨ X%11 = 3*Y%11 := by
    by_cases h : u = 0
    · have hv : v ≠ 0 := by intro e; rw [e,h] at large; norm_num at large
      exact Or.inr (match_p 11 (by decide) (dvd_mul_of_dvd_right
        (dvd_pow (by decide : 11 ∣ 121) hv) _))
    · exact Or.inl (match_p 7 (by decide) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow (by decide : 7 ∣ 49) h) _) _))
  have test (k t m : ℕ) (pos : 0 < k) (dv : m ∣ 77*M) (per : t^k ≡ 1 [MOD m])
      (i j : ℕ) (hi : t^i ≡ 49 [MOD m]) (hj : t^j ≡ 121 [MOD m]) : possible X Y k t m := by
    refine ⟨⟨(i*u+j*v)%k, Nat.mod_lt _ pos⟩, ?_⟩
    have term := (hi.pow u).mul (hj.pow v)
    rw [← pow_mul, ← pow_mul, ← pow_add] at term
    have z := ((period t _ per).trans term).mul_left 6
    rw [← mul_assoc 6 (49^u)] at z
    have e := (x.of_dvd dv).add z
    rw [eq] at e
    exact e.trans ((y.mul_left 3).of_dvd dv).symm
  have dm : M ∣ 77*M := dvd_mul_left _ _
  have zz := ((period (M := M) (k := 60) 49 u (by decide)).mul_left 6).mul
    (period (M := M) (k := 60) 121 v (by decide))
  have endEq := (x.of_dvd dm).add zz
  rw [eq] at endEq
  exact sieveFour ⟨a%60,by omega⟩ ⟨b%60,by omega⟩ ne flag
    (test 4 121 32 (by decide) (by decide) (by decide) 2 1 (by decide) (by decide))
    (test 30 49 403 (by decide) (by decide) (by decide) 1 11 (by decide) (by decide))
    (test 60 49 533 (by decide) (by decide) (by decide) 1 17 (by decide) (by decide))
    (test 30 49 61 (by decide) (by decide) (by decide) 1 15 (by decide) (by decide))
    ⟨u%60,by omega⟩ ⟨v%60,by omega⟩ (endEq.trans ((y.mul_left 3).of_dvd dm).symm)

private theorem parity3 (p i : ℕ) (hp : p%3 = 2) :
    p^i%3 = if i%2 = 0 then 1 else 2 := by
  have sq : p^2 ≡ 1 [MOD 3] := by
    rw [pow_two]
    change p*p%3 = 1%3
    rw [Nat.mul_mod,hp]
  have h := period p i sq
  unfold Nat.ModEq at h
  rw [← h]
  by_cases even : i%2 = 0
  · simp [even]
  · rw [if_neg even, show i%2 = 1 by omega, pow_one,hp]

private theorem rem3_one (p i : ℕ) (hp : p%3 = 1) : p^i%3 = 1 := by
  have h : p ≡ 1 [MOD 3] := hp
  have q := h.pow i
  rw [one_pow] at q
  exact q

private theorem odd_part (s E a b c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 3 ≤ a) (ao : a%2 = 1)
    (eq : 3^a+E = 3*(2^b*5^c)) (sum : s+3^a = 2*(2^b*5^c))
    (rem : (2^b*5^c)%3 = 2) (odd : E%2 = 1)
    (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let T := E/3
  have et : E = 3*T := by dsimp [T]; omega
  have remT : T%3 = 2 := by omega
  have par : (b%2 = 0 ∧ c%2 = 1) ∨ (b%2 = 1 ∧ c%2 = 0) := by
    rw [Nat.mul_mod, parity3 2 b (by decide), parity3 5 c (by decide)] at rem
    split_ifs at rem <;> norm_num at rem <;> omega
  have red (p : ℕ) (pr : p.Prime) (d : p ∣ T) :
      (p = 7 ∧ b%2 = 1) ∨ (p = 11 ∧ b%2 = 0) := by
    have de : p ∣ E := by rw [et]; exact dvd_mul_of_dvd_right d _
    have hi := small p pr de
    have no2 : p ≠ 2 := by rintro rfl; omega
    have no3 : p ≠ 3 := by rintro rfl; omega
    have test : ∀ q : Fin 13, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
        ∀ i j : Fin q.val, i.val ≠ 0 →
        (i.val^2%q.val = (5*j.val^2)%q.val → q.val = 11) ∧
        (i.val^2%q.val = (2*j.val^2)%q.val → q.val = 7) := by decide +kernel
    let X := 3^(a/2)
    let Y := 2^(b/2)*5^(c/2)
    have nx : X%p ≠ 0 := by
      intro h
      exact no3 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp
        (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)))
    have rule := test ⟨p,by omega⟩ pr no2 no3 ⟨X%p,Nat.mod_lt _ pr.pos⟩
      ⟨Y%p,Nat.mod_lt _ pr.pos⟩ nx
    have ee : 3^a = 3*X^2 := by
      dsimp [X]
      rw [← pow_mul, ← pow_succ', show a/2*2+1 = a by omega]
    have sumT : X^2+T = 2^b*5^c := by omega
    have con : X^2 ≡ 2^b*5^c [MOD p] := by
      have e := (Nat.ModEq.refl (X^2)).add (Nat.modEq_zero_iff_dvd.mpr d)
      rw [sumT,add_zero] at e
      exact e.symm
    have lift (k : ℕ) (h : 2^b*5^c = k*Y^2) :
        (X%p)^2%p = (k*(Y%p)^2)%p := by
      rw [h] at con
      exact ((Nat.mod_modEq X p).pow 2).trans
        (con.trans (((Nat.mod_modEq Y p).pow 2).mul_left k).symm)
    rcases par with l | r
    · refine Or.inr ⟨rule.1 (lift 5 ?_),l.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show b/2*2 = b by omega,
        show 5^c = 5*5^(c/2*2) by rw [← pow_succ',show c/2*2+1=c by omega]]
      ring
    · refine Or.inl ⟨rule.2 (lift 2 ?_),r.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show c/2*2 = c by omega,
        show 2^b = 2*2^(b/2*2) by rw [← pow_succ',show b/2*2+1=b by omega]]
      ring
  have t : T = 11^T.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p pr d
    rcases red p pr d with h | h
    · have seven : T = 7^T.primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        intro q pq dq
        rcases red q pq dq with l | r <;> omega
      have h7 := rem3_one 7 T.primeFactorsList.length (by decide)
      rw [← seven] at h7
      omega
    · exact h.1
  let j := T.primeFactorsList.length
  have t' : T = 11^j := t
  have jo : j%2 = 1 := by
    have r := parity3 11 j (by decide)
    rw [← t'] at r
    split at r <;> omega
  have evenb : b%2 = 0 := by
    have l := red 11 (by decide) (by rw [t']; exact dvd_pow_self _ (by omega))
    omega
  have e8 := residue 11 j (by decide)
  have a8 := residue 3 a (by decide)
  rw [← t'] at e8
  rw [if_neg (by omega : j%2 ≠ 0)] at e8
  rw [if_neg (by omega : a%2 ≠ 0)] at a8
  have eqb : b = 2 := by
    by_cases g : 3 ≤ b
    · have h8 : 8 ∣ 2^b*5^c := dvd_mul_of_dvd_left (pow_dvd_pow 2 g) _
      omega
    have h5 := residue 5 c (by decide)
    by_cases z : b = 0
    · rw [z,pow_zero,one_mul] at eq
      split at h5 <;> omega
    omega
  have hx : 3^a = 3*9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(a/2)+1 = a by omega]
  have hy : 2^b*5^c = 20*25^(c/2) := by
    rw [eqb, show 25 = (5:ℕ)^2 by decide, ← pow_mul,
      show 5^c = 5*5^(2*(c/2)) by rw [← pow_succ',show 2*(c/2)+1=c by omega]]
    ring
  have ht : E = 33*121^(j/2) := by
    rw [et,t', show 121 = (11:ℕ)^2 by decide, ← pow_mul,
      show 11^j = 11*11^(2*(j/2)) by rw [← pow_succ',show 2*(j/2)+1=j by omega]]
    ring
  exact sieve2 (a/2) (c/2) (j/2) s no13 (by omega) (by omega)

private theorem even_part (s E a c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 2 ≤ a) (ae : a%2 = 0) (co : c%2 = 1)
    (eq : 3^a+E = 3*5^c) (sum : s+3^a = 2*5^c)
    (large : 6 < E) (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have a8 := residue 3 a (by decide)
  have c8 := residue 5 c (by decide)
  rw [if_pos ae] at a8
  rw [if_neg (by omega : c%2 ≠ 0)] at c8
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 big
  have c3 := parity3 5 c (by decide)
  rw [if_neg (by omega : c%2 ≠ 0)] at c3
  let T := E/6
  have factor : E = 6*T := by dsimp [T]; omega
  have t3 : T%3 = 1 := by omega
  have t4 : T%4 = 1 := by omega
  have facts (p : ℕ) (pr : p.Prime) (dp : p ∣ T) : p = 7 ∨ p = 11 := by
    have de : p ∣ E := by rw [factor]; exact dvd_mul_of_dvd_right dp _
    have hi := small p pr de
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n3 : p ≠ 3 := by rintro rfl; omega
    have n5 : p ≠ 5 := by
      rintro rfl
      have dy : 5 ∣ 5^c := dvd_pow_self 5 (by omega)
      have dx : 5 ∣ 3^a := by omega
      exact (by decide : ¬ 5 ∣ 3) (pr.dvd_of_dvd_pow dx)
    exact (by decide : ∀ r : Fin 13, r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ≠ 5 →
      r.val = 7 ∨ r.val = 11) ⟨p,by omega⟩ pr n2 n3 n5
  obtain ⟨u,v,ht⟩ := smooth 7 11 T (by omega) facts
  have ve : v%2 = 0 := by
    rw [ht,Nat.mul_mod,rem3_one 7 u (by decide),parity3 11 v (by decide)] at t3
    split at t3 <;> omega
  have ue : u%2 = 0 := by
    have t8 : T%8 = 1 ∨ T%8 = 5 := by omega
    rw [ht, Nat.mul_mod, residue 7 u (by decide), residue 11 v (by decide), if_pos ve] at t8
    split at t8 <;> omega
  have hx : 3^a = 9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, show 2*(a/2)=a by omega]
  have hy : 5^c = 5*25^(c/2) := by
    rw [show 25 = (5:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(c/2)+1=c by omega]
  have hT : T = 49^(u/2)*121^(v/2) := by
    rw [ht, show 49 = (7:ℕ)^2 by decide, show 121 = (11:ℕ)^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(u/2) = u by omega,show 2*(v/2) = v by omega]
  apply sieve4 (a/2) (c/2) (u/2) (v/2) s no13
  · rw [mul_assoc 6, ← hT]
    omega
  · omega
  · rw [← hT]
    omega

private structure Bad (m : ℕ) : Prop where
  high : 42 < m
  lt : m < 4*m.totient
  first : ∀ p ∈ (m+m.totient).primeFactors, (p-1)*m.totient ≤ m
  second : ∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m
  common : ∀ d : ℕ, d ∣ m → d ∣ d.totient*m.totient → d.totient*m.totient ≤ m
  test : ∀ t : ℕ, t ∣ m.totient*(m+1) → m < t → ¬ (t-m).Prime
  none : ¬ (∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient*n.totient)

private theorem Bad.reject {m n : ℕ} (h : Bad m) (pos : 0 < n)
    (dv : m+n ∣ m.totient*n.totient) : False := by
  apply h.none
  refine ⟨n,pos,?_,dv⟩
  intro prime
  have raw := (OMA.R_mo_303516_R1.prime_witness prime).mp dv
  exact h.test (m+n) raw (by omega) (by simpa using prime)

private theorem Bad.four {m : ℕ} (h : Bad m) : ¬ 4 ∣ (4*m.totient-m).totient := by
  intro dv
  apply h.reject (Nat.sub_pos_of_lt h.lt)
  rw [Nat.add_sub_of_le h.lt.le]
  exact dvd_trans (dvd_of_eq (mul_comm 4 m.totient)) (Nat.mul_dvd_mul_left _ dv)

private theorem Bad.big_prime {m p : ℕ} (h : Bad m) (lt : m < 3*m.totient)
    (four : 4 ∣ m.totient) (pr : p.Prime) (dv : p ∣ m+m.totient/4) : p ≤ 12 := by
  by_contra! big
  let u := m.totient/4
  have uf : 4*u = m.totient := by dsimp [u]; omega
  have size : m < (p-1)*u := by
    have h' := Nat.mul_le_mul_right u (by omega : 12 ≤ p-1)
    omega
  let n := (p-1)*u - m
  have eq : m+n = (p-1)*u := by dsimp [n]; omega
  have pn : p ∣ n := by
    have d := Nat.dvd_sub (dvd_mul_right p u) dv
    change p ∣ p*u-(m+u) at d
    rwa [show n = p*u-(m+u) by dsimp [n]; rw [Nat.sub_mul, one_mul]; omega]
  apply h.reject (n := n) (by omega)
  rw [eq, mul_comm (p-1), ← Nat.totient_prime pr]
  exact Nat.mul_dvd_mul (show u ∣ m.totient from ⟨4, by rw [mul_comm, uf]⟩)
    (Nat.totient_dvd_of_dvd pn)

private theorem Bad.smooth_first {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ m+m.totient) : p = 2 ∨ p = 3 := by
  have high := h.high
  have bound := h.first p (pr.mem_primeFactors dp (by omega))
  have lt := h.lt
  have lo := pr.two_le
  have sm : p-1 < 4 := by
    by_contra! ge
    exact lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
  omega

private theorem Bad.smooth_second {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ 2*m+m.totient) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∧ 3*m.totient ≤ m := by
  by_cases eq : p = 2
  · exact Or.inl eq
  have odd := pr.odd_of_ne_two eq
  have hp : 2*(p/2)+1 = p := by have := Nat.odd_iff.mp odd; omega
  have bound := h.second (p/2) (by rwa [hp]) (by rwa [hp])
  have sm : p/2 < 4 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have lo := pr.two_le
  by_cases e : p = 7
  · subst p; exact Or.inr (Or.inr (Or.inr ⟨rfl,bound⟩))
  omega

private theorem Bad.squarefree {m s : ℕ} (h : Bad m) (ho : Odd s) (ds : s ∣ m) :
    Squarefree s := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pr dv
  have dn := dv.trans ds
  have df := Nat.totient_dvd_of_dvd dn
  rw [← pow_two,Nat.totient_prime_pow_succ pr 1,pow_one] at df
  have dm : p ∣ m := dvd_trans (dvd_mul_right _ _) dn
  have pg := dvd_trans (dvd_mul_right _ _) df
  rcases h.smooth_first pr (dvd_add dm pg) with rfl | rfl
  · exact ho.not_two_dvd_nat (dvd_trans (dvd_mul_right _ _) dv)
  · have h9 := h.common 9 dn (by rw [show Nat.totient 9 = 6 by decide]; omega)
    rw [show Nat.totient 9 = 6 by decide] at h9
    have := h.lt
    omega

private theorem as_prime {s : ℕ} (hs : 1 < s) (sf : Squarefree s)
    (card : s.primeFactors.card ≤ 1) : s.Prime := by
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_cases hz : s.primeFactors.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at prod
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : s.primeFactors.card = 1)
  have pr := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [hp])
  rw [hp, Finset.prod_singleton] at prod
  exact prod ▸ pr

private theorem exact_two {s : ℕ} (hs : 1 < s) (ho : Odd s) (sf : Squarefree s)
    (four : 4 ∣ s.totient) (n8 : ¬ 8 ∣ s.totient) :
    s%4 = 1 ∧ (s.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s=p*q ∧ s.totient=(p-1)*(q-1)) := by
  by_cases low : s.primeFactors.card ≤ 1
  · have pr := as_prime hs sf low
    rw [Nat.totient_prime pr] at four
    exact ⟨by omega,Or.inl pr⟩
  have few : s.primeFactors.card ≤ 2 := by
    by_contra! many
    exact n8 (two_power ho (by omega : 3 ≤ s.primeFactors.card))
  obtain ⟨p,q,ne,e⟩ := Finset.card_eq_two.mp (by omega : s.primeFactors.card = 2)
  have hp := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [e])
  have hq := Nat.prime_of_mem_primeFactors (show q ∈ s.primeFactors by simp [e])
  have prod := Nat.prod_primeFactors_of_squarefree sf
  rw [e, Finset.prod_pair ne] at prod
  have phi : s.totient = (p-1)*(q-1) := by
    rw [← prod,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ne),
        Nat.totient_prime hp,Nat.totient_prime hq]
  have np : ¬ 2 ∣ p := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_left h q)
  have nq : ¬ 2 ∣ q := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_right h p)
  have n4p : ¬ 4 ∣ p-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul h (by omega : 2 ∣ q-1))
  have n4q : ¬ 4 ∣ q-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul (by omega : 2 ∣ p-1) h)
  refine ⟨?_,Or.inr ⟨p,q,hp,hq,prod.symm,phi⟩⟩
  rw [← prod,Nat.mul_mod,show p%4=3 by omega,show q%4=3 by omega]

private theorem prime_from_sum {s m : ℕ} (h : Bad m) (ho : Odd s)
    (four : 4 ∣ s.totient) (dvd : s+s.totient/2 ∣ m+m.totient) :
    ∃ a : ℕ, s+s.totient/2 = 3^a := by
  have n2 := ho.not_two_dvd_nat
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p pr dp
  rcases h.smooth_first pr (dp.trans dvd) with rfl | e
  · omega
  · exact e

private theorem two_not_one {s m : ℕ} (h : Bad m) (hs : 10 < s)
    (ho : Odd s) (ds : s ∣ m) (sum : s+s.totient/2 ∣ m+m.totient)
    (one : 2*s.totient-s = 1) : False := by
  have sf := h.squarefree ho ds
  by_cases four : 4 ∣ s.totient
  · obtain ⟨a,ha⟩ := prime_from_sum h ho four sum
    by_cases eight : 8 ∣ s.totient
    · have p := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at p
      have even : a%2 = 0 := by
        by_contra no
        rcases (show a%4=1 ∨ a%4=3 by omega) with t | t <;> rw [t] at p <;> norm_num at p <;> omega
      have r := residue 3 a (by decide)
      rw [if_pos even] at r
      omega
    · have e := (exact_two (by omega) ho sf four eight).1
      omega
  · have card : s.primeFactors.card ≤ 1 := by
      by_contra! many
      exact four (two_power ho (by omega : 2 ≤ s.primeFactors.card))
    have pr := as_prime (by omega) sf card
    rw [Nat.totient_prime pr] at one
    omega

private theorem multiple_four {m : ℕ} (h : Bad m) (dv : 4 ∣ m) : False := by
  obtain ⟨s,rfl⟩ := dv
  have high := h.high
  have four := h.four
  have lt := h.lt
  have ev := (Nat.totient_even (by omega : 2 < 4*s)).two_dvd
  rcases Nat.even_or_odd s with he | ho
  · have e := he.two_dvd
    have d8 : 8 ∣ 4*(4*s).totient-4*s := by omega
    have raw := Nat.totient_dvd_of_dvd d8
    rw [show Nat.totient 8 = 4 by decide] at raw
    exact four raw
  · have phi : (4*s).totient = 2*s.totient := by
      rw [show 4*s=2*(2*s) by omega,Nat.totient_two_mul_of_even (by exact even_two_mul _),
        Nat.totient_two_mul_of_odd ho]
    have ge := (Nat.totient_even (by omega : 2 < s)).two_dvd
    let t := 2*s.totient-s
    have notone : t ≠ 1 := by
      apply two_not_one h (by omega) ho (dvd_mul_left _ _)
      exact ⟨4,by omega⟩
    have ot : Odd t := by
      apply Nat.odd_iff.mpr
      have := ho.not_two_dvd_nat
      dsimp [t]
      omega
    have tp : 2 < t := by have := ot.not_two_dvd_nat; omega
    have ee := (Nat.totient_even tp).two_dvd
    rw [show 4*(4*s).totient-4*s = 2*(2*t) by dsimp [t]; omega,
        Nat.totient_two_mul_of_even (even_two_mul t),Nat.totient_two_mul_of_odd ot] at four
    omega

private theorem three_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (four : 4 ∣ s.totient) (d3 : 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have sf := h.squarefree ho (dvd_mul_left s 2)
  have no9 := Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)
  have d9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let t := 2*s.totient-s
  have dt : 3 ∣ t := by dsimp [t]; omega
  have n9 : ¬ 9 ∣ t := by dsimp [t]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have tor : Odd t := by
    apply Nat.odd_iff.mpr
    have := ho.not_two_dvd_nat
    dsimp [t]
    omega
  have no4 : ¬ 4 ∣ t.totient := by
    have nd := h.four
    rw [show 4*(2*s).totient-2*s=2*t by dsimp [t]; omega, Nat.totient_two_mul_of_odd tor] at nd
    exact nd
  have eq : t = 3 := by
    obtain ⟨v,ev⟩ := dt
    by_contra ne
    have not3 : ¬ 3 ∣ v := by omega
    have vodd : ¬ 2 ∣ v := by have := tor.not_two_dvd_nat; omega
    have vbig : 2 < v := by omega
    rw [ev,Nat.totient_mul ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr not3),
        show Nat.totient 3=2 by decide] at no4
    have := (Nat.totient_even vbig).two_dvd
    omega
  have eq3 : 2*s.totient-s=3 := eq
  have n8 : ¬ 8 ∣ s.totient := by
    intro d8
    have r := residue 3 a (by decide)
    have even : a%2=0 := by rw [← ha] at r; split at r <;> omega
    have t5 : 3^a%5 = 1 ∨ 3^a%5 = 4 := by
      have e := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at e
      rw [← e]
      rcases (show a%4=0 ∨ a%4=2 by omega) with t | t <;> rw [t] <;> decide
    omega
  rcases (exact_two (by omega) ho sf four n8).2 with hs | ⟨p,q,hp,hq,prod,g⟩
  · rw [Nat.totient_prime hs] at eq3
    omega
  · rw [prod] at d3
    rcases (by decide : Nat.Prime 3).dvd_mul.mp d3 with d | d
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp d
      subst p; omega
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp d
      subst q; omega

private theorem prime_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s) (pr : s.Prime) : False := by
  have high := h.high
  have phi : (2*s).totient = s-1 := by
    rw [Nat.totient_two_mul_of_odd ho,Nat.totient_prime pr]
  let t := 2*s+(2*s).totient
  have ts : t+1=3*s := by dsimp [t]; omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, t = 2^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    rcases h.smooth_first hp d with e | rfl
    · exact e
    · omega
  have ge : 3 ≤ a := by by_contra! ne; interval_cases a <;> norm_num at ha <;> omega
  have e8 : 8 ∣ t := by rw [ha]; exact pow_dvd_pow 2 ge
  let u := 2*(2*s)+(2*s).totient
  have us : u+1=5*s := by dsimp [u]; omega
  have r : u%8=6 := by omega
  obtain ⟨b,hb⟩ : ∃ b : ℕ, u/2 = 3^b := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    have du : p ∣ u := by rw [show u=2*(u/2) by omega]; exact dvd_mul_of_dvd_right d _
    rcases h.smooth_second hp du with rfl | ok | rfl | ⟨_,bad⟩
    · omega
    · exact ok
    · omega
    · omega
  have eq : 3^(b+1) = 5*2^(a-1)+1 := by
    have h2 : 2^a=2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_succ]
    omega
  have four : (b+1)%4 = 0 := by
    have e := period (M:=5) (k:=4) 3 (b+1) (by decide)
    unfold Nat.ModEq at e
    have bound := Nat.mod_lt (b+1) (by decide : 0 < 4)
    interval_cases h' : (b+1)%4 <;> norm_num at e <;> omega
  let z := 3^((b+1)/2)
  have sq : z*z = 3^(b+1) := by
    dsimp [z]
    rw [← pow_add, show (b+1)/2+(b+1)/2=b+1 by omega]
  have rz : z%8=1 := by
    dsimp [z]
    rw [residue 3 _ (by decide), if_pos (by omega : ((b+1)/2)%2=0)]
  have d : z+1 ∣ 5*2^(a-1) := by
    refine ⟨z-1,?_⟩
    rw [Nat.mul_sub,add_mul,one_mul,mul_one]
    omega
  let v := (z+1)/2
  have odd : Odd v := by apply Nat.odd_iff.mpr; dsimp [v]; omega
  have dv : v ∣ z+1 := ⟨2,by dsimp [v]; omega⟩
  have d5 : v ∣ 5 := (odd.coprime_two_right.pow_right (a-1)).dvd_of_dvd_mul_right (dv.trans d)
  have vl := Nat.le_of_dvd (by decide : 0 < 5) d5
  have zl : z ≤ 9 := by dsimp [v] at vl; omega
  have bound := Nat.mul_le_mul zl zl
  rw [pow_succ] at sq
  omega
private theorem no_four {u : ℕ} (hu : 1 < u) (odd : u%2 = 1) (no : ¬ 4 ∣ u.totient) :
    ∃ r j : ℕ, r.Prime ∧ r%4 = 3 ∧ u = r^j := by
  obtain ⟨r, pr, dr⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have low := pr.two_le
  have oddr : ¬ 2 ∣ r := fun h => (by omega : ¬ 2 ∣ u) (h.trans dr)
  have dv := Nat.totient_dvd_of_dvd dr
  rw [Nat.totient_prime pr] at dv
  have rem : ¬ 4 ∣ r-1 := fun h => no (h.trans dv)
  have card : u.primeFactors.card ≤ 1 := by
    by_contra! many
    exact no (two_power (Nat.odd_iff.mpr odd) (by omega : 2 ≤ u.primeFactors.card))
  refine ⟨r, _, pr, by omega, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp dp
  exact Finset.card_le_one_iff.mp card (hp.mem_primeFactors dp (by omega))
    (pr.mem_primeFactors dr (by omega))

private theorem square_mod_five {t : ℕ} (ht : 0 < t)
    (ht4 : t%4=1) (no : ¬ 4 ∣ t.totient) : t%5 ≠ 2 ∧ t%5 ≠ 3 := by
  by_cases eq : t=1
  · rw [eq]; decide
  obtain ⟨p,j,_,rem,e⟩ := no_four (by omega : 1 < t) (by omega) no
  have res := residue p j (by omega)
  rw [← e] at res
  have even : j%2=0 := by split at res <;> omega
  have sq : t=p^(j/2)*p^(j/2) := by rw [← pow_add, show j/2+j/2=j by omega,e]
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt (p^(j/2)) (by decide : 0<5)
  interval_cases hv : p^(j/2)%5 <;> decide

set_option maxHeartbeats 900000 in
private theorem parity_a {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a) :
    a%2=0 := by
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have ra := residue 3 a (by decide)
  by_contra no
  rw [if_neg no] at ra
  let t := 2*s.totient-s
  have ht : 0 < t := by dsimp [t]; omega
  have ht4 : t%4=1 := by dsimp [t]; omega
  have htodd : Odd t := Nat.odd_iff.mpr (by omega)
  have n4 := h.four
  rw [show 4*(2*s).totient-2*s = 2*t by dsimp [t]; omega,Nat.totient_two_mul_of_odd htodd] at n4
  have sq := square_mod_five ht ht4 n4
  have e : 5 ∣ t+3^a := by dsimp [t]; omega
  have h5 := period (M:=5) (k:=4) 3 a (by decide)
  unfold Nat.ModEq at h5
  rcases (show a%4=1 ∨ a%4=3 by omega) with hc|hc <;> rw [hc] at h5 <;> norm_num at h5 <;> omega

set_option maxHeartbeats 1500000 in
private theorem parity_of_eight {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a)
    (rB : (s+s.totient/4)%3=2) :
    a%2=0 ∧ ¬ 5 ∣ s ∧ ¬ 32 ∣ s.totient := by
  let B := s+s.totient/4
  have r : B%3=2 := rB
  have high := h.high
  have lt := h.lt
  have n2 := ho.not_two_dvd_nat
  have phi := Nat.totient_two_mul_of_odd ho
  have sum : 2*(2*s)+(2*s).totient = 4*B := by dsimp [B]; omega
  have odd : ¬ 2 ∣ B := by dsimp [B]; omega
  obtain ⟨c,d,pow⟩ : ∃ c d : ℕ, B=5^c*7^d := by
    refine smooth 5 7 B (by omega) ?_
    intro p hp dp
    have dv : p ∣ 2*(2*s)+(2*s).totient := by rw [sum]; exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with rfl | rfl | e | ⟨e,_⟩
    · omega
    · omega
    · exact Or.inl e
    · exact Or.inr e
  have co : c%2=1 := by
    rw [pow,Nat.mul_mod,parity3 5 c (by decide),rem3_one 7 d (by decide)] at r
    split at r <;> omega
  have d5 : 5 ∣ B := by
    rw [pow]; exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
  have ae := parity_a h ho eight a ha
  have ra := residue 3 a (by decide)
  refine ⟨ae,?_,?_⟩
  · intro d
    have dv : 5 ∣ 3^a := by dsimp [B] at d5; omega
    exact (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dv)
  intro d32
  rw [if_pos ae] at ra
  have rem : B%8=1 := by dsimp [B]; omega
  rw [pow,Nat.mul_mod,residue 5 c (by decide),residue 7 d (by decide),if_neg (by omega : c%2≠0)] at rem
  split at rem <;> norm_num at rem

private theorem no_five {s : ℕ} (hs : 21 < s)
    (sf : Squarefree s) (n8 : ¬ 8 ∣ s.totient) : ¬ 5 ∣ s := by
  rintro ⟨w,rfl⟩
  have n5 : ¬ 5 ∣ w := by
    intro d
    exact Nat.squarefree_iff_prime_squarefree.mp sf 5 (by decide) (Nat.mul_dvd_mul_left 5 d)
  have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  have ev := (Nat.totient_even (by omega : 2 < w)).two_dvd
  rw [Nat.totient_mul cop,show Nat.totient 5 = 4 by decide] at n8
  omega

set_option maxHeartbeats 600000 in
private theorem ratio {s : ℕ} (hs : 21 < s) (ho : Odd s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) (n5 : ¬ 5 ∣ s)
    (n32 : ¬ 32 ∣ s.totient) : 2*s < 3*s.totient := by
  have card : s.primeFactors.card ≤ 4 := by
    by_contra! ge
    exact n32 (two_power ho (by omega : 5 ≤ s.primeFactors.card))
  have low (p : ℕ) (hp : p ∈ s.primeFactors) : 11 ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 2 ∣ p := fun d => ho.not_two_dvd_nat (d.trans dp)
    have b : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have c : ¬ 5 ∣ p := fun d => n5 (d.trans dp)
    have d : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    by_contra! small
    exact (by decide : ∀ r : Fin 11, r.val.Prime → ¬ 2 ∣ r.val → ¬ 3 ∣ r.val →
      ¬ 5 ∣ r.val → ¬ 3 ∣ r.val-1 → False) ⟨p,small⟩ pr a b c d
  have compare : (∏ p ∈ s.primeFactors, 10*p) ≤ ∏ p ∈ s.primeFactors, 11*(p-1) :=
    Finset.prod_le_prod (by intros; omega) (by intro p hp; have := low p hp; omega)
  have prod := Nat.prod_primeFactors_of_squarefree sf
  have phi : s.totient = ∏ p ∈ s.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,prod,Nat.div_self (by omega),one_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    prod,← phi] at compare
  interval_cases e : s.primeFactors.card <;> norm_num at compare <;> omega

private theorem phi_mod_three {s : ℕ} (hs : 21 < s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) : s.totient%3 = 1 := by
  have each (p : ℕ) (hp : p ∈ s.primeFactors) : (p-1)%3=1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have b : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    have lo := pr.two_le
    omega
  have aux (S : Finset ℕ) (h : ∀ p ∈ S, (p-1)%3=1) : (∏ p ∈ S, (p-1))%3=1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self p S),
          ih (fun z hz => h z (Finset.mem_insert_of_mem hz))]
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self (by omega),one_mul]
  exact aux _ each

set_option maxHeartbeats 2500000 in
private theorem regular {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (sf : Squarefree s) (four : 4 ∣ s.totient) (n3 : ¬ 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have hs : 21 < s := by omega
  have d3 : 3 ∣ 3^a := dvd_pow_self _ (by omega)
  have nf : ¬ 3 ∣ s.totient := by omega
  have no13 : ¬ 13 ∣ s := by
    intro d
    have t := Nat.totient_dvd_of_dvd d
    rw [Nat.totient_prime (by decide : Nat.Prime 13)] at t
    omega
  have rG := phi_mod_three hs sf n3 nf
  let B := s+s.totient/4
  have rB : B%3=2 := by dsimp [B]; omega
  have eight := fun e => parity_of_eight h ho e a ha rB
  have limits : (¬ 5 ∣ s) ∧ ¬ 32 ∣ s.totient := by
    by_cases e : 8 ∣ s.totient
    · exact (eight e).2
    · exact ⟨no_five hs sf e,by omega⟩
  have lt := ratio hs ho sf n3 nf limits.1 limits.2
  have phi := Nat.totient_two_mul_of_odd ho
  have lt3 : 2*s < 3*(2*s).totient := by omega
  let E := 2*s+(2*s).totient/4
  have small (p : ℕ) (hp : p.Prime) (dp : p ∣ E) : p ≤ 12 :=
    h.big_prime lt3 (by omega) hp dp
  have support (p : ℕ) (hp : p.Prime) (dp : p ∣ B) : p=2 ∨ p=5 := by
    have dv : p ∣ 2*(2*s)+(2*s).totient := by
      rw [show 2*(2*s)+(2*s).totient=4*B by dsimp [B]; omega]
      exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with e | rfl | e | ⟨_,bad⟩
    · exact Or.inl e
    · omega
    · exact Or.inr e
    · omega
  have eq : 3^a+E=3*B := by dsimp [B,E]; omega
  have sum : s+3^a=2*B := by dsimp [B]; omega
  have n2 := ho.not_two_dvd_nat
  by_cases e : 8 ∣ s.totient
  · have ae := (eight e).1
    obtain ⟨c,pow⟩ : ∃ c : ℕ, B=5^c := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dp
      rcases support p hp dp with rfl | r
      · dsimp [B] at dp; omega
      · exact r
    have co : c%2=1 := by
      rw [pow,parity3 5 c (by decide)] at rB
      split at rB <;> omega
    exact even_part s E a c no13 (by omega) ae co (by omega) (by omega) (by omega) small
  · have rem := (exact_two (by omega) ho sf four e).1
    have ao : a%2=1 := by
      have remA := residue 3 a (by decide)
      split at remA <;> omega
    obtain ⟨b,c,pow⟩ := smooth 2 5 B (by omega) support
    have odd : E%2=1 := by dsimp [E]; omega
    exact odd_part s E a b c no13 big ao (by omega) (by omega) (by omega) odd small

theorem close : OMA.R_mo_303516_R1_H2_R1.H1 := by
  intro m hm he lt first second _four common test
  by_contra none
  have h : Bad m := ⟨hm,lt,first,second,common,test,none⟩
  by_cases d4 : 4 ∣ m
  · exact multiple_four h d4
  obtain ⟨s,rfl⟩ := he.two_dvd
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have sf := h.squarefree ho (dvd_mul_left s 2)
  by_cases pr : s.Prime
  · exact prime_case h ho pr
  have card : 2 ≤ s.primeFactors.card := by
    by_contra! few
    exact pr (as_prime (by omega) sf (by omega))
  have four : 4 ∣ s.totient := two_power ho card
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨a,ha⟩ := prime_from_sum h ho four ⟨2,by omega⟩
  have big : 3 ≤ a := by by_contra! sm; interval_cases a <;> norm_num at ha <;> omega
  by_cases d3 : 3 ∣ s
  · exact three_case h ho four d3 a big ha
  · exact regular h ho sf four d3 a big ha
end SunEven

theorem OMA.solution : OMA.R_mo_303516_R1_H2_R1.H1 := SunEven.close
