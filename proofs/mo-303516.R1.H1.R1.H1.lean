import OMAReductions.R_mo_303516_R1_H1_R1

/-!
# Rigidity in the odd branch of Sun's totient congruence
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Write F = φ(m). The parent tests impose that m+F is a power of 3
and that 4F−m is an odd prime power. These are negatives modulo 8,
so 3 cannot divide m. If 8F−m fails as a witness, write 8F−m = 9u.
Then 4 cannot divide φ(u), and the residues of u force m ≡ 1 mod 8.
There are at least four distinct odd primes in m, giving 16 ∣ F.
Thus m+F/2 is also 1 mod 8 and the only possible prime factors are
5 and 7. Both exponents are even.
-/

namespace OddTotientSquares

open Finset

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

/-- With at most three prime factors, all at least 5, the ratio φ(m)/m
is at least (4/5)^3, inconsistent with the residual upper bound. -/
private theorem four_primes {m : ℕ} (hm : 42 < m) (ho : Odd m) (n3 : ¬ 3 ∣ m)
    (many : 3 ≤ m.primeFactors.card) (half : 2*m.totient ≤ m+2) :
    4 ≤ m.primeFactors.card := by
  by_contra! small
  have card : m.primeFactors.card = 3 := by omega
  have low (p : ℕ) (hp : p ∈ m.primeFactors) : 5 ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have h2 := ho.not_two_dvd_nat
    have lo := pr.two_le
    have a : p ≠ 2 := fun e => h2 (e ▸ dv)
    have b : p ≠ 3 := fun e => n3 (e ▸ dv)
    have c : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
    omega
  have bound : (∏ _ ∈ m.primeFactors, 5) ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_le_prod (by intros; omega) low
  rw [Finset.prod_const, card] at bound
  have size := Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m)
  have compare : (∏ p ∈ m.primeFactors, 4*p) ≤ ∏ p ∈ m.primeFactors, 5*(p-1) :=
    Finset.prod_le_prod (by intros; omega) (by intro p hp; have := low p hp; omega)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    card] at compare
  have scaled := Nat.mul_le_mul_left m compare
  have eq := Nat.totient_mul_prod_primeFactors m
  rw [← mul_assoc, mul_comm m (4^3), mul_assoc, ← mul_assoc m, mul_comm m (5^3),
    mul_assoc, ← eq] at scaled
  have h := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
    4^3*m*(∏ p ∈ m.primeFactors, p) ≤ 5^3*m.totient*(∏ p ∈ m.primeFactors, p))
    (by omega)
  omega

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

private theorem residue_three (e : ℕ) : (3^e)%8 = 1 ∨ (3^e)%8 = 3 := by
  rw [residue 3 e (by decide)]
  split <;> decide

/-- The unique odd prime divisor of an odd number with φ not divisible by four. -/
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

private theorem powers_five_seven (w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = 5 ∨ p = 7) :
    ∃ b c : ℕ, w = 5^b*7^c := by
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
    rcases dich with rfl | rfl
    · exact ⟨b+1, c, by rw [he, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, pow_succ]; ring⟩

private theorem second_square {m : ℕ} (_hm : 42 < m) (n3 : ¬ 3 ∣ m)
    (three : 3 ∣ m+m.totient) (mod8 : m%8 = 1) (div16 : 16 ∣ m.totient)
    (lt : m < 4*m.totient)
    (test : ∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) :
    ∃ b c : ℕ, m+m.totient/2 = (5^b*7^c)^2 := by
  let w := m+m.totient/2
  have eq : 2*w = 2*m+m.totient := by dsimp [w]; omega
  have rem : w%8 = 1 := by dsimp [w]; omega
  have factors : ∀ p : ℕ, p.Prime → p ∣ w → p = 5 ∨ p = 7 := by
    intro p hp dp
    have oddp : ¬ 2 ∣ p := fun h => (by omega : ¬ 2 ∣ w) (h.trans dp)
    have n3p : ¬ 3 ∣ p := fun h => (by omega : ¬ 3 ∣ w) (h.trans dp)
    have low := hp.two_le
    have e : 2*(p/2)+1 = p := by omega
    have small := test (p/2) (by rwa [e]) (by rw [e, ← eq]; exact dvd_mul_of_dvd_right dp _)
    have bnd : p/2 < 4 := by
      by_contra! large
      exact lt.not_ge ((Nat.mul_le_mul_right m.totient large).trans small)
    omega
  obtain ⟨b,c,hw⟩ := powers_five_seven w (by omega) factors
  rw [hw, Nat.mul_mod, residue 5 b (by decide), residue 7 c (by decide)] at rem
  have par : b%2 = 0 ∧ c%2 = 0 := by
    split_ifs at rem <;> norm_num at rem
    omega
  refine ⟨b/2,c/2,?_⟩
  change w = _
  rw [hw, mul_pow, ← pow_mul, ← pow_mul, show b/2*2 = b by omega, show c/2*2 = c by omega]

private theorem first_power {m : ℕ} (hm : 42 < m) (ho : Odd m)
    (lt : m < 4*m.totient)
    (test : ∀ p ∈ (m + m.totient).primeFactors, (p-1)*m.totient ≤ m) :
    ∃ e : ℕ, m+m.totient = 3^e := by
  have two := ho.not_two_dvd_nat
  have ev := (Nat.totient_even (by omega : 2 < m)).two_dvd
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp dv
  have bound := test p (hp.mem_primeFactors dv (by omega))
  have low := hp.two_le
  have bnd : p-1 < 4 := by
    by_contra! large
    exact lt.not_ge ((Nat.mul_le_mul_right m.totient large).trans bound)
  have oddp : ¬ 2 ∣ p := fun h => (by omega : ¬ 2 ∣ m+m.totient) (h.trans dv)
  omega

private theorem four_shape {m : ℕ} (hm : 42 < m) (lt : m < 4*m.totient)
    (e : ℕ) (he : m+m.totient = 3^e) (eight : 8 ∣ m.totient)
    (four : ((4*m.totient-m).primeFactors.erase 2).card ≤ 1) :
    (¬ 3 ∣ m) ∧ ∃ q i : ℕ, q.Prime ∧ 4*m.totient-m = q^i ∧ q%2 = 1 := by
  let n := 4*m.totient-m
  have hres := residue_three e
  have rem : n%8 = 5 ∨ n%8 = 7 := by dsimp [n]; omega
  have gt : 1 < n := by omega
  have nod : ¬ 2 ∣ n := by omega
  have unique (p : ℕ) (hp : p.Prime) (dp : p ∣ n) : n = p^n.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq dq
    apply Finset.card_le_one_iff.mp four
    · exact Finset.mem_erase.mpr ⟨fun h => nod (h ▸ dq), hq.mem_primeFactors dq (by omega)⟩
    · exact Finset.mem_erase.mpr ⟨fun h => nod (h ▸ dp), hp.mem_primeFactors dp (by omega)⟩
  constructor
  · intro h3
    have three : 3 ∣ 3^e := by
      cases e with
      | zero => simp at he; omega
      | succ k => exact dvd_pow_self _ (by omega)
    have dv : 3 ∣ n := by dsimp [n]; omega
    have eq := unique 3 (by decide) dv
    have := residue_three n.primeFactorsList.length
    rw [← eq] at this
    omega
  · obtain ⟨q, pr, dv⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have odd : ¬ 2 ∣ q := fun h => nod (h.trans dv)
    exact ⟨q, _, pr, unique q pr dv, by omega⟩

private theorem eight_shape {m : ℕ} (hm : 42 < m) (lt : m < 4*m.totient)
    (e : ℕ) (he : m+m.totient = 3^e) (eight : 8 ∣ m.totient)
    (n3 : ¬ 3 ∣ m) (fail : ¬ 8 ∣ (8*m.totient-m).totient) :
    m%8 = 1 ∧ ∃ r j : ℕ, r.Prime ∧ r%8 = 7 ∧ 8*m.totient-m = 9*r^j := by
  have big : 3 ≤ e := by
    by_contra! lt'
    interval_cases e <;> norm_num at he <;> omega
  have d27 : 27 ∣ m+m.totient := by rw [he]; exact pow_dvd_pow 3 big
  let u := (8*m.totient-m)/9
  have eq : 8*m.totient-m = 9*u := by dsimp [u]; omega
  have hres := residue_three e
  have rem : u%8 = 5 ∨ u%8 = 7 := by omega
  have cop : Nat.Coprime 9 u := by
    exact (show Nat.Coprime 3 u from (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (by omega)).pow_left 2
  have no : ¬ 4 ∣ u.totient := by
    rw [eq, Nat.totient_mul cop, show Nat.totient 9 = 6 by decide] at fail
    omega
  obtain ⟨r,j,pr,hr,pow⟩ := no_four (u := u) (by omega) (by omega) no
  have res := residue r j (by omega)
  rw [← pow] at res
  split at res
  · omega
  · exact ⟨by omega, r, j, pr, by omega, eq.trans (by rw [pow])⟩

theorem classify : OMA.R_mo_303516_R1_H1_R1.H1 := by
  intro m hm ho many half lt first second four fail
  have d8 : 8 ∣ m.totient := two_power ho many
  obtain ⟨e,he⟩ := first_power hm ho lt first
  obtain ⟨n3,q,i,pq,eq,oddq⟩ := four_shape hm lt e he d8 four
  obtain ⟨mod8,r,j,pr,rr,er⟩ := eight_shape hm lt e he d8 n3 fail
  have rq : q%8 = 7 := by
    have res := residue q i oddq
    rw [← eq] at res
    split at res <;> omega
  have ae : e%2 = 0 := by
    have res := residue 3 e (by decide)
    rw [← he] at res
    split at res <;> omega
  have power : m+m.totient = (3^(e/2))^2 := by
    rw [he, ← pow_mul, show e/2*2 = e by omega]
  have three : 3 ∣ m+m.totient := by
    rw [he]
    apply dvd_pow_self
    intro zero
    rw [zero, pow_zero] at he
    omega
  have d16 : 16 ∣ m.totient := two_power ho (four_primes hm ho n3 many half)
  obtain ⟨b,c,sq⟩ := second_square hm n3 three mod8 d16 lt second
  exact ⟨n3,mod8,e/2,b,c,q,r,i,j,power,sq,pq,rq,eq,pr,rr,er⟩

end OddTotientSquares

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1.H1 := OddTotientSquares.classify
