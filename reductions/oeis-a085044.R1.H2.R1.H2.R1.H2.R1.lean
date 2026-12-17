import OMAReductions.R_oeis_a085044_R1_H2_R1_H2_R1

-- Reduction oeis-a085044.R1.H2.R1.H2.R1.H2.R1 of step oeis-a085044.R1.H2.R1.H2.R1.H2
-- Credit: @bdharris26

/-!
# A085044 on multiples of 7380 coprime to the remaining factor

Write n = 7380 m with m positive and coprime to 7380. We do not need the
further restrictions 7, 11, 811 ∣ m in this step. Two results are independent
of the sieve. The Chinese remainder construction proves H1 below. A finite
set of disjoint prime pairs gives direct witnesses in a large initial range.

For the general case, put X = 2304 U, Y = 1062882 V, Z = 36 r³ W.
They are spaced by 3690. When two of U, V, W are products of two distinct
primes above r > m, take the corresponding pair among
  (2X, 2Y), (2Y, 2Z), (X, Z).
In each case the gap is 7380. Before multiplying by 4 for the two primes
the divisor counts are respectively (30,39), (39,48), (27,36). So each
difference is 36 = τ(7380). Multiplying both entries by m finishes.

This specializes the three-translate method of @uson1x in
reductions/oeis-a085044.R3.lean. Here only one auxiliary prime is needed.
The exponents are fixed independently of the size or factorization of m.

H2 is the analytic input, a special case of Theorem 1 on page 2 of
Goldston, Graham, Panidapu, Pintz, Schettler and Yıldırım,
https://arxiv.org/pdf/2003.03661 . All slopes are positive with prime
factors among 2, 3 and r. At each of these primes all three constants
are units by H1. At any other prime the three forms exclude at most
three residues and the prime is at least five. Their roots are distinct
by the equal nonzero spacing after scaling. Thus the triple is admissible.
The theorem with bound r gives two products as required, infinitely often.
The use of that theorem is explicit in H2 and is not formalized here.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H2_R1_H2_R1

/-- Set up all three primitive forms at once. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 410 < r →
    ∃ u v w : ℕ, 128*u + 205 = 59049*v ∧ 59049*v + 205 = 2*r^3*w ∧
      Nat.Coprime (6*r) (u*v*w)

/-- The two-out-of-three theorem restricted to one family of triples. -/
def H2 : Prop :=
  ∀ r u v w : ℕ, r.Prime → 410 < r →
    128*u + 205 = 59049*v → 59049*v + 205 = 2*r^3*w →
    Nat.Coprime (6*r) (u*v*w) →
    ∃ t : ℕ,
      let hit := fun x : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r < p ∧ r < q ∧ p ≠ q ∧ x = p*q
      let U := u + 354294*r^4*t
      let V := v + 768*r^4*t
      let W := w + 22674816*r*t
      (hit U ∧ hit V) ∨ (hit V ∧ hit W) ∨ (hit U ∧ hit W)

lemma base_factor (n : ℕ) (h8 : n % 8 = 4) (h9 : 9 ∣ n) (h27 : ¬27 ∣ n)
    (h5 : 5 ∣ n) (h25 : ¬25 ∣ n) (h41 : 41 ∣ n) (h1681 : ¬1681 ∣ n) :
    ∃ m, 0 < m ∧ n = 7380*m ∧ Nat.Coprime 7380 m := by
  have h4 : 4 ∣ n := by omega
  have h36 := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
  have h180 := (show Nat.Coprime 36 5 by decide).mul_dvd_of_dvd_of_dvd h36 h5
  have h : 7380 ∣ n := (show Nat.Coprime 180 41 by decide).mul_dvd_of_dvd_of_dvd h180 h41
  obtain ⟨m,rfl⟩ := h
  have hm : 0 < m := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at h8
  have c2 : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 8 ∣ 7380*m := Nat.mul_dvd_mul (show 4 ∣ 7380 by decide) h
    exact absurd (Nat.mod_eq_zero_of_dvd hd) (by rw [h8]; decide)
  have c3 : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr
    fun h => h27 (Nat.mul_dvd_mul (show 9 ∣ 7380 by decide) h)
  have c5 : Nat.Coprime 5 m := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    fun h => h25 (Nat.mul_dvd_mul (show 5 ∣ 7380 by decide) h)
  have c41 : Nat.Coprime 41 m := (show Nat.Prime 41 by decide).coprime_iff_not_dvd.mpr
    fun h => h1681 (Nat.mul_dvd_mul (show 41 ∣ 7380 by decide) h)
  exact ⟨m,hm,rfl,(((c2.pow_left 2).mul_left (c3.pow_left 2)).mul_left c5).mul_left c41⟩

/-- An integer congruent to a small residue is that residue plus a multiple. -/
lemma progression {a b d : ℕ} (hb : b < d) (h : a ≡ b [MOD d]) :
    ∃ t, a = b + d*t := by
  refine ⟨a / d, ?_⟩
  have eq : a % d = b := Eq.trans h (Nat.mod_eq_of_lt hb)
  simpa only [eq] using (Nat.mod_add_div a d).symm

/-- The two congruences give a common starting point. -/
theorem starts : H1 := by
  intro r hr hbig
  have cr (n : ℕ) (h : 0 < n) (hl : n ≤ 410) : r.Coprime n :=
    Nat.coprime_of_lt_prime h.ne' (by omega) hr
  have co : Nat.Coprime 22674816 (r^4) := by
    rw [show 22674816 = 2^7*3^11 by decide]
    exact (((cr 2 (by decide) (by decide)).symm.pow_left 7).mul_left
      ((cr 3 (by decide) (by decide)).symm.pow_left 11)).pow_right 4
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder co 147725 (r^3)
  obtain ⟨t,ht⟩ := progression (by decide) hz
  have hpow : r^3 < r^4 := by
    rw [show 4 = 3+1 by rfl, pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by omega)
  obtain ⟨s,hs⟩ := progression hpow hz'
  let u := 2305 + 354294*t
  let v := 5 + 768*t
  let w := 1 + r*s
  have hu : 128*u + 205 = 59049*v := by dsimp [u,v]; omega
  have hz1 : 64*u + 205 = r^3*w := by
    calc
      _ = z := by dsimp [u]; omega
      _ = _ := by rw [hs]; dsimp [w]; ring
  have hv : 59049*v + 205 = 2*r^3*w := by linarith only [hu,hz1]
  refine ⟨u,v,w,hu,hv,?_⟩
  have cu : Nat.Coprime 6 u := by
    rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_left, Nat.prime_two.coprime_iff_not_dvd,
      Nat.prime_three.coprime_iff_not_dvd]
    dsimp [u]; omega
  have cv : Nat.Coprime 6 v := by
    rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_left, Nat.prime_two.coprime_iff_not_dvd,
      Nat.prime_three.coprime_iff_not_dvd]
    dsimp [v]; omega
  have cw : Nat.Coprime 6 w := by
    have cz : Nat.Coprime 6 z := by
      rw [show 6 = 2*3 by rfl, Nat.coprime_mul_iff_left, Nat.prime_two.coprime_iff_not_dvd,
        Nat.prime_three.coprime_iff_not_dvd]
      omega
    apply Nat.Coprime.of_dvd_right _ cz
    rw [show z = r^3*w by rw [hs]; dsimp [w]; ring]
    exact dvd_mul_left _ _
  have ru : r.Coprime u := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have h0 : r ∣ 64*u + 205 := hz1.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 3 ≠ 0)) w
    exact (hr.coprime_iff_not_dvd.mp (cr 205 (by decide) (by decide)))
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 64)).mpr h0)
  have rv : r.Coprime v := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have h0 : r ∣ 59049*v + 205 := by
      rw [hv, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 3 ≠ 0)) w) 2
    exact (hr.coprime_iff_not_dvd.mp (cr 205 (by decide) (by decide)))
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 59049)).mpr h0)
  have rw' : r.Coprime w := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_right r s)).mpr h)
  exact ((cu.mul_right cv).mul_right cw).mul_left ((ru.mul_right rv).mul_right rw')

lemma count_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

lemma twos_threes (i j : ℕ) :
    ((2:ℕ)^i * 3^j).divisors.card = (i+1)*(j+1) := by
  rw [(((show Nat.Coprime 2 3 by decide).pow_left i).pow_right j).card_divisors_mul,
    count_power Nat.prime_two, count_power Nat.prime_three]

lemma base_count : (7380 : ℕ).divisors.card = 36 := by
  rw [show 7380 = 2^2 * 3^2 * (5^1 * 41^1) by decide,
    (show Nat.Coprime (2^2 * 3^2) (5^1 * 41^1) by decide).card_divisors_mul,
    twos_threes, (show Nat.Coprime (5^1) (41^1) by decide).card_divisors_mul,
    count_power (by decide : Nat.Prime 5), count_power (by decide : Nat.Prime 41)]

/-- Scale two counts whose difference is 36. -/
lemma scale {m x y a : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (hx : 0 < x ∧ x.Coprime m ∧ x.divisors.card = a)
    (hy : 0 < y ∧ y.Coprime m ∧ y.divisors.card = a+36)
    (gap : x+7380 = y) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card = (7380*m+k).divisors.card := by
  refine ⟨x*m,Nat.mul_pos hx.1 hm,?_⟩
  rw [← add_mul, add_comm 7380 x, gap, cm.card_divisors_mul,
    hx.2.1.card_divisors_mul, hy.2.1.card_divisors_mul, hx.2.2, hy.2.2, base_count]
  ring

lemma hit_count {m r x : ℕ} (hm : 0 < m) (hsmall : m < r) (hr : r.Prime)
    (hr' : 410 < r)
    (hit : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r < p ∧ r < q ∧ p ≠ q ∧ x = p*q) :
    0 < x ∧ x.Coprime m ∧ Nat.Coprime (6*r) x ∧ x.divisors.card = 4 := by
  obtain ⟨p,q,hp,hq,lp,lq,ne,rfl⟩ := hit
  have fresh {b : ℕ} (hb : b.Prime) (lb : r < b) : Nat.Coprime (6*r) b :=
    ((Nat.coprime_of_lt_prime (by decide : 6 ≠ 0) (by omega) hb).mul_right
      (Nat.coprime_of_lt_prime hr.ne_zero lb hb)).symm
  refine ⟨Nat.mul_pos hp.pos hq.pos,
    (Nat.coprime_of_lt_prime hm.ne' (hsmall.trans lp) hp).mul_left
      (Nat.coprime_of_lt_prime hm.ne' (hsmall.trans lq) hq),
    (fresh hp lp).mul_right (fresh hq lq), ?_⟩
  rw [((Nat.coprime_primes hp hq).mpr ne).card_divisors_mul,
    hp.divisors,hq.divisors,Finset.card_pair hp.one_lt.ne,Finset.card_pair hq.one_lt.ne]

lemma entry {m r x : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (hr : r.Prime) (hr' : 410 < r) (hsmall : m < r)
    (hit : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r < p ∧ r < q ∧ p ≠ q ∧ x = p*q)
    (i j k : ℕ) :
    let d := 2^i * 3^j * r^k * x
    0 < d ∧ d.Coprime m ∧ d.divisors.card = (i+1)*(j+1)*(k+1)*4 := by
  obtain ⟨hx,cx,hc,tx⟩ := hit_count hm hsmall hr hr' hit
  have split {z : ℕ} (h : Nat.Coprime 6 z) : Nat.Coprime (2^i*3^j) z :=
    ((Nat.Coprime.of_dvd_left (show 2 ∣ 6 by decide) h).pow_left i).mul_left
      ((Nat.Coprime.of_dvd_left (show 3 ∣ 6 by decide) h).pow_left j)
  have c6m := Nat.Coprime.of_dvd_left (show 6 ∣ 7380 by decide) cm
  have cr := Nat.coprime_of_lt_prime hm.ne' hsmall hr
  obtain ⟨c6x,crx⟩ := Nat.coprime_mul_iff_left.mp hc
  have cd := (split (Nat.coprime_of_lt_prime (by decide : 6 ≠ 0) (by omega) hr).symm).pow_right k
  have cg := (split c6x).mul_left (crx.pow_left k)
  have rp := hr.pos
  dsimp only
  refine ⟨by positivity, ((split c6m).mul_left (cr.pow_left k)).mul_left cx, ?_⟩
  rw [cg.card_divisors_mul, cd.card_divisors_mul, twos_threes, count_power hr, tx]

/-- The same pair of factors is enough regardless of which two forms succeed. -/
theorem all_multipliers (initial : H1) (sieve : H2) (m : ℕ)
    (hm : 0 < m) (cm : Nat.Coprime 7380 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card = (7380*m+k).divisors.card := by
  obtain ⟨r,lr,hr⟩ := Nat.exists_infinite_primes (m+411)
  have hr' : 410 < r := by omega
  have hsmall : m < r := by omega
  obtain ⟨u,v,w,hu,hv,co⟩ := initial r hr hr'
  obtain ⟨t,ht⟩ := sieve r u v w hr hr' hu hv co
  let U := u + 354294*r^4*t
  let V := v + 768*r^4*t
  let W := w + 22674816*r*t
  have h1 : 128*U + 205 = 59049*V := by dsimp [U,V]; linarith only [hu]
  have h2 : 59049*V + 205 = 2*r^3*W := by dsimp [V,W]; linarith only [hv]
  rcases ht with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · apply scale (a := 120) hm cm
      (entry hm cm hr hr' hsmall (x := U) a 9 2 0)
      (entry hm cm hr hr' hsmall (x := V) b 2 12 0)
    linarith only [h1]
  · apply scale (a := 156) hm cm
      (entry hm cm hr hr' hsmall (x := V) a 2 12 0)
      (entry hm cm hr hr' hsmall (x := W) b 3 2 3)
    linarith only [h2]
  · apply scale (a := 108) hm cm
      (entry hm cm hr hr' hsmall (x := U) a 8 2 0)
      (entry hm cm hr hr' hsmall (x := W) b 2 2 3)
    linarith only [h1,h2]

/-! ## A direct certificate, independent of both hypotheses

For primes p = 8q - 41, the two numbers 180 p and 1440 q are 7380 apart
and have 36 and 72 divisors. Unless m contains p or q this gives a
witness. We use disjoint pairs throughout, so every failure costs a
different prime divisor. The counting idea also occurs for a different
family of pairs in the reduction by @Eloitor. The list proof below
uses the same idea of checking primes in small blocks.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8dab4f6a0f6cd5793b97226e96295829bd54bab5/reductions/oeis-a085044.R1.H1.R1.H3.R1.H2.R1.lean
-/

open Finset

lemma pair_solution {m q : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (lq : 10000 < q) (hq : q.Prime) (hp : (8*q-41).Prime)
    (nq : ¬ q ∣ m) (np : ¬ 8*q-41 ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card = (7380*m+k).divisors.card := by
  have c1 := Nat.Coprime.of_dvd_left (show 180 ∣ 7380 by decide) cm
  have c2 := Nat.Coprime.of_dvd_left (show 1440 ∣ 7380^3 by decide) (cm.pow_left 3)
  have t1 : (180 : ℕ).divisors.card = 18 := by
    rw [show 180 = 2^2 * 3^2 * 5^1 by decide,
      (show Nat.Coprime (2^2 * 3^2) (5^1) by decide).card_divisors_mul, twos_threes,
      count_power (by decide : Nat.Prime 5)]
  have t2 : (1440 : ℕ).divisors.card = 36 := by
    rw [show 1440 = 2^5 * 3^2 * 5^1 by decide,
      (show Nat.Coprime (2^5 * 3^2) (5^1) by decide).card_divisors_mul, twos_threes,
      count_power (by decide : Nat.Prime 5)]
  refine scale (a := 36) (x := 180*(8*q-41)) (y := 1440*q) hm cm
    ⟨Nat.mul_pos (by decide) hp.pos, c1.mul_left (hp.coprime_iff_not_dvd.mpr np), ?_⟩
    ⟨Nat.mul_pos (by decide) hq.pos, c2.mul_left (hq.coprime_iff_not_dvd.mpr nq), ?_⟩ (by omega)
  · rw [(Nat.coprime_of_lt_prime (by decide : 180 ≠ 0) (by omega) hp).symm.card_divisors_mul,
      t1, hp.divisors, card_pair hp.one_lt.ne]
  · rw [(Nat.coprime_of_lt_prime (by decide : 1440 ≠ 0) (by omega) hq).symm.card_divisors_mul,
      t2, hq.divisors, card_pair hq.one_lt.ne]

/-- A counterexample has at least one large prime divisor for each pair. -/
lemma obstructed {m : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card =
      (7380*m+k).divisors.card)
    (L : List ℕ) (data : L.Nodup ∧ ∀ q ∈ L, 10000 < q ∧ q ≤ 40000 ∧
      q.Prime ∧ (8*q-41).Prime) :
    L.length ≤ (m.primeFactors.filter fun p => 10000 < p).card := by
  let f (q : ℕ) := if q ∣ m then q else 8*q-41
  rw [← List.toFinset_card_of_nodup data.1]
  apply card_le_card_of_injOn f
  · intro q h
    obtain ⟨lo,_,hq,hp⟩ := data.2 q (List.mem_toFinset.mp h)
    simp only [Finset.mem_coe, mem_filter, Nat.mem_primeFactors]
    unfold f
    split
    · exact ⟨⟨hq,by assumption,hm.ne'⟩,lo⟩
    · rename_i nq
      have hd : 8*q-41 ∣ m := by
        by_contra np
        exact bad (pair_solution hm cm lo hq hp nq np)
      exact ⟨⟨hp,hd,hm.ne'⟩,by omega⟩
  · intro i hi j hj eq
    obtain ⟨li,ui,_,_⟩ := data.2 i (List.mem_toFinset.mp hi)
    obtain ⟨lj,uj,_,_⟩ := data.2 j (List.mem_toFinset.mp hj)
    unfold f at eq
    split_ifs at eq <;> omega

lemma from_many {m : ℕ} (hm : 0 < m) :
    10000 ^ (m.primeFactors.filter fun p => 10000 < p).card ≤ m := by
  let S := m.primeFactors.filter fun p => 10000 < p
  calc
    10000 ^ S.card = ∏ _p ∈ S, (10000 : ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (by intros; omega)
      (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ m := Nat.le_of_dvd hm (dvd_trans
          (Finset.prod_dvd_prod_of_subset S m.primeFactors id (filter_subset _ _))
          (Nat.prod_primeFactors_dvd m))

/-- Prepend a verified pair to a list of strictly larger pairs. -/
lemma prepend_pair {i k : ℕ} (q : ℕ)
    (ok : i < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime)
    (tail : ∃ L : List ℕ, L.length = k ∧ L.Nodup ∧
      ∀ b ∈ L, q < b ∧ b ≤ 40000 ∧ b.Prime ∧ (8*b-41).Prime) :
    ∃ L : List ℕ, L.length = k+1 ∧ L.Nodup ∧
      ∀ q ∈ L, i < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  obtain ⟨L,hL,nd,pairs⟩ := tail
  have absent : q ∉ L := fun h => (lt_irrefl q) (pairs q h).1
  refine ⟨q::L, by simp [hL], List.nodup_cons.mpr ⟨absent,nd⟩,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | mem
  · exact ok
  · exact ⟨ok.1.trans (pairs p mem).1, (pairs p mem).2⟩

set_option maxHeartbeats 4000000 in
lemma pairs_16 :
    ∃ L : List ℕ, L.length = 16 ∧ L.Nodup ∧
      ∀ q ∈ L, 30689 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 30881 (by norm_num) ?_
  refine prepend_pair 31013 (by norm_num) ?_
  refine prepend_pair 31193 (by norm_num) ?_
  refine prepend_pair 31259 (by norm_num) ?_
  refine prepend_pair 31391 (by norm_num) ?_
  refine prepend_pair 31601 (by norm_num) ?_
  refine prepend_pair 31643 (by norm_num) ?_
  refine prepend_pair 31859 (by norm_num) ?_
  refine prepend_pair 31883 (by norm_num) ?_
  refine prepend_pair 31973 (by norm_num) ?_
  refine prepend_pair 31991 (by norm_num) ?_
  refine prepend_pair 32009 (by norm_num) ?_
  refine prepend_pair 32321 (by norm_num) ?_
  refine prepend_pair 32531 (by norm_num) ?_
  refine prepend_pair 32573 (by norm_num) ?_
  refine prepend_pair 32771 (by norm_num) ?_
  exact ⟨[],by simp⟩

set_option maxHeartbeats 4000000 in
lemma pairs_32 :
    ∃ L : List ℕ, L.length = 32 ∧ L.Nodup ∧
      ∀ q ∈ L, 28499 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 28619 (by norm_num) ?_
  refine prepend_pair 28661 (by norm_num) ?_
  refine prepend_pair 28703 (by norm_num) ?_
  refine prepend_pair 28793 (by norm_num) ?_
  refine prepend_pair 28949 (by norm_num) ?_
  refine prepend_pair 29153 (by norm_num) ?_
  refine prepend_pair 29303 (by norm_num) ?_
  refine prepend_pair 29363 (by norm_num) ?_
  refine prepend_pair 29501 (by norm_num) ?_
  refine prepend_pair 29531 (by norm_num) ?_
  refine prepend_pair 29759 (by norm_num) ?_
  refine prepend_pair 29873 (by norm_num) ?_
  refine prepend_pair 29879 (by norm_num) ?_
  refine prepend_pair 30011 (by norm_num) ?_
  refine prepend_pair 30593 (by norm_num) ?_
  refine prepend_pair 30689 (by norm_num) ?_
  exact pairs_16

set_option maxHeartbeats 4000000 in
lemma pairs_48 :
    ∃ L : List ℕ, L.length = 48 ∧ L.Nodup ∧
      ∀ q ∈ L, 26903 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 27059 (by norm_num) ?_
  refine prepend_pair 27329 (by norm_num) ?_
  refine prepend_pair 27431 (by norm_num) ?_
  refine prepend_pair 27689 (by norm_num) ?_
  refine prepend_pair 27701 (by norm_num) ?_
  refine prepend_pair 27749 (by norm_num) ?_
  refine prepend_pair 27893 (by norm_num) ?_
  refine prepend_pair 27983 (by norm_num) ?_
  refine prepend_pair 28109 (by norm_num) ?_
  refine prepend_pair 28151 (by norm_num) ?_
  refine prepend_pair 28163 (by norm_num) ?_
  refine prepend_pair 28319 (by norm_num) ?_
  refine prepend_pair 28409 (by norm_num) ?_
  refine prepend_pair 28439 (by norm_num) ?_
  refine prepend_pair 28463 (by norm_num) ?_
  refine prepend_pair 28499 (by norm_num) ?_
  exact pairs_32

set_option maxHeartbeats 4000000 in
lemma pairs_64 :
    ∃ L : List ℕ, L.length = 64 ∧ L.Nodup ∧
      ∀ q ∈ L, 25679 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 25733 (by norm_num) ?_
  refine prepend_pair 25793 (by norm_num) ?_
  refine prepend_pair 25799 (by norm_num) ?_
  refine prepend_pair 26171 (by norm_num) ?_
  refine prepend_pair 26189 (by norm_num) ?_
  refine prepend_pair 26321 (by norm_num) ?_
  refine prepend_pair 26339 (by norm_num) ?_
  refine prepend_pair 26399 (by norm_num) ?_
  refine prepend_pair 26561 (by norm_num) ?_
  refine prepend_pair 26633 (by norm_num) ?_
  refine prepend_pair 26681 (by norm_num) ?_
  refine prepend_pair 26729 (by norm_num) ?_
  refine prepend_pair 26759 (by norm_num) ?_
  refine prepend_pair 26813 (by norm_num) ?_
  refine prepend_pair 26891 (by norm_num) ?_
  refine prepend_pair 26903 (by norm_num) ?_
  exact pairs_48

set_option maxHeartbeats 4000000 in
lemma pairs_80 :
    ∃ L : List ℕ, L.length = 80 ∧ L.Nodup ∧
      ∀ q ∈ L, 24029 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 24239 (by norm_num) ?_
  refine prepend_pair 24329 (by norm_num) ?_
  refine prepend_pair 24419 (by norm_num) ?_
  refine prepend_pair 24473 (by norm_num) ?_
  refine prepend_pair 24683 (by norm_num) ?_
  refine prepend_pair 24923 (by norm_num) ?_
  refine prepend_pair 24953 (by norm_num) ?_
  refine prepend_pair 25013 (by norm_num) ?_
  refine prepend_pair 25121 (by norm_num) ?_
  refine prepend_pair 25229 (by norm_num) ?_
  refine prepend_pair 25349 (by norm_num) ?_
  refine prepend_pair 25463 (by norm_num) ?_
  refine prepend_pair 25523 (by norm_num) ?_
  refine prepend_pair 25583 (by norm_num) ?_
  refine prepend_pair 25643 (by norm_num) ?_
  refine prepend_pair 25679 (by norm_num) ?_
  exact pairs_64

set_option maxHeartbeats 4000000 in
lemma pairs_96 :
    ∃ L : List ℕ, L.length = 96 ∧ L.Nodup ∧
      ∀ q ∈ L, 23063 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 23081 (by norm_num) ?_
  refine prepend_pair 23201 (by norm_num) ?_
  refine prepend_pair 23279 (by norm_num) ?_
  refine prepend_pair 23339 (by norm_num) ?_
  refine prepend_pair 23459 (by norm_num) ?_
  refine prepend_pair 23549 (by norm_num) ?_
  refine prepend_pair 23609 (by norm_num) ?_
  refine prepend_pair 23669 (by norm_num) ?_
  refine prepend_pair 23741 (by norm_num) ?_
  refine prepend_pair 23753 (by norm_num) ?_
  refine prepend_pair 23789 (by norm_num) ?_
  refine prepend_pair 23801 (by norm_num) ?_
  refine prepend_pair 23831 (by norm_num) ?_
  refine prepend_pair 23909 (by norm_num) ?_
  refine prepend_pair 23993 (by norm_num) ?_
  refine prepend_pair 24029 (by norm_num) ?_
  exact pairs_80

set_option maxHeartbeats 4000000 in
lemma pairs_112 :
    ∃ L : List ℕ, L.length = 112 ∧ L.Nodup ∧
      ∀ q ∈ L, 21929 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 22013 (by norm_num) ?_
  refine prepend_pair 22031 (by norm_num) ?_
  refine prepend_pair 22079 (by norm_num) ?_
  refine prepend_pair 22229 (by norm_num) ?_
  refine prepend_pair 22271 (by norm_num) ?_
  refine prepend_pair 22283 (by norm_num) ?_
  refine prepend_pair 22481 (by norm_num) ?_
  refine prepend_pair 22541 (by norm_num) ?_
  refine prepend_pair 22739 (by norm_num) ?_
  refine prepend_pair 22751 (by norm_num) ?_
  refine prepend_pair 22769 (by norm_num) ?_
  refine prepend_pair 22871 (by norm_num) ?_
  refine prepend_pair 22901 (by norm_num) ?_
  refine prepend_pair 22943 (by norm_num) ?_
  refine prepend_pair 23039 (by norm_num) ?_
  refine prepend_pair 23063 (by norm_num) ?_
  exact pairs_96

set_option maxHeartbeats 4000000 in
lemma pairs_128 :
    ∃ L : List ℕ, L.length = 128 ∧ L.Nodup ∧
      ∀ q ∈ L, 20441 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 20753 (by norm_num) ?_
  refine prepend_pair 20759 (by norm_num) ?_
  refine prepend_pair 20939 (by norm_num) ?_
  refine prepend_pair 20963 (by norm_num) ?_
  refine prepend_pair 21023 (by norm_num) ?_
  refine prepend_pair 21149 (by norm_num) ?_
  refine prepend_pair 21269 (by norm_num) ?_
  refine prepend_pair 21383 (by norm_num) ?_
  refine prepend_pair 21401 (by norm_num) ?_
  refine prepend_pair 21521 (by norm_num) ?_
  refine prepend_pair 21599 (by norm_num) ?_
  refine prepend_pair 21773 (by norm_num) ?_
  refine prepend_pair 21821 (by norm_num) ?_
  refine prepend_pair 21851 (by norm_num) ?_
  refine prepend_pair 21893 (by norm_num) ?_
  refine prepend_pair 21929 (by norm_num) ?_
  exact pairs_112

set_option maxHeartbeats 4000000 in
lemma pairs_144 :
    ∃ L : List ℕ, L.length = 144 ∧ L.Nodup ∧
      ∀ q ∈ L, 19181 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 19373 (by norm_num) ?_
  refine prepend_pair 19379 (by norm_num) ?_
  refine prepend_pair 19391 (by norm_num) ?_
  refine prepend_pair 19421 (by norm_num) ?_
  refine prepend_pair 19433 (by norm_num) ?_
  refine prepend_pair 19463 (by norm_num) ?_
  refine prepend_pair 19583 (by norm_num) ?_
  refine prepend_pair 19661 (by norm_num) ?_
  refine prepend_pair 19793 (by norm_num) ?_
  refine prepend_pair 19919 (by norm_num) ?_
  refine prepend_pair 19979 (by norm_num) ?_
  refine prepend_pair 20051 (by norm_num) ?_
  refine prepend_pair 20231 (by norm_num) ?_
  refine prepend_pair 20333 (by norm_num) ?_
  refine prepend_pair 20399 (by norm_num) ?_
  refine prepend_pair 20441 (by norm_num) ?_
  exact pairs_128

set_option maxHeartbeats 4000000 in
lemma pairs_160 :
    ∃ L : List ℕ, L.length = 160 ∧ L.Nodup ∧
      ∀ q ∈ L, 17981 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 18089 (by norm_num) ?_
  refine prepend_pair 18131 (by norm_num) ?_
  refine prepend_pair 18191 (by norm_num) ?_
  refine prepend_pair 18233 (by norm_num) ?_
  refine prepend_pair 18251 (by norm_num) ?_
  refine prepend_pair 18413 (by norm_num) ?_
  refine prepend_pair 18443 (by norm_num) ?_
  refine prepend_pair 18461 (by norm_num) ?_
  refine prepend_pair 18719 (by norm_num) ?_
  refine prepend_pair 18803 (by norm_num) ?_
  refine prepend_pair 18911 (by norm_num) ?_
  refine prepend_pair 18959 (by norm_num) ?_
  refine prepend_pair 19001 (by norm_num) ?_
  refine prepend_pair 19013 (by norm_num) ?_
  refine prepend_pair 19139 (by norm_num) ?_
  refine prepend_pair 19181 (by norm_num) ?_
  exact pairs_144

set_option maxHeartbeats 4000000 in
lemma pairs_176 :
    ∃ L : List ℕ, L.length = 176 ∧ L.Nodup ∧
      ∀ q ∈ L, 15923 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 15971 (by norm_num) ?_
  refine prepend_pair 16301 (by norm_num) ?_
  refine prepend_pair 16553 (by norm_num) ?_
  refine prepend_pair 16619 (by norm_num) ?_
  refine prepend_pair 16703 (by norm_num) ?_
  refine prepend_pair 16829 (by norm_num) ?_
  refine prepend_pair 17033 (by norm_num) ?_
  refine prepend_pair 17099 (by norm_num) ?_
  refine prepend_pair 17123 (by norm_num) ?_
  refine prepend_pair 17489 (by norm_num) ?_
  refine prepend_pair 17519 (by norm_num) ?_
  refine prepend_pair 17609 (by norm_num) ?_
  refine prepend_pair 17669 (by norm_num) ?_
  refine prepend_pair 17783 (by norm_num) ?_
  refine prepend_pair 17789 (by norm_num) ?_
  refine prepend_pair 17981 (by norm_num) ?_
  exact pairs_160

set_option maxHeartbeats 4000000 in
lemma pairs_192 :
    ∃ L : List ℕ, L.length = 192 ∧ L.Nodup ∧
      ∀ q ∈ L, 14639 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 14771 (by norm_num) ?_
  refine prepend_pair 14813 (by norm_num) ?_
  refine prepend_pair 14891 (by norm_num) ?_
  refine prepend_pair 15053 (by norm_num) ?_
  refine prepend_pair 15083 (by norm_num) ?_
  refine prepend_pair 15101 (by norm_num) ?_
  refine prepend_pair 15131 (by norm_num) ?_
  refine prepend_pair 15149 (by norm_num) ?_
  refine prepend_pair 15173 (by norm_num) ?_
  refine prepend_pair 15443 (by norm_num) ?_
  refine prepend_pair 15551 (by norm_num) ?_
  refine prepend_pair 15629 (by norm_num) ?_
  refine prepend_pair 15683 (by norm_num) ?_
  refine prepend_pair 15761 (by norm_num) ?_
  refine prepend_pair 15773 (by norm_num) ?_
  refine prepend_pair 15923 (by norm_num) ?_
  exact pairs_176

set_option maxHeartbeats 4000000 in
lemma pairs_208 :
    ∃ L : List ℕ, L.length = 208 ∧ L.Nodup ∧
      ∀ q ∈ L, 13163 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 13259 (by norm_num) ?_
  refine prepend_pair 13499 (by norm_num) ?_
  refine prepend_pair 13613 (by norm_num) ?_
  refine prepend_pair 13679 (by norm_num) ?_
  refine prepend_pair 13763 (by norm_num) ?_
  refine prepend_pair 13913 (by norm_num) ?_
  refine prepend_pair 14009 (by norm_num) ?_
  refine prepend_pair 14033 (by norm_num) ?_
  refine prepend_pair 14243 (by norm_num) ?_
  refine prepend_pair 14423 (by norm_num) ?_
  refine prepend_pair 14549 (by norm_num) ?_
  refine prepend_pair 14561 (by norm_num) ?_
  refine prepend_pair 14591 (by norm_num) ?_
  refine prepend_pair 14621 (by norm_num) ?_
  refine prepend_pair 14633 (by norm_num) ?_
  refine prepend_pair 14639 (by norm_num) ?_
  exact pairs_192

set_option maxHeartbeats 4000000 in
lemma pairs_224 :
    ∃ L : List ℕ, L.length = 224 ∧ L.Nodup ∧
      ∀ q ∈ L, 12143 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 12149 (by norm_num) ?_
  refine prepend_pair 12203 (by norm_num) ?_
  refine prepend_pair 12239 (by norm_num) ?_
  refine prepend_pair 12251 (by norm_num) ?_
  refine prepend_pair 12281 (by norm_num) ?_
  refine prepend_pair 12323 (by norm_num) ?_
  refine prepend_pair 12539 (by norm_num) ?_
  refine prepend_pair 12569 (by norm_num) ?_
  refine prepend_pair 12611 (by norm_num) ?_
  refine prepend_pair 12653 (by norm_num) ?_
  refine prepend_pair 12713 (by norm_num) ?_
  refine prepend_pair 12953 (by norm_num) ?_
  refine prepend_pair 13001 (by norm_num) ?_
  refine prepend_pair 13109 (by norm_num) ?_
  refine prepend_pair 13151 (by norm_num) ?_
  refine prepend_pair 13163 (by norm_num) ?_
  exact pairs_208

set_option maxHeartbeats 4000000 in
lemma pairs_240 :
    ∃ L : List ℕ, L.length = 240 ∧ L.Nodup ∧
      ∀ q ∈ L, 10889 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 10973 (by norm_num) ?_
  refine prepend_pair 11159 (by norm_num) ?_
  refine prepend_pair 11279 (by norm_num) ?_
  refine prepend_pair 11321 (by norm_num) ?_
  refine prepend_pair 11369 (by norm_num) ?_
  refine prepend_pair 11399 (by norm_num) ?_
  refine prepend_pair 11483 (by norm_num) ?_
  refine prepend_pair 11519 (by norm_num) ?_
  refine prepend_pair 11621 (by norm_num) ?_
  refine prepend_pair 11681 (by norm_num) ?_
  refine prepend_pair 11813 (by norm_num) ?_
  refine prepend_pair 11909 (by norm_num) ?_
  refine prepend_pair 11939 (by norm_num) ?_
  refine prepend_pair 12071 (by norm_num) ?_
  refine prepend_pair 12119 (by norm_num) ?_
  refine prepend_pair 12143 (by norm_num) ?_
  exact pairs_224

set_option maxHeartbeats 4000000 in
lemma pairs_256 :
    ∃ L : List ℕ, L.length = 256 ∧ L.Nodup ∧
      ∀ q ∈ L, 10000 < q ∧ q ≤ 40000 ∧ q.Prime ∧ (8*q-41).Prime := by
  refine prepend_pair 10061 (by norm_num) ?_
  refine prepend_pair 10091 (by norm_num) ?_
  refine prepend_pair 10103 (by norm_num) ?_
  refine prepend_pair 10133 (by norm_num) ?_
  refine prepend_pair 10139 (by norm_num) ?_
  refine prepend_pair 10211 (by norm_num) ?_
  refine prepend_pair 10259 (by norm_num) ?_
  refine prepend_pair 10313 (by norm_num) ?_
  refine prepend_pair 10433 (by norm_num) ?_
  refine prepend_pair 10463 (by norm_num) ?_
  refine prepend_pair 10529 (by norm_num) ?_
  refine prepend_pair 10559 (by norm_num) ?_
  refine prepend_pair 10691 (by norm_num) ?_
  refine prepend_pair 10799 (by norm_num) ?_
  refine prepend_pair 10853 (by norm_num) ?_
  refine prepend_pair 10889 (by norm_num) ?_
  exact pairs_240

theorem many_factors {m : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card =
      (7380*m+k).divisors.card) :
    256 ≤ (m.primeFactors.filter fun p => 10000 < p).card := by
  obtain ⟨L,len,nd,h⟩ := pairs_256
  rw [← len]
  exact obstructed hm cm bad L ⟨nd,h⟩

/-- No analytic input is used here. -/
theorem direct {m : ℕ} (hm : 0 < m) (cm : Nat.Coprime 7380 m)
    (small : m < 10^1024) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380*m).divisors.card + k.divisors.card = (7380*m+k).divisors.card := by
  by_contra bad
  have h := many_factors hm cm bad
  have bound : 10000^256 ≤ m :=
    le_trans (Nat.pow_le_pow_right (by decide) h) (from_many hm)
  apply small.not_ge
  rw [show 1024 = 4*256 by rfl, pow_mul]
  exact bound

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H2_R1_H2_R1.H2 := by
  intro initial sieve n h8 h9 h27 h5 h25 h41 h1681 _ _ _
  obtain ⟨m,hm,rfl,cm⟩ := base_factor n h8 h9 h27 h5 h25 h41 h1681
  by_cases small : m < 10^1024
  · exact direct hm cm small
  exact all_multipliers initial sieve m hm cm

end OMA.R_oeis_a085044_R1_H2_R1_H2_R1_H2_R1
