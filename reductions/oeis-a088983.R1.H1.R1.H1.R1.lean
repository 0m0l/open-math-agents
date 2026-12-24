import OMAReductions.R_oeis_a088983_R1_H1_R1

/-!
# A088983: eliminating the early positions on both pure-power axes

Write N = 6 p^j and e = j+1. Of the three possible positions t=0,1,2,
only t=2 survives. On both axes the new exponent e must be prime.

If p=2, then e is 1 modulo 12, and both 3*2^(e-1)-1 and 3*2^(e-1)+1
must be prime. If p=3, then 2*3^(e-1)+1 must be prime. In both cases
the other noncentral even or multiple-of-three offsets are
converted to exact prime-power or primality conditions. H1 and H2 need
only rule out the two odd neighbours N-1 and N+1 under these conditions.

All congruence tables have explicit periods and are checked by Lean.
No search cutoff is used for the large exponents.
See https://oeis.org/A088983 and the parent reduction in PR #298341.
-/

namespace OMA.R_oeis_a088983_R1_H1_R1_H1_R1

private theorem known_pair {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : m.primeFactors.card = 2) (u : p ∣ m) (v : q ∣ m) :
    m.primeFactors = {p,q} := by
  have hm : m ≠ 0 := by intro hh; simp [hh] at h
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,u,hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,v,hm⟩
  · simp [h,hpq]

private theorem pair_power {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : m.primeFactors.card = 2) (u : p ∣ m) (v : q ∣ m) :
    ∃ a b : ℕ, m = p^a * q^b := by
  have hm : m ≠ 0 := by intro hh; simp [hh] at h
  have he : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m :=
    Nat.prod_factorization_pow_eq_self hm
  rw [known_pair hp hq hpq h u v, Finset.prod_insert (by simp [hpq]),
      Finset.prod_singleton] at he
  exact ⟨_,_,he.symm⟩

private theorem one_power {m p q w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : m.primeFactors.card = 2) (u : p ∣ m) (v : w ∣ m)
    (a : ¬ p ∣ w) (b : q ∣ w) : ∃ j : ℕ, w = q^j := by
  have hm : m ≠ 0 := by intro hh; simp [hh] at h
  have hw : w ≠ 0 := by intro hh; exact a (by simp [hh])
  have hq' := known_pair hp hq hpq h u (dvd_trans b v)
  have hf : w.primeFactors = {q} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨px,dx,_⟩ := Nat.mem_primeFactors.mp hx
      have : x ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨px,dvd_trans dx v,hm⟩
      rw [hq',Finset.mem_insert,Finset.mem_singleton] at this
      exact this.resolve_left (by rintro rfl; exact a dx)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hq,b,hw⟩
  have he : ∏ r ∈ w.primeFactors, r ^ w.factorization r = w :=
    Nat.prod_factorization_pow_eq_self hw
  rw [hf,Finset.prod_singleton] at he
  exact ⟨_,he.symm⟩

private theorem cycle_pow {a M v d : ℕ}
    (h : a^(v+d) ≡ a^v [MOD M]) (k : ℕ) :
    a^(v+k) ≡ a^(v+k%d) [MOD M] := by
  have move (r n : ℕ) : a^(v+r+d*n) ≡ a^(v+r) [MOD M] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Nat.mul_succ,show v + r + (d*n + d) = v+d+(r+d*n) by omega, pow_add]
      apply (h.mul_right (a^(r+d*n))).trans
      rw [← pow_add, ← Nat.add_assoc]
      exact ih
  simpa only [Nat.add_assoc,Nat.mod_add_div] using move (k%d) (k/d)

private theorem cyc {a M d : ℕ} (h : a^d ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ a^(k%d) [MOD M] := by
  simpa only [Nat.zero_add] using
    (cycle_pow (a:=a) (M:=M) (v:=0) (d:=d) (by simpa using h) k)

private theorem no_square {x c r : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 3) (hr : 5 ≤ r)
    (hs : x^2 = c*2^r+1) : False := by
  obtain ⟨d,rfl⟩ : ∃ d, r = d+2 := ⟨r-2,by omega⟩
  have hb : 8 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ d)
  rw [pow_add] at hs
  norm_num at hs
  have hodd : x % 2 = 1 := by
    by_contra hh
    obtain ⟨u,rfl⟩ : ∃ u, x = 2*u := ⟨x/2,by omega⟩
    have h2 : 4*(u*u) = 4*(c*2^d)+1 := by nlinarith only [hs]
    omega
  obtain ⟨b,rfl⟩ : ∃ b, x = 2*b+1 := ⟨x/2,by omega⟩
  have hb0 : b ≠ 0 := by
    intro hh
    subst b
    nlinarith only [hs,hb,hc]
  have hdiv : 2^d ∣ b*(b+1) := by
    refine ⟨c,?_⟩
    nlinarith only [hs]
  have hl : 2^d ≤ b+1 := by
    by_cases ho : b%2 = 1
    · have hcp := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left d
      exact Nat.le_of_dvd (by omega) (hcp.dvd_of_dvd_mul_left hdiv)
    · have hcp := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : (b+1)%2=1))).pow_left d
      have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (hcp.dvd_of_dvd_mul_right hdiv)
      omega
  have hb1 : 7 ≤ b := by omega
  have hbj := Nat.mul_le_mul_right (2^d) hc'
  nlinarith only [hs,hb,hbj,Nat.mul_le_mul hb1 hl]

private theorem no_pair {c r : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 3) (hr : 5 ≤ r)
    {a b : ℕ} (h : c*2^r+1 = 5^a*7^b) : False := by
  have hu : 8 ∣ 2^r := pow_dvd_pow 2 (by omega : 3 ≤ r)
  have hv : 5^a*7^b ≡ 1 [MOD 8] := by
    rw [← h]
    have h1 := dvd_mul_of_dvd_right hu c
    unfold Nat.ModEq
    omega
  have h5 := cyc (a:=5) (M:=8) (d:=2) (by decide) a
  have h7 := cyc (a:=7) (M:=8) (d:=2) (by decide) b
  have small : ∀ x y : Fin 2, 5^x.val*7^y.val ≡ 1 [MOD 8] → x.val=0 ∧ y.val=0 := by decide
  obtain ⟨ha,hb⟩ := small ⟨a%2,by omega⟩ ⟨b%2,by omega⟩ ((h5.mul h7).symm.trans hv)
  change a%2=0 at ha
  change b%2=0 at hb
  refine no_square (x:=5^(a/2)*7^(b/2)) hc hc' hr ?_
  rw [h,mul_pow,← pow_mul,← pow_mul,show a/2*2=a by omega,show b/2*2=b by omega]

private theorem no_small_prime {p m c r : ℕ} (hp : p.Prime) (h5 : p ≠ 5)
    (h7 : p ≠ 7) (hc : 1 ≤ c) (hc' : c ≤ 3) (hr : 5 ≤ r)
    (h : m.primeFactors.card = 2) (u : p ∣ m) (v : (c*2^r+1) ∣ m)
    (a : ¬ p ∣ c*2^r+1) (b : 5 ∣ c*2^r+1 ∨ 7 ∣ c*2^r+1) : False := by
  rcases b with b | b
  · obtain ⟨i,hi⟩ := one_power hp (by decide) h5 h u v a b
    exact no_pair (a:=i) (b:=0) hc hc' hr (by simpa using hi)
  · obtain ⟨i,hi⟩ := one_power hp (by decide) h7 h u v a b
    exact no_pair (a:=0) (b:=i) hc hc' hr (by simpa using hi)

private theorem two_table (z : ℕ) :
    let x := 2^(5+z)
    (5 ∣ 6*x+1 ∨ 7 ∣ 6*x+1) ∨
    (5 ∣ 4*x+1 ∧ ¬ 3 ∣ 4*x+1) ∨
    (5 ∣ 12*x+1 ∧ 7 ∣ 12*x+1) ∨
    ((5 ∣ 3*x+1 ∨ 7 ∣ 3*x+1) ∧ (z%12=2 ∨ z%12=6 ∨ z%12=8)) := by
  have cert : ∀ i : Fin 12,
    let x := 2^(5+i.val)
    (5 ∣ 6*x+1 ∨ 7 ∣ 6*x+1) ∨
    (5 ∣ 4*x+1 ∧ ¬ 3 ∣ 4*x+1) ∨
    (5 ∣ 12*x+1 ∧ 7 ∣ 12*x+1) ∨
    ((5 ∣ 3*x+1 ∨ 7 ∣ 3*x+1) ∧ (i.val=2 ∨ i.val=6 ∨ i.val=8)) := by decide
  have h := cycle_pow (a:=2) (M:=105) (v:=5) (d:=12) (by decide) z
  have dvd (d k : ℕ) (hd : d ∣ 105) := ((h.mul_left k).add_right 1).dvd_iff hd
  dsimp only
  rw [dvd 5 6 (by decide),dvd 7 6 (by decide),dvd 5 4 (by decide),
    dvd 3 4 (by decide),dvd 5 12 (by decide),dvd 7 12 (by decide),
    dvd 5 3 (by decide),dvd 7 3 (by decide)]
  exact cert ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem two_axis {k t z : ℕ} (ht : t < 3)
    (h : k+t = 6*2^(6+z)) (run : ∀ i < 6, (k+i).primeFactors.card=2) :
    t=2 ∧ (z%12=2 ∨ z%12=6 ∨ z%12=8) := by
  let x := 2^(5+z)
  have two : 2^(6+z) = 2*x := by dsimp [x]; rw [show 6+z=5+z+1 by omega,pow_succ,mul_comm]
  have four : 2^(7+z) = 4*x := by dsimp [x]; rw [show 7+z=5+z+2 by omega,pow_add]; ring
  have hx : 2 ∣ x := dvd_pow_self 2 (by omega : 5+z ≠ 0)
  have mid : k+t=12*x := by omega
  rcases two_table z with a | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · change 5 ∣ 6*x+1 ∨ 7 ∣ 6*x+1 at a
    have h2 := run (t+2) (by omega)
    rw [show k+(t+2)=2*(3*2^(6+z)+1) by omega] at h2
    exact False.elim (no_small_prime (p:=2) (c:=3) (r:=6+z) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h2 (dvd_mul_right _ _)
      (dvd_mul_left _ _) (by omega) (by omega))
  · change 5 ∣ 4*x+1 at a
    change ¬ 3 ∣ 4*x+1 at b
    have h3 := run (t+3) (by omega)
    rw [show k+(t+3)=3*(1*2^(7+z)+1) by omega] at h3
    exact False.elim (no_small_prime (p:=3) (c:=1) (r:=7+z) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h3 (dvd_mul_right _ _)
      (dvd_mul_left _ _) (by omega) (Or.inl (by omega)))
  · change 5 ∣ 12*x+1 at a
    change 7 ∣ 12*x+1 at b
    have h1 := run (t+1) (by omega)
    obtain ⟨i,j,hij⟩ := pair_power (p:=5) (q:=7) (by decide) (by decide) (by decide)
      h1 (by omega) (by omega)
    exact False.elim (no_pair (a:=i) (b:=j) (c:=3) (r:=7+z)
      (by decide) (by decide) (by omega) (by omega))
  · refine ⟨?_,b⟩
    by_contra htt
    have h4 := run (t+4) (by omega)
    rw [show k+(t+4)=4*(3*2^(5+z)+1) by change k+(t+4)=4*(3*x+1); omega] at h4
    exact no_small_prime (p:=2) (c:=3) (r:=5+z) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h4 (by omega)
      (dvd_mul_left _ _) (by change ¬ 2 ∣ 3*x+1; omega) a

private theorem rem5 {a : ℕ} (h : 5^a ≡ 2 [MOD 9]) : 5^a ≡ 25 [MOD 31] := by
  have s := cyc (a:=5) (M:=279) (d:=6) (by decide) a
  have h₀ : ∀ i : Fin 6, 5^i.val ≡ 2 [MOD 9] → 5^i.val ≡ 25 [MOD 31] := by decide
  exact (s.of_dvd (by decide : 31 ∣ 279)).trans
    (h₀ ⟨a%6,by omega⟩ ((s.of_dvd (by decide : 9 ∣ 279)).symm.trans h))

set_option maxHeartbeats 2000000 in
private theorem rem57 {a b : ℕ} (h : 5^a*7^b ≡ 1 [MOD 9]) :
    (5^a*7^b)^5 ≡ 1 [MOD 31] := by
  have s := (cyc (a:=5) (M:=279) (d:=6) (by decide) a).mul
    (cyc (a:=7) (M:=279) (d:=15) (by decide) b)
  have h₀ : ∀ (i : Fin 6) (j : Fin 15), 5^i.val*7^j.val ≡ 1 [MOD 9] →
      (5^i.val*7^j.val)^5 ≡ 1 [MOD 31] := by decide
  exact ((s.of_dvd (by decide : 31 ∣ 279)).pow 5).trans
    (h₀ ⟨a%6,by omega⟩ ⟨b%15,by omega⟩ ((s.of_dvd (by decide : 9 ∣ 279)).symm.trans h))

private theorem lift5 (e : ℕ) (h : 25 ∣ 3^e+1) : 1181 ∣ 3^e+1 := by
  have s := (cyc (a:=3) (M:=29525) (d:=20) (by decide) e).add_right 1
  have h₀ : ∀ i : Fin 20, 25 ∣ 3^i.val+1 → 1181 ∣ 3^i.val+1 := by decide
  exact (s.dvd_iff (by decide : 1181 ∣ 29525)).mpr
    (h₀ ⟨e%20,by omega⟩ ((s.dvd_iff (by decide : 25 ∣ 29525)).mp h))

private theorem lift7 (e : ℕ) (h : 49 ∣ 3^e+1) : 547 ∣ 3^e+1 := by
  have s := (cyc (a:=3) (M:=26803) (d:=42) (by decide) e).add_right 1
  have h₀ : ∀ i : Fin 42, 49 ∣ 3^i.val+1 → 547 ∣ 3^i.val+1 := by decide
  exact (s.dvd_iff (by decide : 547 ∣ 26803)).mpr
    (h₀ ⟨e%42,by omega⟩ ((s.dvd_iff (by decide : 49 ∣ 26803)).mp h))

private theorem apart {d q a : ℕ} (h : d ∣ q^a) (h₀ : d ≠ 1) (hp : q.Prime)
    (h₁ : ¬ q ∣ d) : False := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  exact h₁ (dvd_pow_self _ (by rintro rfl; simp at h₀))

private theorem no5plus {e : ℕ} (he : 7 ≤ e) (h : (2*3^e+2).primeFactors.card = 2)
    (h1 : 3^e ≡ 1 [MOD 8]) (h5 : 5 ∣ 3^e+1) : False := by
  have hlarge : 3^7 ≤ 3^e := Nat.pow_le_pow_right (by decide) he
  unfold Nat.ModEq at h1
  obtain ⟨u,hu⟩ : ∃ u, 3^e+1=2*u := ⟨(3^e+1)/2,by omega⟩
  have hw : u ∣ 2*3^e+2 := ⟨4,by omega⟩
  obtain ⟨a,ha⟩ := one_power (p:=2) (q:=5) (by decide) (by decide) (by decide)
    h (by omega) hw (by omega) (by omega)
  have ha2 : 2 ≤ a := by
    by_contra hle
    have : a=0 ∨ a=1 := by omega
    rcases this with rfl | rfl <;> norm_num at ha <;> omega
  have ha5 : 25 ∣ u := ha.symm ▸ (pow_dvd_pow 5 ha2)
  have hq := lift5 e (by omega)
  exact apart (d:=1181) (q:=5) (a:=a) (by omega) (by decide) (by decide) (by decide)

private theorem no7plus {e : ℕ} (he : 7 ≤ e) (h : (2*3^e+2).primeFactors.card = 2)
    (h1 : 3^e ≡ 3 [MOD 8]) (h7 : 7 ∣ 3^e+1) : False := by
  have hlarge : 3^7 ≤ 3^e := Nat.pow_le_pow_right (by decide) he
  unfold Nat.ModEq at h1
  obtain ⟨u,hu⟩ : ∃ u, 3^e+1=4*u := ⟨(3^e+1)/4,by omega⟩
  have hw : u ∣ 2*3^e+2 := ⟨8,by omega⟩
  obtain ⟨a,ha⟩ := one_power (p:=2) (q:=7) (by decide) (by decide) (by decide)
    h (by omega) hw (by omega) (by omega)
  have ha2 : 2 ≤ a := by
    by_contra hle
    have : a=0 ∨ a=1 := by omega
    rcases this with rfl | rfl <;> norm_num at ha <;> omega
  have ha7 : 49 ∣ u := ha.symm ▸ (pow_dvd_pow 7 ha2)
  have hq := lift7 e (by omega)
  exact apart (d:=547) (q:=7) (a:=a) (by omega) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
private theorem three_table (z : ℕ) :
    let y := 3^(6+z)
    let x := 3*y
    (x ≡ 1 [MOD 8] ∧ (5 ∣ x+1 ∨ 5 ∣ 2*y+1)) ∨
    (x ≡ 3 [MOD 8] ∧ (7 ∣ x+1 ∨
      ((z%12=0 ∨ z%12=4 ∨ z%12=6 ∨ z%12=10) ∧
      ((5 ∣ x+2 ∧ ¬ x+2 ≡ 25 [MOD 31]) ∨ 7 ∣ x+2 ∨ 11 ∣ x+2 ∨
      (5 ∣ 2*x+1 ∧ 7 ∣ 2*x+1 ∧ ¬ (2*x+1)^5 ≡ 1 [MOD 31]))))) := by
  have cert : ∀ i : Fin 60,
    let y := 3^(6+i.val)
    let x := 3*y
    (x ≡ 1 [MOD 8] ∧ (5 ∣ x+1 ∨ 5 ∣ 2*y+1)) ∨
    (x ≡ 3 [MOD 8] ∧ (7 ∣ x+1 ∨
      ((i.val%12=0 ∨ i.val%12=4 ∨ i.val%12=6 ∨ i.val%12=10) ∧
      ((5 ∣ x+2 ∧ ¬ x+2 ≡ 25 [MOD 31]) ∨ 7 ∣ x+2 ∨ 11 ∣ x+2 ∨
      (5 ∣ 2*x+1 ∧ 7 ∣ 2*x+1 ∧ ¬ (2*x+1)^5 ≡ 1 [MOD 31]))))) := by decide
  have h := cycle_pow (a:=3) (M:=95480) (v:=6) (d:=60) (by decide) z
  have hx := h.mul_left 3
  have h2 := (hx.mul_left 2).add_right 1
  have modiff {x y M : ℕ} (u : x ≡ y [MOD M]) (a : ℕ) :
      (x ≡ a [MOD M]) ↔ (y ≡ a [MOD M]) :=
    ⟨u.symm.trans,u.trans⟩
  dsimp only
  rw [modiff (hx.of_dvd (by decide : 8 ∣ 95480)) 1,
    modiff (hx.of_dvd (by decide : 8 ∣ 95480)) 3,
    (hx.add_right 1).dvd_iff (by decide : 5 ∣ 95480),
    ((h.mul_left 2).add_right 1).dvd_iff (by decide : 5 ∣ 95480),
    (hx.add_right 1).dvd_iff (by decide : 7 ∣ 95480),
    (hx.add_right 2).dvd_iff (by decide : 5 ∣ 95480),
    modiff ((hx.add_right 2).of_dvd (by decide : 31 ∣ 95480)) 25,
    (hx.add_right 2).dvd_iff (by decide : 7 ∣ 95480),
    (hx.add_right 2).dvd_iff (by decide : 11 ∣ 95480),
    h2.dvd_iff (by decide : 5 ∣ 95480),h2.dvd_iff (by decide : 7 ∣ 95480),
    modiff ((h2.pow 5).of_dvd (by decide : 31 ∣ 95480)) 1,
    show z%12 = z%60%12 by omega]
  exact cert ⟨z%60,by omega⟩

private theorem three_axis {k t z : ℕ} (ht : t < 3)
    (h : k+t = 6*3^(6+z)) (run : ∀ i < 6, (k+i).primeFactors.card=2) :
    t=2 ∧ (z%12=0 ∨ z%12=4 ∨ z%12=6 ∨ z%12=10) := by
  let y := 3^(6+z)
  let x := 3*y
  have hx : 3^(7+z)=x := by dsimp [x,y]; rw [show 7+z=6+z+1 by omega,pow_succ,mul_comm]
  have hy : 3 ∣ y := dvd_pow_self _ (by omega : 6+z ≠ 0)
  have h9 : 9 ∣ x := by dsimp [x]; omega
  have mid : k+t=2*x := by change k+t=2*(3*3^(6+z)); omega
  have h2 := run (t+2) (by omega)
  rw [show k+(t+2)=2*3^(7+z)+2 by omega] at h2
  rcases three_table z with ⟨a,b|b⟩ | ⟨a,b|⟨c,d⟩⟩
  · rw [hx] at h2
    exact False.elim (no5plus (e:=7+z) (by omega)
      (by rw [hx]; exact h2) (by rw [hx]; exact a) (by rw [hx]; exact b))
  · change x ≡ 1 [MOD 8] at a
    change 5 ∣ 2*y+1 at b
    have h3 := run (t+3) (by omega)
    rw [show k+(t+3)=3*(2*y+1) by change k+(t+3)=3*(2*3^(6+z)+1); omega] at h3
    obtain ⟨i,hi⟩ := one_power (p:=3) (q:=5) (by decide) (by decide) (by decide)
      h3 (dvd_mul_right _ _) (dvd_mul_left _ _) (by omega) b
    have u := cyc (a:=5) (M:=8) (d:=2) (by decide) i
    unfold Nat.ModEq at u a
    change 3*y%8=1%8 at a
    have : i%2=0 ∨ i%2=1 := by omega
    rcases this with hh | hh <;> rw [hh] at u <;> norm_num at u <;> omega
  · exact False.elim (no7plus (e:=7+z) (by omega) h2
      (by rw [hx]; exact a) (by rw [hx]; exact b))
  · refine ⟨?_,c⟩
    by_contra htt
    have h4 := run (t+4) (by omega)
    rw [show k+(t+4)=2*(x+2) by omega] at h4
    change x ≡ 3 [MOD 8] at a
    unfold Nat.ModEq at a
    have odd : ¬ 2 ∣ x+2 := by omega
    rcases d with ⟨b,b'⟩ | b | b | ⟨b,b',b''⟩
    · obtain ⟨i,hi⟩ := one_power (p:=2) (q:=5) (by decide) (by decide) (by decide)
        h4 (dvd_mul_right _ _) (dvd_mul_left _ _) odd b
      apply b'
      change x+2 ≡ 25 [MOD 31]
      rw [hi]
      apply rem5
      unfold Nat.ModEq
      omega
    · obtain ⟨i,hi⟩ := one_power (p:=2) (q:=7) (by decide) (by decide) (by decide)
        h4 (dvd_mul_right _ _) (dvd_mul_left _ _) odd b
      have u := cyc (a:=7) (M:=8) (d:=2) (by decide) i
      unfold Nat.ModEq at u
      have : i%2=0 ∨ i%2=1 := by omega
      rcases this with hh | hh <;> rw [hh] at u <;> norm_num at u <;> omega
    · obtain ⟨i,hi⟩ := one_power (p:=2) (q:=11) (by decide) (by decide) (by decide)
        h4 (dvd_mul_right _ _) (dvd_mul_left _ _) odd b
      have u := cyc (a:=11) (M:=8) (d:=2) (by decide) i
      unfold Nat.ModEq at u
      have : i%2=0 ∨ i%2=1 := by omega
      rcases this with hh | hh <;> rw [hh] at u <;> norm_num at u <;> omega
    · have h1 := run (t+1) (by omega)
      rw [show k+(t+1)=2*x+1 by omega] at h1
      obtain ⟨i,j,hij⟩ := pair_power (p:=5) (q:=7) (by decide) (by decide) (by decide) h1 b b'
      apply b''
      change (2*x+1)^5 ≡ 1 [MOD 31]
      rw [hij]
      apply rem57
      unfold Nat.ModEq
      omega

private theorem no_third {e : ℕ} (he : 13 ≤ e) (ho : e%2=1) (hd : 3 ∣ e)
    (h : (3*(2^e+1)).primeFactors.card=2) : False := by
  obtain ⟨s,rfl⟩ := hd
  have hs : 5 ≤ s := by omega
  let y := 2^s
  let v := y^2+1-y
  have big : 32 ≤ y := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hy : y=2^s := rfl
  have h8 : 8 ∣ y := pow_dvd_pow 2 (by omega : 3 ≤ s)
  have h3 : 3 ∣ y+1 := by
    have a := cyc (a:=2) (M:=3) (d:=2) (by decide) s
    rw [show s%2=1 by omega] at a
    unfold Nat.ModEq at a
    change 3 ∣ 2^s+1
    omega
  have vpos : 3 < v := by
    dsimp [v]
    have : y+4 ≤ y^2 := by nlinarith
    omega
  have ve : v+y=y^2+1 := Nat.sub_add_cancel (by nlinarith)
  have vplus : v=(y-2)*(y+1)+3 := by
    have hsub := Nat.sub_add_cancel (by omega : 2 ≤ y)
    nlinarith only [hsub,ve,congrArg (fun t => t*y) hsub]
  have h3v : 3 ∣ v := by
    rw [vplus]
    exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_refl 3)
  have h9v : ¬ 9 ∣ v := by
    have eq : v+3*y=(y+1)^2 := by nlinarith only [ve]
    have hd9 : 9 ∣ (y+1)^2 := pow_dvd_pow_of_dvd h3 2
    omega
  have shape : 3*(2^(3*s)+1) = 3*((y+1)*v) := by
    rw [mul_comm 3 s,pow_mul,← hy]
    nlinarith only [ve,congrArg (fun t => t*y) ve]
  rw [shape] at h
  let m := 3*((y+1)*v)
  have hq : ∃ q ∈ m.primeFactors, q ≠ 3 := by
    by_contra! hbad
    have sub : m.primeFactors ⊆ ({3} : Finset ℕ) :=
      fun q hq => Finset.mem_singleton.mpr (hbad q hq)
    have hc := Finset.card_le_card sub
    change m.primeFactors.card=2 at h
    simp [h] at hc
  obtain ⟨q,hq,hn⟩ := hq
  obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
  have qu : q ∣ y+1 := by
    by_contra hnq
    obtain ⟨b,hb⟩ := one_power pq (by decide : Nat.Prime 3) hn h dq
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hnq h3
    have hmod := cyc (a:=3) (M:=8) (d:=2) (by decide) b
    unfold Nat.ModEq at hmod
    have even : b%2=0 := by
      by_contra hodd
      rw [show b%2=1 by omega] at hmod
      omega
    apply no_square (c:=1) (x:=3^(b/2)) (by decide) (by decide) hs
    rw [← pow_mul,show b/2*2=b by omega,← hb,one_mul]
  have qv : q ∣ v := by
    by_contra hnq
    obtain ⟨b,hb⟩ := one_power pq (by decide : Nat.Prime 3) hn h dq
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) hnq h3v
    have h2 : 2 ≤ b := by
      by_contra hsmall
      have : b=0 ∨ b=1 := by omega
      rcases this with rfl|rfl <;> norm_num at hb <;> omega
    exact h9v (hb.symm ▸ pow_dvd_pow 3 h2)
  rw [vplus] at qv
  have d : q ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right qu (y-2))).mp qv
  exact hn (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ d).resolve_left pq.ne_one)

/-- The quotient (a^r+1)/(a+1) for odd r is congruent to r modulo a+1. -/
private theorem odd_quotient {a r : ℕ} (ha : 2 ≤ a) (hr : r%2=1) :
    ∃ w : ℕ, a^r+1=(a+1)*w ∧ w ≡ r [MOD a+1] := by
  obtain ⟨t,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  clear hr
  have s : (t+2)^2 ≡ 1 [MOD t+2+1] := by
    rw [show (t+2)^2=(t+2+1)*(t+1)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have v : (t+2)*(t+1) ≡ 2 [MOD t+2+1] := by
    rw [show (t+2)*(t+1)=(t+2+1)*t+2 by ring]
    exact Nat.ModEq.modulus_mul_add
  induction k with
  | zero => exact ⟨1,by simp,by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨w,hw,hmod⟩ := ih
    refine ⟨w+(t+2)^(2*k+1)*(t+1),?_,?_⟩
    · rw [mul_add (t+2+1) w, ← hw,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
      ring
    · rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_succ, pow_mul, mul_assoc]
      have sp : ((t+2)^2)^k ≡ 1 [MOD t+2+1] := by simpa using s.pow k
      exact hmod.add (by simpa only [one_mul] using sp.mul v)

private theorem prime_divisor {w q k : ℕ} (hq : q.Prime) (hw : w ∣ q^k)
    (h : w ≠ 1) : q ∣ w := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hw
  exact dvd_pow_self _ (by rintro rfl; simp at h)

private theorem prime_exponent {a e : ℕ} (ha : 2 ≤ a) (he : 2 ≤ e)
    (odd : e%2=1) (hpow : IsPrimePow ((a^e+1)/(a+1)))
    (hcop : Nat.Coprime (a+1) ((a^e+1)/(a+1))) : e.Prime := by
  obtain ⟨q,k,hq,hk,heq⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨z,hz,_⟩ := odd_quotient ha odd
  have hmain : a^e+1 = (a+1)*q^k := by
    rw [heq,Nat.mul_div_cancel' (show a+1 ∣ a^e+1 from ⟨z,hz⟩)]
  have hq0 : ¬ q ∣ a+1 := by
    intro h
    have hd : q ∣ (a^e+1)/(a+1) := by rw [← heq]; exact dvd_pow_self _ hk.ne'
    exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop h hd)
  by_contra hbad
  obtain ⟨r,pr,s,hrs⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have hr := pr.two_le
  have hs : 2 ≤ s := by
    by_contra h
    have : s=0 ∨ s=1 := by omega
    rcases this with rfl | rfl
    · simp at hrs; omega
    · simp at hrs; exact hbad (hrs.symm ▸ pr)
  have od (u v : ℕ) (eq : e=u*v) : u%2=1 := by
    by_contra h
    have h2 : 2 ∣ u := by omega
    have : 2 ∣ e := eq.symm ▸ (dvd_mul_of_dvd_left h2 v)
    omega
  have odd_r := od r s hrs
  have odd_s := od s r (by rw [mul_comm,← hrs])
  obtain ⟨u,hu,_⟩ := odd_quotient ha odd_s
  obtain ⟨w,hw,hwmod⟩ := odd_quotient
    (show 2 ≤ a^s from ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<a) (by omega : 1 ≤ s))) odd_r
  have hprod : q^k=u*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a+1 by omega)
    rw [← hmain,← mul_assoc,← hu,← hw,← pow_mul,mul_comm s r,← hrs]
  have h1 : a < a^s := by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < a) (by omega : 1 < s)
  have h2 : a^s < (a^s)^r := by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < a^s) (by omega : 1 < r)
  have qu : q ∣ u := prime_divisor (k:=k) hq (by rw [hprod]; exact dvd_mul_right _ _)
    (by intro h; rw [h,mul_one] at hu; omega)
  have qw : q ∣ w := prime_divisor (k:=k) hq (by rw [hprod]; exact dvd_mul_left _ _)
    (by intro h; rw [h,mul_one] at hw; omega)
  have qs : q ∣ a^s+1 := by rw [hu]; exact dvd_mul_of_dvd_right qu _
  have qr : q ∣ r := (hwmod.dvd_iff qs).mp qw
  have eq : q=r := (pr.eq_one_or_self_of_dvd q qr).resolve_left hq.ne_one
  have fer : a^r ≡ a [MOD q] := by
    rw [← eq,← Int.natCast_modEq_iff,Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self hq a
  obtain ⟨w',hw',_⟩ := odd_quotient ha odd_r
  have hu' : q ∣ a^r+1 := by
    have hdiv : a^r+1 ∣ a^e+1 := by
      rw [hrs,pow_mul]
      obtain ⟨v,hv,_⟩ := odd_quotient (show 2 ≤ a^r from ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<a) (by omega : 1 ≤ r))) odd_s
      exact ⟨v,hv⟩
    obtain ⟨v,hv⟩ := hdiv
    have hwdiv : w' ∣ q^k := by
      refine ⟨v,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < a+1 by omega)
      rw [← hmain,← mul_assoc,← hw',← hv]
    have hwne : w' ≠ 1 := by
      intro h
      rw [h,mul_one] at hw'
      have : a < a^r := by simpa using Nat.pow_lt_pow_right (by omega : 1<a) (by omega : 1<r)
      omega
    rw [hw']
    exact dvd_mul_of_dvd_right (prime_divisor hq hwdiv hwne) _
  exact hq0 (((fer.add_right 1).dvd_iff (dvd_refl _)).mp hu')

private theorem power_cofactor {w p m j : ℕ} (hp : p.Prime) (hj : j ≠ 0)
    (h : m.primeFactors.card=2) (he : m=p^j*w) (hn : ¬ p ∣ w) : IsPrimePow w := by
  have hw : w ≠ 0 := fun h0 => hn (by rw [h0]; exact dvd_zero p)
  have out : p ∉ w.primeFactors := fun h' => hn (Nat.dvd_of_mem_primeFactors h')
  rw [he,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hw,Nat.primeFactors_pow p hj,
    hp.primeFactors,Finset.singleton_union,Finset.card_insert_of_notMem out] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

private theorem difference_quotient {a : ℕ} (ha : 2 ≤ a) (he : a%2=1) (k : ℕ) :
    ∃ w : ℕ, a^k=(a-1)*w+1 ∧ w%2=k%2 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,hw,hm⟩ := ih
    refine ⟨w*a+1,?_,?_⟩
    · rw [pow_succ,hw]
      nlinarith only [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    · rw [Nat.add_mod, Nat.mul_mod,hm,show a%2=1 by omega]
      omega

private theorem not_large_odd_divisor {w d : ℕ} (how : w%2=1) (hs : 3<w)
    (hd : w ∣ 3*2^d) : False := by
  have cp := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr how)).pow_right d
  exact (Nat.not_le.mpr hs) (Nat.le_of_dvd (by decide) (cp.dvd_of_dvd_mul_right hd))

private theorem twin_prime {w d : ℕ} (hd : 5 ≤ d)
    (side : w = 3*2^d+1 ∨ w+1=3*2^d) (h : IsPrimePow w) : w.Prime := by
  obtain ⟨q,k,pq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have oddq : q%2=1 := by
    have ht : 2 ∣ 2^d := dvd_pow_self _ (by omega)
    by_contra hh
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have oddk : k%2=1 := by
    by_contra hh
    let b := q^(k/2)
    have sq : b^2=q^k := by dsimp [b]; rw [← pow_mul,show k/2*2=k by omega]
    rcases side with hs | hs
    · exact no_square (x:=b) (c:=3) (by decide) (by decide) hd (sq.trans hs)
    · have tab : ∀ i : Fin 3, i.val^2%3 ≠ 2 := by decide
      have hm := tab ⟨b%3,by omega⟩
      change (b%3)^2%3 ≠ 2 at hm
      rw [← Nat.pow_mod, sq] at hm
      omega
  by_cases hk1 : k=1
  · simpa [hk1] using pq
  have hk3 : 3 ≤ k := by omega
  have hq3 : 3 ≤ q := by have := pq.two_le; omega
  have hbig : q^3 ≤ q^k := Nat.pow_le_pow_right pq.pos hk3
  have hmin : 3*(q+1) < q^3 := by
    have h1 : 9 ≤ q^2 := Nat.pow_le_pow_left hq3 2
    nlinarith only [hq3,Nat.mul_le_mul_right q h1]
  rcases side with hs | hs
  · obtain ⟨v,hv,hm⟩ := difference_quotient pq.two_le oddq k
    have he : 3*2^d=(q-1)*v := by omega
    apply False.elim
    refine not_large_odd_divisor (w:=v) (d:=d) (by omega) ?_ (by rw [he]; exact dvd_mul_left _ _)
    by_contra! hl
    nlinarith only [hbig,hmin,hv,Nat.mul_le_mul (show q-1≤q by omega) hl,Nat.zero_le q]
  · obtain ⟨v,hv,hm⟩ := odd_quotient pq.two_le oddk
    have he : 3*2^d=(q+1)*v := hs.symm.trans hv
    have ht := hm.of_dvd (by omega : 2 ∣ q+1)
    unfold Nat.ModEq at ht
    apply False.elim
    refine not_large_odd_divisor (w:=v) (d:=d) (by omega) ?_ (by rw [he]; exact dvd_mul_left _ _)
    by_contra! hl
    nlinarith only [hbig,hmin,hv,Nat.mul_le_mul_left (q+1) hl]

private theorem three_prime {d : ℕ} (hd : 1 ≤ d) (he : d%2=0)
    (h : IsPrimePow (2*3^d+1)) : (2*3^d+1).Prime := by
  obtain ⟨q,k,pq,hk,eq⟩ := (isPrimePow_nat_iff _).mp h
  have q2 := pq.two_le
  have oq : q%2=1 := by
    by_contra hq
    have : 2 ∣ q^k := dvd_pow (by omega : 2 ∣ q) hk.ne'
    omega
  have ok : k%2=1 := by
    by_contra hh
    have h8 := cyc (a:=3) (M:=8) (d:=2) (by decide) d
    rw [he] at h8
    unfold Nat.ModEq at h8
    have hm : (q^(k/2))^2=q^k := by rw [← pow_mul,show k/2*2=k by omega]
    have tab : ∀ i : Fin 8, i.val^2%8≠3 := by decide
    have hf := tab ⟨q^(k/2)%8,by omega⟩
    change (q^(k/2)%8)^2%8≠3 at hf
    rw [← Nat.pow_mod,hm] at hf
    omega
  by_cases hk1 : k=1
  · rw [← eq,hk1,pow_one]
    exact pq
  have qs : q ∣ 2*3^d+1 := eq ▸ dvd_pow_self q hk.ne'
  have q3 : 3<q := by
    have tt : 3 ∣ 3^d := dvd_pow_self _ (by omega)
    by_contra hu
    rw [show q=3 by omega] at qs
    omega
  obtain ⟨v,hv,hm⟩ := difference_quotient q2 oq k
  have prod : 2*3^d=(q-1)*v := by omega
  have big : 1 < v := by
    have hq : q < q^k := by simpa using Nat.pow_lt_pow_right (by omega : 1<q) (by omega : 1<k)
    by_contra! hv'
    have hle := Nat.mul_le_mul_left (q-1) hv'
    omega
  have div (u : ℕ) (hu : u ∣ 2*3^d) (uh : 2 < u) : 3 ∣ u := by
    by_contra hh
    have cop := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hh).symm.pow_right d
    exact (Nat.not_le.mpr uh) (Nat.le_of_dvd (by decide) (cop.dvd_of_dvd_mul_right hu))
  have q1 : 3 ∣ q-1 := div _ (by rw [prod]; exact dvd_mul_right _ _) (by omega)
  have v3 : 3 ∣ v := div _ (by rw [prod]; exact dvd_mul_left _ _) (by omega)
  have k3 : 3 ∣ k := by
    have modq : q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have diff (i : ℕ) : ∃ u, q^i=(q-1)*u+1 ∧ u ≡ i [MOD 3] := by
      induction i with
      | zero => exact ⟨0,by simp [Nat.ModEq]⟩
      | succ i ih =>
        obtain ⟨u,hu,hu'⟩ := ih
        refine ⟨u*q+1,?_,?_⟩
        · rw [pow_succ,hu]
          nlinarith only [Nat.sub_add_cancel (by omega : 1 ≤ q)]
        · simpa only [mul_one] using (hu'.mul modq).add_right 1
    obtain ⟨u,hu,hu'⟩ := diff k
    have : u=v := Nat.eq_of_mul_eq_mul_left (show 0<q-1 by omega) (by omega)
    unfold Nat.ModEq at hu'
    omega
  obtain ⟨s,hs⟩ := k3
  have div3 : q^3-1 ∣ 2*3^d := by
    have gt : 2 ≤ q^3 := by nlinarith [Nat.pow_le_pow_left q2 3]
    have od : q^3%2=1 := by rw [Nat.pow_mod,oq]
    obtain ⟨u,hu,_⟩ := difference_quotient gt od s
    rw [← pow_mul,← hs,eq] at hu
    exact ⟨u,by omega⟩
  let w := q^2+q+1
  have hw : w ∣ 2*3^d := by
    apply dvd_trans _ div3
    refine ⟨q-1,?_⟩
    dsimp [w]
    have ht := Nat.sub_add_cancel (by omega : 1≤q)
    have hh : q^3=(q^2+q+1)*(q-1)+1 := by
      nlinarith only [ht,congrArg (fun x => (q^2+q+1)*x) ht]
    omega
  have oddw : w%2=1 := by
    have a : q^2%2=1 := by rw [Nat.pow_mod,oq]
    dsimp [w]
    omega
  have hdv : w ∣ 3^d :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr oddw)).dvd_of_dvd_mul_left hw
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdv
  have bigw : 3<w := by dsimp [w]; omega
  have h2 : 2 ≤ i := by
    by_contra hsm
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl | rfl <;> norm_num at hi <;> omega
  have h9 : 9 ∣ w := hi.symm ▸ pow_dvd_pow 3 h2
  have h9' : 9 ∣ (q-1)^2 := pow_dvd_pow_of_dvd q1 2
  have val : w=(q-1)^2+3*q := by
    dsimp [w]
    have ht := Nat.sub_add_cancel (by omega : 1≤q)
    nlinarith only [ht,congrArg (fun x => x*x) ht]
  omega

set_option maxHeartbeats 2000000 in
private theorem avoid_small2 {k t j : ℕ} (ht : t < 3)
    (h : k+t=6*2^j) (run : ∀ i < 6, (k+i).primeFactors.card=2) : 8 ≤ j := by
  have small : ∀ i : Fin 8, (6*2^i.val+1).primeFactors.card ≠ 2 := by decide +kernel
  by_contra! hj
  have hr := run (t+1) (by omega)
  rw [← Nat.add_assoc,h] at hr
  exact small ⟨j,hj⟩ hr

set_option maxHeartbeats 2000000 in
private theorem avoid_small3 {k t j : ℕ} (ht : t < 3)
    (h : k+t=6*3^j) (run : ∀ i < 6, (k+i).primeFactors.card=2) : 6 ≤ j := by
  have small : ∀ i : Fin 6, i.val ≠ 2 → (6*3^i.val+1).primeFactors.card ≠ 2 := by decide +kernel
  by_contra! hj
  by_cases he : j=2
  · subst j
    norm_num at h
    by_cases ht0 : t=0
    · have u := run 5 (by decide)
      rw [show k+5=59 by omega] at u
      exact (by decide +kernel : (59 : ℕ).primeFactors.card ≠ 2) u
    · have u := run (t-1) (by omega)
      rw [show k+(t-1)=53 by omega] at u
      exact (by decide +kernel : (53 : ℕ).primeFactors.card ≠ 2) u
  have hr := run (t+1) (by omega)
  rw [← Nat.add_assoc,h] at hr
  exact small ⟨j,hj⟩ he hr

private theorem case9 {k : ℕ} (h : k+2=6*2^8) (run : ∀ i < 6, (k+i).primeFactors.card=2) : False := by
  have u := run 0 (by decide)
  norm_num at h
  rw [show k+0=1534 by omega] at u
  exact (by decide +kernel : (1534 : ℕ).primeFactors.card ≠ 2) u

/-- A possible run with centre 3*2^e must have a prime exponent 1 modulo 12,
a twin-prime pair, and a prime power from the last term of the run. -/
def H1 : Prop := ∀ e : ℕ, 13 ≤ e → e.Prime → e%12=1 →
    (3*2^(e-1)-1).Prime → (3*2^(e-1)+1).Prime → IsPrimePow ((2^e+1)/3) →
    (3*2^e-1).primeFactors.card ≠ 2 ∨ (3*2^e+1).primeFactors.card ≠ 2

/-- A possible run with centre 2*3^e forces a prime exponent, a prime
of the form 2*3^(e-1)+1, and two prime powers at the even offsets. -/
def H2 : Prop := ∀ e : ℕ, 7 ≤ e → e.Prime →
    (2*3^(e-1)+1).Prime → IsPrimePow ((3^e-1)/2) → IsPrimePow ((3^e+1)/4) →
    (2*3^e-1).primeFactors.card ≠ 2 ∨ (2*3^e+1).primeFactors.card ≠ 2

theorem solve_two (H : H1) {k t j : ℕ} (ht : t < 3)
    (h : k+t=6*2^j) (run : ∀ i < 6, (k+i).primeFactors.card=2) : False := by
  have hj := avoid_small2 ht h run
  have hz : k+t=6*2^(6+(j-6)) := by rw [show 6+(j-6)=j by omega,h]
  obtain ⟨rfl,tab⟩ := two_axis ht hz run
  have hn : j ≠ 8 := fun a => case9 (a ▸ h) run
  let e := j+1
  have he : e=j+1 := rfl
  have ho : e%2=1 := by omega
  have lb : 13 ≤ e := by omega
  have mid : k+2=3*2^e := by rw [he,pow_succ,h]; ring
  have hlast := run 5 (by decide)
  rw [show k+5=3*(2^e+1) by omega] at hlast
  have h3 : ¬ 3 ∣ e := fun hd => no_third lb ho hd hlast
  have hres : e%12=1 := by omega
  have sm : 2^e ≡ 2 [MOD 9] := by
    have u := cyc (a:=2) (M:=9) (d:=6) (by decide) e
    rw [show e%6=1 by omega] at u
    exact u
  unfold Nat.ModEq at sm
  have cp : ¬ 3 ∣ (2^e+1)/3 := by omega
  have pp := power_cofactor (p:=3) (j:=2) (by decide) (by decide) hlast
    (w:=(2^e+1)/3) (by norm_num; omega) cp
  have pe := prime_exponent (a:=2) (e:=e) (by decide) (by omega) ho pp
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr cp)
  have hv : e-1=j := by omega
  have ht2 : 2 ∣ 2^(e-1) := dvd_pow_self _ (by omega)
  have hn2 : k+2=6*2^(e-1) := by rw [hv,h]
  have hL := power_cofactor (p:=2) (j:=1) (by decide) (by decide)
    (run 0 (by decide)) (w:=3*2^(e-1)-1) (by norm_num; omega) (by omega)
  have hR := power_cofactor (p:=2) (j:=1) (by decide) (by decide)
    (run 4 (by decide)) (w:=3*2^(e-1)+1) (by norm_num; omega) (by omega)
  have left : (3*2^(e-1)-1).Prime :=
    twin_prime (d:=e-1) (by omega) (Or.inr (by omega)) hL
  have right : (3*2^(e-1)+1).Prime :=
    twin_prime (d:=e-1) (by omega) (Or.inl rfl) hR
  rcases H e lb pe hres left right pp with bad | bad
  · rw [show 3*2^e-1=k+1 by omega] at bad
    exact bad (run 1 (by decide))
  · rw [show 3*2^e+1=k+3 by omega] at bad
    exact bad (run 3 (by decide))

theorem solve_three (H : H2) {k t j : ℕ} (ht : t < 3)
    (h : k+t=6*3^j) (run : ∀ i < 6, (k+i).primeFactors.card=2) : False := by
  have hj := avoid_small3 ht h run
  have hz : k+t=6*3^(6+(j-6)) := by rw [show 6+(j-6)=j by omega,h]
  obtain ⟨rfl,tab⟩ := three_axis ht hz run
  let e := j+1
  have he : e=j+1 := rfl
  have ho : e%2=1 := by omega
  have lb : 7 ≤ e := by omega
  have mid : k+2=2*3^e := by rw [he,pow_succ,h]; ring
  have sm := cyc (a:=3) (M:=8) (d:=2) (by decide) e
  rw [ho] at sm
  unfold Nat.ModEq at sm
  have cp : ¬ 2 ∣ (3^e+1)/4 := by omega
  have pp := power_cofactor (p:=2) (j:=3) (by decide) (by decide) (run 4 (by decide))
    (w:=(3^e+1)/4) (by norm_num; omega) cp
  have pm := power_cofactor (p:=2) (j:=2) (by decide) (by decide) (run 0 (by decide))
    (w:=(3^e-1)/2) (by norm_num; omega) (by omega)
  have pe := prime_exponent (a:=3) (e:=e) (by decide) (by omega) ho pp
    (show (2^2).Coprime ((3^e+1)/4) from
      ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr cp).pow_left 2)
  have hv : e-1=j := by omega
  have ht3 : 3 ∣ 3^(e-1) := dvd_pow_self _ (by omega)
  have hn3 : k+2=6*3^(e-1) := by rw [hv,h]
  have h3 := power_cofactor (p:=3) (j:=1) (by decide) (by decide)
    (run 5 (by decide)) (w:=2*3^(e-1)+1) (by norm_num; omega) (by omega)
  have pr := three_prime (d:=e-1) (by omega) (by omega) h3
  rcases H e lb pe pr pm pp with bad | bad
  · rw [show 2*3^e-1=k+1 by omega] at bad
    exact bad (run 1 (by decide))
  · rw [show 2*3^e+1=k+3 by omega] at bad
    exact bad (run 3 (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a088983_R1_H1_R1.H1 := by
  intro h₁ h₂ k t p j ht hp h _
  by_contra! run
  rcases hp with rfl | rfl
  · exact solve_two h₁ ht h run
  · exact solve_three h₂ ht h run

end OMA.R_oeis_a088983_R1_H1_R1_H1_R1
