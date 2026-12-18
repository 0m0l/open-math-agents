import OMAReductions.R_oeis_a085044_R3_H2_R1

/-!
# Reduction of residual odd-exponent cases in A085044

This reduction strengthens and splits `OMA.R_oeis_a085044_R3_H2_R1.H2` into three
structurally distinct regimes for `n = 2^(2*v+1) * m` with `m` odd and `4 ∤ τ(m)`:

* `H1`: `v = 0` (`n = 2 * s^2`, twice an odd square).
* `H2`: `1 ≤ v` with `4 ∤ (v + 1)` and `m = s^2` an odd square (`n = 2^(2*v+1) * s^2`).
* `H3`: `2 ≤ v` with `Even v` and `m` nonsquare (`τ(m) ≡ 2 (mod 4)`).

Unconditional eliminations proved here on top of the parent reduction:
1. Arbitrary multiplicative seed scaling (`scale_seed_odd_exp`) for `2^(2*v+1)`, strictly
   subsuming `odd_exponent_pair` and settling `v = 2` whenever `3 ∤ m` via `(32, 4)`.
2. Square prime-power divisor pairs (`square_prime_div_pair`): when `m = p^(2*j) * u`
   with `p ∤ u` and odd primes `q, r` coprime to `u` satisfy
   `p^(2*j) + r = 2^((v+1)*(2*j+1)) * q`, taking `k = 2^(2*v+1) * r * u` works
   for all `v ≥ 0` (e.g. `p^2 + r = 8*q` at `v = 0`, `p^2 + r = 64*q` at `v = 1`,
   `p^2 + r = 512*q` at `v = 2`).
3. Odd prime-power multiplier pairs (`odd_power_pair`): when `m = p^(2*j) * u` with
   `1 + p^(2*j+1) = 2^(v+1) * q`, taking `k = p^(2*j+1) * n` works (e.g. `(v,p,j,q) =
   (1,3,1,7)` and `(2,7,1,43)`).
4. Unitary prime quotient (`case_div`): when `m = r * u` with `1 + r = 2^(v+1) * p`,
   taking `k = 2^(2*v+1) * u` works.
5. Unitary prime with power-of-two witness (`prime_pow2_witness`): when `m = p * u`,
   `w < 2*v+1`, and `(2*v+2)*2 + (w+1) = (w+1) * τ(2^(2*v+1-w)*p + 1)`, taking
   `k = 2^w * u` works (e.g. `32*5*u + 8*u = 168*u` at `v = 2`).
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H2_R1

private lemma prime_pow_card {p e : ℕ} (hp : p.Prime) :
    (p^e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma odd_pos {x : ℕ} (hx : Odd x) : 0 < x := by
  obtain ⟨j, hj⟩ := hx
  omega

private lemma odd_coprime_two {x : ℕ} (hx : Odd x) : (2 : ℕ).Coprime x :=
  Nat.prime_two.coprime_iff_not_dvd.mpr hx.not_two_dvd_nat

private lemma odd_of_odd_sq {s : ℕ} (hs : Odd (s^2)) : Odd s := by
  rw [Nat.odd_iff] at hs ⊢
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have : s^2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
    omega
  · exact h

private lemma odd_of_dvd_odd {a b : ℕ} (hab : Odd (a * b)) : Odd a ∧ Odd b :=
  Nat.odd_mul.mp hab

private lemma odd_card_divisors_sq {m : ℕ} (hm : Odd m) (hcard : Odd m.divisors.card) :
    ∃ s : ℕ, Odd s ∧ m = s^2 := by
  have hm0 : m ≠ 0 := (odd_pos hm).ne'
  rw [Nat.card_divisors hm0] at hcard
  have heven : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    have hprod : ∀ S : Finset ℕ, Odd (S.prod (m.factorization · + 1)) →
        ∀ p ∈ S, Odd (m.factorization p + 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Nat.odd_mul]
        intro ⟨ha1, hS⟩ p hp
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · exact ha1
        · exact ih hS p hpS
    intro p hp
    obtain ⟨k, hk⟩ := hprod m.primeFactors hcard p hp
    exact ⟨k, by omega⟩
  let s := m.primeFactors.prod (fun p => p ^ (m.factorization p / 2))
  have hs2 : s^2 = m := by
    dsimp [s]
    rw [← Finset.prod_pow]
    have hcongr : m.primeFactors.prod (fun p => (p ^ (m.factorization p / 2))^2) =
        m.primeFactors.prod (fun p => p ^ m.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := heven p hp
      congr 1
      omega
    rw [hcongr, ← m.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm0
  refine ⟨s, odd_of_odd_sq (hs2.symm ▸ hm), hs2.symm⟩

private lemma v2_seed {m : ℕ} (hm : Odd m) (c3 : (3 : ℕ).Coprime m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*2+1)*m).divisors.card + k.divisors.card =
      (2^(2*2+1)*m + k).divisors.card := by
  have c2 : (2 : ℕ).Coprime m := odd_coprime_two hm
  have mpos : 0 < m := odd_pos hm
  have c32 : (32 : ℕ).Coprime m := by
    simpa only [show (2 : ℕ)^5 = 32 by decide] using c2.pow_left 5
  have c4 : (4 : ℕ).Coprime m := by
    simpa only [show (2 : ℕ)^2 = 4 by decide] using c2.pow_left 2
  have c36 : (32 + 4 : ℕ).Coprime m := by
    simpa only [show (2 : ℕ)^2 * 3^2 = 32 + 4 by decide] using
      (c2.pow_left 2).mul_left (c3.pow_left 2)
  simpa only [show 2*2+1 = 5 by decide, show (2 : ℕ)^5 = 32 by decide] using
    OMA.R_oeis_a085044_R3_H2_R1.scale_seed 32 4 m (by decide) mpos c32 c4 c36 (by decide)

private lemma scale_seed_odd_exp (v m b : ℕ) (hm : Odd m) (hb : 0 < b)
    (cb : b.Coprime m) (cab : (2^(2*v+1) + b).Coprime m)
    (seed : (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1) + b).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card + k.divisors.card =
      (2^(2*v+1)*m + k).divisors.card :=
  OMA.R_oeis_a085044_R3_H2_R1.scale_seed (2^(2*v+1)) b m hb (odd_pos hm)
    ((odd_coprime_two hm).pow_left _) cb cab seed

private lemma square_prime_div_pair (v p q r j u : ℕ) (hm : Odd (p^(2*j)*u))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (_op : Odd p) (oq : Odd q) (orr : Odd r)
    (cpu : p.Coprime u) (cqu : q.Coprime u) (cru : r.Coprime u)
    (rel : p^(2*j) + r = 2^((v+1)*(2*j+1))*q) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*(p^(2*j)*u)).divisors.card + k.divisors.card =
      (2^(2*v+1)*(p^(2*j)*u) + k).divisors.card := by
  have hu : Odd u := (odd_of_dvd_odd hm).2
  have upos : 0 < u := odd_pos hu
  refine ⟨2^(2*v+1)*(r*u), Nat.mul_pos (by positivity) (Nat.mul_pos hr.pos upos), ?_⟩
  have sum : 2^(2*v+1)*(p^(2*j)*u) + 2^(2*v+1)*(r*u) =
      2^((2*v+1) + (v+1)*(2*j+1))*(q*u) := by
    calc
      _ = 2^(2*v+1)*((p^(2*j) + r)*u) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) (2*v+1) ((v+1)*(2*j+1))]; ring
  rw [sum, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ (orr.mul hu),
    OMA.R_oeis_a085044_R3.dyadic _ (oq.mul hu),
    (cpu.pow_left (2*j)).card_divisors_mul, cru.card_divisors_mul, cqu.card_divisors_mul,
    prime_pow_card hp, OMA.R_oeis_a085044_R3_H2_R1.prime_count hr,
    OMA.R_oeis_a085044_R3_H2_R1.prime_count hq]
  ring

private lemma odd_power_pair (v p q j u : ℕ) (hm : Odd (p^(2*j)*u))
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (cpu : p.Coprime u) (cqu : q.Coprime u)
    (rel : 1 + p^(2*j+1) = 2^(v+1)*q) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*(p^(2*j)*u)).divisors.card + k.divisors.card =
      (2^(2*v+1)*(p^(2*j)*u) + k).divisors.card := by
  have hu : Odd u := (odd_of_dvd_odd hm).2
  have upos : 0 < u := odd_pos hu
  have hpq : p.Coprime q := by
    refine hp.coprime_iff_not_dvd.mpr fun h => ?_
    have hd1 : p ∣ 2^(v+1)*q := h.mul_left _
    rw [← rel] at hd1
    have hd2 : p ∣ p^(2*j+1) := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hd2).mpr hd1)
  refine ⟨2^(2*v+1)*(p^(4*j+1)*u),
    Nat.mul_pos (by positivity) (Nat.mul_pos (pow_pos hp.pos _) upos), ?_⟩
  have sum : 2^(2*v+1)*(p^(2*j)*u) + 2^(2*v+1)*(p^(4*j+1)*u) =
      2^((2*v+1)+(v+1))*(p^(2*j)*(q*u)) := by
    calc
      _ = 2^(2*v+1)*p^(2*j)*(1 + p^(2*j+1))*u := by
        rw [show 4*j+1 = 2*j + (2*j+1) by omega, pow_add]; ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) (2*v+1) (v+1)]; ring
  rw [sum, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ ((op.pow).mul hu),
    OMA.R_oeis_a085044_R3.dyadic _ ((op.pow).mul (oq.mul hu)),
    (cpu.pow_left (2*j)).card_divisors_mul,
    (cpu.pow_left (4*j+1)).card_divisors_mul,
    ((hpq.pow_left (2*j)).mul_right (cpu.pow_left (2*j))).card_divisors_mul,
    cqu.card_divisors_mul, prime_pow_card hp, prime_pow_card hp,
    OMA.R_oeis_a085044_R3_H2_R1.prime_count hq]
  ring

private lemma case_div (v p r u : ℕ) (hm : Odd (r*u))
    (hp : p.Prime) (hr : r.Prime) (op : Odd p) (_orr : Odd r)
    (cpu : p.Coprime u) (cru : r.Coprime u) (rel : 1 + r = 2^(v+1)*p) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*(r*u)).divisors.card + k.divisors.card =
      (2^(2*v+1)*(r*u) + k).divisors.card := by
  have hu : Odd u := (odd_of_dvd_odd hm).2
  have upos : 0 < u := odd_pos hu
  refine ⟨2^(2*v+1)*u, Nat.mul_pos (by positivity) upos, ?_⟩
  have sum : 2^(2*v+1)*(r*u) + 2^(2*v+1)*u = 2^((2*v+1)+(v+1))*(p*u) := by
    calc
      _ = 2^(2*v+1)*((1 + r)*u) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) (2*v+1) (v+1)]; ring
  rw [sum, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ hu,
    OMA.R_oeis_a085044_R3.dyadic _ (op.mul hu),
    cru.card_divisors_mul, cpu.card_divisors_mul,
    OMA.R_oeis_a085044_R3_H2_R1.prime_count hr,
    OMA.R_oeis_a085044_R3_H2_R1.prime_count hp]
  ring

private lemma prime_pow2_witness (v p u w : ℕ) (hm : Odd (p*u))
    (hp : p.Prime) (cpu : p.Coprime u) (hw : w < 2*v+1)
    (cu : (2^(2*v+1-w)*p + 1).Coprime u)
    (hc : (2*v+2)*2 + (w+1) = (w+1)*(2^(2*v+1-w)*p + 1).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*(p*u)).divisors.card + k.divisors.card =
      (2^(2*v+1)*(p*u) + k).divisors.card := by
  have hu : Odd u := (odd_of_dvd_odd hm).2
  have upos : 0 < u := odd_pos hu
  have hodd : Odd (2^(2*v+1-w)*p + 1) := by
    have hpow : Even (2^(2*v+1-w)*p) := by
      have h1 : 1 ≤ 2*v+1-w := by omega
      rw [show 2*v+1-w = (2*v-w) + 1 by omega, pow_succ]
      exact ⟨2^(2*v-w)*p, by ring⟩
    exact hpow.add_one
  refine ⟨2^w*u, Nat.mul_pos (by positivity) upos, ?_⟩
  have sum : 2^(2*v+1)*(p*u) + 2^w*u = 2^w*((2^(2*v+1-w)*p + 1)*u) := by
    have hexp : 2^(2*v+1) = 2^w * 2^(2*v+1-w) := by
      rw [← pow_add, show w + (2*v+1-w) = 2*v+1 by omega]
    rw [hexp]; ring
  rw [sum, OMA.R_oeis_a085044_R3.dyadic _ hm,
    OMA.R_oeis_a085044_R3.dyadic _ hu,
    OMA.R_oeis_a085044_R3.dyadic _ (hodd.mul hu),
    cpu.card_divisors_mul, cu.card_divisors_mul,
    OMA.R_oeis_a085044_R3_H2_R1.prime_count hp]
  calc
    (2*v+1+1)*(2*u.divisors.card) + (w+1)*u.divisors.card
        = ((2*v+2)*2 + (w+1))*u.divisors.card := by ring
    _ = (w+1)*((2^(2*v+1-w)*p + 1).divisors.card * u.divisors.card) := by rw [hc]; ring

def H1 : Prop :=
  ∀ s : ℕ, Odd s →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2+b).Coprime s ∧
      (2 : ℕ).divisors.card + b.divisors.card = (2+b).divisors.card) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^(2*j+1)*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2 + k).divisors.card

def H2 : Prop :=
  ∀ v s : ℕ, 1 ≤ v → ¬ 4 ∣ (v + 1) → Odd s →
    (v = 2 → ¬ (3 : ℕ).Coprime s) →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2^(2*v+1)+b).Coprime s ∧
      (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card) →
    (¬ ∃ p q j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      p.Coprime w ∧ q.Coprime w ∧ 1 + p^(2*j+1) = 2^(v+1)*q ∧ s = p^j*w) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*s^2).divisors.card + k.divisors.card =
      (2^(2*v+1)*s^2 + k).divisors.card

def H3 : Prop :=
  ∀ v m : ℕ, 2 ≤ v → Even v → Odd m → m.divisors.card % 4 = 2 →
    (v = 2 → ¬ (3 : ℕ).Coprime m) →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1+p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^(2*v+1)*u) →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ (2^(2*v+1)+b).Coprime m ∧
      (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card) →
    (¬ ∃ p r u : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧
      p.Coprime u ∧ r.Coprime u ∧ 1+r = 2^(v+1)*p ∧ m = r*u) →
    (¬ ∃ p u w : ℕ, p.Prime ∧ Odd p ∧ p.Coprime u ∧ m = p*u ∧ w < 2*v+1 ∧
      (2^(2*v+1-w)*p + 1).Coprime u ∧
      (2*v+2)*2 + (w+1) = (w+1)*(2^(2*v+1-w)*p + 1).divisors.card) →
    (¬ ∃ p q j u : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      p.Coprime u ∧ q.Coprime u ∧ 1+p^(2*j+1) = 2^(v+1)*q ∧ m = p^(2*j)*u) →
    (¬ ∃ p q r j u : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime u ∧ q.Coprime u ∧ r.Coprime u ∧
      p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ m = p^(2*j)*u) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card + k.divisors.card =
      (2^(2*v+1)*m + k).divisors.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085044_R3_H2_R1.H2 := by
  intro h1 h2 h3 v m hm h4m h8 h1e hmatched _
  by_cases hseed : ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ (2^(2*v+1)+b).Coprime m ∧
      (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card
  · obtain ⟨b, hb, cb, cab, hsb⟩ := hseed
    exact scale_seed_odd_exp v m b hm hb cb cab hsb
  by_cases hodd : Odd m.divisors.card
  · obtain ⟨s, hs, rfl⟩ := odd_card_divisors_sq hm hodd
    have h4v : ¬ 4 ∣ (v + 1) := by
      intro hdv
      apply h8
      rw [OMA.R_oeis_a085044_R3.dyadic _ hm]
      obtain ⟨t, ht⟩ := hdv
      refine ⟨t * (s^2).divisors.card, ?_⟩
      rw [show 2*v+1+1 = 2*(v+1) by omega, ht]
      ring
    have hseed_s : ¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2^(2*v+1)+b).Coprime s ∧
        (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card := by
      rintro ⟨b, hb, cb, cab, hsb⟩
      exact hseed ⟨b, hb, cb.pow_right 2, cab.pow_right 2, hsb⟩
    by_cases hsqdiv : ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
        p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ s = p^j*w
    · obtain ⟨p, q, r, j, w, hj, hp, hq, hr, op, oq, orr, cpw, cqw, crw, rel, rfl⟩ := hsqdiv
      rw [mul_pow, ← pow_mul, show j * 2 = 2*j by ring] at hm ⊢
      exact square_prime_div_pair v p q r j (w^2) hm hp hq hr op oq orr
        (cpw.pow_right 2) (cqw.pow_right 2) (crw.pow_right 2) rel
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [mul_zero, zero_add, pow_one, one_mul] at hseed_s hsqdiv ⊢
      exact h1 s hs hseed_s hsqdiv
    · by_cases hv2 : v = 2 ∧ (3 : ℕ).Coprime s
      · rcases hv2 with ⟨rfl, c3⟩
        exact v2_seed hm (c3.pow_right 2)
      · have hv2' : v = 2 → ¬ (3 : ℕ).Coprime s := fun e c3 => hv2 ⟨e, c3⟩
        by_cases hpow : ∃ p q j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
            p.Coprime w ∧ q.Coprime w ∧ 1 + p^(2*j+1) = 2^(v+1)*q ∧ s = p^j*w
        · obtain ⟨p, q, j, w, hj, hp, hq, op, oq, cpw, cqw, rel, rfl⟩ := hpow
          rw [mul_pow, ← pow_mul, show j * 2 = 2*j by ring] at hm ⊢
          exact odd_power_pair v p q j (w^2) hm hp hq op oq
            (cpw.pow_right 2) (cqw.pow_right 2) rel
        · exact h2 v s hv h4v hs hv2' hseed_s hpow hsqdiv
  · have heven_card : Even m.divisors.card := Nat.not_odd_iff_even.mp hodd
    have hmod4 : m.divisors.card % 4 = 2 := by
      obtain ⟨t, ht⟩ := heven_card
      omega
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply h1e (by decide)
      rw [OMA.R_oeis_a085044_R3.dyadic _ hm]
      obtain ⟨t, ht⟩ := heven_card
      refine ⟨t, ?_⟩
      rw [ht]
      ring
    have heven_v : Even v := by
      rw [Nat.even_iff]
      by_contra hvo
      have hv1 : v % 2 = 1 := by omega
      apply h8
      rw [OMA.R_oeis_a085044_R3.dyadic _ hm]
      obtain ⟨t, ht⟩ := heven_card
      obtain ⟨u, hu⟩ : ∃ u, v + 1 = 2 * u := ⟨(v + 1) / 2, by omega⟩
      refine ⟨u * t, ?_⟩
      rw [show 2*v+1+1 = 2*(v+1) by omega, hu, ht]
      ring
    have hv2 : 2 ≤ v := by
      obtain ⟨t, ht⟩ := heven_v
      omega
    by_cases hv2c : v = 2 ∧ (3 : ℕ).Coprime m
    · rcases hv2c with ⟨rfl, c3⟩
      exact v2_seed hm c3
    · have hv2c' : v = 2 → ¬ (3 : ℕ).Coprime m := fun e c3 => hv2c ⟨e, c3⟩
      by_cases hdiv : ∃ p r u : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧
          p.Coprime u ∧ r.Coprime u ∧ 1+r = 2^(v+1)*p ∧ m = r*u
      · obtain ⟨p, r, u, hp, hr, op, orr, cpu, cru, rel, rfl⟩ := hdiv
        exact case_div v p r u hm hp hr op orr cpu cru rel
      · by_cases hpw2 : ∃ p u w : ℕ, p.Prime ∧ Odd p ∧ p.Coprime u ∧ m = p*u ∧ w < 2*v+1 ∧
            (2^(2*v+1-w)*p + 1).Coprime u ∧
            (2*v+2)*2 + (w+1) = (w+1)*(2^(2*v+1-w)*p + 1).divisors.card
        · obtain ⟨p, u, w, hp, op, cpu, rfl, hw, cu, hc⟩ := hpw2
          exact prime_pow2_witness v p u w hm hp cpu hw cu hc
        · by_cases hpow : ∃ p q j u : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
              p.Coprime u ∧ q.Coprime u ∧ 1+p^(2*j+1) = 2^(v+1)*q ∧ m = p^(2*j)*u
          · obtain ⟨p, q, j, u, hj, hp, hq, op, oq, cpu, cqu, rel, rfl⟩ := hpow
            exact odd_power_pair v p q j u hm hp hq op oq cpu cqu rel
          · by_cases hsqdiv : ∃ p q r j u : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
                Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime u ∧ q.Coprime u ∧ r.Coprime u ∧
                p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ m = p^(2*j)*u
            · obtain ⟨p, q, r, j, u, hj, hp, hq, hr, op, oq, orr, cpu, cqu, cru, rel, rfl⟩ := hsqdiv
              exact square_prime_div_pair v p q r j u hm hp hq hr op oq orr cpu cqu cru rel
            · exact h3 v m hv2 heven_v hm hmod4 hv2c' hmatched hseed hdiv hpw2 hpow hsqdiv

end OMA.R_oeis_a085044_R3_H2_R1_H2_R1
