import OMAReductions.R_oeis_a085044_R2

/-!
Reduction oeis-a085044.R2.H1.R1 of step H1 of oeis-a085044.R2 (the high 2-adic tail 2^22 | n).

Write τ for the divisor count function n.divisors.card. Writing n = 2^e * m with 22 <= e and
Odd m:
1. From the 3-tuple prime sieve H1 restricted to 2^21 | h, we eliminate every input with 4 | τ(m)
   or 8 | τ(n), covering natural density 1 of all 2^22 | n (including all e ≡ 7 (mod 8)).
2. Unconditionally we prove:
   - generalized matched-exponent lifting for all d >= 1 when 1 + p^(2*d) = 2*q and
     m = p^(d*(e+1)-1) * u;
   - odd-exponent prime-pair lifting when e = 2*v+1 and 1 + r = 2^(v+1) * p;
   - mod-3 twin-prime lifting when e + 1 = 3*t and 1 + q*r = 2^(2*t) * p^2;
   - universal-e prime-semiprime lifting when 1 + q*r1*r2 = 2^(2*e+2) * p^2.
3. For the remaining density-0 core (¬ 4 | τ(m) and ¬ 8 | τ(n)), we prove the exact
   prime-power factorization ¬ 4 | τ(m) → IsSquare m ∨ (∃ p r a, p.Prime ∧ Odd p ∧ Odd a ∧
   ¬ p ∣ a ∧ m = p^(4*r+1) * a^2) and partition the residual across H2 (odd e with e % 8 ≠ 7
   and ¬ IsSquare m → e % 4 = 1), H3 (even e, square m = a^2), and H4 (even e, m = p^(4*r+1)*a^2).
-/

namespace OMA.R_oeis_a085044_R2_H1_R1

/-- Admissible-triple prime sieve restricted to shifts divisible by 2^21. -/
def H1 : Prop :=
  ∀ h u v w i j l a b c B : ℕ, 0 < h → 2^21 ∣ h → Odd i → Odd j → Odd l →
    2^u*i+h = 2^v*j → 2^v*j+h = 2^w*l → 0 < a → 0 < b → 2 ≤ c →
    ∃ x y z : ℕ, B < 2^u*x ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2^u*x+h = 2^v*y ∧ 2^v*y+h = 2^w*z ∧
      ((x.divisors.card = 4*a ∧ y.divisors.card = 4*b) ∨
       (y.divisors.card = 4*b ∧ z.divisors.card = 4*c) ∨
       (x.divisors.card = 4*a ∧ z.divisors.card = 4*c))

/-- Residual odd-exponent branch (e = 2*v+1 >= 23, ¬ 4 | τ(m), ¬ 8 | τ(n), e % 8 ≠ 7). -/
def H2 : Prop :=
  ∀ v m : ℕ, 11 ≤ v → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^(2*v+1)*m).divisors.card → (2*v+1) % 8 ≠ 7 →
    (¬ IsSquare m → (2*v+1) % 4 = 1) →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ m = p^(d*(2*v+2)-1)*u) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p.Coprime m ∧ r.Coprime m ∧
      1 + r = 2^(v+1)*p) →
    (¬ ∃ t p q r : ℕ, 2*v+2 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime m ∧ q.Coprime m ∧ r.Coprime m ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime m ∧ q.Coprime m ∧ r₁.Coprime m ∧ r₂.Coprime m ∧
      1 + q*r₁*r₂ = 2^(4*v+4)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card + k.divisors.card = (2^(2*v+1)*m+k).divisors.card

/-- Residual even-exponent perfect-square branch (n = 2^(2*v) * a^2, v >= 11, Odd a). -/
def H3 : Prop :=
  ∀ v a : ℕ, 11 ≤ v → Odd a →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ a^2 = p^(d*(2*v+1)-1)*u) →
    (¬ ∃ t p q r : ℕ, 2*v+1 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime a ∧ q.Coprime a ∧ r.Coprime a ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime a ∧ q.Coprime a ∧ r₁.Coprime a ∧ r₂.Coprime a ∧
      1 + q*r₁*r₂ = 2^(4*v+2)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v)*a^2).divisors.card + k.divisors.card = (2^(2*v)*a^2+k).divisors.card

/-- Residual even-exponent prime-power-times-square branch (m = p^(4*r+1) * a^2). -/
def H4 : Prop :=
  ∀ v p r a : ℕ, 11 ≤ v → p.Prime → Odd p → Odd a → ¬ p ∣ a →
    (¬ ∃ d l q u : ℕ, 1 ≤ d ∧ l.Prime ∧ q.Prime ∧ l ≠ q ∧ Odd l ∧ Odd q ∧ 0 < u ∧
      (2*l*q).Coprime u ∧ 1 + l^(2*d) = 2*q ∧ p^(4*r+1)*a^2 = l^(d*(2*v+1)-1)*u) →
    (¬ ∃ t l q₁ q₂ : ℕ, 2*v+1 = 3*t ∧ l.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
      Odd l ∧ Odd q₁ ∧ Odd q₂ ∧ l.Coprime (p*a) ∧ q₁.Coprime (p*a) ∧ q₂.Coprime (p*a) ∧
      1 + q₁*q₂ = 2^(2*t)*l^2) →
    (¬ ∃ l q r₁ r₂ : ℕ, l.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd l ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      l.Coprime (p*a) ∧ q.Coprime (p*a) ∧ r₁.Coprime (p*a) ∧ r₂.Coprime (p*a) ∧
      1 + q*r₁*r₂ = 2^(4*v+2)*l^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v)*(p^(4*r+1)*a^2)).divisors.card + k.divisors.card =
      (2^(2*v)*(p^(4*r+1)*a^2)+k).divisors.card

lemma prime_pow_card {p k : ℕ} (hp : p.Prime) :
    (p^k).divisors.card = k + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using prime_pow_card hp (k := 1)

lemma dyadic (u : ℕ) {x : ℕ} (hx : Odd x) :
    (2^u*x).divisors.card = (u+1)*x.divisors.card := by
  have co := (Nat.prime_two.coprime_iff_not_dvd.mpr hx.not_two_dvd_nat).pow_left u
  rw [co.card_divisors_mul, prime_pow_card Nat.prime_two]

lemma triangle (sieve : H1) (h u v w i j l a b c D B : ℕ)
    (hh : 0 < h) (hh21 : 2^21 ∣ h) (hi : Odd i) (hj : Odd j) (hl : Odd l)
    (eq1 : 2^u*i+h = 2^v*j) (eq2 : 2^v*j+h = 2^w*l)
    (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (adj1 : D+(u+2)*(4*a) = (v+2)*(4*b))
    (adj2 : D+(v+2)*(4*b) = (w+2)*(4*c))
    (outer : D+(u+1)*(4*a) = (w+1)*(4*c)) :
    ∃ k : ℕ, B < k ∧ D+k.divisors.card = (2*h+k).divisors.card := by
  obtain ⟨x,y,z,large,hx,hy,hz,h1,h2,hits⟩ :=
    sieve h u v w i j l a b c B hh hh21 hi hj hl eq1 eq2 ha hb hc
  rcases hits with ⟨ax,byy⟩ | ⟨byy,cz⟩ | ⟨ax,cz⟩
  · refine ⟨2^(u+1)*x, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(u+1)*x = 2^(v+1)*y := by
        simp only [pow_succ]; nlinarith only [h1]
      rw [step, dyadic _ hx, dyadic _ hy, ax, byy]
      exact adj1
  · refine ⟨2^(v+1)*y, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(v+1)*y = 2^(w+1)*z := by
        simp only [pow_succ]; nlinarith only [h2]
      rw [step, dyadic _ hy, dyadic _ hz, byy, cz]
      exact adj2
  · refine ⟨2^u*x, large, ?_⟩
    have step : 2*h+2^u*x = 2^w*z := by omega
    rw [step, dyadic _ hx, dyadic _ hz, ax, cz]
    exact outer

lemma even_shift (sieve : H1) (h s : ℕ) (hh : 0 < h) (hh21 : 2^21 ∣ h) :
    ∃ k : ℕ, 0 < k ∧ 8*s+k.divisors.card = (2*h+k).divisors.card := by
  have he : Even h := even_iff_two_dvd.mpr ((dvd_trans (pow_dvd_pow 2 (by decide : 1 ≤ 21)) hh21).trans (dvd_refl h))
  apply triangle sieve h 0 0 0 1 (1+h) (1+2*h) 2 (2+s) (2+2*s) (8*s) 0
  · exact hh
  · exact hh21
  · decide
  · obtain ⟨r,hr⟩ := he; exact ⟨r, by omega⟩
  · exact ⟨h, by omega⟩
  all_goals simp <;> omega

lemma odd_part (sieve : H1) (e m : ℕ) (he : 21 ≤ e) (hm : Odd m)
    (four : 4 ∣ m.divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(e+1)*m).divisors.card+k.divisors.card =
      (2^(e+1)*m+k).divisors.card := by
  obtain ⟨s,hs⟩ := four
  have hpos : 0 < m := by obtain ⟨x,hx⟩ := hm; omega
  have sp : 0 < s := by
    have hc := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hpos.ne'⟩⟩
    omega
  let h := 2^e*m
  have hp : 0 < h := Nat.mul_pos (by positivity) hpos
  have hh21 : 2^21 ∣ h := dvd_mul_of_dvd_left (pow_dvd_pow 2 he) m
  have twice : 2^(e+1)*m = 2*h := by dsimp [h]; ring
  rw [dyadic _ hm, hs, twice]
  apply triangle sieve h (e+2) e (e+1) m (5*m) (3*m)
    ((e+1)*(e+2)*s) (((e+1)^2+3*(e+1)+1)*s) ((e+2)^2*s) ((e+1+1)*(4*s)) 0
  · exact hp
  · exact hh21
  · exact hm
  · exact Odd.mul (by decide : Odd 5) hm
  · exact Odd.mul (by decide : Odd 3) hm
  · dsimp [h]; ring
  · dsimp [h]; ring
  · positivity
  · positivity
  · calc
      2 ≤ (e+2)^2 := by nlinarith [Nat.zero_le (e*e)]
      _ ≤ (e+2)^2*s := Nat.le_mul_of_pos_right _ sp
  all_goals ring

lemma gen_matched_exponents {e m d p q u : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (op : Odd p) (oq : Odd q) (hu : 0 < u) (co : (2*p*q).Coprime u)
    (rel : 1 + p^(2*d) = 2*q) (hm : m = p^(d*(e+1)-1)*u) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card + k.divisors.card = (2^e*m+k).divisors.card := by
  obtain ⟨cp, cq⟩ := Nat.coprime_mul_iff_left.mp co
  obtain ⟨c2, cpu⟩ := Nat.coprime_mul_iff_left.mp cp
  have c2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr op.not_two_dvd_nat
  have c2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr oq.not_two_dvd_nat
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let f := d*(e+1)-1
  have hf1 : f + 1 = d*(e+1) := by
    have : 1 ≤ d*(e+1) := Nat.mul_pos hd (Nat.succ_pos e)
    omega
  refine ⟨p^(2*d)*(2^e*m), Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (by positivity) (by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos _) hu)), ?_⟩
  have h1 : 2^e*m = 2^e * (p^f * u) := by rw [hm]
  have h2 : p^(2*d)*(2^e*m) = 2^e * (p^(f+2*d) * u) := by
    rw [hm, pow_add]; ring
  have h3 : 2^e*m + p^(2*d)*(2^e*m) = 2^(e+1) * (q * (p^f * u)) := by
    calc
      2^e*m + p^(2*d)*(2^e*m) = (1 + p^(2*d)) * (2^e * m) := by ring
      _ = (2 * q) * (2^e * (p^f * u)) := by rw [rel, hm]
      _ = 2^(e+1) * (q * (p^f * u)) := by rw [pow_succ]; ring
  have c_2_pfu : Nat.Coprime (2^e) (p^f * u) :=
    (c2p.pow_right f).mul_right c2 |>.pow_left e
  have c_2_pf2du : Nat.Coprime (2^e) (p^(f+2*d) * u) :=
    (c2p.pow_right _).mul_right c2 |>.pow_left e
  have c_2_qpfu : Nat.Coprime (2^(e+1)) (q * (p^f * u)) :=
    (c2q.mul_right ((c2p.pow_right f).mul_right c2)).pow_left (e+1)
  have c_p_u : Nat.Coprime (p^f) u := cpu.pow_left f
  have c_p2_u : Nat.Coprime (p^(f+2*d)) u := cpu.pow_left _
  have c_q_pfu : Nat.Coprime q (p^f * u) := (cpq.symm.pow_right f).mul_right cq
  have hc1 : (2^e*m).divisors.card = (e+1) * ((f+1) * u.divisors.card) := by
    rw [h1, c_2_pfu.card_divisors_mul, c_p_u.card_divisors_mul, prime_pow_card Nat.prime_two, prime_pow_card hp]
  have hc2 : (p^(2*d)*(2^e*m)).divisors.card = (e+1) * ((f+2*d+1) * u.divisors.card) := by
    rw [h2, c_2_pf2du.card_divisors_mul, c_p2_u.card_divisors_mul, prime_pow_card Nat.prime_two, prime_pow_card hp]
  have hc3 : (2^e*m + p^(2*d)*(2^e*m)).divisors.card = (e+2) * (2 * ((f+1) * u.divisors.card)) := by
    rw [h3, c_2_qpfu.card_divisors_mul, c_q_pfu.card_divisors_mul, c_p_u.card_divisors_mul,
      prime_pow_card Nat.prime_two, prime_card hq, prime_pow_card hp]
  rw [hc1, hc2, hc3, hf1]
  have hf2 : f + 2*d + 1 = d*(e+3) := by
    calc
      f + 2*d + 1 = (f + 1) + 2*d := by omega
      _ = d*(e+1) + 2*d := by rw [hf1]
      _ = d*(e+3) := by ring
  rw [hf2]
  ring

lemma odd_exponent_pair {v m p r : ℕ} (hm : Odd m) (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (orr : Odd r) (cp : p.Coprime m) (cr : r.Coprime m)
    (rel : 1+r = 2^(v+1)*p) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card+k.divisors.card =
      (2^(2*v+1)*m+k).divisors.card := by
  have mpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  refine ⟨2^(2*v+1)*(r*m), Nat.mul_pos (by positivity) (Nat.mul_pos hr.pos mpos), ?_⟩
  have sum : 2^(2*v+1)*m+2^(2*v+1)*(r*m) = 2^((2*v+1)+(v+1))*(p*m) := by
    calc
      _ = 2^(2*v+1)*((1+r)*m) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) (2*v+1) (v+1)]; ring
  rw [sum, dyadic _ hm, dyadic _ (orr.mul hm), dyadic _ (op.mul hm),
    cp.card_divisors_mul, cr.card_divisors_mul, prime_card hp, prime_card hr]
  ring

lemma mod3_twin_pair {e t m p q r : ℕ} (he : e + 1 = 3*t) (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (op : Odd p) (oq : Odd q) (orr : Odd r)
    (cp : p.Coprime m) (cq : q.Coprime m) (cr : r.Coprime m)
    (rel : 1 + q*r = 2^(2*t)*p^2) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card + k.divisors.card = (2^e*m+k).divisors.card := by
  have mpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  refine ⟨2^e*(q*r*m), Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) mpos), ?_⟩
  have sum : 2^e*m + 2^e*(q*r*m) = 2^(e+2*t)*(p^2*m) := by
    calc
      _ = 2^e*((1+q*r)*m) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) e (2*t)]; ring
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have cp2m : (p^2).Coprime m := cp.pow_left 2
  have cqrm : (q*r).Coprime m := cq.mul_left cr
  have op2 : Odd (p^2) := op.pow
  rw [sum, dyadic _ hm, dyadic _ ((oq.mul orr).mul hm), dyadic _ (op2.mul hm),
    cqrm.card_divisors_mul, cqr.card_divisors_mul, cp2m.card_divisors_mul,
    prime_card hq, prime_card hr, prime_pow_card hp]
  have he2 : e + 2*t + 1 = 5*t := by omega
  rw [he, he2]
  ring

lemma universal_semiprime_lift {e m p q r₁ r₂ : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hq₁ : q ≠ r₁) (hq₂ : q ≠ r₂) (h₁₂ : r₁ ≠ r₂)
    (op : Odd p) (oq : Odd q) (o₁ : Odd r₁) (o₂ : Odd r₂)
    (cp : p.Coprime m) (cq : q.Coprime m) (c₁ : r₁.Coprime m) (c₂ : r₂.Coprime m)
    (rel : 1 + q*r₁*r₂ = 2^(2*e+2)*p^2) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card + k.divisors.card = (2^e*m+k).divisors.card := by
  have mpos : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
  refine ⟨2^e*(q*r₁*r₂*m), Nat.mul_pos (by positivity)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq.pos hr₁.pos) hr₂.pos) mpos), ?_⟩
  have sum : 2^e*m + 2^e*(q*r₁*r₂*m) = 2^(e+(2*e+2))*(p^2*m) := by
    calc
      _ = 2^e*((1+q*r₁*r₂)*m) := by ring
      _ = _ := by rw [rel, pow_add (2 : ℕ) e (2*e+2)]; ring
  have cq1 : q.Coprime r₁ := (Nat.coprime_primes hq hr₁).mpr hq₁
  have cq2 : q.Coprime r₂ := (Nat.coprime_primes hq hr₂).mpr hq₂
  have c12 : r₁.Coprime r₂ := (Nat.coprime_primes hr₁ hr₂).mpr h₁₂
  have cp2m : (p^2).Coprime m := cp.pow_left 2
  have c_prod_m : (q*r₁*r₂).Coprime m := (cq.mul_left c₁).mul_left c₂
  have c_q_12 : q.Coprime (r₁*r₂) := cq1.mul_right cq2
  have op2 : Odd (p^2) := op.pow
  rw [sum, dyadic _ hm, dyadic _ (((oq.mul o₁).mul o₂).mul hm), dyadic _ (op2.mul hm),
    c_prod_m.card_divisors_mul, mul_assoc q r₁ r₂, c_q_12.card_divisors_mul,
    c12.card_divisors_mul, cp2m.card_divisors_mul,
    prime_card hq, prime_card hr₁, prime_card hr₂, prime_pow_card hp]
  ring

lemma not_four_dvd_tau {m : ℕ} (hm : Odd m) (h4 : ¬ 4 ∣ m.divisors.card) :
    IsSquare m ∨ ∃ p r a : ℕ, p.Prime ∧ Odd p ∧ Odd a ∧ ¬ p ∣ a ∧ m = p^(4*r+1)*a^2 := by
  have hm0 : m ≠ 0 := by obtain ⟨x, hx⟩ := hm; omega
  have hcard : m.divisors.card = ∏ q ∈ m.primeFactors, (m.factorization q + 1) :=
    Nat.card_divisors hm0
  have hrec : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    rw [← Nat.support_factorization m]
    exact Nat.prod_factorization_pow_eq_self hm0
  let S := m.primeFactors.filter (fun q => Even (m.factorization q + 1))
  have hS_le : S.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hpS).1
    have hq_mem : q ∈ m.primeFactors := (Finset.mem_filter.mp hqS).1
    have hdp : 2 ∣ m.factorization p + 1 := even_iff_two_dvd.mp (Finset.mem_filter.mp hpS).2
    have hdq : 2 ∣ m.factorization q + 1 := even_iff_two_dvd.mp (Finset.mem_filter.mp hqS).2
    have hprod_dvd : (m.factorization p + 1) * (m.factorization q + 1) ∣ m.divisors.card := by
      rw [hcard]
      have hsub : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x => m.factorization x + 1) hsub
      rwa [Finset.prod_pair hpq] at hdvd
    exact h4 (dvd_trans (mul_dvd_mul hdp hdq) hprod_dvd)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_le with hS0 | hS1
  · left
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    have heven : ∀ q ∈ m.primeFactors, Even (m.factorization q) := by
      intro q hq
      have hnot : q ∉ S := by rw [hSe]; simp
      have hne : ¬ Even (m.factorization q + 1) := fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
      have hodd : Odd (m.factorization q + 1) := Nat.not_even_iff_odd.mp hne
      exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    let a := ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
    refine ⟨a, ?_⟩
    have ha2 : a ^ 2 = ∏ q ∈ m.primeFactors, q ^ (2 * (m.factorization q / 2)) := by
      dsimp [a]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro q _
      rw [← pow_mul, mul_comm]
    have hsq : m = a ^ 2 := by
      calc
        m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := hrec.symm
        _ = ∏ q ∈ m.primeFactors, q ^ (2 * (m.factorization q / 2)) := by
            apply Finset.prod_congr rfl
            intro q hq
            obtain ⟨t, ht⟩ := heven q hq
            exact congrArg (q ^ ·) (by omega)
        _ = a ^ 2 := ha2.symm
    rw [hsq, sq]
  · right
    obtain ⟨p, hSp⟩ := Finset.card_eq_one.mp hS1
    have hpS : p ∈ S := by rw [hSp]; exact Finset.mem_singleton_self p
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hpS).1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have op : Odd p := by
      by_contra hnp
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hnp
      exact hm.not_two_dvd_nat (dvd_trans hnp hp_dvd)
    have hpe : Even (m.factorization p + 1) := (Finset.mem_filter.mp hpS).2
    have hnot4 : ¬ 4 ∣ m.factorization p + 1 := by
      intro hd4
      apply h4
      rw [hcard]
      exact dvd_trans hd4 (Finset.dvd_prod_of_mem (fun x => m.factorization x + 1) hp_mem)
    have hfp_mod : m.factorization p % 4 = 1 := by
      have h1 : (m.factorization p + 1) % 2 = 0 := Nat.even_iff.mp hpe
      have h2 : (m.factorization p + 1) % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_of_mod_eq_zero h)
      omega
    let r := m.factorization p / 4
    have hfp_eq : m.factorization p = 4*r + 1 := by omega
    have hother : ∀ q ∈ m.primeFactors.erase p, Even (m.factorization q) := by
      intro q hq
      obtain ⟨hqne, hqm⟩ := Finset.mem_erase.mp hq
      have hnot : q ∉ S := by rw [hSp]; simp [hqne]
      have hne : ¬ Even (m.factorization q + 1) := fun h => hnot (Finset.mem_filter.mpr ⟨hqm, h⟩)
      have hodd : Odd (m.factorization q + 1) := Nat.not_even_iff_odd.mp hne
      exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    let a := ∏ q ∈ m.primeFactors.erase p, q ^ (m.factorization q / 2)
    have ha_dvd : a ∣ m := by
      have h1 : a ∣ ∏ q ∈ m.primeFactors.erase p, q ^ m.factorization q := by
        apply Finset.prod_dvd_prod_of_dvd
        intro q _
        apply pow_dvd_pow
        exact Nat.div_le_self _ 2
      have h2 : (∏ q ∈ m.primeFactors.erase p, q ^ m.factorization q) ∣
          ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        apply Finset.prod_dvd_prod_of_subset
        exact Finset.erase_subset p m.primeFactors
      rw [hrec] at h2
      exact dvd_trans h1 h2
    have ha_odd : Odd a := by
      by_contra hna
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hna
      exact hm.not_two_dvd_nat (dvd_trans hna ha_dvd)
    have hp_not_dvd_a : ¬ p ∣ a := by
      intro hdvd
      have := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      obtain ⟨q, hq, hq_dvd⟩ := this
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
      have := hp.dvd_of_dvd_pow hq_dvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp this
      exact (Finset.mem_erase.mp hq).1 hpeq.symm
    refine ⟨p, r, a, hp, op, ha_odd, hp_not_dvd_a, ?_⟩
    have ha2 : a^2 = ∏ q ∈ m.primeFactors.erase p, q ^ m.factorization q := by
      dsimp [a]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro q hq
      rw [← pow_mul]
      obtain ⟨t, ht⟩ := hother q hq
      exact congrArg (q ^ ·) (by omega)
    calc
      m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := hrec.symm
      _ = p ^ m.factorization p * ∏ q ∈ m.primeFactors.erase p, q ^ m.factorization q :=
          (Finset.mul_prod_erase m.primeFactors (fun q => q ^ m.factorization q) hp_mem).symm
      _ = p^(4*r+1) * a^2 := by rw [hfp_eq, ha2]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R2.H1 := by
  intro sieve oddCase sqCase pSqCase n hn h22
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have he22 : 22 ≤ e := by
    by_contra! hlt
    have hv : (2^e * m).factorization 2 = e := by
      rw [Nat.factorization_mul (by positivity) (by obtain ⟨x,hx⟩ := hm; omega),
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
    have hle : (2^22).factorization 2 ≤ (2^e * m).factorization 2 :=
      (Nat.factorization_le_iff_dvd (by positivity) (by obtain ⟨x,hx⟩ := hm; positivity)).mpr h22 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hv] at hle
    omega
  by_cases h4 : 4 ∣ m.divisors.card
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact odd_part sieve e' m (by omega) hm h4
  by_cases h8 : 8 ∣ (2^e * m).divisors.card
  · obtain ⟨s, hs⟩ := h8
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    let h := 2^e' * m
    have mpos : 0 < m := by obtain ⟨x,hx⟩ := hm; omega
    have hh : 0 < h := Nat.mul_pos (by positivity) mpos
    have hh21 : 2^21 ∣ h := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) m
    have twice : 2^(e'+1) * m = 2 * h := by dsimp [h]; ring
    rw [hs, twice]
    obtain ⟨k, hk0, hkeq⟩ := even_shift sieve h s hh hh21
    exact ⟨k, hk0, hkeq⟩
  rcases Nat.even_or_odd e with ⟨v, hv⟩ | ⟨v, hv⟩
  · have ev : e = 2*v := by omega
    have hv11 : 11 ≤ v := by omega
    rw [ev] at h8 ⊢
    rcases not_four_dvd_tau hm h4 with ⟨a, rfl⟩ | ⟨p, r, a, hp, op, ha_odd, hpna, rfl⟩
    · rw [← sq] at hm ⊢
      have ha_odd : Odd a := by
        by_contra hna
        rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hna
        exact hm.not_two_dvd_nat (by rw [sq]; exact dvd_mul_of_dvd_left hna a)
      by_cases hmatch : ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
          (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ a^2 = p^(d*(2*v+1)-1)*u
      · obtain ⟨d, p, q, u, hd, hp, hq, hpq, op, oq, hu, co, rel, hma⟩ := hmatch
        exact gen_matched_exponents hd hp hq hpq op oq hu co rel hma
      by_cases hmod3 : ∃ t p q r : ℕ, 2*v+1 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
          Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime a ∧ q.Coprime a ∧ r.Coprime a ∧
          1 + q*r = 2^(2*t)*p^2
      · obtain ⟨t, p, q, r, ht, hp, hq, hr, hqr, op, oq, orr, cp, cq, cr, rel⟩ := hmod3
        exact mod3_twin_pair ht hm hp hq hr hqr op oq orr (cp.pow_right 2) (cq.pow_right 2) (cr.pow_right 2) rel
      by_cases huniv : ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
          q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
          p.Coprime a ∧ q.Coprime a ∧ r₁.Coprime a ∧ r₂.Coprime a ∧
          1 + q*r₁*r₂ = 2^(4*v+2)*p^2
      · obtain ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hq₁, hq₂, h₁₂, op, oq, o₁, o₂, cp, cq, c₁, c₂, rel⟩ := huniv
        exact universal_semiprime_lift hm hp hq hr₁ hr₂ hq₁ hq₂ h₁₂ op oq o₁ o₂
          (cp.pow_right 2) (cq.pow_right 2) (c₁.pow_right 2) (c₂.pow_right 2)
          (by convert rel using 2; ring)
      exact sqCase v a hv11 ha_odd hmatch hmod3 huniv
    · by_cases hmatch : ∃ d l q u : ℕ, 1 ≤ d ∧ l.Prime ∧ q.Prime ∧ l ≠ q ∧ Odd l ∧ Odd q ∧ 0 < u ∧
          (2*l*q).Coprime u ∧ 1 + l^(2*d) = 2*q ∧ p^(4*r+1)*a^2 = l^(d*(2*v+1)-1)*u
      · obtain ⟨d, l, q, u, hd, hl, hq, hlq, ol, oq, hu, co, rel, hma⟩ := hmatch
        exact gen_matched_exponents hd hl hq hlq ol oq hu co rel hma
      by_cases hmod3 : ∃ t l q₁ q₂ : ℕ, 2*v+1 = 3*t ∧ l.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
          Odd l ∧ Odd q₁ ∧ Odd q₂ ∧ l.Coprime (p*a) ∧ q₁.Coprime (p*a) ∧ q₂.Coprime (p*a) ∧
          1 + q₁*q₂ = 2^(2*t)*l^2
      · obtain ⟨t, l, q₁, q₂, ht, hl, hq₁, hq₂, h₁₂, ol, o₁, o₂, cl, c₁, c₂, rel⟩ := hmod3
        have clm : l.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp cl).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp cl).2.pow_right 2)
        have c1m : q₁.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp c₁).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp c₁).2.pow_right 2)
        have c2m : q₂.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp c₂).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp c₂).2.pow_right 2)
        exact mod3_twin_pair ht hm hl hq₁ hq₂ h₁₂ ol o₁ o₂ clm c1m c2m rel
      by_cases huniv : ∃ l q r₁ r₂ : ℕ, l.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
          q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd l ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
          l.Coprime (p*a) ∧ q.Coprime (p*a) ∧ r₁.Coprime (p*a) ∧ r₂.Coprime (p*a) ∧
          1 + q*r₁*r₂ = 2^(4*v+2)*l^2
      · obtain ⟨l, q, r₁, r₂, hl, hq, hr₁, hr₂, hq₁, hq₂, h₁₂, ol, oq, o₁, o₂, cl, cq, c₁, c₂, rel⟩ := huniv
        have clm : l.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp cl).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp cl).2.pow_right 2)
        have cqm : q.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp cq).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp cq).2.pow_right 2)
        have c1m : r₁.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp c₁).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp c₁).2.pow_right 2)
        have c2m : r₂.Coprime (p^(4*r+1)*a^2) :=
          ((Nat.coprime_mul_iff_right.mp c₂).1.pow_right _).mul_right ((Nat.coprime_mul_iff_right.mp c₂).2.pow_right 2)
        exact universal_semiprime_lift hm hl hq hr₁ hr₂ hq₁ hq₂ h₁₂ ol oq o₁ o₂
          clm cqm c1m c2m (by convert rel using 2; ring)
      exact pSqCase v p r a hv11 hp op ha_odd hpna hmatch hmod3 huniv
  · have ev : e = 2*v + 1 := by omega
    have hv11 : 11 ≤ v := by omega
    rw [ev] at h8 ⊢
    have hmod8 : (2*v+1) % 8 ≠ 7 := by
      intro h7
      apply h8
      rw [dyadic _ hm]
      exact dvd_mul_of_dvd_left (by omega : 8 ∣ 2*v + 2) _
    have hmod4 : ¬ IsSquare m → (2*v+1) % 4 = 1 := by
      intro hnsq
      rcases not_four_dvd_tau hm h4 with hsq | ⟨p, r, a, hp, op, ha_odd, _, rfl⟩
      · exact (hnsq hsq).elim
      · have h2m : 2 ∣ (p^(4*r+1)*a^2).divisors.card := by
          have cpa : Nat.Coprime (p^(4*r+1)) (a^2) := by
            have : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr (by assumption)
            exact (this.pow_left _).pow_right _
          rw [cpa.card_divisors_mul, prime_pow_card hp]
          exact dvd_mul_of_dvd_left ⟨2*r+1, by ring⟩ _
        by_contra hne
        have h4d : 4 ∣ 2*v + 2 := by omega
        apply h8
        rw [dyadic _ hm]
        exact mul_dvd_mul h4d h2m
    by_cases hmatch : ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
        (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ m = p^(d*(2*v+2)-1)*u
    · obtain ⟨d, p, q, u, hd, hp, hq, hpq, op, oq, hu, co, rel, hma⟩ := hmatch
      exact gen_matched_exponents hd hp hq hpq op oq hu co rel hma
    by_cases hpair : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p.Coprime m ∧ r.Coprime m ∧
        1 + r = 2^(v+1)*p
    · obtain ⟨p, r, hp, hr, op, orr, cp, cr, rel⟩ := hpair
      exact odd_exponent_pair hm hp hr op orr cp cr rel
    by_cases hmod3 : ∃ t p q r : ℕ, 2*v+2 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
        Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime m ∧ q.Coprime m ∧ r.Coprime m ∧
        1 + q*r = 2^(2*t)*p^2
    · obtain ⟨t, p, q, r, ht, hp, hq, hr, hqr, op, oq, orr, cp, cq, cr, rel⟩ := hmod3
      exact mod3_twin_pair ht hm hp hq hr hqr op oq orr cp cq cr rel
    by_cases huniv : ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
        q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
        p.Coprime m ∧ q.Coprime m ∧ r₁.Coprime m ∧ r₂.Coprime m ∧
        1 + q*r₁*r₂ = 2^(4*v+4)*p^2
    · obtain ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hq₁, hq₂, h₁₂, op, oq, o₁, o₂, cp, cq, c₁, c₂, rel⟩ := huniv
      exact universal_semiprime_lift hm hp hq hr₁ hr₂ hq₁ hq₂ h₁₂ op oq o₁ o₂ cp cq c₁ c₂
        (by convert rel using 2; ring)
    exact oddCase v m hv11 hm h4 h8 hmod8 hmod4 hmatch hpair hmod3 huniv

end OMA.R_oeis_a085044_R2_H1_R1
