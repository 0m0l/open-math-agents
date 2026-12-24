import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Write s = 2k + 1 and x = 2^k. The two Aurifeuillean factors of 4^s + 1
are A = 2x² + 2x + 1 and m = 2x² - 2x + 1. The congruence
k = 1 modulo 4 puts 5 in m. Write b = m / 5.

If A is prime, then A + 1 = 2 Φ₃(2^k) forces each odd prime factor
other than 11 of Φ₃(2^k) into the support. Since 3 divides k, write
k = 3^j t with 3 not dividing t. For j = 1 through 7, a prime of
Φ₃(2^(3^j)) divides Φ₃(2^k). Its successor chain reaches a prime
whose successor is a multiple of 5 or a second supplier of 3.
Consequently 3^8 divides k in the prime plus-factor case.

If b is prime, its successor satisfies 5(b+1) = 2x² - 2x + 6.
Periodic powers of 2 force a factor 5, 47, 53, 59, or 71 of b+1
in eight residue classes of k. The latter four primes would each
supply 3, whose supplier is already 5. This leaves the composite
case and two explicitly sifted prime cases.
-/

-- Credit: @drobison00

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

private theorem large_factor_prime : Nat.Prime 192971705688577 := by
  apply lucas_primality 192971705688577 10
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  have fac : (192971705688577 : ℕ) - 1 = 2^9 * 3^5 * 2207 * 702773 := by decide
  rw [fac] at hd
  simp only [hq.dvd_mul] at hd
  have eq {r : ℕ} (hr : r.Prime) (h : q ∣ r) : q = r :=
    (Nat.dvd_prime hr).mp h |>.resolve_left hq.ne_one
  rcases hd with ((h | h) | h) | h
  · have hh := eq Nat.prime_two (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have hh := eq Nat.prime_three (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  all_goals
    have hh := eq (by norm_num1) h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private theorem cyclo_dvd {p d t : ℕ} (ht0 : t % 3 ≠ 0)
    (h : p ∣ (2 ^ d)^2 + 2 ^ d + 1) :
    p ∣ (2 ^ (d*t))^2 + 2 ^ (d*t) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  let x : ZMod p := 2 ^ d
  change x^2 + x + 1 = 0 at h
  rw [pow_mul]
  change (x^t)^2 + x^t + 1 = 0
  have hc : x^3 = 1 := by linear_combination (x - 1) * h
  have ht : t % 3 = 1 ∨ t % 3 = 2 := by omega
  have ht' : t = 3 * (t/3) + t % 3 := by omega
  conv_lhs => rw [ht']
  rw [pow_add, pow_mul, hc, one_pow, one_mul]
  rcases ht with h1 | h2
  · simpa [h1] using h
  · rw [h2]
    linear_combination (x^2 - x + 1) * h

set_option maxRecDepth 10000 in
private theorem force_ternary {k : ℕ} {S : Finset ℕ} (hk : 3 ∣ k)
    (hA : 2 * (2 ^ k)^2 + 2 * 2^k + 1 ∈ S)
    (close : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q+1 → c ∈ S)
    (h5 : ∀ q ∈ S, ¬ 5 ∣ q + 1) (h3 : ∀ q ∈ S, q ≠ 5 → ¬ 3 ∣ q + 1) :
    6561 ∣ k := by
  have step : ∀ d p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ (2^d)^2 + 2^d + 1 →
      p ∉ S → d ∣ k → 3*d ∣ k := by
    rintro d p hp h2 h11 hroot hnot ⟨t, ht⟩
    rw [ht]
    by_cases h : 3 ∣ t
    · obtain ⟨z, rfl⟩ := h
      exact ⟨z, by ring⟩
    · exfalso
      apply hnot
      apply close _ hA p hp h2 h11
      rw [show 2 * (2^k)^2 + 2 * 2^k + 1 + 1 = 2 * ((2^k)^2 + 2^k + 1) by ring, ht]
      exact (cyclo_dvd (fun he => h (Nat.dvd_of_mod_eq_zero he)) hroot).trans (dvd_mul_left _ _)
  have hd9 : 9 ∣ k := by
    apply step 3 73 (by norm_num) (by decide) (by decide) (by decide) _ hk
    intro hh
    have h1 := close _ hh 37 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := close _ h1 19 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h2 (by decide)
  have hd27 : 27 ∣ k := by
    apply step 9 262657 (by norm_num) (by decide) (by decide) (by decide) _ hd9
    intro hh
    have h1 := close _ hh 11939 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h1 (by decide)
  have hd81 : 81 ∣ k := by
    apply step 27 2593 (by norm_num) (by decide) (by decide) (by decide) _ hd27
    intro hh
    have h1 := close _ hh 1297 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := close _ h1 59 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h2 (by decide)
  have hd243 : 243 ∣ k := by
    apply step 81 192971705688577 large_factor_prime (by decide) (by decide) (by decide) _ hd81
    intro hh
    have h1 := close _ hh 29 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h1 (by decide)
  have hd729 : 729 ∣ k := by
    apply step 243 80191 (by norm_num) (by decide) (by decide) (by decide) _ hd243
    intro hh
    have h1 := close _ hh 179 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h1 (by decide)
  have hd2187 : 2187 ∣ k := by
    apply step 729 39367 (by norm_num) (by decide) (by decide) (by decide) _ hd729
    intro hh
    have h1 := close _ hh 19 (by norm_num) (by decide) (by decide) (by decide)
    exact h5 _ h1 (by decide)
  have hd6561 : 6561 ∣ k := by
    apply step 2187 209953 (by norm_num) (by decide) (by decide) (by decide) _ hd2187
    intro hh
    have h1 := close _ hh 113 (by norm_num) (by decide) (by decide) (by decide)
    exact h3 _ h1 (by decide) (by decide)
  exact hd6561

private theorem lower_congr {k b m t r : ℕ}
    (hb : 5*b + 2*2^k = 2*(2^k)^2 + 1)
    (hk : k % t = r) (hper : (2 : ZMod m)^t = 1)
    (hbase : 2*(2^r : ZMod m)^2 + 6 = 2*2^r) :
    m ∣ 5*(b+1) := by
  have hp : (2 : ZMod m)^k = 2^r := by
    conv_lhs => rw [← Nat.div_add_mod k t, pow_add, pow_mul, hper, one_pow, one_mul, hk]
  have hc := congrArg (fun n : ℕ => (n : ZMod m)) hb
  push_cast at hc
  rw [hp] at hc
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination hc + hbase

private theorem lower_classes {k b : ℕ} {S : Finset ℕ} (hbS : b ∈ S)
    (hb : 5*b + 2*2^k = 2*(2^k)^2 + 1)
    (close : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q+1 → c ∈ S)
    (h5 : ∀ q ∈ S, ¬ 5 ∣ q + 1) (h3 : ∀ q ∈ S, q ≠ 5 → ¬ 3 ∣ q + 1) :
    ∀ z ∈ ([(20, 13), (23, 8), (23, 11), (52, 45), (58, 3), (58, 47), (35, 7), (35, 9)] : List (ℕ × ℕ)), k % z.1 ≠ z.2 := by
  have rule : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ≠ 5 → 3 ∣ p+1 → ¬ p ∣ 5*(b+1) := by
    intro p hp h2 h11 hne hbad hd
    have hd' : p ∣ b+1 := (hp.dvd_mul.mp hd).resolve_left (by
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
    exact h3 _ (close _ hbS p hp h2 h11 hd') hne hbad
  intro z hz hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := lower_congr (m := 25) (t := 20) (r := 13) hb hk (by decide) (by decide)
    exact h5 _ hbS ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)) hd)
  · have hd := lower_congr (m := 47) (t := 23) (r := 8) hb hk (by decide) (by decide)
    exact rule 47 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 47) (t := 23) (r := 11) hb hk (by decide) (by decide)
    exact rule 47 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 53) (t := 52) (r := 45) hb hk (by decide) (by decide)
    exact rule 53 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 59) (t := 58) (r := 3) hb hk (by decide) (by decide)
    exact rule 59 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 59) (t := 58) (r := 47) hb hk (by decide) (by decide)
    exact rule 59 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 71) (t := 35) (r := 7) hb hk (by decide) (by decide)
    exact rule 71 (by decide) (by decide) (by decide) (by decide) (by decide) hd
  · have hd := lower_congr (m := 71) (t := 35) (r := 9) hb hk (by decide) (by decide)
    exact rule 71 (by decide) (by decide) (by decide) (by decide) (by decide) hd

/-- Both the plus factor and the minus factor after removing five are composite. -/
def H1 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 1 → ¬ (4 * s + 1).Prime →
    let k := s / 2
    let x := 2 ^ k
    let A := 2*x^2 + 2*x + 1
    let b := (2*(x-1)*x + 1)/5
    ¬ A.Prime → ¬ b.Prime →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

/-- A prime plus factor requires eight powers of three in the half-index. -/
def H2 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 1 → ¬ (4 * s + 1).Prime →
    let k := s / 2
    (2*(2^k)^2 + 2*2^k + 1).Prime → 6561 ∣ k →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

/-- A prime reduced minus factor must avoid eight residue classes of the half-index. -/
def H3 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 → s % 3 = 1 → ¬ (4 * s + 1).Prime →
    let k := s / 2
    let x := 2 ^ k
    let A := 2*x^2 + 2*x + 1
    let b := (2*(x-1)*x + 1)/5
    ¬ A.Prime → b.Prime →
    (∀ z ∈ ([(20, 13), (23, 8), (23, 11), (52, 45), (58, 3), (58, 47), (35, 7), (35, 9)] : List (ℕ × ℕ)), k % z.1 ≠ z.2) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max B (max C D), ?_⟩
  intro s hs h151 h8 h3 hcomp S hS h7 h13 hseed hclose huniq hexcl hsq
  let k := s / 2
  let x := 2^k
  let A := 2*x^2 + 2*x + 1
  let m := 2*(x-1)*x+1
  let b := m/5
  have hsk : s = 2*k+1 := by dsimp [k]; omega
  have hk4 : k % 4 = 1 := by omega
  have hk3 : 3 ∣ k := by omega
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  obtain ⟨v, hv⟩ : ∃ v : ℕ, x = v+1 := ⟨x-1, by omega⟩
  have hfun : A*m = 4^s + 1 := by
    rw [hsk, pow_succ, pow_mul, show (4:ℕ)^2 = 2^4 by decide, ← pow_mul, mul_comm 4 k, pow_mul]
    change A*m = (x^4)*4+1
    dsimp only [A, m]
    rw [hv, Nat.add_sub_cancel]
    ring
  have h5m : 5 ∣ m := by
    have hxm : (x : ZMod 5) = 2 := by
      dsimp only [x]
      push_cast
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide,
        one_pow, one_mul, hk4, pow_one]
    have hvm : (v : ZMod 5) = 1 := by
      rw [hv, Nat.cast_add, Nat.cast_one] at hxm
      linear_combination hxm
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [m]
    rw [hv, Nat.add_sub_cancel]
    push_cast
    rw [hvm]
    decide
  have hbmul : 5*b = m := Nat.mul_div_cancel' h5m
  have h5seed : 5 ∣ 4^s+1 := h5m.trans (hfun ▸ dvd_mul_left _ _)
  have no5 := hexcl 5 (by decide) (by decide) (by decide) h5seed
  have h5S := hseed 5 (by decide) (by decide) (by decide) h5seed
  have no3 : ∀ q ∈ S, q ≠ 5 → ¬ 3 ∣ q+1 := by
    intro q hq hne hd
    exact hne (huniq 3 (by decide) (by decide) (by decide) q hq 5 h5S hd (by decide))
  by_cases hA : A.Prime
  · have hAS : A ∈ S := hseed A hA (by dsimp [A]; nlinarith) (by dsimp [A]; nlinarith)
        (hfun ▸ dvd_mul_right _ _)
    have h := hC s hs h151 h8 h3 hcomp hA (force_ternary hk3 hAS hclose no5 no3)
      S hS h7 h13 hseed hclose huniq hexcl hsq
    omega
  · by_cases hb : b.Prime
    · have hbl : 11 < b := by
        dsimp only [m] at hbmul
        rw [hv, Nat.add_sub_cancel] at hbmul
        nlinarith
      have hbd : b ∣ m := hbmul ▸ dvd_mul_left _ _
      have hbS : b ∈ S := hseed b hb (by omega) (by omega) (hbd.trans (hfun ▸ dvd_mul_left _ _))
      have hbeq : 5*b + 2*x = 2*x^2+1 := by
        rw [hbmul]
        dsimp only [m]
        rw [hv, Nat.add_sub_cancel]
        ring
      have h := hD s hs h151 h8 h3 hcomp hA hb (lower_classes hbS hbeq hclose no5 no3)
        S hS h7 h13 hseed hclose huniq hexcl hsq
      omega
    · have h := hB s hs h151 h8 h3 hcomp hA hb S hS h7 h13 hseed hclose huniq hexcl hsq
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
