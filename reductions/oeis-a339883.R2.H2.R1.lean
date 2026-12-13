import OMAReductions.R_oeis_a339883_R2

/-
  Structural reduction of the remaining factor-of-three claim for starts
  coprime to three.  If 3 does not divide x, then 3 divides none of the four
  terms of the arithmetic progression, so a factor of three in phi(x) can
  come only from a prime p \equiv 1 (mod 3) dividing one of those terms.
  Equivalently, the four terms cannot all have odd prime factors only in the
  residue class 2 (mod 3).

  For even starts the 2-adic pattern of the four terms is a rotation of
  (>=3, 1, 2, 1).  The two terms of 2-valuation exactly one differ by 12
  and therefore have odd parts m and m+6.  Those odd parts again lie in
  the same prime class and have equal totients.  Odd starts give the same
  pair directly from the first two terms.  Thus the claim reduces to the
  absence of an odd equal-totient pair differing by 6 in that class,
  split here into a finite range and an unbounded tail.
-/

namespace OMA.R_oeis_a339883_R2_H2_R1

open OMA.S_oeis_a339883

private theorem totient_shift {x : ℕ} (h : IsStart x) {i : ℕ} (hi : i < 4) :
    Nat.totient (x + 6 * i) = Nat.totient x := by
  interval_cases i
  · simp
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem not_three_dvd_shift {x i : ℕ} (h : ¬ 3 ∣ x) : ¬ 3 ∣ (x + 6 * i) := by
  intro hd
  have hm : 3 ∣ 6 * i := ⟨2 * i, by ring⟩
  exact h ((Nat.dvd_add_iff_left hm).mpr hd)

private theorem three_dvd_totient_of_one_mod_three {n p : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) (hd : p ∣ n) : 3 ∣ Nat.totient n := by
  have hpt : 3 ∣ Nat.totient p := by
    rw [Nat.totient_prime hp]
    have : 2 ≤ p := hp.two_le
    omega
  exact hpt.trans (Nat.totient_dvd_of_dvd hd)

private theorem primes_two_mod_three_of_not_three_totient {n : ℕ} (h3 : ¬ 3 ∣ n)
    (ht : ¬ 3 ∣ Nat.totient n) :
    ¬ 3 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2 := by
  refine ⟨h3, fun p hp hpn => ?_⟩
  have hne3 : p ≠ 3 := fun he => h3 (he ▸ hpn)
  have hnz : p % 3 ≠ 0 := by
    intro hz
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have : p = 3 := ((hp.eq_one_or_self_of_dvd 3 this).resolve_left (by decide)).symm
    exact hne3 this
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with hmod | hmod
  · exact (ht (three_dvd_totient_of_one_mod_three hp hmod hpn)).elim
  · exact hmod

private theorem odd_of_mod_four {n : ℕ} (h : n % 4 = 2) : Odd (n / 2) := by
  have : n / 2 = 2 * (n / 4) + 1 := by omega
  exact this ▸ odd_two_mul_add_one (n / 4)

private theorem totient_two_mul_odd {m : ℕ} (hm : Odd m) :
    Nat.totient (2 * m) = Nat.totient m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]

private theorem primes_div_two {m : ℕ}
    (h : ¬ 3 ∣ (2 * m) ∧ ∀ p : ℕ, p.Prime → p ∣ (2 * m) → p % 3 = 2) :
    ¬ 3 ∣ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2 := by
  refine ⟨fun hd => h.1 (dvd_mul_of_dvd_right hd 2), fun p hp hpm => ?_⟩
  exact h.2 p hp (dvd_mul_of_dvd_right hpm 2)

private theorem even_witness {x : ℕ} (hx : IsStart x) (he : Even x) (h3 : ¬ 3 ∣ x)
    (ht : ¬ 3 ∣ Nat.totient x) :
    ∃ m : ℕ, Odd m ∧ Nat.totient m = Nat.totient (m + 6) ∧ ¬ 3 ∣ m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) := by
  have hall : ∀ i : ℕ, i < 4 →
      (¬ 3 ∣ (x + 6 * i) ∧ ∀ p : ℕ, p.Prime → p ∣ (x + 6 * i) → p % 3 = 2) := by
    intro i hi
    exact primes_two_mod_three_of_not_three_totient (not_three_dvd_shift h3)
      (by rwa [totient_shift hx hi])
  have h2x : 2 ∣ x := even_iff_two_dvd.mp he
  have hmod : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
  have : ∃ n : ℕ, n % 4 = 2 ∧
      Nat.totient n = Nat.totient x ∧ Nat.totient (n + 12) = Nat.totient x ∧
      (¬ 3 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2) ∧
      (¬ 3 ∣ (n + 12) ∧ ∀ p : ℕ, p.Prime → p ∣ (n + 12) → p % 3 = 2) := by
    rcases hmod with hm | hm | hm | hm
    · refine ⟨x + 6, by omega, totient_shift hx (by decide : (1 : ℕ) < 4),
        totient_shift hx (by decide : (3 : ℕ) < 4), hall 1 (by decide), hall 3 (by decide)⟩
    · refine ⟨x, by omega, by simp, totient_shift hx (by decide : (2 : ℕ) < 4),
        hall 0 (by decide), hall 2 (by decide)⟩
    · refine ⟨x + 6, by omega, totient_shift hx (by decide : (1 : ℕ) < 4),
        totient_shift hx (by decide : (3 : ℕ) < 4), hall 1 (by decide), hall 3 (by decide)⟩
    · refine ⟨x, by omega, by simp, totient_shift hx (by decide : (2 : ℕ) < 4),
        hall 0 (by decide), hall 2 (by decide)⟩
  obtain ⟨n, hn4, htn, htn12, hsn, hsn12⟩ := this
  have h2n : 2 ∣ n := by omega
  set m := n / 2
  have hm_odd : Odd m := odd_of_mod_four hn4
  have hn_eq : 2 * m = n := Nat.mul_div_cancel' h2n
  have h12_eq : 2 * (m + 6) = n + 12 := by omega
  have htm : Nat.totient m = Nat.totient n := by
    rw [← totient_two_mul_odd hm_odd, hn_eq]
  have htm6 : Nat.totient (m + 6) = Nat.totient (n + 12) := by
    have : Odd (m + 6) := hm_odd.add_even (by decide : Even 6)
    rw [← totient_two_mul_odd this, h12_eq]
  have hsm := primes_div_two (hn_eq ▸ hsn)
  have hsm6 := primes_div_two (h12_eq ▸ hsn12)
  refine ⟨m, hm_odd, ?_, hsm.1, hsm.2, hsm6.2⟩
  rw [htm, htm6, htn, htn12]

private theorem odd_witness {x : ℕ} (hx : IsStart x) (ho : Odd x) (h3 : ¬ 3 ∣ x)
    (ht : ¬ 3 ∣ Nat.totient x) :
    Odd x ∧ Nat.totient x = Nat.totient (x + 6) ∧ ¬ 3 ∣ x ∧
      (∀ p : ℕ, p.Prime → p ∣ x → p % 3 = 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ (x + 6) → p % 3 = 2) := by
  have hs0 := primes_two_mod_three_of_not_three_totient h3 ht
  have hs1 := primes_two_mod_three_of_not_three_totient (not_three_dvd_shift (i := 1) h3)
    (by rwa [totient_shift hx (by decide : (1 : ℕ) < 4)])
  exact ⟨ho, hx.2.1.symm, hs0.1, hs0.2, hs1.2⟩

/-- An odd start-pair of bound 1000 with only prime factors congruent to 2 modulo 3 cannot have equal totients. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ≤ 1000 → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
    (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) →
      Nat.totient m ≠ Nat.totient (m + 6)

/-- The same obstruction for odd starts larger than 1000. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1000 < m → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
    (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) →
      Nat.totient m ≠ Nat.totient (m + 6)

theorem main : H1 → H2 → OMA.R_oeis_a339883_R2.H2 := by
  intro h1 h2 x hx h3
  by_contra ht
  have apply_pair : ∀ m : ℕ, Odd m → Nat.totient m = Nat.totient (m + 6) → ¬ 3 ∣ m →
      (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
      (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) → False := by
    intro m hm heq hm3 hp hp6
    rcases Nat.lt_or_ge 1000 m with hlt | hle
    · exact (h2 m hm hlt hm3 hp hp6) heq
    · exact (h1 m hm hle hm3 hp hp6) heq
  rcases Nat.even_or_odd x with he | ho
  · obtain ⟨m, hm, heq, hm3, hp, hp6⟩ := even_witness hx he h3 ht
    exact apply_pair m hm heq hm3 hp hp6
  · obtain ⟨hm, heq, hm3, hp, hp6⟩ := odd_witness hx ho h3 ht
    exact apply_pair x hm heq hm3 hp hp6

end OMA.R_oeis_a339883_R2_H2_R1
