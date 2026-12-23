import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
import Mathlib

/-!
For prime `p ≥ 5`, write `C = 2^(2*p) - 2^p + 1 = 3*D`. Then `D` is
prime to `3` and equals `3` modulo `8`. Every prime `q` of `D` sees
`(-2)^(3*p) = 1` with odd exponent, so it equals `1` or `3` modulo `8`.
Consequently some `q` equal to `3` modulo `8` occurs to odd multiplicity.
Either it is already a valuation-one witness or its cube divides `C`.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1

private theorem le_square_of_positive {x : ℕ} (hx : 0 < x) : x ≤ x^2 := by
  calc
    x = x*1 := (Nat.mul_one x).symm
    _ ≤ x*x := Nat.mul_le_mul_left x hx
    _ = x^2 := (pow_two x).symm

private theorem seed_congruences {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    let C := ((2 : ℕ)^p)^2 - 2^p + 1
    0 < C ∧ C%9 = 3 ∧ C%8 = 1 := by
  let x : ℕ := 2^p
  let C := x^2-x+1
  change 0 < C ∧ C%9 = 3 ∧ C%8 = 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hxs := le_square_of_positive hx
  have hpos : 0 < C := by dsimp only [C]; omega
  have hp₂ := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hp₃ : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hd | hd <;> omega
  have hp₆ : p%6 = 1 ∨ p%6 = 5 := by omega
  have hcycle : (2 : ZMod 9)^6 = 1 := by decide
  have hx₉ : (x : ZMod 9) = 2 ∨ (x : ZMod 9) = 5 := by
    dsimp only [x]
    push_cast
    rcases hp₆ with h | h
    · have he : p = 6*(p/6)+1 := by omega
      left
      rw [he, pow_add, pow_mul, hcycle, one_pow, one_mul, pow_one]
    · have he : p = 6*(p/6)+5 := by omega
      right
      rw [he, pow_add, pow_mul, hcycle, one_pow, one_mul]
      decide
  have hC₉ : (C : ZMod 9) = 3 := by
    dsimp only [C]
    push_cast [hxs]
    rcases hx₉ with h | h <;> rw [h] <;> decide
  have hx₈ : (x : ZMod 8) = 0 := by
    have he : p = 3+(p-3) := by omega
    have hz : (2 : ZMod 8)^3 = 0 := by decide
    dsimp only [x]
    push_cast
    rw [he, pow_add, hz, zero_mul]
  have hC₈ : (C : ZMod 8) = 1 := by
    dsimp only [C]
    push_cast [hxs]
    rw [hx₈] <;> decide
  exact ⟨hpos, by simpa using (ZMod.natCast_eq_natCast_iff' C 3 9).mp hC₉,
    by simpa using (ZMod.natCast_eq_natCast_iff' C 1 8).mp hC₈⟩

private theorem factor_remainder {p q : ℕ} (hp : p%2 = 1) (hq : q.Prime)
    (hq₂ : q ≠ 2) (hd : q ∣ ((2 : ℕ)^p)^2 - 2^p + 1) :
    q%8 = 1 ∨ q%8 = 3 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hx : 0 < (2 : ℕ)^p := by positivity
  have hxs := le_square_of_positive hx
  have hpoly := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast [hxs] at hpoly
  have hpow : (2 : ZMod q)^(3*p) = -1 := by
    rw [mul_comm 3 p, pow_mul]
    linear_combination ((2 : ZMod q)^p+1) * hpoly
  have he : 3*p = 2*(3*p/2)+1 := by omega
  have hsign : (-1 : ZMod q)^(3*p) = -1 := by
    rw [he, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hneg : (-2 : ZMod q)^(3*p) = 1 := by
    calc
      _ = ((-1 : ZMod q)*2)^(3*p) := by simp
      _ = 1 := by rw [mul_pow, hsign, hpow] <;> simp
  apply (ZMod.exists_sq_eq_neg_two_iff hq₂).mp
  refine ⟨(-2 : ZMod q)^(3*p/2+1), ?_⟩
  rw [← pow_add]
  have hdouble : 3*p/2+1+(3*p/2+1) = 3*p+1 := by omega
  rw [hdouble, pow_succ, hneg, one_mul]

private theorem odd_remainder_factor {n : ℕ} (hn : n ≠ 0) (hmod : n%8 = 3)
    (hclass : ∀ q ∈ n.primeFactors, q%8 = 1 ∨ q%8 = 3) :
    ∃ q ∈ n.primeFactors, q%8 = 3 ∧ n.factorization q % 2 = 1 := by
  classical
  by_contra hnone
  have hterm (q : ℕ) (hq : q ∈ n.primeFactors) :
      (q : ZMod 8)^(n.factorization q) = 1 := by
    rcases hclass q hq with h | h
    · have hq₁ : (q : ZMod 8) = 1 :=
        (ZMod.natCast_eq_natCast_iff' q 1 8).mpr (by simpa using h)
      rw [hq₁, one_pow]
    · have he : n.factorization q % 2 ≠ 1 := fun ho => hnone ⟨q, hq, h, ho⟩
      have hdouble : n.factorization q = 2*(n.factorization q / 2) := by omega
      have hq₃ : (q : ZMod 8) = 3 :=
        (ZMod.natCast_eq_natCast_iff' q 3 8).mpr (by simpa using h)
      have hs : (3 : ZMod 8)^2 = 1 := by decide
      calc
        _ = (3 : ZMod 8)^(2*(n.factorization q / 2)) := by rw [hq₃, ← hdouble]
        _ = 1 := by rw [pow_mul, hs, one_pow]
  have hprod := congrArg (fun z : ℕ => (z : ZMod 8)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at hprod
  have hprod₁ : (∏ q ∈ n.primeFactors, (q : ZMod 8)^(n.factorization q)) = 1 :=
    Finset.prod_eq_one hterm
  have hn₁ : (n : ZMod 8) = 1 := hprod.trans hprod₁
  have h1 := (ZMod.natCast_eq_natCast_iff' n 1 8).mp hn₁
  omega

private theorem seed_witness_or_cube {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    let C := 2 ^ (2*p) - 2^p + 1
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ C ∧ ¬ q^2 ∣ C) ∨
      (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ C) := by
  let C := ((2 : ℕ)^p)^2 - 2^p + 1
  have hpow : ((2 : ℕ)^p)^2 = 2^(2*p) := by rw [← pow_mul, mul_comm p 2]
  rw [← hpow]
  change (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ C ∧ ¬ q^2 ∣ C) ∨
      (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ C)
  obtain ⟨hpos, h9, h8⟩ : 0 < C ∧ C%9 = 3 ∧ C%8 = 1 := seed_congruences hp hp₅
  let D := C/3
  have hdiv₃ : 3 ∣ C := by
    refine ⟨3*(C/9)+1, ?_⟩
    have h := Nat.mod_add_div C 9
    omega
  have hfac : C = 3*D := by
    have hr := Nat.mod_eq_zero_of_dvd hdiv₃
    have h := Nat.mod_add_div C 3
    dsimp only [D]
    omega
  have hD₈ : D%8 = 3 := by
    have hmod : (3*(D%8))%8 = 1 := by
      rw [← h8, hfac, Nat.mul_mod 3 D 8]
    generalize h : D%8 = r at hmod ⊢
    have hr : r < 8 := h ▸ Nat.mod_lt D (by decide)
    interval_cases r <;> norm_num at hmod <;> decide
  have hD₃ : ¬ 3 ∣ D := by
    rintro ⟨e, he⟩
    have hd : 9 ∣ C := ⟨e, by omega⟩
    exact (by omega : ¬ 9 ∣ C) hd
  have hD₂ : ¬ 2 ∣ D := by omega
  have hD₀ : D ≠ 0 := by omega
  have hp₂ := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hclass (q : ℕ) (hq : q ∈ D.primeFactors) : q%8 = 1 ∨ q%8 = 3 := by
    obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hq₂ : q ≠ 2 := by rintro rfl; exact hD₂ hqd
    have hqC : q ∣ C := by rw [hfac]; exact dvd_mul_of_dvd_right hqd 3
    exact factor_remainder hp₂ hqprime hq₂ hqC
  obtain ⟨q, hq, hqmod, hodd⟩ := odd_remainder_factor hD₀ hD₈ hclass
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hq₃ : 3 < q := by
    have hq₂ := hqprime.two_le
    by_contra! h
    interval_cases q
    · exact hD₂ hqd
    · exact hD₃ hqd
  have hqC : q ∣ C := by rw [hfac]; exact dvd_mul_of_dvd_right hqd 3
  have hnot : ¬ q ∣ 3 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have he : C.factorization q = D.factorization q := by
    rw [hfac, Nat.factorization_mul (by decide : 3 ≠ 0) hD₀, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
  by_cases hsq : q^2 ∣ C
  · have htwo := (hqprime.pow_dvd_iff_le_factorization hpos.ne').mp hsq
    have hthree : 3 ≤ C.factorization q := by omega
    exact Or.inr ⟨q, hqprime, hq₃, hqmod, (hqprime.pow_dvd_iff_le_factorization hpos.ne').mpr hthree⟩
  · exact Or.inl ⟨q, hqprime, hq₃, hqC, hsq⟩

/-- Valuation-one witnesses for indices `1` modulo `4` in the remaining cube case. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p%4 = 1 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

/-- Valuation-one witnesses for indices `3` modulo `4` in the remaining cube case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p%4 = 3 →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q%8 = 3 ∧ q^3 ∣ 2^(2*p)-2^p+1) →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2^(2*p)-2^p+1 ∧ ¬ t^2 ∣ 2^(2*p)-2^p+1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hp hp₅
  rcases seed_witness_or_cube hp hp₅ with h | h
  · exact h
  · have hp₂ := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
    have hp₄ : p%4 = 1 ∨ p%4 = 3 := by omega
    exact hp₄.elim (fun h₄ => h1 p hp hp₅ h₄ h) (fun h₄ => h2 p hp hp₅ h₄ h)

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1
