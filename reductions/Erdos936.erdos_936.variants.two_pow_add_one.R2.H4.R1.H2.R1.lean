import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1
import Mathlib.Tactic

/-!
Write the exponent parameter as `m = 2^k * t` with `t` odd.
If a prime divides the discriminant of a solution, then the order of
`2^t` modulo that prime is exactly `2^(k+4)`. When `2^(k+4)`
is at least `C`, the entire nontrivial discriminant must divide the
odd part `t`, and every prime factor is one modulo `2^(k+4)`.

The negative Pell formulation is from the accepted parent reduction.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1

private theorem decompose (m : ℕ) (hm : 0 < m) :
    ∃ k t : ℕ, Odd t ∧ m = 2^k * t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · obtain ⟨k,t,ht,hjt⟩ := ih j (by omega) (by omega)
      refine ⟨k+1,t,ht,?_⟩
      rw [hjt, pow_succ', mul_assoc]
    · exact ⟨0, 2*j+1, ⟨j,rfl⟩, by simp⟩

private theorem pell_prime_order {p k t : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hd : p ∣ (2 : ℕ)^(8*(2^k*t)) + 1) : 2^(k+4) ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (2 : ZMod p)^t
  have he : t * 2^(k+3) = 8*(2^k*t) := by
    norm_num [pow_add] <;> ring
  have hz : (((2 : ℕ)^(8*(2^k*t)) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsum : a^(2^(k+3)) + 1 = 0 := by
    change ((2 : ZMod p)^t)^(2^(k+3)) + 1 = 0
    rw [← pow_mul, he]
    exact hz
  have hneg : a^(2^(k+3)) = -1 := by linear_combination hsum
  have hpgt : 2 < p := by have := hp.two_le; omega
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod p) = 0 := by linear_combination -h
    have hpdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hpgt) hpdiv
  have ha : a ≠ 0 := by
    intro h
    have he0 : 2^(k+3) ≠ 0 := by positivity
    rw [h, zero_pow he0] at hneg
    exact (by simp : (0 : ZMod p) ≠ -1) hneg
  have hpow : a^(2^(k+4)) = 1 := calc
    _ = (a^(2^(k+3)))^2 := by
      rw [show k+4 = (k+3)+1 by omega, pow_succ, pow_mul]
    _ = _ := by rw [hneg]; ring
  have hdvd : orderOf a ∣ 2^(k+4) := (orderOf_dvd_iff_pow_eq_one).2 hpow
  obtain ⟨j,hj,horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hnot : ¬ j ≤ k+3 := by
    intro h
    have hdiv : orderOf a ∣ 2^(k+3) := by
      rw [horder]
      exact pow_dvd_pow (2 : ℕ) h
    exact hn (hneg.symm.trans ((orderOf_dvd_iff_pow_eq_one).1 hdiv))
  have hj' : j = k+4 := by omega
  rw [hj'] at horder
  rw [← horder]
  exact (orderOf_dvd_iff_pow_eq_one).2 (ZMod.pow_card_sub_one_eq_one ha)

private theorem add_one_nonsquare {x y : ℕ} (hx : 0 < x) : x^2 + 1 ≠ y^2 := by
  intro heq
  by_cases hy : y ≤ x
  · have hh := Nat.pow_le_pow_left hy 2
    omega
  · have hxy : x+1 ≤ y := by omega
    have hh := Nat.pow_le_pow_left hxy 2
    nlinarith only [hh, heq, hx]

private theorem discriminant_dvd_odd_part {C k t d y : ℕ} (hC : 0 < C) (ht : Odd t)
    (hCbound : C ≤ 2^(k+4)) (hd : d ∣ C * (8*(2^k*t)))
    (heq : (2^(4*(2^k*t)))^2 + 1 = d*y^2) :
    1 < d ∧ d ∣ t ∧ ∀ p : ℕ, p.Prime → p ∣ d → 2^(k+4) ∣ p-1 := by
  have htpos : 0 < t := by obtain ⟨j,hj⟩ := ht; omega
  have hX : 0 < (2 : ℕ)^(4*(2^k*t)) := by positivity
  have hdpos : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    simpa [hd0] using heq
  have hdne : d ≠ 1 := by
    rintro rfl
    exact add_one_nonsquare hX (by simpa using heq)
  have orders (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
      2 < p ∧ 2^(k+4) ∣ p-1 := by
    have hdiv : p ∣ (2^(4*(2^k*t)))^2 + 1 := by
      rw [heq]
      exact hpd.trans (dvd_mul_right _ _)
    have h₈ : 4*(2^k*t)*2 = 8*(2^k*t) := by ring
    rw [← pow_mul, h₈] at hdiv
    have hptwo : p ≠ 2 := by
      intro h
      subst p
      have hh : 2 ∣ (2 : ℕ)^(8*(2^k*t)) := dvd_pow_self 2 (by positivity)
      exact (by decide : ¬ 2 ∣ 1) (by simpa using Nat.dvd_sub hdiv hh)
    exact ⟨by have := hp.two_le; omega, pell_prime_order hp hptwo hdiv⟩
  have he : C * (8*(2^k*t)) = (C*2^(k+3))*t := by
    norm_num [pow_add] <;> ring
  have hcop : d.Coprime (C * 2^(k+3)) := by
    by_contra h
    obtain ⟨p,hp,hpd,hpProd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨hpgt, horder⟩ := orders p hp hpd
    have hple : 2^(k+4) ≤ p-1 := Nat.le_of_dvd (by omega) horder
    rcases hp.dvd_mul.mp hpProd with hpC | hpow
    · exact (Nat.not_dvd_of_pos_of_lt hC (by omega)) hpC
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hpgt) (hp.dvd_of_dvd_pow hpow)
  rw [he] at hd
  exact ⟨by omega, hcop.dvd_of_dvd_mul_left hd, fun p hp hpd => (orders p hp hpd).2⟩

/-- The two-power part is small relative to the fixed multiplier. -/
def H1 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ M : ℕ, ∀ k t : ℕ, Odd t → M ≤ 2^k*t →
    2^(k+4) < C → ∀ d y : ℕ, Squarefree d → d ∣ C*(8*(2^k*t)) →
    (2^(4*(2^k*t)))^2 + 1 ≠ d*y^2

/-- The discriminant divides the odd part and all its primes lie in the forced class. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ M : ℕ, ∀ k t : ℕ, Odd t → M ≤ 2^k*t →
    C ≤ 2^(k+4) → ∀ d y : ℕ, Squarefree d → 1 < d → d ∣ t →
    (∀ p : ℕ, p.Prime → p ∣ d → 2^(k+4) ∣ p-1) →
    (2^(4*(2^k*t)))^2 + 1 ≠ d*y^2

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1.H2 := by
  intro hsmall hlarge C hC
  obtain ⟨M₁,h₁⟩ := hsmall C hC
  obtain ⟨M₂,h₂⟩ := hlarge C hC
  refine ⟨max 1 (max M₁ M₂), ?_⟩
  intro m hm d y hsq hd
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_left _ _).trans hm)
  have hm₁ : M₁ ≤ m := (le_max_left M₁ M₂).trans ((le_max_right _ _).trans hm)
  have hm₂ : M₂ ≤ m := (le_max_right M₁ M₂).trans ((le_max_right _ _).trans hm)
  obtain ⟨k,t,ht,rfl⟩ := decompose m hmpos
  by_cases h : C ≤ 2^(k+4)
  · intro he
    obtain ⟨hdgt, hdt, hprimes⟩ := discriminant_dvd_odd_part hC ht h hd he
    exact h₂ k t ht hm₂ h d y hsq hdgt hdt hprimes he
  · exact h₁ k t ht hm₁ (lt_of_not_ge h) d y hsq hd

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1_H2_R1
