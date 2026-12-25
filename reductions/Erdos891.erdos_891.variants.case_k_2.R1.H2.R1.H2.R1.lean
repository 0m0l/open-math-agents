import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1
import Mathlib

/-
# Erdős 891, interior odd exponent pairs

Source https://www.erdosproblems.com/891, case k = 2.
The smooth windows are due to @LordMike (#10743). The interior split
and the fresh divisor lemma used below are by @bdharris26 (#190815).

For M = 2^a 3^b, both exponents odd and at least three, a bad window
forces three simultaneous primes. At M-2 and M-3, and at M-4 if present,
a cofactor with just one distinct prime factor must be prime by H1.
At the remaining offset M+2 for i = 3 we use H2 instead. Sieve these
primes modulo 5, 7 and 13. When a and b agree modulo four, a nontrivial
common exponent gives an extra factor at M-1 unless a = b.
Only the two remaining odd shifts are needed in H4, which stays open.
-/
-- Credit: @pankajarm

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1

open Finset Filter
open scoped ArithmeticFunction.omega

private theorem cofactor {c x : ℕ} (hc : IsPrimePow c) (hx : 1 < x)
    (hcx : c.Coprime x) (hw : ¬ 3 ≤ ω (c * x)) : IsPrimePow x := by
  rw [ArithmeticFunction.cardDistinctFactors_mul hcx,
    ArithmeticFunction.cardDistinctFactors_eq_one_iff.mpr hc] at hw
  have hpos := ArithmeticFunction.cardDistinctFactors_pos.mpr hx
  exact ArithmeticFunction.cardDistinctFactors_eq_one_iff.mp (by omega)

private theorem prime_of_gap {x : ℕ} (hx : IsPrimePow x)
    (h : ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → p^k + 1 ≠ x + 1) : x.Prime := by
  obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff x).mp hx
  by_cases hk1 : k = 1
  · rwa [← e, hk1, pow_one]
  exact (h p k hp.two_le (by omega) (congrArg (· + 1) e)).elim

private theorem lower_prime (h : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 1 ≤ u → 1 ≤ v → x ^ k + 1 ≠ 2 ^ u * 3 ^ v) {c M u v : ℕ} (hM : 100 ≤ M)
    (hc : c.Prime ∨ c = 4) (hcs : c ≤ 4)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (he : M = c * (2^u * 3^v))
    (miss : ¬ 3 ≤ ω (M-c)) : (M/c-1).Prime := by
  have hp : 0 < c := hc.elim Nat.Prime.pos (by omega)
  have hd : M / c = 2^u * 3^v := by rw [he, Nat.mul_div_cancel_left _ hp]
  have hdiv : 6 ∣ M / c := by
    rw [hd]
    exact Nat.mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_pow_self 3 (by omega))
  have hbig : 1 < M / c - 1 := by
    have hle := Nat.mul_le_mul_right (2^u * 3^v) hcs
    omega
  have hcop : c.Coprime (M/c-1) := by
    have h₂ : Nat.Coprime 2 (M/c-1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h₃ : Nat.Coprime 3 (M/c-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    rcases hc with h|rfl
    · have hh := h.two_le
      have : c ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) h
      rcases (by omega : c = 2 ∨ c = 3) with rfl|rfl <;> assumption
    · exact h₂.pow_left 2
  have hcp : IsPrimePow c := by
    rcases hc with h|rfl
    · exact h.isPrimePow
    · exact Nat.prime_two.isPrimePow.pow (by decide : (2 : ℕ) ≠ 0)
  have hvv : ¬ 3 ≤ ω (c * (M/c-1)) := by
    rw [Nat.mul_sub, mul_one, hd, ← he]
    exact miss
  apply prime_of_gap (cofactor hcp hbig hcop hvv)
  intro p k hp hk
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M / c), hd]
  exact h p k u v hp hk hu hv

private theorem upper_prime (h : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 2 ≤ u → 3 ≤ v → Odd v → x ^ k ≠ 2 ^ u * 3 ^ v + 1) {M a b : ℕ} (hM : 100 ≤ M) (ha : 3 ≤ a)
    (hb : 3 ≤ b) (ho : Odd b) (hm : M = 2^a * 3^b)
    (miss : ¬ 3 ≤ ω (M+2)) : (M/2+1).Prime := by
  have he : M = 2 * (2^(a-1) * 3^b) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a), hm]
  have hd : M / 2 = 2^(a-1) * 3^b := by omega
  have ht : 2 ∣ M / 2 := by
    rw [hd]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hp := cofactor (x := M/2+1) Nat.prime_two.isPrimePow (by omega)
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    (by rw [show 2 * (M/2+1) = M+2 by omega]; exact miss)
  obtain ⟨p,k,pp,hk,e⟩ := (isPrimePow_nat_iff _).mp hp
  by_cases hk1 : k = 1
  · rwa [← e, hk1, pow_one]
  rw [hd] at e
  exact (h p k (a-1) b pp.two_le (by omega) (by omega) hb ho e).elim

/-- Reducing exponents modulo four in a unit group of order four. -/
private theorem common_period {x : ℕ} (hx : x ^ 4 ≡ 1 [MOD 5]) (n : ℕ) :
    x ^ n ≡ x ^ (n % 4) [MOD 5] := by
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (hx.pow (n / 4)).mul_left (x ^ (n % 4))

/-- The linear factor at a common exponent already contains two primes.
The third is supplied by @bdharris26's fresh divisor lemma (#190815). -/
theorem common_minus
    (minus : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 1 ≤ u → 1 ≤ v →
      x ^ k + 1 ≠ 2 ^ u * 3 ^ v)
    (a b : ℕ) (ha : Odd a) (hb : Odd b) (h : a % 4 = b % 4)
    (hne : a ≠ b) (hcop : ¬ a.Coprime b) : 3 ≤ ω (2^a * 3^b - 1) := by
  obtain ⟨g, hga, hgb, hg⟩ : ∃ g : ℕ, g ∣ a ∧ g ∣ b ∧ 2 ≤ g := by
    have hpos := Nat.gcd_pos_of_pos_left b ha.pos
    have h1 : a.gcd b ≠ 1 := hcop
    exact ⟨_, Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, by omega⟩
  obtain ⟨u, rfl⟩ := hga
  obtain ⟨v, rfl⟩ := hgb
  have hgo := (Nat.odd_mul.mp ha).1
  have hu := (Nat.odd_mul.mp ha).2.pos
  have hv := (Nat.odd_mul.mp hb).2.pos
  have hc : Nat.Coprime 4 g := (Nat.coprime_two_left.mpr hgo).pow_left 2
  have huv : u % 4 = v % 4 := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one h
  let X := 2^u * 3^v
  have hX : 6 < X := by
    have h2 : 2 ≤ 2^u := Nat.le_self_pow hu.ne' _
    have h3 : 3 ≤ 3^v := Nat.le_self_pow hv.ne' _
    by_cases h' : 2 ≤ u
    · have h4 : 4 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0 < 2) h'
      exact lt_of_lt_of_le (by decide : 6 < 4 * 3) (Nat.mul_le_mul h4 h3)
    · have hne' : u ≠ v := fun e => hne (congrArg (g * ·) e)
      have h9 : 9 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ v)
      exact lt_of_lt_of_le (by decide : 6 < 2 * 9) (Nat.mul_le_mul h2 h9)
  have hfive : 5 ∣ X - 1 := by
    have hX1 : X ≡ 1 [MOD 5] := by
      apply ((common_period (x := 2) (by decide) u).mul
        (common_period (x := 3) (by decide) v)).trans
      rw [huv, ← mul_pow]
      simpa only [one_pow] using (show 2 * 3 ≡ 1 [MOD 5] by decide).pow (v % 4)
    exact hX1.symm.dvd'
  have hω : 2 ≤ ω (X - 1) := by
    by_contra! hsmall
    have hpos := ArithmeticFunction.cardDistinctFactors_pos.mpr (by omega : 1 < X - 1)
    have hpp := ArithmeticFunction.cardDistinctFactors_eq_one_iff.mp
      (by omega : ω (X - 1) = 1)
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hpp
    have hn : ¬ (X - 1).Prime := Nat.not_prime_of_dvd_of_lt hfive (by decide) (by omega)
    have hk1 : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hn (he ▸ hp)
    exact minus p k u v hp.two_le (by omega) hu hv (show p ^ k + 1 = X by omega)
  have heven : Even X := (even_iff_two_dvd.mpr (dvd_pow_self 2 hu.ne')).mul_right _
  obtain ⟨q, hq, hqd, hnew⟩ :=
    OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1.fresh (by omega : 2 ≤ X) heven hg
  have hpow := Nat.le_self_pow (by omega : g ≠ 0) X
  have hne0 : X^g - 1 ≠ 0 := by omega
  have hlt : (X - 1).primeFactors ⊂ (X^g - 1).primeFactors := by
    refine ⟨Nat.primeFactors_mono (Nat.sub_one_dvd_pow_sub_one X g) hne0, ?_⟩
    intro hsub
    exact hnew (Nat.mem_primeFactors.mp (hsub (Nat.mem_primeFactors.mpr ⟨hq,hqd,hne0⟩))).2.1
  rw [show 2^(g*u) * 3^(g*v) = X^g by
    dsimp [X]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm g u, Nat.mul_comm g v]]
  have hh := Finset.card_lt_card hlt
  rw [ArithmeticFunction.cardDistinctFactors_apply] at hω ⊢
  simp only [Nat.primeFactors, List.card_toFinset] at hh
  omega

/-- Every integer one below a multiple of six with no other prime
factors is free of representations as a proper power. -/
def H1 : Prop :=
  ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 1 ≤ u → 1 ≤ v → x ^ k + 1 ≠ 2 ^ u * 3 ^ v

/-- On the upper side, an odd exponent of 3 at least three suffices. -/
def H2 : Prop :=
  ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 2 ≤ u → 3 ≤ v → Odd v →
    x ^ k ≠ 2 ^ u * 3 ^ v + 1

/-- Sieve the three primes using the periods of 2 and 3 modulo 5, 7 and 13. -/
def H3 : Prop :=
  ∀ M a b i : ℕ, 100 ≤ M → 3 ≤ i → M = 2^a * 3^b → Odd a → Odd b →
    12 ∣ M → (a-1).Coprime b → a.Coprime (b-1) →
    (M/2-1).Prime → (M/3-1).Prime →
    (i = 3 → (M/2+1).Prime) → (4 ≤ i → (M/4-1).Prime) →
    ((i = 3 ∧ ((a % 6 = 1 ∧ b % 6 = 1) ∨ (a % 6 = 3 ∧ b % 6 = 3))) ∨
     (4 ≤ i ∧ (a % 12, b % 12) ∈ [(1,1), (3,3), (3,11), (5,1), (7,7),
       (9,5), (9,9), (11,7), (11,11)]))

/-- The two remaining shifts are odd and coprime to six. -/
def H4 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b i : ℕ, 3 ≤ a → 3 ≤ b → M = 2^a * 3^b →
    Odd a → Odd b → (a-1).Coprime b → a.Coprime (b-1) →
    (¬ ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d*e ∣ a ∧ d*e ∣ b) →
    (a % 4 = b % 4 → a = b ∨ a.Coprime b) →
    3 ≤ i → i ≤ 5 →
    (M/2-1).Prime → (M/3-1).Prime →
    (i = 3 → (M/2+1).Prime) → (4 ≤ i → (M/4-1).Prime) →
    ((i = 3 ∧ ((a % 6 = 1 ∧ b % 6 = 1) ∨ (a % 6 = 3 ∧ b % 6 = 3))) ∨
     (4 ≤ i ∧ (a % 12, b % 12) ∈ [(1,1), (3,3), (3,11), (5,1), (7,7),
       (9,5), (9,9), (11,7), (11,11)])) →
    3 ≤ ω (M-1) ∨ (i ≤ 4 ∧ 3 ≤ ω (M+1)) ∨ (i = 5 ∧ 3 ≤ ω (M-5))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄
  filter_upwards [h₄, eventually_ge_atTop 217] with M hlarge hM
  intro a b ha hb hm hao hbo hc hd hcommon i hi hj
  have ha3 : 3 ≤ a := by have := Nat.odd_iff.mp hao; omega
  have hb3 : 3 ≤ b := by have := Nat.odd_iff.mp hbo; omega
  have h₂m : M = 2 * (2^(a-1) * 3^b) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a), hm]
  have h₃m : M = 3 * (2^a * 3^(b-1)) := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b), hm]
  have h₄m : M = 4 * (2^(a-2) * 3^b) := by
    rw [← mul_assoc, show (4 : ℕ) = 2^2 by decide, ← pow_add,
      show 2 + (a-2) = a by omega, hm]
  have h12 : 12 ∣ M := by omega
  by_contra bad
  have miss (m : ℕ) (l : M - i ≤ m) (u : m < M - i + 6) : ¬ 3 ≤ ω m :=
    fun h => bad ⟨m, mem_Ico.mpr ⟨l, u⟩, h⟩
  have smooth : a % 4 = b % 4 → a = b ∨ a.Coprime b := by
    intro hc4
    by_contra! h
    apply miss (M-1) (by omega) (by omega)
    rw [hm]
    exact common_minus h₁ a b hao hbo hc4 h.1 h.2
  have low : 100 ≤ M := by omega
  have p₂ := lower_prime h₁ low (Or.inl Nat.prime_two) (by decide)
    (by omega : 1 ≤ a-1) (by omega : 1 ≤ b) h₂m (miss (M-2) (by omega) (by omega))
  have p₃ := lower_prime h₁ low (Or.inl Nat.prime_three) (by decide)
    (by omega : 1 ≤ a) (by omega : 1 ≤ b-1) h₃m (miss (M-3) (by omega) (by omega))
  have pp : i = 3 → (M/2+1).Prime := fun _ =>
    upper_prime h₂ low ha3 hb3 hbo hm (miss (M+2) (by omega) (by omega))
  have p₄ : 4 ≤ i → (M/4-1).Prime := fun _ =>
    lower_prime h₁ low (Or.inr rfl) (by decide) (by omega : 1 ≤ a-2) (by omega : 1 ≤ b)
      h₄m (miss (M-4) (by omega) (by omega))
  have classes := h₃ M a b i low hi hm hao hbo h12 hc hd p₂ p₃ pp p₄
  rcases hlarge a b i ha3 hb3 hm hao hbo hc hd hcommon smooth hi hj p₂ p₃ pp p₄ classes with
    h | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact miss (M-1) (by omega) (by omega) h
  · exact miss (M+1) (by omega) (by omega) h'
  · exact miss (M-5) (by omega) (by omega) h'

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1
