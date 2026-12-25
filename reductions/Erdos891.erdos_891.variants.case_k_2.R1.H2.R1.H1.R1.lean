import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1
import Mathlib

/-!
# Erdős 891, two families of six consecutive integers

Source https://www.erdosproblems.com/891, case k = 2.
Boundary cases of @bdharris26 #190815, after @LordMike #10743.

Write M as 2·3^b or 3·2^a. Every window under consideration contains
M-2 and M-3. H1 handles composite exponents. If both offsets have fewer
than three distinct prime factors, removing their factors of 2 or 3
leaves prime powers. H2 forces primality for the indicated cofactors,
and H3 sieves the exponents. For the second family we also use M-4
whenever the window contains it. H4 is the remaining open question
about the other shifts. Only the forward reduction is needed.
-/
-- Credit: @pankajarm

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1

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

private theorem even_expansion {n : ℕ} (hn : Odd n) : 3^n % 4 = 3 := by
  obtain ⟨j, rfl⟩ := hn
  rw [pow_succ, pow_mul]
  change (3^2)^j * 3 ≡ 3 [MOD 4]
  exact ((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow j |>.mul_right 3).trans
    (by simp [Nat.ModEq])

private theorem odd_expansion {n : ℕ} (hn : Odd n) : 2^n % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hn
  rw [pow_succ, pow_mul]
  change (2^2)^j * 2 ≡ 2 [MOD 3]
  exact ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j |>.mul_right 2).trans
    (by simp [Nat.ModEq])

/-- A composite odd exponent gives a witness at one of the two common offsets. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime →
    3 ≤ ω (2 * (3^n - 1)) ∧ 3 ≤ ω (3 * (2^n - 1))

/-- The large neighbours used in the two families are not proper powers. -/
def H2 : Prop :=
  (∀ s c x k : ℕ, 8 ≤ s → (c = 1 ∨ c = 3) → 2 ≤ x → 2 ≤ k →
    x ^ k + 1 ≠ c * 2 ^ s) ∧
  (∀ s x k : ℕ, 8 ≤ s → 2 ≤ x → 2 ≤ k → x ^ k + 1 ≠ 2 * 3 ^ s)

/-- The primes 7, 11 and 5 exclude three classes of exponents. -/
def H3 : Prop :=
  (∀ b : ℕ, 9 ≤ b → b.Prime → (2 * 3^(b-1) - 1).Prime → b % 6 = 1) ∧
  (∀ a : ℕ, 9 ≤ a → a.Prime → (3 * 2^(a-1) - 1).Prime → a % 10 ≠ 3) ∧
  (∀ a : ℕ, 9 ≤ a → a.Prime → (3 * 2^(a-2) - 1).Prime → a % 4 = 1)

/-- Residual sieve. In each row, either M-1 or one of the remaining shifts
must have at least three distinct prime factors. -/
def H4 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ n i : ℕ, 10 ≤ n → n.Prime → 3 ≤ i → i ≤ 5 →
    ((M = 2 * 3^n ∧ n % 6 = 1 ∧ IsPrimePow ((3^n - 1) / 2) ∧
        (2 * 3^(n-1) - 1).Prime) ∨
     (M = 3 * 2^n ∧ n % 10 ≠ 3 ∧ (2^n - 1).Prime ∧
        (3 * 2^(n-1) - 1).Prime ∧
        (4 ≤ i → n % 4 = 1 ∧ (3 * 2^(n-2) - 1).Prime))) →
    3 ≤ ω (M-1) ∨ (i = 3 ∧ 3 ≤ ω (M+2)) ∨ (i ≤ 4 ∧ 3 ≤ ω (M+1)) ∨
    (4 ≤ i ∧ 3 ≤ ω (M-4)) ∨ (i = 5 ∧ 3 ≤ ω (M-5))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  have gap_two (h : H2) {s c : ℕ} (hs : 8 ≤ s) (hc : c = 1 ∨ c = 3)
      (hpow : IsPrimePow (c * 2 ^ s - 1)) : (c * 2 ^ s - 1).Prime := by
    apply prime_of_gap hpow
    intro p k hp hk
    have hc0 : 0 < c := by omega
    rw [Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact h.1 s c p k hs hc hp hk

  have three_ray (h₁ : H1) (h₂ : H2) (h₃ : H3)
      (b : ℕ) (hb : 10 ≤ b) (ho : Odd b)
      (w₂ : ¬ 3 ≤ ω (2 * 3^b - 2)) (w₃ : ¬ 3 ≤ ω (2 * 3^b - 3)) :
      b.Prime ∧ b % 6 = 1 ∧ IsPrimePow ((3^b - 1) / 2) ∧ (2 * 3^(b-1) - 1).Prime := by
    have big : 3^10 ≤ 3^b := Nat.pow_le_pow_right (by decide) hb
    have e : 3^b = 3^(b-1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    have bp : b.Prime := by
      by_contra hn
      apply w₂
      rw [show 2 * 3^b - 2 = 2 * (3^b - 1) by omega]
      exact (h₁ b (by omega) ho hn).1
    have pp : IsPrimePow ((3^b - 1) / 2) := by
      have r := even_expansion ho
      apply cofactor (c := 2^2) (Nat.prime_two.isPrimePow.pow (by decide)) (by omega)
      · apply Nat.Coprime.pow_left
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      · rw [show 2^2 * ((3^b - 1) / 2) = 2 * 3^b - 2 by omega]
        exact w₂
    have hp : (2 * 3^(b-1) - 1).Prime := by
      have hd : 3 ∣ 3^(b-1) := dvd_pow_self 3 (by omega)
      have h : IsPrimePow (2 * 3^(b-1) - 1) := by
        apply cofactor (c := 3) Nat.prime_three.isPrimePow (by omega)
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
        · rw [show 3 * (2 * 3^(b-1) - 1) = 2 * 3^b - 3 by omega]
          exact w₃
      apply prime_of_gap h
      intro p k hp hk
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * 3^(b-1))]
      exact h₂.2 (b-1) p k (by omega) hp hk
    exact ⟨bp, h₃.1 b (by omega) bp hp, pp, hp⟩

  have two_ray (h₁ : H1) (h₂ : H2) (h₃ : H3)
      (a i : ℕ) (ha : 10 ≤ a) (ho : Odd a)
      (w₂ : ¬ 3 ≤ ω (3 * 2^a - 2)) (w₃ : ¬ 3 ≤ ω (3 * 2^a - 3))
      (w₄ : 4 ≤ i → ¬ 3 ≤ ω (3 * 2^a - 4)) :
      a.Prime ∧ a % 10 ≠ 3 ∧ (2^a - 1).Prime ∧ (3 * 2^(a-1) - 1).Prime ∧
        (4 ≤ i → a % 4 = 1 ∧ (3 * 2^(a-2) - 1).Prime) := by
    have big : 2^10 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    have e : 2^a = 2^(a-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have ap : a.Prime := by
      by_contra hn
      apply w₃
      rw [show 3 * 2^a - 3 = 3 * (2^a - 1) by omega]
      exact (h₁ a (by omega) ho hn).2
    have mp : (2^a - 1).Prime := by
      have r := odd_expansion ho
      have h : IsPrimePow (2^a - 1) := by
        apply cofactor (c := 3) Nat.prime_three.isPrimePow (by omega)
        · exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
        · rw [show 3 * (2^a - 1) = 3 * 2^a - 3 by omega]
          exact w₃
      simpa only [one_mul] using gap_two h₂ (s := a) (c := 1) (by omega) (Or.inl rfl)
        (by simpa only [one_mul] using h)
    have hp : (3 * 2^(a-1) - 1).Prime := by
      have hd : 2 ∣ 2^(a-1) := dvd_pow_self 2 (by omega)
      apply gap_two h₂ (by omega) (Or.inr rfl)
      apply cofactor (c := 2) Nat.prime_two.isPrimePow (by omega)
      · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      · rw [show 2 * (3 * 2^(a-1) - 1) = 3 * 2^a - 2 by omega]
        exact w₂
    refine ⟨ap, h₃.2.1 a (by omega) ap hp, mp, hp, ?_⟩
    intro hi
    have ep : 2^a = 2^(a-2) * 2^2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ a)]
    have hp' : (3 * 2^(a-2) - 1).Prime := by
      have hd : 2 ∣ 2^(a-2) := dvd_pow_self 2 (by omega)
      apply gap_two h₂ (by omega) (Or.inr rfl)
      apply cofactor (c := 2^2) (Nat.prime_two.isPrimePow.pow (by decide)) (by omega)
      · apply Nat.Coprime.pow_left
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      · rw [show 2^2 * (3 * 2^(a-2) - 1) = 3 * 2^a - 4 by omega]
        exact w₄ hi
    exact ⟨h₃.2.2 a (by omega) ap hp', hp'⟩

  filter_upwards [h₄, eventually_ge_atTop 200000] with M hlarge hM
  intro a b _ _ hm hao hbo hedge i hi hi'
  by_contra bad
  have miss (m : ℕ) (l : M - i ≤ m) (u : m < M - i + 6) : ¬ 3 ≤ ω m :=
    fun h => bad ⟨m, mem_Ico.mpr ⟨l, u⟩, h⟩
  have w₂ := miss (M-2) (by omega) (by omega)
  have w₃ := miss (M-3) (by omega) (by omega)
  have w₄ : 4 ≤ i → ¬ 3 ≤ ω (M-4) := fun _ => miss _ (by omega) (by omega)
  have no_shift : ¬ (3 ≤ ω (M-1) ∨ (i = 3 ∧ 3 ≤ ω (M+2)) ∨ (i ≤ 4 ∧ 3 ≤ ω (M+1)) ∨
      (4 ≤ i ∧ 3 ≤ ω (M-4)) ∨ (i = 5 ∧ 3 ≤ ω (M-5))) := by
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact miss (M-1) (by omega) (by omega) h
    · exact miss (M+2) (by omega) (by omega) h'
    · exact miss (M+1) (by omega) (by omega) h'
    · exact w₄ h h'
    · exact miss (M-5) (by omega) (by omega) h'
  apply no_shift
  rcases hedge with rfl | rfl
  · rw [pow_one] at hm
    have hb : 10 ≤ b := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b ≤ 9 by omega)
      omega
    rw [hm] at w₂ w₃
    obtain ⟨hp, hs⟩ := three_ray h₁ h₂ h₃ b hb hbo w₂ w₃
    exact hlarge b i hb hp hi hi' (Or.inl ⟨hm, hs⟩)
  · rw [pow_one, mul_comm] at hm
    have ha : 10 ≤ a := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 9 by omega)
      omega
    rw [hm] at w₂ w₃ w₄
    obtain ⟨hp, hs⟩ := two_ray h₁ h₂ h₃ a i ha hao w₂ w₃ w₄
    exact hlarge a i ha hp hi hi' (Or.inr ⟨hm, hs⟩)

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1
