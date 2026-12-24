import OMAStatements.S_oeis_a063869
import Mathlib
namespace OMA.P063869

open ArithmeticFunction Finset

lemma P (p : ℕ) (h : p % 2 = 1) : ∀ n, (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, h, one_pow]; omega

lemma K (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm : sigma 1 (p ^ k) = 3 ^ m) : p = 2 ∧ k = 1 := by
  rw [sigma_one_apply_prime_pow hp] at hm
  have g := geom_sum_mul_add (p - 1) (k + 1)
  rw [show p - 1 + 1 = p from Nat.sub_add_cancel hp.pos, hm] at g
  have s : k + 2 ≤ 3 ^ m := by
    rw [← hm, sum_range_succ]
    have h1 : k ≤ ∑ i ∈ range k, p ^ i := by
      simpa using card_nsmul_le_sum (range k) (fun i => p ^ i) 1 fun i _ => Nat.one_le_pow _ _ hp.pos
    have h2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    omega
  rcases hp.eq_two_or_odd with rfl | h
  · refine ⟨rfl, ?_⟩
    by_contra hk1
    have : 2 ^ (k + 1) % 8 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, k + 1 = j + 3 := ⟨k - 2, by omega⟩
      rw [hj, pow_add]
      norm_num [Nat.mul_mod_left]
    have t : ∀ m : ℕ, 3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
      intro m
      induction m with
      | zero => left; rfl
      | succ m ih => rw [pow_succ]; omega
    rw [show (2 : ℕ) - 1 = 1 from rfl, mul_one] at g
    have := t m
    omega
  · exfalso
    have a := P p h (k + 1)
    rw [hm] at a
    have b : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at s <;> omega
    have z : 3 ^ m * (p - 1) % 3 = 0 := by
      rw [Nat.mul_mod, Nat.pow_mod]
      simp [m0]
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with c | c | c
    · have : p ^ (k + 1) % 3 = 0 := by rw [Nat.pow_mod, c]; simp
      omega
    · have hl := padicValNat.pow_sub_pow (p := 3) (by decide) (x := p) (y := 1)
        hp.one_lt (by omega) (by omega) (n := k + 1) (by omega)
      have u : 3 ^ m ≠ 0 := by positivity
      have v : p - 1 ≠ 0 := by have := hp.two_le; omega
      rw [one_pow, show p ^ (k + 1) - 1 = 3 ^ m * (p - 1) by omega, padicValNat.mul u v,
        padicValNat.prime_pow] at hl
      have d : 3 ^ m ∣ k + 1 := by
        rw [show m = padicValNat 3 (k + 1) by omega]
        exact pow_padicValNat_dvd
      have := Nat.le_of_dvd (by omega) d
      omega
    · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      have : p ^ (k + 1) % 3 = 2 := by
        rw [hj, Nat.pow_mod, c, pow_succ, pow_mul]
        norm_num [Nat.mul_mod, Nat.pow_mod]
      omega

end OMA.P063869

open OMA.P063869 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a063869.main := by
  rintro ⟨x, n, hn, hx⟩
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [ArithmeticFunction.map_zero] at hx
    exact absurd hx.symm (by positivity)
  have hf : ∀ p, p.Prime → p ∣ x → p = 2 ∧ x.factorization p = 1 := by
    intro p hp hpx
    have hk : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization h0).mp hpx
    have hs : sigma 1 x = sigma 1 (p ^ x.factorization p) * sigma 1 (x / p ^ x.factorization p) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self x p]
      exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp h0).pow_left _)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (hx ▸ hs ▸ dvd_mul_right _ _ : sigma 1 (p ^ x.factorization p) ∣ 3 ^ n)
    exact K p _ m hp hk hm
  have h2 : x ∣ 2 := by
    rw [← Nat.factorization_le_iff_dvd h0 (by norm_num), Finsupp.le_def]
    intro p
    by_cases h : p.Prime ∧ p ∣ x
    · obtain ⟨rfl, h1⟩ := hf p h.1 h.2
      rw [h1, Nat.Prime.factorization_self Nat.prime_two]
    · rw [(Nat.factorization_eq_zero_iff _ _).2 (by tauto)]
      exact Nat.zero_le _
  have h9 : 9 ≤ 3 ^ n := (Nat.pow_le_pow_right (by norm_num) hn : 3 ^ 2 ≤ _)
  have := Nat.le_of_dvd (by norm_num) h2
  interval_cases x
  · exact h0 rfl
  · rw [isMultiplicative_sigma.map_one] at hx
    omega
  · have h2 := sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simp at h2
    omega
