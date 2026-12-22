import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1

-- Reduction OeisA7468.conjecture.R1.H2.R1.H2.R2 of step OeisA7468.conjecture.R1.H2.R1.H2
-- Credit: @Sovexe

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R2

open OeisA7468

/-- A prime above the square root of the shifted quarter-sum leaves
only one possible consecutive pair. Test its cofactor directly. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 1 → a n % 8 = 1 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    let q := 2 * (a n / 8)
    ∀ p : ℕ, p.Prime → p ∣ q → q < p * p → q / p + 1 ≠ p

/-- For smooth shifted quarter-sums only, bound the gap between
complementary coprime divisors. One can search by assigning entire
prime powers to the two sides, ignoring all other divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 1 → a n % 8 = 1 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    let q := 2 * (a n / 8)
    (∀ p : ℕ, p.Prime → p ∣ q → p * p ≤ q) →
    ∀ d e : ℕ, d * e = q → d.Coprime e → d < e → d + 2 ≤ e

lemma large_prime {t p : ℕ} (ht : 0 < t) (hp : Nat.Prime p)
    (hd : p ∣ t * (t + 1)) (hl : t * (t + 1) < p * p) : t + 1 = p := by
  have hlt : t < p := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul h (by omega))
  rcases hp.dvd_mul.mp hd with h | h
  · exact (hlt.not_ge (Nat.le_of_dvd ht h)).elim
  · have := Nat.le_of_dvd (by omega : 0 < t + 1) h
    omega

lemma positive_row (n : ℕ) (hn : 100 < n) : 8 ≤ a n := by
  unfold a
  calc
    8 ≤ ∑ _i ∈ Finset.range n, (2 : ℕ) := by simp; omega
    _ ≤ _ := Finset.sum_le_sum fun i _ => (Nat.prime_nth_prime _).two_le

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1_H2_R1.H2 := by
  intro hlarge hsmooth n hn hodd h8 hr t heq
  have ht : 0 < t := by
    have := positive_row n hn
    by_contra! hz
    have hzero : t = 0 := by omega
    rw [hzero, zero_mul] at heq
    omega
  by_cases h : ∀ p : ℕ, p.Prime → p ∣ 2 * (a n / 8) → p * p ≤ 2 * (a n / 8)
  · have := hsmooth n hn hodd h8 hr h t (t + 1) heq (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)) (by omega)
    omega
  · push Not at h
    obtain ⟨p, hp, hd, hl⟩ := h
    apply hlarge n hn hodd h8 hr p hp hd hl
    rw [← heq] at hd hl ⊢
    have hp' := large_prime ht hp hd hl
    rw [hp', Nat.mul_div_cancel _ hp.pos]
    exact hp'

end OMA.R_OeisA7468_conjecture_R1_H2_R1_H2_R2
