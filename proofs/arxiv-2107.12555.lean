import OMAStatements.S_arxiv_2107_12555
import Mathlib

namespace OMA.P_arxiv_2107_12555

theorem sumA (p : ℕ) (hp : p.Prime) (d : ℤ) (m : ℕ) :
    ((p : ℤ) + 1) * ∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℤ) * (d * (p : ℤ) ^ (j - 1)) =
      d * ((p : ℤ) ^ (2 * m) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p := hp.one_lt.le
    push_cast [h1]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    ring

theorem sumB (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℤ) = (p : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p := hp.one_lt.le
    push_cast [h1]
    ring

end OMA.P_arxiv_2107_12555

theorem OMA.P_arxiv_2107_12555.part1 : ∀ (p d : ℕ) (s dd g : ℕ → ℤ), p.Prime →
    (∀ n, 1 ≤ n → s n = (d : ℤ) * (p : ℤ) ^ (n - 1)) →
    (∀ n, 1 ≤ n → dd n = (p : ℤ) ^ (n - 1) * s n -
      ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.totient (p ^ j) : ℤ) * s j) →
    (∀ n, 2 * g n - 2 = (p : ℤ) ^ n * (2 * g 0 - 2) +
      ∑ i ∈ Finset.Icc 1 n, (Nat.totient (p ^ i) : ℤ) * (s i + 1)) →
    g 0 = 0 →
    ∀ n, 1 ≤ n →
      ((p : ℤ) + 1) * dd n = (d : ℤ) * ((p : ℤ) ^ (2 * n - 1) + 1) ∧
      ((p : ℤ) + 1) * (2 * g n - 2) =
        (d : ℤ) * (p : ℤ) ^ (2 * n) - ((p : ℤ) + 1) * (p : ℤ) ^ n - ((p : ℤ) + 1 + d) := by
  intro p d s dd g hp hs hdd hg hg0 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum : ∀ k, ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * s j =
      ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * ((d : ℤ) * (p : ℤ) ^ (j - 1)) := by
    intro k
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j (Finset.mem_Icc.mp hj).1]
  have hsum2 : ∀ k, ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * (s j + 1) =
      ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * ((d : ℤ) * (p : ℤ) ^ (j - 1)) +
        ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) := by
    intro k
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j (Finset.mem_Icc.mp hj).1]
    ring
  constructor
  · rw [hdd _ hn, hs _ hn, Nat.add_sub_cancel, hsum, mul_sub, OMA.P_arxiv_2107_12555.sumA p hp]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ]
    ring
  · have h2 := hg (m + 1)
    rw [hg0, hsum2, OMA.P_arxiv_2107_12555.sumB p hp] at h2
    have h3 := OMA.P_arxiv_2107_12555.sumA p hp (d : ℤ) (m + 1)
    rw [h2]
    linear_combination h3

theorem OMA.P_arxiv_2107_12555.part2 : ∀ (d : ℕ) (dd a : ℕ → ℤ), Odd d →
      (∀ n, 1 ≤ n → 3 * dd n = (d : ℤ) * (2 ^ (2 * n - 1) + 1)) →
      (∀ n, 1 ≤ n → (dd n % 4 = 1 → 4 * a n = dd n - 1) ∧ (dd n % 4 = 3 → 4 * a n = dd n + 1)) →
      ∀ n, 1 < n →
        (d % 4 = 1 → 24 * a n = (d : ℤ) * 2 ^ (2 * n) + 2 * ((d : ℤ) + 3)) ∧
        (d % 4 = 3 → 24 * a n = (d : ℤ) * 2 ^ (2 * n) + 2 * ((d : ℤ) - 3)) := by
  intro d dd a hd hdd ha n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := hdd (m + 2) (by omega)
  have h2 := ha (m + 2) (by omega)
  rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega] at h1
  rw [show 2 * (m + 2) = 2 * m + 4 by omega]
  have e1 : (d : ℤ) * (2 ^ (2 * m + 3) + 1) = 8 * ((d : ℤ) * 4 ^ m) + d := by
    rw [pow_add, pow_mul]; ring
  have e2 : (d : ℤ) * 2 ^ (2 * m + 4) = 16 * ((d : ℤ) * 4 ^ m) := by
    rw [pow_add, pow_mul]; ring
  rw [e1] at h1
  rw [e2]
  generalize (d : ℤ) * 4 ^ m = y at h1 ⊢
  obtain ⟨k, hk⟩ := hd
  subst hk
  push_cast at h1 h2 ⊢
  constructor
  · intro h4
    have : dd (m + 2) % 4 = 3 := by omega
    have := h2.2 this
    omega
  · intro h4
    have : dd (m + 2) % 4 = 1 := by omega
    have := h2.1 this
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_12555.main := ⟨OMA.P_arxiv_2107_12555.part1, OMA.P_arxiv_2107_12555.part2⟩
