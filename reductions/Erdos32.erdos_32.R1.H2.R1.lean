import OMAReductions.R_Erdos32_erdos_32_R1

/-!
# Sparse shifts from Fibonacci and Catalan numbers

We use the congruence obstruction behind Henriksson's conditional approach to
Erdős 32. The progression 208641 modulo 312018 comes from *Arithmetic Progressions
not Containing Numbers of the Form p + Fn* (doi:10.1080/00150517.2025.2475883).
The obstruction is verified below over one Fibonacci period.

The Hou–Zeng conjecture would imply H1, but we only require bounded gaps between
represented terms of this single progression. H2 concerns only divisibility of
Catalan numbers. It is amenable to counting carries in the central binomial
coefficient, one prime divisor of 312018 at a time.

Translate each target down by the minimum allowed shift and then by a bounded
remainder to reach a represented term. The obstruction forces a Catalan index
from the density-zero set. Counting the possible remainders and both indices
gives the required size bound and leaves no exceptions, even without parity.
-/

namespace OMA.R_Erdos32_erdos_32_R1_H2_R1

open Filter Finset

/-- Bounded gaps along one progression for prime–Fibonacci–Catalan sums. -/
def H1 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, m ≤ n ∧ n < m + D ∧ m % 312018 = 208641 ∧
      ∃ p i k : ℕ, p.Prime ∧ m = p + Nat.fib i + catalan k

/-- Almost every Catalan number is divisible by the fixed squarefree modulus. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop,
    (((range t).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)).card : ℝ) ≤ δ * t

/-- Doubling in two Fibonacci steps. -/
lemma fib_growth (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Nat.fib_add_two, pow_succ]
    have := @Nat.fib_le_fib_succ (2 * k + 1)
    omega

/-- The two end terms of the Catalan convolution suffice for exponential growth. -/
lemma catalan_growth (k : ℕ) : 2 ^ k ≤ catalan (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : ({(0, k + 1), (k + 1, 0)} : Finset (ℕ × ℕ)) ⊆
        Finset.HasAntidiagonal.antidiagonal (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have h := Finset.sum_le_sum_of_subset
      (f := fun x : ℕ × ℕ => catalan x.1 * catalan x.2) hsub
    rw [Finset.sum_pair (by simp)] at h
    simp only [catalan_zero, one_mul, mul_one] at h
    rw [pow_succ, catalan_succ' (k + 1)]
    exact le_trans (by rw [mul_two]; exact Nat.add_le_add ih ih) h

set_option maxRecDepth 4096 in
lemma fib_period (i : ℕ) :
    Nat.fib (i + 144) % 312018 = Nat.fib i % 312018 ∧
    Nat.fib (i + 144 + 1) % 312018 = Nat.fib (i + 1) % 312018 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change Nat.fib (i + 144 + 2) % 312018 = Nat.fib (i + 2) % 312018
    rw [Nat.fib_add_two, Nat.fib_add_two (n := i), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]

lemma fib_reduce (i : ℕ) : Nat.fib i % 312018 = Nat.fib (i % 144) % 312018 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 144
    · rw [Nat.mod_eq_of_lt hi]
    · have hp := (fib_period (i - 144)).1
      rw [Nat.sub_add_cancel (by omega : 144 ≤ i)] at hp
      exact hp.trans ((ih (i - 144) (by omega)).trans (by rw [Nat.mod_eq_sub_mod (by omega : 144 ≤ i)]))

-- The required prime residue has a proper nontrivial common divisor with the
-- modulus. The strict upper bound also rules out primes dividing the modulus.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma residue_check : ∀ i : Fin 144,
    let r := (520659 - Nat.fib i % 312018) % 312018
    1 < Nat.gcd r 312018 ∧ Nat.gcd r 312018 < r := by
  decide +kernel

lemma catalan_exception (p i k : ℕ) (hp : p.Prime)
    (h : (p + Nat.fib i + catalan k) % 312018 = 208641) :
    ¬ 312018 ∣ catalan k := by
  intro hd
  have hc := Nat.dvd_iff_mod_eq_zero.mp hd
  have hr : p % 312018 = (520659 - Nat.fib (i % 144) % 312018) % 312018 := by
    rw [← fib_reduce]
    omega
  have hg := residue_check ⟨i % 144, Nat.mod_lt _ (by decide)⟩
  change 1 < Nat.gcd ((520659 - Nat.fib (i % 144) % 312018) % 312018) 312018 ∧
    Nat.gcd ((520659 - Nat.fib (i % 144) % 312018) % 312018) 312018 <
      (520659 - Nat.fib (i % 144) % 312018) % 312018 at hg
  rw [← hr, ← Nat.gcd_rec, Nat.gcd_comm] at hg
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p 312018) with h1 | h2
  · exact (ne_of_gt hg.1) h1
  · exact (ne_of_lt (hg.2.trans_le (Nat.mod_le _ _))) h2

lemma index_bounds (u i k : ℕ) (hu : 0 < u)
    (hf : Nat.fib i < 2 ^ (4 * u)) (hc : catalan k < 2 ^ (4 * u)) :
    i < 10 * u ∧ k < 10 * u := by
  constructor
  · by_contra! hi
    exact hf.not_ge ((fib_growth (4 * u)).trans (Nat.fib_mono (by omega)))
  · cases k with
    | zero => omega
    | succ k =>
      by_contra! hk
      exact hc.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 * u ≤ k)).trans
        (catalan_growth k))

/-- Finite covering lemma. The bounded gap costs a factor of D, independently
of both the translation L and the logarithmic scale u. -/
lemma cover (D N L u : ℕ) (hu : 0 < u)
    (hrep : ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ n < m + D ∧ m % 312018 = 208641 ∧
        ∃ p i k : ℕ, p.Prime ∧ m = p + Nat.fib i + catalan k) :
    ∃ B : Finset ℕ,
      (∀ a ∈ B, L ≤ a) ∧
      B.card ≤ D * (10 * u * ((range (10 * u)).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)).card) ∧
      ∀ n : ℕ, L + N ≤ n → n < 2 ^ (4 * u) →
        ∃ p : ℕ, p.Prime ∧ ∃ a ∈ B, n = p + a := by
  let K := (range (10 * u)).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)
  let S := range D ×ˢ (range (10 * u) ×ˢ K)
  let shift := fun x : ℕ × ℕ × ℕ => L + x.1 + Nat.fib x.2.1 + catalan x.2.2
  refine ⟨S.image shift, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    dsimp [shift]
    omega
  · exact card_image_le.trans (by simp only [S, K, card_product, card_range, le_refl])
  · intro n hlo hhi
    obtain ⟨m, hm, hgap, hmod, p, i, k, hp, heq⟩ := hrep (n - L) (by omega)
    have hk := catalan_exception p i k hp (heq ▸ hmod)
    obtain ⟨hi, hki⟩ := index_bounds u i k hu (by omega) (by omega)
    refine ⟨p, hp, shift (n - L - m, i, k), mem_image.mpr ⟨_, ?_, rfl⟩, ?_⟩
    · exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_product.mpr
        ⟨mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hki, hk⟩⟩⟩
    · dsimp [shift]
      omega

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R1.H2 := by
  classical
  rintro ⟨D, hD, hrep⟩ hd ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrep
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hd (ε / (D * 100)) (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop T] with j hjN hjT
  let u : ℕ := 2 ^ j
  have hu : 0 < u := Nat.two_pow_pos _
  have hju : j < u := Nat.lt_two_pow_self
  have huL : u < 2 ^ u := Nat.lt_two_pow_self
  obtain ⟨B, hmin, hcard, hcov⟩ := cover D N (2 ^ u) u hu hN
  refine ⟨B, hmin, ?_, ?_⟩
  · have hsmall := hT (10 * u) (by omega)
    push_cast at hsmall
    change (B.card : ℝ) ≤ ε * (u : ℝ) ^ 2
    calc
      (B.card : ℝ) ≤ (D : ℝ) * (10 * (u : ℝ) *
          (((range (10 * u)).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)).card : ℝ)) := by
        exact_mod_cast hcard
      _ ≤ (D : ℝ) * (10 * (u : ℝ) * (ε / ((D : ℝ) * 100) * (10 * u))) := by
        gcongr
      _ = ε * (u : ℝ) ^ 2 := by
        have hD' : (D : ℝ) ≠ 0 := by positivity
        field_simp
        <;> ring
  · have hlo : 2 ^ u + N ≤ 2 ^ (2 ^ (j + 1)) := by
      rw [pow_succ, mul_two, pow_add]
      change 2 ^ u + N ≤ 2 ^ u * 2 ^ u
      nlinarith
    have hhi : (2 : ℕ) ^ (2 ^ (j + 2)) = 2 ^ (4 * u) := by
      rw [pow_add, mul_comm (2 ^ j)]
      rfl
    rw [Finset.filter_eq_empty_iff.mpr (by
      intro n hn hbad
      obtain ⟨hl, hh⟩ := mem_Ico.mp hn
      exact hbad.2 (hcov n (hlo.trans hl) (hh.trans_eq hhi)))]
    simp only [card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos32_erdos_32_R1_H2_R1
