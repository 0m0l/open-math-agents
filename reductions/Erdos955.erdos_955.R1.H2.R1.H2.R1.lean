import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1

/-!
# A parity-preserving bounded-output reduction for aliquot sums

Write `s(n)` for the sum of the proper divisors. The sum of `s(n)` over
`n < N` is at most `N²`: for each divisor `d`, the total contribution of
the multiples of `d` is at most `d * (N / d) ≤ N`. Thus the high-output
tail has at most `N / C` members above `C*N`, independently of the sparse
target set.

The parity restriction follows from the divisor-sum parity criterion.
If the squarefree part of `n` has an odd prime factor, its geometric-sum
factor in `σ(n)` is even. Therefore `s(n)` and `n` have the same parity
outside the squares and the twice-squares. These supply at most
`2 * (sqrt N + 1)` exceptional inputs. For the use of this parity
observation in studying aliquot values, see Carl Pomerance,
*The first function and its iterates*, §1,
https://math.dartmouth.edu/~carlp/aliquot.pdf.

The two residuals concern the even-to-even and odd-to-odd fibers,
each with the original lower cutoff and a fixed linear upper cutoff.
-/

open Finset
open scoped Classical ArithmeticFunction.sigma

namespace OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R1

private lemma divisor_contribution (N d : ℕ) :
    ((range N).filter (fun n => d ∈ n.properDivisors)).card * d ≤ N := by
  let D := (range N).filter fun n => d ∈ n.properDivisors
  change D.card * d ≤ N
  have hcard : D.card ≤ N / d := by
    calc
      D.card ≤ (Icc 1 (N / d)).card := by
        apply Finset.card_le_card_of_injOn (fun n : ℕ => n / d)
        · intro n hn
          obtain ⟨hnN, hnd⟩ := Finset.mem_filter.mp (show n ∈ D from hn)
          exact Finset.mem_Icc.mpr
            ⟨(Nat.one_lt_div_of_mem_properDivisors hnd).le,
              Nat.div_le_div_right (Finset.mem_range.mp hnN).le⟩
        · intro n hn k hk hnk
          have hnd := (Nat.mem_properDivisors.mp
            (Finset.mem_filter.mp (show n ∈ D from hn)).2).1
          have hkd := (Nat.mem_properDivisors.mp
            (Finset.mem_filter.mp (show k ∈ D from hk)).2).1
          calc
            n = d * (n / d) := (Nat.mul_div_cancel' hnd).symm
            _ = d * (k / d) := by
              change n / d = k / d at hnk
              rw [hnk]
            _ = k := Nat.mul_div_cancel' hkd
      _ = N / d := by simp [Nat.card_Icc]
  exact (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self N d)

private lemma total_properSum (N : ℕ) :
    ∑ n ∈ range N, (∑ d ∈ n.properDivisors, d) ≤ N * N := by
  calc
    (∑ n ∈ range N, (∑ d ∈ n.properDivisors, d)) =
        ∑ n ∈ range N, ∑ d ∈ range N, if d ∈ n.properDivisors then d else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hset : (range N).filter (fun d => d ∈ n.properDivisors) =
          n.properDivisors := by
        ext d
        constructor
        · exact fun hd => (Finset.mem_filter.mp hd).2
        · intro hd
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr
              ((Nat.mem_properDivisors.mp hd).2.trans (Finset.mem_range.mp hn)), hd⟩
      rw [← Finset.sum_filter, hset]
    _ = ∑ d ∈ range N, ((range N).filter (fun n => d ∈ n.properDivisors)).card * d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ _ ∈ range N, N :=
      Finset.sum_le_sum fun d _ => divisor_contribution N d
    _ = N * N := by simp

private lemma tail_count (N C : ℕ) (hN : 0 < N) :
    C * ((range N).filter (fun n => C * N < (∑ d ∈ n.properDivisors, d))).card ≤ N := by
  let tail := (range N).filter (fun n => C * N < (∑ d ∈ n.properDivisors, d))
  have h : (∑ _ ∈ tail, C * N) ≤ N * N := by
    calc
      _ ≤ ∑ n ∈ tail, (∑ d ∈ n.properDivisors, d) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ range N, (∑ d ∈ n.properDivisors, d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro n _ _
          exact Nat.zero_le _)
      _ ≤ N * N := total_properSum N
  have h' : (C * tail.card) * N ≤ N * N := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc, mul_comm] using h
  exact Nat.le_of_mul_le_mul_right h' hN

private lemma odd_powers (p b : ℕ) (hp : p % 2 = 1) :
    (∑ i ∈ range b, p ^ i) % 2 = b % 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
      have hpow : p ^ b % 2 = 1 := by rw [Nat.pow_mod, hp, one_pow] <;> decide
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
      omega

private lemma sigma_odd_support {n : ℕ} (hodd : ArithmeticFunction.sigma 1 n % 2 ≠ 0) :
    ∃ b : ℕ, n = b ^ 2 ∨ n = 2 * b ^ 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hodd
  obtain ⟨a, b, ha_pos, hb_pos, hab, ha⟩ :=
    Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have hsub : a.primeFactors ⊆ (2 : ℕ).primeFactors := by
    intro p hp_mem
    obtain ⟨hp, hpa, _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hp2 : p = 2 := by
      by_contra hp2
      have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hfac_a : a.factorization p = 1 :=
        le_antisymm (ha.natFactorization_le_one p) (hp.factorization_pos_of_dvd ha.ne_zero hpa)
      have hfac_n : n.factorization p = 2 * b.factorization p + 1 := by
        rw [← hab, Nat.factorization_mul (pow_ne_zero _ hb_pos.ne') ha.ne_zero,
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_a]
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, hpa.trans (by rw [← hab]; exact dvd_mul_left a (b ^ 2)), hn⟩
      have hsum : 2 ∣ ∑ i ∈ range (n.factorization p + 1), p ^ i := by
        apply Nat.dvd_of_mod_eq_zero
        rw [odd_powers _ _ hpodd, hfac_n]
        omega
      have hd : (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣
          ArithmeticFunction.sigma 1 n := by
        rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
        simp only [mul_one]
        exact Finset.dvd_prod_of_mem _ hpn
      exact hodd (Nat.mod_eq_zero_of_dvd (hsum.trans hd))
    subst p
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
  have hdiv : a ∣ 2 := by
    rw [← Nat.prod_primeFactors_of_squarefree ha]
    exact (Nat.prod_primeFactors_dvd_iff (by decide : (2 : ℕ) ≠ 0)).2 hsub
  have hle : a ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  refine ⟨b, ?_⟩
  rcases (by omega : a = 1 ∨ a = 2) with ha1 | ha2
  · exact Or.inl (by simpa [ha1] using hab.symm)
  · exact Or.inr (by simpa [ha2, mul_comm] using hab.symm)

private lemma parity_exception {n : ℕ} (h : (∑ d ∈ n.properDivisors, d) % 2 ≠ n % 2) :
    ∃ b : ℕ, n = b ^ 2 ∨ n = 2 * b ^ 2 := by
  apply sigma_odd_support
  intro he
  rw [ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_mod] at he
  exact h (by omega)

private lemma exception_count (N : ℕ) :
    ((range N).filter (fun n => (∑ d ∈ n.properDivisors, d) % 2 ≠ n % 2)).card ≤
      2 * (N.sqrt + 1) := by
  let S := (range (N.sqrt + 1)).image (fun b : ℕ => b ^ 2)
  let T := (range (N.sqrt + 1)).image (fun b : ℕ => 2 * b ^ 2)
  have hsub : (range N).filter (fun n => (∑ d ∈ n.properDivisors, d) % 2 ≠ n % 2) ⊆ S ∪ T := by
    intro n hn
    obtain ⟨hnN, hnpar⟩ := Finset.mem_filter.mp hn
    have hnlt := Finset.mem_range.mp hnN
    obtain ⟨b, hb | hb⟩ := parity_exception hnpar
    · have hbs : b ≤ N.sqrt := Nat.le_sqrt'.2 (by omega)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨b, Finset.mem_range.mpr (by omega), hb.symm⟩)
    · have hbs : b ≤ N.sqrt := Nat.le_sqrt'.2 (by omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨b, Finset.mem_range.mpr (by omega), hb.symm⟩)
  calc
    _ ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card + T.card := Finset.card_union_le _ _
    _ ≤ 2 * (N.sqrt + 1) := by
      have hS : S.card ≤ N.sqrt + 1 := by
        calc
          _ ≤ (range (N.sqrt + 1)).card := Finset.card_image_le
          _ = N.sqrt + 1 := Finset.card_range _
      have hT : T.card ≤ N.sqrt + 1 := by
        calc
          _ ≤ (range (N.sqrt + 1)).card := Finset.card_image_le
          _ = N.sqrt + 1 := Finset.card_range _
      omega

/-- Even inputs with an even aliquot sum in a sparse set, at a fixed output scale. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ C m : ℕ, 1 ≤ C → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => ¬ n.Prime ∧ N < (∑ d ∈ n.properDivisors, d) ^ 3 ∧
        (∑ d ∈ n.properDivisors, d) ∈ A ∧ (∑ d ∈ n.properDivisors, d) ≤ C * N ∧ n % 2 = 0 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 0)).card ≤ N

/-- Odd inputs with an odd aliquot sum in a sparse set, at a fixed output scale. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ C m : ℕ, 1 ≤ C → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((range N).filter (fun n => ¬ n.Prime ∧ N < (∑ d ∈ n.properDivisors, d) ^ 3 ∧
        (∑ d ∈ n.properDivisors, d) ∈ A ∧ (∑ d ∈ n.properDivisors, d) ≤ C * N ∧ n % 2 = 1 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 1)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos955_erdos_955_R1_H2_R1.H2 := by
  intro h_even h_odd A hA m hm
  obtain ⟨N₁, h₁⟩ := h_even A hA (4 * m) (4 * m) (by omega) (by omega)
  obtain ⟨N₂, h₂⟩ := h_odd A hA (4 * m) (4 * m) (by omega) (by omega)
  refine ⟨max (max N₁ N₂) ((16 * m) ^ 2), fun N hN => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)
  have hsqrt : 16 * m ≤ N.sqrt := Nat.le_sqrt'.2 ((le_max_right _ _).trans hN)
  have hsqrt_pos : 1 ≤ N.sqrt := by omega
  have hN_pos : 0 < N := by have := Nat.sqrt_le_self N; omega
  let target := (range N).filter
    (fun n => ¬ n.Prime ∧ N < (∑ d ∈ n.properDivisors, d) ^ 3 ∧ (∑ d ∈ n.properDivisors, d) ∈ A)
  let evenHits := target.filter
    (fun n => (∑ d ∈ n.properDivisors, d) ≤ (4 * m) * N ∧ n % 2 = 0 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 0)
  let oddHits := target.filter
    (fun n => (∑ d ∈ n.properDivisors, d) ≤ (4 * m) * N ∧ n % 2 = 1 ∧ (∑ d ∈ n.properDivisors, d) % 2 = 1)
  let large := (range N).filter (fun n => (4 * m) * N < (∑ d ∈ n.properDivisors, d))
  let badParity := (range N).filter (fun n => (∑ d ∈ n.properDivisors, d) % 2 ≠ n % 2)
  have he : (4 * m) * evenHits.card ≤ N := by
    simpa only [evenHits, target, Finset.filter_filter, and_assoc] using h₁ N hN₁
  have ho : (4 * m) * oddHits.card ≤ N := by
    simpa only [oddHits, target, Finset.filter_filter, and_assoc] using h₂ N hN₂
  have hl : (4 * m) * large.card ≤ N := tail_count N (4 * m) hN_pos
  have hp : (4 * m) * badParity.card ≤ N := by
    calc
      _ ≤ (4 * m) * (2 * (N.sqrt + 1)) :=
        Nat.mul_le_mul_left _ (exception_count N)
      _ ≤ (16 * m) * N.sqrt := by nlinarith
      _ ≤ N.sqrt * N.sqrt := Nat.mul_le_mul_right _ hsqrt
      _ ≤ N := Nat.sqrt_le N
  have hcover : target ⊆ (evenHits ∪ oddHits) ∪ (large ∪ badParity) := by
    intro n hn
    have hnN := (Finset.mem_filter.mp hn).1
    by_cases hlarge : (4 * m) * N < (∑ d ∈ n.properDivisors, d)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hnN, hlarge⟩))
    by_cases hmismatch : (∑ d ∈ n.properDivisors, d) % 2 ≠ n % 2
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnN, hmismatch⟩))
    by_cases hpar : n % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hn, by omega, hpar, by omega⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn, by omega, by omega, by omega⟩))
  have hc : target.card ≤ evenHits.card + oddHits.card + (large.card + badParity.card) :=
    ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
  change m * target.card ≤ N
  nlinarith [Nat.mul_le_mul_left m hc]

end OMA.R_Erdos955_erdos_955_R1_H2_R1_H2_R1
