import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1

-- Step Erdos393.erdos_393.R1.H1.R1.H2: hypothesis H2 of reduction Erdos393.erdos_393.R1.H1.R1
-- Credit: @tox5tox5

/-!
With `x = 2a + m`, `x² = m² + 4·n!`. Put `g = gcd(m², 4·n!)` and `A = m²/g`, `B = 4·n!/g`,
`C = x²/g`. Then `A + B = C`, `A` and `B` are coprime, `x² = g·C ≤ m²·C`, and `ABC` divides
`m²·4·n!·x²`, whose radical is at most `m · 4ⁿ · x` (the primes of `4·n!` are at most `n`,
and their product is at most `4ⁿ`).
-/

namespace OMA.Erdos393_R1_H1_R1_H2

open scoped Nat

lemma radical_le (n : ℕ) (hn : 0 < n) : ABC.radical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma radical_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma radical_pow (x k : ℕ) (hk : k ≠ 0) : ABC.radical (x ^ k) = ABC.radical x := by
  unfold ABC.radical
  rw [Nat.primeFactors_pow _ hk]

lemma radical_le_of_dvd (x y : ℕ) (h : x ∣ y) (hy : y ≠ 0) :
    ABC.radical x ≤ ABC.radical y :=
  Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hy)
    fun _p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma radical_four_factorial (n : ℕ) (hn : 2 ≤ n) : ABC.radical (4 * n !) ≤ 4 ^ n := by
  have hsub : (4 * n !).primeFactors ⊆ Finset.filter Nat.Prime (Finset.range (n + 1)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    rcases (Nat.Prime.dvd_mul hpp).mp hpd with h4 | hf
    · have h2 : p ∣ 2 ^ 2 := by norm_num; exact h4
      have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.Prime.dvd_factorial hpp).mp hf
      omega
  calc ABC.radical (4 * n !) ≤ primorial n := by
        unfold ABC.radical primorial
        refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
        · intro p hp
          have h := hsub hp
          simp only [Finset.mem_filter, Finset.mem_range] at h ⊢
          exact h
        · intro p hp _
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          exact hp.2.one_lt.le
    _ ≤ 4 ^ n := primorial_le_four_pow n

lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

end OMA.Erdos393_R1_H1_R1_H2

open OMA.Erdos393_R1_H1_R1_H2 in
open scoped Nat in
theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1.H2 := by
  intro m a n hm ha
  have hn : 2 ≤ n := by
    by_contra h
    have hlt : n < 2 := by omega
    have hf : n ! = 1 := by interval_cases n <;> rfl
    rw [hf] at ha
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · simp at ha
    · nlinarith
  have hfac : 0 < n ! := Nat.factorial_pos n
  have hx2 : (2 * a + m) ^ 2 = m ^ 2 + 4 * n ! := by rw [← ha]; ring
  set g := Nat.gcd (m ^ 2) (4 * n !) with hg
  have hm2 : 0 < m ^ 2 := by positivity
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm2
  have hgA : g ∣ m ^ 2 := Nat.gcd_dvd_left _ _
  have hgB : g ∣ 4 * n ! := Nat.gcd_dvd_right _ _
  have hgC : g ∣ (2 * a + m) ^ 2 := by rw [hx2]; exact dvd_add hgA hgB
  have hsum : m ^ 2 / g + 4 * n ! / g = (2 * a + m) ^ 2 / g := by
    rw [hx2, Nat.add_div_of_dvd_right hgA]
  have hAB : (m ^ 2 / g).Coprime (4 * n ! / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hA : 0 < m ^ 2 / g := Nat.div_pos (Nat.le_of_dvd hm2 hgA) hgpos
  have hB : 0 < 4 * n ! / g := Nat.div_pos (Nat.le_of_dvd (by positivity) hgB) hgpos
  refine ⟨m ^ 2 / g, 4 * n ! / g, (2 * a + m) ^ 2 / g, hA, hB,
    lt_of_lt_of_le hA (by rw [← hsum]; exact Nat.le_add_right _ _), ?_, hsum, ?_, ?_⟩
  · rw [← hsum]; exact pairwise_of_sum _ _ hAB
  · calc (2 * a + m) ^ 2 = g * ((2 * a + m) ^ 2 / g) := (Nat.mul_div_cancel' hgC).symm
      _ ≤ m ^ 2 * ((2 * a + m) ^ 2 / g) :=
          Nat.mul_le_mul_right _ (Nat.le_of_dvd hm2 hgA)
  · have hx0 : 0 < 2 * a + m := by omega
    have hdvd : m ^ 2 / g * (4 * n ! / g) * ((2 * a + m) ^ 2 / g) ∣
        m ^ 2 * (4 * n !) * (2 * a + m) ^ 2 :=
      mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgA) (Nat.div_dvd_of_dvd hgB))
        (Nat.div_dvd_of_dvd hgC)
    calc ABC.radical (m ^ 2 / g * (4 * n ! / g) * ((2 * a + m) ^ 2 / g))
        ≤ ABC.radical (m ^ 2 * (4 * n !) * (2 * a + m) ^ 2) :=
          radical_le_of_dvd _ _ hdvd (by positivity)
      _ ≤ ABC.radical (m ^ 2 * (4 * n !)) * ABC.radical ((2 * a + m) ^ 2) :=
          radical_mul_le _ _ (by positivity) (by positivity)
      _ ≤ ABC.radical (m ^ 2) * ABC.radical (4 * n !) * ABC.radical ((2 * a + m) ^ 2) :=
          Nat.mul_le_mul_right _ (radical_mul_le _ _ (by positivity) (by positivity))
      _ = ABC.radical m * ABC.radical (4 * n !) * ABC.radical (2 * a + m) := by
          rw [radical_pow _ _ (by norm_num), radical_pow _ _ (by norm_num)]
      _ ≤ m * 4 ^ n * (2 * a + m) :=
          Nat.mul_le_mul (Nat.mul_le_mul (radical_le m hm) (radical_four_factorial n hn))
            (radical_le _ hx0)
      _ ≤ 2 * (m * 4 ^ n * (2 * a + m)) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 2 * m * 4 ^ n * (2 * a + m) := by ring
