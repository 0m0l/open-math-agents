import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R1.H2: hypothesis H2 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R1
-- Credit: @tox5tox5

/-!
The quartic map a+b=c ↦ a⁴ + b(c+a)(c²+a²) = c⁴. Coprimality comes from gcd(a,c)=1,
16 divides the product by parity, and the radical grows by at most (c+a)(c²+a²) ≤ 4c³.
-/

namespace OMA.ABC_R2_H1

lemma radical_le (n : ℕ) (hn : 0 < n) : ABC.radical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma radical_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma radical_mul_of_subset (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y.primeFactors ⊆ x.primeFactors) : ABC.radical (x * y) = ABC.radical x := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx hy, Finset.union_eq_left.mpr h]

lemma pow_four_mod (x : ℕ) (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h : x % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 16 % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases hr : x % 16 <;> simp_all

end OMA.ABC_R2_H1

open OMA.ABC_R2_H1 in
theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H2 := by
  intro a b c ha hb hc hp habc
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  set Q := (c + a) * (c ^ 2 + a ^ 2) with hQ
  have hQpos : 0 < Q := by positivity
  have hsum : a ^ 4 + b * Q = c ^ 4 := by subst habc; rw [hQ]; ring
  have hA4 : Nat.Coprime (a ^ 4) (c ^ 4) := Nat.Coprime.pow 4 4 hac
  have hAB : Nat.Coprime (a ^ 4) (b * Q) := by
    rw [← hsum, Nat.coprime_self_add_right] at hA4
    exact hA4
  have hBC : Nat.Coprime (b * Q) (c ^ 4) := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hAB.symm
  refine ⟨a ^ 4, b * Q, c ^ 4, by positivity, by positivity, by positivity, ?_, hsum,
    rfl, rfl, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | exact Nat.Coprime.symm (by assumption)
  · rcases Nat.even_or_odd a with ⟨k, hk⟩ | hao
    · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
      exact ⟨k ^ 4, by subst hk; ring⟩
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | hco
    · refine Dvd.dvd.mul_left ?_ _
      exact ⟨k ^ 4, by subst hk; ring⟩
    have h1 := pow_four_mod a (Nat.odd_iff.mp hao)
    have h2 := pow_four_mod c (Nat.odd_iff.mp hco)
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    omega
  · have hb0 : b ≠ 0 := hb.ne'
    have ha0 : a ≠ 0 := ha.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hQ0 : Q ≠ 0 := hQpos.ne'
    have habc0 : a * b * c ≠ 0 := by positivity
    have heq : a ^ 4 * (b * Q) * c ^ 4 = (a * b * c * Q) * (a * c) ^ 3 := by ring
    have hsub : ((a * c) ^ 3).primeFactors ⊆ (a * b * c * Q).primeFactors := by
      rw [Nat.primeFactors_pow _ (by norm_num)]
      exact Nat.primeFactors_mono ⟨b * Q, by ring⟩ (by positivity)
    rw [heq, radical_mul_of_subset _ _ (by positivity) (by positivity) hsub]
    have hQle : Q ≤ 4 * c ^ 3 := by
      have hle : a ≤ c := by omega
      rw [hQ]
      have h1 : c + a ≤ 2 * c := by omega
      have h2 : c ^ 2 + a ^ 2 ≤ 2 * c ^ 2 := by nlinarith
      calc (c + a) * (c ^ 2 + a ^ 2) ≤ (2 * c) * (2 * c ^ 2) := Nat.mul_le_mul h1 h2
        _ = 4 * c ^ 3 := by ring
    calc ABC.radical (a * b * c * Q) ≤ ABC.radical (a * b * c) * ABC.radical Q :=
          radical_mul_le _ _ habc0 hQ0
      _ ≤ ABC.radical (a * b * c) * Q := Nat.mul_le_mul_left _ (radical_le Q hQpos)
      _ ≤ ABC.radical (a * b * c) * (4 * c ^ 3) := Nat.mul_le_mul_left _ hQle
      _ = 4 * c ^ 3 * ABC.radical (a * b * c) := by ring
