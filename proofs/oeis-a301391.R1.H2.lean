import OMAReductions.R_oeis_a301391_R1

theorem OMA.solution : OMA.R_oeis_a301391_R1.H2 := by
  intro n a ha
  have hm : n - a ≠ 0 := Nat.sub_ne_zero_of_lt ha
  have hp : n + a ≠ 0 := by omega
  have hprod : n^2 - a^2 = (n - a) * (n + a) := by
    rw [Nat.sq_sub_sq, mul_comm]
  have hle : a^2 ≤ n^2 := Nat.pow_le_pow_left ha.le 2
  have hnorm : (∃ z w : ℕ, n^2 = a^2 + z^2 + w^2) ↔
      ∃ z w : ℕ, (n - a) * (n + a) = z^2 + w^2 := by
    rw [← hprod]
    constructor <;> rintro ⟨z, w, h⟩ <;> exact ⟨z, w, by omega⟩
  rw [hnorm, Nat.eq_sq_add_sq_iff]
  have hval (p : ℕ) (hprime : p.Prime) :
      padicValNat p ((n-a)*(n+a)) = (n-a).factorization p + (n+a).factorization p := by
    rw [← Nat.factorization_def _ hprime, Nat.factorization_mul hm hp, Finsupp.add_apply]
  constructor
  · intro hn p hprime hmod
    by_cases h : p ∈ ((n-a)*(n+a)).primeFactors
    · have he := hn p h hmod
      rw [hval p hprime, even_iff_two_dvd] at he
      omega
    · have hnot : ¬ p ∣ (n-a)*(n+a) := fun hd =>
        h ((Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hm hp)).mpr ⟨hprime, hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hnot (dvd_mul_of_dvd_left h _)),
        Nat.factorization_eq_zero_of_not_dvd (fun h => hnot (dvd_mul_of_dvd_right h _))]
  · intro hn p hmem hmod
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have h := hn p hprime hmod
    rw [hval p hprime, even_iff_two_dvd]
    omega
