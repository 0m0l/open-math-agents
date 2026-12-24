import OMAStatements.S_oeis_a098699

/-!
# A098699: search over cofactors instead of antiderivatives

The product rule, proved below from the factorization sum, gives Robert
Israel's bound for every witness. The work left is existence. A Goldbach
partition supplies a witness as in M. F. Hasler's comment. Outside that
case, the following search is exact.

* Even witnesses must be 4u, and work exactly when k = 2(u + u').
* An odd witness splits as p m. The cofactor m must be odd and composite,
  m < 2k, and (2k − m) / m' must be an integral prime. Conversely that
  test reconstructs a witness. Thus a quadratic interval can be replaced
  with a linear one, with no minimization.

H1 concerns odd k. H2 only concerns even k left over after the 4u test.
The two search conditions are necessary as well as sufficient.

Source: https://oeis.org/A098699 (M. F. Hasler, 2015 and R. Israel, 2023).
-/
namespace OMA.R_oeis_a098699_R2
open OMA.S_oeis_a098699 Finset

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Odd k →
    (∀ p q : ℕ, p.Prime → q.Prime → p + q ≠ 2 * k) →
    ∃ m : ℕ, 1 < m ∧ m < 2 * k ∧ Odd m ∧ ¬m.Prime ∧
      arithDeriv m ∣ 2 * k - m ∧ ((2 * k - m) / arithDeriv m).Prime

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    (∀ p q : ℕ, p.Prime → q.Prime → p + q ≠ 2 * k) →
    (∀ u : ℕ, k ≠ 2 * (u + arithDeriv u)) →
    ∃ m : ℕ, 1 < m ∧ m < 2 * k ∧ Odd m ∧ ¬m.Prime ∧
      arithDeriv m ∣ 2 * k - m ∧ ((2 * k - m) / arithDeriv m).Prime

lemma scaled_sum {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ p ∈ (a * b).primeFactors, a.factorization p * (a * b / p)) =
      arithDeriv a * b := by
  rw [arithDeriv, if_neg ha, sum_mul]
  have sub : a.primeFactors ⊆ (a * b).primeFactors := by
    rw [Nat.primeFactors_mul ha hb]
    exact subset_union_left
  rw [← sum_subset sub (fun p hp h => by
    have nd : ¬ p ∣ a := fun e => h ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors e ha)
    rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_mul])]
  apply sum_congr rfl
  intro p hp
  rw [mul_comm a b, Nat.mul_div_assoc b (Nat.dvd_of_mem_primeFactors hp)]
  ring

lemma product (a b : ℕ) :
    arithDeriv (a * b) = arithDeriv a * b + arithDeriv b * a := by
  by_cases ha : a = 0
  · simp [ha, arithDeriv]
  by_cases hb : b = 0
  · simp [hb, arithDeriv]
  rw [← scaled_sum ha hb, ← scaled_sum hb ha, mul_comm b a]
  rw [arithDeriv, if_neg (mul_ne_zero ha hb), Nat.factorization_mul ha hb]
  simp only [Finsupp.add_apply, add_mul, sum_add_distrib]

lemma prime_deriv {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.ne_zero, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

lemma deriv_pos {m : ℕ} (hm : 1 < m) : 0 < arithDeriv m := by
  obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd hm.ne'
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
  rw [product, prime_deriv hp, one_mul]
  omega

lemma bound {x k : ℕ} (hk : 2 ≤ k) (hx : arithDeriv x = 2 * k) :
    0 < x ∧ x ≤ k ^ 2 := by
  have two : 1 < x := by
    by_contra! h
    interval_cases x <;> simp [arithDeriv] at hx <;> omega
  refine ⟨by omega, ?_⟩
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd two.ne'
  have hm : 1 < m := by
    by_contra! h
    interval_cases m
    · simp at two
    · rw [mul_one, prime_deriv hp] at hx
      omega
  rw [product, prime_deriv hp, one_mul] at hx
  have le : p ≤ arithDeriv m * p := Nat.le_mul_of_pos_left p (deriv_pos hm)
  have e : m + p ≤ 2 * k := by omega
  have esq := Nat.mul_self_le_mul_self e
  zify at esq ⊢
  nlinarith [sq_nonneg ((m : ℤ) - p)]

lemma even_witness (u : ℕ) : arithDeriv (4 * u) = 4 * (u + arithDeriv u) := by
  have h : arithDeriv 4 = 4 := by
    rw [show 4 = 2 * 2 by rfl, product, prime_deriv Nat.prime_two]
  rw [product, h]
  ring

/-- The non-Goldbach search is exact, with no bound assumed on the original witness. -/
lemma search {k : ℕ} (hk : 2 ≤ k)
    (ng : ∀ p q : ℕ, p.Prime → q.Prime → p + q ≠ 2 * k) :
    (∃ x : ℕ, arithDeriv x = 2 * k) ↔
      (∃ u : ℕ, k = 2 * (u + arithDeriv u)) ∨
      ∃ m : ℕ, 1 < m ∧ m < 2 * k ∧ Odd m ∧ ¬m.Prime ∧
        arithDeriv m ∣ 2 * k - m ∧ ((2 * k - m) / arithDeriv m).Prime := by
  constructor
  · rintro ⟨x, h⟩
    rcases Nat.even_or_odd x with he | ho
    · obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp he
      have e := h
      rw [product, prime_deriv Nat.prime_two, one_mul] at e
      obtain ⟨u, rfl⟩ : 2 ∣ t := by omega
      rw [← mul_assoc, show 2 * 2 = 4 by decide, even_witness] at h
      exact Or.inl ⟨u, by omega⟩
    right
    have ne : x ≠ 1 := by
      rintro rfl
      simp [arithDeriv] at h
      omega
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd ne
    have om : Odd m := (Nat.odd_mul.mp ho).2
    rw [product, prime_deriv hp, one_mul] at h
    have hm : 1 < m := by
      by_contra! hle
      interval_cases m <;> simp [arithDeriv] at h <;> omega
    have cm : ¬ m.Prime := fun e => ng p m hp e (by rw [prime_deriv e] at h; omega)
    have pos := deriv_pos hm
    have pos' := Nat.mul_pos pos hp.pos
    have eq : 2 * k - m = arithDeriv m * p := by omega
    refine ⟨m, hm, by omega, om, cm, ?_, ?_⟩
    · exact ⟨p, eq⟩
    · rwa [eq, Nat.mul_div_cancel_left _ pos]
  · rintro (⟨u, hu⟩ | ⟨m, -, lt, -, -, hd, hp⟩)
    · exact ⟨4 * u, by rw [even_witness]; omega⟩
    · refine ⟨(2 * k - m) / arithDeriv m * m, ?_⟩
      rw [product, prime_deriv hp, one_mul, Nat.mul_div_cancel' hd]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098699.main := by
  intro o e k hk
  have found : ∃ x : ℕ, arithDeriv x = 2 * k := by
    by_cases g : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k
    · obtain ⟨p, q, hp, hq, eq⟩ := g
      exact ⟨p * q, by rw [product, prime_deriv hp, prime_deriv hq, one_mul, one_mul, add_comm, eq]⟩
    have ng : ∀ p q : ℕ, p.Prime → q.Prime → p + q ≠ 2 * k :=
      fun p q hp hq t => g ⟨p, q, hp, hq, t⟩
    apply (search hk ng).mpr
    rcases Nat.even_or_odd k with he | ho
    · by_cases u : ∃ u : ℕ, k = 2 * (u + arithDeriv u)
      · exact Or.inl u
      · exact Or.inr (e k hk he ng (fun i a => u ⟨i, a⟩))
    · exact Or.inr (o k hk ho ng)
  exact bound hk (Nat.sInf_mem (show {x : ℕ | arithDeriv x = 2 * k}.Nonempty from found) :
    arithDeriv (a (2 * k)) = 2 * k)

end OMA.R_oeis_a098699_R2
