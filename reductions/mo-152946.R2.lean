import OMAStatements.S_mo_152946

/-! Reduction for MO 152946. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_152946_R2

open OMA.S_mo_152946 (f)
open scoped BigOperators

/-- A prime in the next term is either an old prime or divides an old exponent. -/
private theorem primeFactors_step {m p : ℕ} (hp : p ∈ (f m).primeFactors) :
    p ∈ m.primeFactors ∨ ∃ q ∈ m.primeFactors, p ∣ m.factorization q := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [f] at hpd
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hpp)
    (fun q => m.factorization q * q ^ (m.factorization q - 1))).mp hpd
  rcases hpp.dvd_mul.mp hd with he | hpow
  · exact Or.inr ⟨q, hq, he⟩
  · have hpq := Nat.prime_eq_prime_of_dvd_pow hpp (Nat.mem_primeFactors.mp hq).1 hpow
    exact Or.inl (hpq ▸ hq)

/-- A common bound on all exponents throughout the orbit bounds the orbit itself. -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ E : ℕ, ∀ p k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ B : ℕ, ∀ k : ℕ, f^[k] n ≤ B

/-- Open remainder: separate bounds on the exponents force a finite total prime support. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →
    ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

/-- The uniform-bound case follows by confining all prime births to the primes at most `E`. -/
theorem uniform_bound_case : H1 := by
  intro n
  rintro ⟨E, hE⟩
  let S := n.primeFactors ∪ ((Finset.range (E + 1)).filter Nat.Prime)
  have hs (k : ℕ) : (f^[k] n).primeFactors ⊆ S := by
    induction k with
    | zero =>
        intro p hp
        exact Finset.mem_union.mpr (Or.inl hp)
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro p hp
        rcases primeFactors_step hp with hold | ⟨q, hq, hd⟩
        · exact ih hold
        · have hpp := (Nat.mem_primeFactors.mp hp).1
          have hpos : 0 < (f^[k] n).factorization q := by
            apply Nat.pos_of_ne_zero
            apply Finsupp.mem_support_iff.mp
            rwa [Nat.support_factorization]
          have hle := (Nat.le_of_dvd hpos hd).trans (hE q k)
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpp⟩))
  have hSprime {p : ℕ} (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.mem_primeFactors.mp hp).1
    · exact (Finset.mem_filter.mp hp).2
  refine ⟨∏ p ∈ S, p ^ E, ?_⟩
  intro k
  let m := f^[k] n
  change m ≤ ∏ p ∈ S, p ^ E
  by_cases hm : m = 0
  · simp [hm]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ p ∈ m.primeFactors, p ^ E := by
      apply Finset.prod_le_prod'
      intro p hp
      exact pow_le_pow_right' (Nat.mem_primeFactors.mp hp).1.one_le (hE p k)
    _ ≤ ∏ p ∈ S, p ^ E :=
      Finset.prod_le_prod_of_subset_of_one_le' (hs k) (fun p hp _ =>
        one_le_pow₀ (hSprime hp).one_le)

theorem main : H1 → H2 → type_of% @OMA.S_mo_152946.main := by
  classical
  intro h1 h2 n hdiv
  by_contra hnone
  have hpBound : ∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E := by
    intro p
    by_cases hp : p.Prime
    · by_contra hb
      apply hnone
      refine ⟨p, hp, ?_⟩
      intro E
      by_contra hE
      exact hb ⟨E, fun k => Nat.le_of_not_gt (fun hk => hE ⟨k, hk⟩)⟩
    · exact ⟨0, fun k => (Nat.factorization_eq_zero_of_not_prime _ hp).le⟩
  obtain ⟨S, hS⟩ := h2 n hpBound
  choose E hE using hpBound
  have hUniform : ∃ C : ℕ, ∀ p k : ℕ, (f^[k] n).factorization p ≤ C := by
    refine ⟨S.sup E, ?_⟩
    intro p k
    by_cases hp : p ∈ (f^[k] n).primeFactors
    · exact (hE p k).trans (Finset.le_sup (hS k hp))
    · rw [← Nat.support_factorization] at hp
      rw [Finsupp.notMem_support_iff.mp hp]
      exact Nat.zero_le _
  obtain ⟨B, hB⟩ := h1 n hUniform
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hdiv (B + 1)
  exact (Nat.not_succ_le_self B) ((hK K le_rfl).trans (hB K))

end OMA.R_mo_152946_R2
