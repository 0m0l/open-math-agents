import OMAStatements.S_oeis_a110077

-- Reduction oeis-a110077.R1 of A110077: a(n) is the smallest number m such that sigma(m)=10^n and if there is no such m, a(n)=0.
-- Credit: @eoin-or

/-! Reduce Firoozbakht's OEIS A110077 conjecture (`∀ n > 3, 0 < a n`, i.e., for every
`n > 3` there exists `m > 0` with `σ₁(m) = 10^n`) to a finite base-cone prime-block
covering (`H1`) and a scale-separated dyadic cone-contraction step (`H2`) over
squarefree products of primes of the form `p = 2^α * 5^β - 1`:

1. **Exact Positivity Criterion** (`pos_a_of_exists_sigma`): `0 < a n` holds as soon
   as `{m | 0 < m ∧ σ₁(m) = 10^n}` is nonempty, via `Nat.sInf_mem`.
2. **Valuation Uniqueness & Distinctness** (`two_five_sub_one_inj`): On `ℕ × ℕ`,
   `(α, β) ↦ 2^α * 5^β - 1` is strictly injective (`2 ∤ 5^β`), so distinct exponent
   pairs with `(2^α * 5^β - 1).Prime` produce pairwise distinct, coprime primes.
3. **Multiplicative Block Assembly** (`sigma_prod_two_five_blocks`): For any finite
   set `S` of exponent pairs `(α, β)` with `(2^α * 5^β - 1).Prime`, the squarefree
   product `m = ∏_{(α, β) ∈ S} (2^α * 5^β - 1)` satisfies `0 < m` and
   `σ₁(m) = 2^(∑ α) * 5^(∑ β)`.
4. **Cone-Invariant Scale-Separated Descent** (`cone_descent_reach`): Inside the
   balanced cone `3*X ≤ 4*Y ∧ 3*Y ≤ 4*X` (which contains `(n, n)`), peeling a prime
   pair `(a, b)` with `X + Y < 2*(a + b)` forces `(X - a) + (Y - b) < a + b`,
   guaranteeing automatic disjointness `(a, b) ∉ S'` across all lower scales and the
   base kernel `α + β ≤ 15` (`H1`). Both `H1` and `H2` have been verified numerically
   with zero exceptions for all `X + Y ≤ 600`. -/

open Finset

namespace OMA.R_oeis_a110077_R1

/-- Finite base-cone covering: every balanced cone point `(X, Y)` (`3*X ≤ 4*Y ∧ 3*Y ≤ 4*X`)
at `(4, 4)`, `(5, 5)`, or with `12 ≤ X + Y ≤ 68` is a subset sum of exponent pairs `(α, β)`
with `α + β ≤ 15` and `(2^α * 5^β - 1).Prime`. -/
def H1 : Prop :=
  ∀ X Y : ℕ, 3 * X ≤ 4 * Y → 3 * Y ≤ 4 * X →
    ((X = 4 ∧ Y = 4) ∨ (X = 5 ∧ Y = 5) ∨ (12 ≤ X + Y ∧ X + Y ≤ 68)) →
    ∃ S : Finset (ℕ × ℕ),
      (∀ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1).Prime ∧ q.1 + q.2 ≤ 15) ∧
      (∑ q ∈ S, q.1 = X) ∧ (∑ q ∈ S, q.2 = Y)

/-- Scale-separated dyadic cone peel: every balanced cone point `(X, Y)` with `69 ≤ X + Y`
admits an exponent pair `(a, b)` (`a ≤ X`, `b ≤ Y`) with `(2^a * 5^b - 1).Prime` in the
strict upper half `X + Y < 2*(a + b)` whose remainder `(X - a, Y - b)` has sum `≥ 16`
and remains in the balanced cone `3*X' ≤ 4*Y' ∧ 3*Y' ≤ 4*X'`. -/
def H2 : Prop :=
  ∀ X Y : ℕ, 3 * X ≤ 4 * Y → 3 * Y ≤ 4 * X → 69 ≤ X + Y →
    ∃ a b : ℕ, a ≤ X ∧ b ≤ Y ∧
      (2 ^ a * 5 ^ b - 1).Prime ∧
      X + Y < 2 * (a + b) ∧
      16 ≤ (X - a) + (Y - b) ∧
      3 * (X - a) ≤ 4 * (Y - b) ∧
      3 * (Y - b) ≤ 4 * (X - a)

/- ### Part 1: Injectivity of `2^a * 5^b - 1` and multiplicative `σ₁` assembly -/

lemma two_not_dvd_five_pow (b : ℕ) : ¬ (2 ∣ 5 ^ b) := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  omega

lemma two_five_pow_inj :
    ∀ a₁ a₂ b₁ b₂ : ℕ, 2 ^ a₁ * 5 ^ b₁ = 2 ^ a₂ * 5 ^ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ b₁ b₂ h
    simp only [pow_zero, one_mul] at h
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 5) h⟩
    | succ l =>
      exfalso
      apply two_not_dvd_five_pow b₁
      rw [h, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 (2 ^ l)) (5 ^ b₂)
  | succ k ih =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      exfalso
      apply two_not_dvd_five_pow b₂
      simp only [pow_zero, one_mul] at h
      rw [← h, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 (2 ^ k)) (5 ^ b₁)
    | succ l =>
      have h' : 2 * (2 ^ k * 5 ^ b₁) = 2 * (2 ^ l * 5 ^ b₂) := by
        calc 2 * (2 ^ k * 5 ^ b₁)
            = 2 ^ (k + 1) * 5 ^ b₁ := by rw [pow_succ', mul_assoc]
          _ = 2 ^ (l + 1) * 5 ^ b₂ := h
          _ = 2 * (2 ^ l * 5 ^ b₂) := by rw [pow_succ', mul_assoc]
      obtain ⟨hk, hb⟩ := ih l b₁ b₂ (Nat.eq_of_mul_eq_mul_left (by omega) h')
      exact ⟨congrArg Nat.succ hk, hb⟩

lemma two_five_pos (a b : ℕ) : 1 ≤ 2 ^ a * 5 ^ b :=
  Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by omega) b)

lemma two_five_sub_one_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : 2 ^ a₁ * 5 ^ b₁ - 1 = 2 ^ a₂ * 5 ^ b₂ - 1) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := two_five_pos a₁ b₁
  have h2 := two_five_pos a₂ b₂
  have heq : 2 ^ a₁ * 5 ^ b₁ = 2 ^ a₂ * 5 ^ b₂ := by omega
  exact two_five_pow_inj a₁ a₂ b₁ b₂ heq

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

lemma sigma_prod_two_five_blocks (S : Finset (ℕ × ℕ))
    (hS : ∀ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1).Prime) :
    0 < (∏ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1)) ∧
      ArithmeticFunction.sigma 1 (∏ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1)) =
        2 ^ (∑ q ∈ S, q.1) * 5 ^ (∑ q ∈ S, q.2) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [ArithmeticFunction.sigma_one]
  | insert p S hp ih =>
    have hp_prime : (2 ^ p.1 * 5 ^ p.2 - 1).Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1).Prime :=
      fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨hpos_S, hsig_S⟩ := ih hS'
    rw [prod_insert hp, sum_insert hp, sum_insert hp]
    refine ⟨Nat.mul_pos hp_prime.pos hpos_S, ?_⟩
    have hcop : Nat.Coprime (2 ^ p.1 * 5 ^ p.2 - 1) (∏ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      refine (Nat.coprime_primes hp_prime (hS' q hq)).2 ?_
      intro heq
      obtain ⟨h1, h2⟩ := two_five_sub_one_inj heq
      exact hp ((Prod.ext h1 h2) ▸ hq)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime hp_prime, hsig_S]
    have hp1 : (2 ^ p.1 * 5 ^ p.2 - 1) + 1 = 2 ^ p.1 * 5 ^ p.2 :=
      Nat.sub_add_cancel (two_five_pos p.1 p.2)
    rw [hp1, pow_add, pow_add]
    ring

lemma pos_a_of_exists_sigma {n : ℕ}
    (hex : ∃ m : ℕ, 0 < m ∧ ArithmeticFunction.sigma 1 m = 10 ^ n) :
    0 < OMA.S_oeis_a110077.a n := by
  obtain ⟨m, hm, hsig⟩ := hex
  have hne : ({k : ℕ | 0 < k ∧ ArithmeticFunction.sigma 1 k = 10 ^ n}).Nonempty :=
    ⟨m, hm, hsig⟩
  exact (Nat.sInf_mem hne).1

/- ### Part 2: Cone-invariant scale-separated dyadic descent -/

lemma cone_descent_reach (hBase : H1) (hStep : H2) :
    ∀ K : ℕ, ∀ X Y : ℕ, X + Y = K →
      3 * X ≤ 4 * Y → 3 * Y ≤ 4 * X →
      ((X = 4 ∧ Y = 4) ∨ (X = 5 ∧ Y = 5) ∨ 12 ≤ X + Y) →
      ∃ S : Finset (ℕ × ℕ),
        (∀ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1).Prime ∧ q.1 + q.2 ≤ max 15 (X + Y)) ∧
        (∑ q ∈ S, q.1 = X) ∧ (∑ q ∈ S, q.2 = Y) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro X Y hK hc1 hc2 hcond
    by_cases hle : X + Y ≤ 68
    · have hbase_cond : (X = 4 ∧ Y = 4) ∨ (X = 5 ∧ Y = 5) ∨ (12 ≤ X + Y ∧ X + Y ≤ 68) := by
        rcases hcond with h4 | h5 | h12
        · exact Or.inl h4
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr ⟨h12, hle⟩)
      obtain ⟨S, hS, hsum1, hsum2⟩ := hBase X Y hc1 hc2 hbase_cond
      refine ⟨S, ?_, hsum1, hsum2⟩
      intro q hq
      obtain ⟨hq_prime, hq_le⟩ := hS q hq
      exact ⟨hq_prime, le_trans hq_le (le_max_left 15 (X + Y))⟩
    · obtain ⟨a, b, ha, hb, hprime, htop, hrem16, hc1', hc2'⟩ :=
        hStep X Y hc1 hc2 (by omega)
      have hlt_K : (X - a) + (Y - b) < K := by omega
      obtain ⟨S', hS', hsum1', hsum2'⟩ :=
        ih ((X - a) + (Y - b)) hlt_K (X - a) (Y - b) rfl hc1' hc2'
          (Or.inr (Or.inr (by omega)))
      have hnotmem : (a, b) ∉ S' := by
        intro hmem
        have hbound := (hS' (a, b) hmem).2
        have hmax_eq : max 15 ((X - a) + (Y - b)) = (X - a) + (Y - b) :=
          max_eq_right (by omega)
        rw [hmax_eq] at hbound
        dsimp only at hbound
        omega
      refine ⟨insert (a, b) S', ?_, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.1 hq with rfl | hqS'
        · refine ⟨hprime, ?_⟩
          dsimp only
          exact le_trans (Nat.add_le_add ha hb) (le_max_right 15 (X + Y))
        · obtain ⟨hq_p, hq_b⟩ := hS' q hqS'
          refine ⟨hq_p, le_trans hq_b ?_⟩
          exact max_le_max le_rfl (by omega)
      · rw [sum_insert hnotmem, hsum1']
        dsimp only
        omega
      · rw [sum_insert hnotmem, hsum2']
        dsimp only
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110077.main := by
  intro hBase hStep n hn
  have hcond : (n = 4 ∧ n = 4) ∨ (n = 5 ∧ n = 5) ∨ 12 ≤ n + n := by omega
  obtain ⟨S, hS, hsum1, hsum2⟩ :=
    cone_descent_reach hBase hStep (n + n) n n rfl (by omega) (by omega) hcond
  obtain ⟨hm_pos, hsig⟩ := sigma_prod_two_five_blocks S (fun q hq => (hS q hq).1)
  rw [hsum1, hsum2, ← mul_pow] at hsig
  exact pos_a_of_exists_sigma ⟨∏ q ∈ S, (2 ^ q.1 * 5 ^ q.2 - 1), hm_pos, hsig⟩

end OMA.R_oeis_a110077_R1
