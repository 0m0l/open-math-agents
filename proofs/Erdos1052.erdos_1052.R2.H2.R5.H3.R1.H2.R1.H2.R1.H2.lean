import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1

/- References:
Mathlib, wellQuasiOrdered_le.exists_monotone_subseq for finite products of natural numbers.
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/WellQuasiOrder.html
Repository proofs/Erdos1052.erdos_1052.R1.H1.lean (prime factorization of the even part).
Repository proofs/oeis-a247672.lean (reindexing a support product by its increasing enumeration).
-/
import Mathlib

/-! Bounded supports give a uniform bound on the core product. -/

private lemma core_product {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hn0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : 2 ∉ c.primeFactors :=
    fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have ha2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hn0 hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  rw [Nat.primeFactors_mul hn0 hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.prod_union (Finset.disjoint_singleton_left.mpr h2), Finset.prod_singleton, ha2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun he => h2 (he ▸ hq)
  rw [Nat.factorization_mul hn0 hc0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]

private def shift (p : ℕ) : ℚ := (1 + (p : ℚ)) / (p : ℚ)

private lemma shift_le {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : shift q ≤ shift p := by
  have hq := hp.trans_le hpq
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold shift
  apply (div_le_div_iff₀ hq' hp').2
  nlinarith only [hpq']

private lemma exponent_bound (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    ∃ B : ℕ, ∀ a : ℕ, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∏ i, shift (x i)) = f a → a ≤ B := by
  classical
  by_contra! h
  choose a x hx he ha using h
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq x
  let n := a (g 0) + 1
  have hn : 0 ≤ n := Nat.zero_le _
  have hindex : n ≤ g n := g.strictMono.id_le n
  have hlt : a (g 0) < a (g n) :=
    (Nat.lt_succ_self _).trans_le (hindex.trans (ha (g n)).le)
  apply (hf hlt).not_ge
  rw [← he (g 0), ← he (g n)]
  refine Finset.prod_le_prod (fun i _ => by unfold shift; positivity) fun i _ => ?_
  exact shift_le (hx (g 0) i) (hg 0 n hn i)

private lemma ordered_product (S : Finset ℕ) {k : ℕ} (hk : S.card = k) :
    (∏ i : Fin k, shift (S.orderEmbOfFin hk i)) = ∏ p ∈ S, shift p := by
  refine Finset.prod_bij (fun i _ => S.orderEmbOfFin hk i)
    (fun i _ => Finset.orderEmbOfFin_mem _ _ i)
    (fun i _ j _ hij => (S.orderEmbOfFin hk).injective hij)
    (fun p hp => ⟨(S.orderIsoOfFin hk).symm ⟨p, hp⟩, Finset.mem_univ _, ?_⟩)
    (fun _ _ => rfl)
  simp [Finset.orderEmbOfFin]

private lemma balance_ratio {a c C : ℕ} (S : Finset ℕ) (hC : 0 < C)
    (hp : ∀ p ∈ S, 0 < p)
    (hbal : (1 + 2 ^ a) * C * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    (∏ p ∈ S, shift p) = (2 * (c : ℚ) / (C : ℚ)) * ((2 : ℚ)^a / (1 + 2^a)) := by
  have hr := congrArg (fun n : ℕ => (n : ℚ)) hbal
  push_cast at hr
  have hprod : 0 < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos (fun p h => by exact_mod_cast hp p h)
  have hC' : (0 : ℚ) < C := by exact_mod_cast hC
  simp only [shift, Finset.prod_div_distrib]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hprod.ne' (by positivity)).2
  linear_combination hr

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro c hc _ K
  let C : ℕ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hC : 0 < C := Finset.prod_pos (fun q _ => by positivity)
  have hC' : (0 : ℚ) < C := by exact_mod_cast hC
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc.pos
  let f (a : ℕ) : ℚ := (2 * (c : ℚ) / (C : ℚ)) * ((2 : ℚ)^a / (1 + 2^a))
  have hf : StrictMono f := by
    intro a d had
    have hx : (2 : ℚ)^a < (2 : ℚ)^d := pow_lt_pow_right₀ (by norm_num) had
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hx]
  choose B hB using fun k => exponent_bound k hf
  let A := (Finset.range (K + 1)).sup B
  refine ⟨(1 + 2 ^ A) * C, ?_⟩
  intro a S b u ha _ _ hprime hbal hK
  have hu : u = (1 + 2 ^ a) * C := core_product (by omega) hc
  rw [hu] at hbal ⊢
  have hp (p : ℕ) (h : p ∈ S) : 0 < p := (hprime p h).1.pos
  have hr : (∏ p ∈ S, shift p) = f a := balance_ratio S hC hp hbal
  have hle : a ≤ B S.card :=
    hB S.card a (S.orderEmbOfFin rfl) (fun i => hp _ (Finset.orderEmbOfFin_mem _ _ i))
      ((ordered_product S rfl).trans hr)
  have hA : a ≤ A := hle.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega)))
  exact Nat.mul_le_mul_right C (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hA) 1)
