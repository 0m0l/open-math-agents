import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1

/-!
# A third-order sieve for the four linear forms

In a dyadic block take Y to be the maximum of the last form. First remove
prime factors from seven through Y^(2/5). In the remaining band up to the square root
of Y, measure divisibility of the product by squarefree moduli with one,
two and three prime factors. The three sums count unordered sets of primes,
including all overlaps between different forms.

A row with t positive hits contributes 1 - t + choose(t,2) - choose(t,3)
to the lower sieve. This equals -choose(t-1,3), so no bound on the number
of hits is needed. The proposed moment bounds leave a fraction at least
1 - 6/5 + 4/9 - 2/9 = 1/45 of the rough rows. All four estimates are open.
-/

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2

open Finset Filter

/-- Switch from squarefree divisors to binomial moments, counting each set once. -/
private lemma switch_sum (S P : Finset ℕ) (F : ℕ → ℕ) (hP : ∀ q ∈ P, q.Prime) (j : ℕ) :
    (∑ D ∈ powersetCard j P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card) =
      ∑ k ∈ S, ((P.filter fun q => q ∣ F k).card).choose j := by
  calc
    _ = ∑ D ∈ powersetCard j P, ∑ k ∈ S,
          if (∏ q ∈ D, q) ∣ F k then (1 : ℕ) else 0 := by simp [sum_boole]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_boole, Nat.cast_id, ← card_powersetCard]
      apply congrArg Finset.card
      ext D
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hc⟩, hd⟩
        refine ⟨fun q hq => mem_filter.mpr ⟨hsub hq, ?_⟩, hc⟩
        exact dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hq) hd
      · rintro ⟨hsub, hc⟩
        have hs : D ⊆ P := fun q hq => (mem_filter.mp (hsub hq)).1
        exact ⟨⟨hs, hc⟩, prod_primes_dvd _ (fun q hq => Nat.prime_iff.mp (hP q (hs hq)))
          (fun q hq => (mem_filter.mp (hsub hq)).2)⟩

private lemma positive_hits (t : ℕ) (ht : 0 < t) :
    1 + t.choose 2 ≤ t.choose 1 + t.choose 3 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Nat.choose_succ_succ n 1, Nat.choose_succ_succ n 0, Nat.choose_succ_succ n 2,
    Nat.choose_zero_right]
  change 1 + (n.choose 1 + n.choose 2) ≤ (1 + n.choose 1) + (n.choose 2 + n.choose 3)
  omega

private lemma survivor (S P : Finset ℕ) (F : ℕ → ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hS : 0 < S.card)
    (h1 : 5 * (∑ D ∈ powersetCard 1 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card) ≤ 6 * S.card)
    (h2 : 4 * S.card ≤ 9 * (∑ D ∈ powersetCard 2 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card))
    (h3 : 9 * (∑ D ∈ powersetCard 3 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card) ≤ 2 * S.card) :
    ∃ k ∈ S, ∀ q ∈ P, ¬ q ∣ F k := by
  rw [switch_sum S P F hP] at h1 h2 h3
  by_contra! all_hit
  let t (k : ℕ) := (P.filter fun q => q ∣ F k).card
  have hi : ∑ k ∈ S, (1 + (t k).choose 2) ≤
      ∑ k ∈ S, ((t k).choose 1 + (t k).choose 3) := by
    refine sum_le_sum fun k hk => positive_hits _ (card_pos.mpr ?_)
    obtain ⟨q, hq, hd⟩ := all_hit k hk
    exact ⟨q, mem_filter.mpr ⟨hq, hd⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hi
  unfold t at hi
  omega

/-- Arbitrarily late blocks have at least one row after the first sieve. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    0 < S.card

/-- Upper bound for single prime incidences. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    let P := (Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y
    5 * (∑ D ∈ powersetCard 1 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card) ≤ 6 * S.card

/-- Lower bound for intersections of two distinct primes. -/
def H3 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    let P := (Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y
    4 * S.card ≤ 9 * (∑ D ∈ powersetCard 2 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card)

/-- Upper bound for intersections of three distinct primes. -/
def H4 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let Y := 60 * X + 19
    let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
    let S := (Ioc X (2*X)).filter fun k =>
      ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
    let P := (Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y
    9 * (∑ D ∈ powersetCard 3 P, (S.filter fun k => (∏ q ∈ D, q) ∣ F k).card) ≤ 2 * S.card

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H2 := by
  intro hpop h1 h2 h3 N
  obtain ⟨B, hb⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  obtain ⟨X, hx, hs⟩ := hpop (max N B)
  obtain ⟨ha, hc, hd⟩ := hb X (le_trans (le_max_right _ _) hx)
  let Y := 60 * X + 19
  let F (k : ℕ) := (30*k+11) * (30*k+13) * (30*k+17) * (30*k+19)
  let S := (Ioc X (2*X)).filter fun k =>
    ∀ q ∈ Icc 7 Y, q.Prime → q^5 ≤ Y^2 → ¬ q ∣ F k
  let P := (Icc 7 Y).filter fun q => q.Prime ∧ Y^2 < q^5 ∧ q^2 ≤ Y
  have hp : ∀ q ∈ P, q.Prime := fun _ hq => (mem_filter.mp hq).2.1
  obtain ⟨k, hk, good⟩ := survivor S P F hp hs ha hc hd
  obtain ⟨hkI, small⟩ := mem_filter.mp hk
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hkI
  refine ⟨k, by omega, ?_⟩
  intro q hq h7 hsq
  have hY : q ^ 2 ≤ Y := by unfold Y; omega
  have hmem : q ∈ Icc 7 Y := mem_Icc.mpr ⟨h7, le_trans (Nat.le_self_pow (by decide) _) hY⟩
  have hn : ¬ q ∣ F k := by
    by_cases h : q ^ 5 ≤ Y ^ 2
    · exact small q hmem hq h
    · exact good q (mem_filter.mpr ⟨hmem, hq, lt_of_not_ge h, hY⟩)
  simpa only [F, hq.dvd_mul, not_or, and_assoc] using hn

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R2
