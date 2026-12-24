import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @zy32tang
/-
Use the central binomial coefficient to count primes in a dyadic
interval. Encode two distinct primes by their low bits, leaving the
extra bit fixed when n is odd. The auxiliary k bits are unrestricted.
-/

/-
The small-prime estimates adapt the proof of `centralBinom_le_of_no_bertrand_prime`
in Mathlib/NumberTheory/Bertrand.lean by Patrick Stevens and Bolton Bailey
(Copyright (c) 2020 Patrick Stevens, Apache 2.0). We retain the prime factors in
the dyadic interval and bound their contribution in terms of their count.
-/

open Finset

private lemma central_bound (M : ℕ) (hM : 2 < M) :
    M.centralBinom ≤ (2*M)^(Nat.sqrt (2*M) + ((Ico M (2*M)).filter Nat.Prime).card) *
      4^(2*M/3) := by
  let L := (range (2 * M / 3 + 1)).filter Nat.Prime
  let P := (Ico M (2 * M)).filter Nat.Prime
  let f (p : ℕ) := p ^ M.centralBinom.factorization p
  have sep : Disjoint L P := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have := (mem_Ico.mp (mem_filter.mp hq).1).1
    omega
  have factors : M.centralBinom = (∏ p ∈ L, f p) * (∏ p ∈ P, f p) := by
    rw [← prod_union sep]
    refine (Eq.trans ?_ M.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [L, P, mem_union, mem_filter, mem_range, mem_Ico] at hp
      rw [mem_range]
      omega
    intro p hp hnot
    unfold f
    by_cases prime : p.Prime
    · have ne : p ≠ 2 * M := by
        rintro rfl
        have := prime.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 M)
        omega
      rw [mem_range] at hp
      simp only [L, P, mem_union, mem_filter, mem_range, mem_Ico, prime, and_true] at hnot
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hM
        (show p ≤ M by omega) (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ prime, pow_zero]
  have crude (p : ℕ) : f p ≤ 2 * M := Nat.pow_factorization_choose_le (by omega)
  have high : (∏ p ∈ P, f p) ≤ (2 * M) ^ P.card := by
    simpa only [prod_const] using (prod_le_prod' (s := P) fun p _ => crude p)
  have low : (∏ p ∈ L, f p) ≤ (2 * M) ^ Nat.sqrt (2 * M) * 4 ^ (2 * M / 3) := by
    rw [← prod_filter_mul_prod_filter_not L (· ≤ Nat.sqrt (2 * M))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod' fun p _ => crude p).trans ?_
      rw [prod_const]
      apply Nat.pow_le_pow_right (by omega)
      have sub : L.filter (· ≤ Nat.sqrt (2 * M)) ⊆ Icc 1 (Nat.sqrt (2 * M)) := by
        intro p hp
        obtain ⟨hl, hs⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_filter.mp hl).2.pos, hs⟩
      simpa using card_le_card sub
    · refine le_trans ?_ (primorial_le_four_pow (2 * M / 3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hl, hs⟩ := mem_filter.mp hp
        refine (Nat.pow_le_pow_right (mem_filter.mp hl).2.pos ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
      refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.pos
  rw [factors, pow_add, mul_right_comm ((2 * M) ^ Nat.sqrt (2 * M))]
  exact Nat.mul_le_mul low high

private def valBits (bs : List Bool) : ℕ :=
  bs.foldl (fun j b => 2 * j + cond b 1 0) 0

private def halves (bs : List Bool) : ℕ × ℕ :=
  let n := bs.length / 2
  (2 ^ n + valBits (bs.take n), 2 ^ n + valBits ((bs.drop n).take n))

private lemma valBits_exists (m j : ℕ) (hj : j < 2 ^ m) :
    ∃ bs : List Bool, bs.length = m ∧ valBits bs = j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hj
    exact ⟨[], rfl, show 0 = j by omega⟩
  | succ m ih =>
    rw [pow_succ] at hj
    obtain ⟨bs, hlen, hval⟩ := ih (j / 2) (by omega)
    let b := decide (j % 2 = 1)
    have hb : (cond b 1 0 : ℕ) = j % 2 := by
      by_cases h : j % 2 = 1 <;> simp [b, h]
      omega
    refine ⟨bs ++ [b], by simp [hlen], ?_⟩
    unfold valBits
    rw [List.foldl_append]
    change 2 * valBits bs + cond b 1 0 = j
    rw [hval, hb]
    omega

private lemma halves_count (n k : ℕ) :
    let P := (Ico (2 ^ (n / 2)) (2 * 2 ^ (n / 2))).filter Nat.Prime
    P.card * (P.card - 1) * 2 ^ k ≤
      (univ.filter (fun z : (Fin n → Bool) × (Fin k → Bool) =>
        let a := halves (List.ofFn z.1)
        a.1.Prime ∧ a.2.Prime ∧ a.1 ≠ a.2)).card := by
  intro P
  have word (p : ℕ) (hp : p ∈ P) :
      ∃ bs : List Bool, bs.length = n / 2 ∧ 2 ^ (n / 2) + valBits bs = p := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp (mem_filter.mp hp).1
    obtain ⟨bs, hl, hv⟩ := valBits_exists (n / 2) (p - 2 ^ (n / 2)) (by omega)
    exact ⟨bs, hl, by rw [hv, Nat.add_sub_of_le h₁]⟩
  have asFn (bs : List Bool) (m : ℕ) (h : bs.length = m) :
      ∃ f : Fin m → Bool, List.ofFn f = bs := by
    subst m
    exact ⟨bs.get, List.ofFn_get bs⟩
  have hc : (P.offDiag ×ˢ (univ : Finset (Fin k → Bool))).card =
      P.card * (P.card - 1) * 2 ^ k := by
    simp [Nat.mul_sub]
  rw [← hc]
  refine card_le_card_of_surjOn (fun z => (halves (List.ofFn z.1), z.2)) ?_
  rintro ⟨⟨p, q⟩, g⟩ h
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp (mem_product.mp h).1
  obtain ⟨a, ha, ea⟩ := word p hp
  obtain ⟨b, hb, eb⟩ := word q hq
  let pad := List.replicate (n % 2) false
  obtain ⟨f, hf⟩ := asFn (a ++ (b ++ pad)) n (by simp [ha, hb, pad]; omega)
  have enc : halves (List.ofFn f) = (p, q) := by
    unfold halves
    rw [List.length_ofFn]
    simp only [hf, List.take_left' ha, List.drop_left' ha, List.take_left' hb, ea, eb]
  refine ⟨(f, g), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [enc]
    exact ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2, hne⟩
  · exact Prod.ext enc rfl

/-- In a dyadic interval, retain enough primes even after excluding one
specified operand. The square-root term comes from small prime powers. -/
private lemma prime_count (m : ℕ) (hm : 20 ≤ m) :
    let M := 2 ^ m
    let P := (Ico M (2*M)).filter Nat.Prime
    M ≤ 4 * (m+1) * (P.card - 1) := by
  intro M P
  have large : 32 * (m+1)^2 ≤ 2^m := by
    clear P M
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ 2 m]
      nlinarith
  change 32 * (m+1)^2 ≤ M at large
  have hM : 4 ≤ M := by nlinarith
  have hs : 4 * (m+1) * Nat.sqrt (2*M) ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 16 * (m+1)^2 * Nat.sqrt (2*M)^2 := by ring
      _ ≤ 16 * (m+1)^2 * (2*M) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = (32 * (m+1)^2) * M := by ring
      _ ≤ M^2 := by rw [sq M]; exact Nat.mul_le_mul_right M large
  have first : 4^M < M * ((2*M)^(Nat.sqrt (2*M) + P.card) * 4^(2*M/3)) :=
    (Nat.four_pow_lt_mul_centralBinom M hM).trans_le
      (Nat.mul_le_mul_left _ (central_bound M (by omega)))
  have lower : 2*M < m + ((m+1)*(Nat.sqrt (2*M) + P.card) + 2*(2*M/3)) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_succ' 2 m]
    exact first
  rw [mul_add] at lower
  have slack : 12 * (2*m+1) ≤ M := by nlinarith only [large, Nat.zero_le m, Nat.zero_le (m^2)]
  rw [mul_assoc 4 (m+1) (Nat.sqrt (2*M))] at hs
  rw [mul_assoc, Nat.mul_sub, mul_one]
  omega

private lemma pair_count (n : ℕ) (hn : 40 ≤ n) :
    let M := 2 ^ (n/2)
    let P := (Ico M (2*M)).filter Nat.Prime
    2^n ≤ n^3 * (P.card * (P.card-1)) := by
  intro M P
  have h : M ≤ 4 * (n/2+1) * (P.card-1) := prime_count (n/2) (by omega)
  have a : M ≤ 4 * n * (P.card-1) :=
    h.trans (Nat.mul_le_mul_right _ (by omega))
  have b : M ≤ 4 * n * P.card := a.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  calc
    2^n ≤ 2^(1+n/2+n/2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 * (M*M) := by rw [add_assoc, pow_add, pow_one, pow_add]
    _ ≤ 2 * ((4*n*P.card) * (4*n*(P.card-1))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul b a)
    _ = 32 * (n^2 * (P.card * (P.card-1))) := by ring
    _ ≤ n * (n^2 * (P.card * (P.card-1))) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1.H1 := by
  intro n k hn
  let P := (Ico (2^(n/2)) (2*2^(n/2))).filter Nat.Prime
  rw [pow_add]
  refine le_trans (Nat.mul_le_mul_right (2^k) (pair_count n hn)) ?_
  change n^3 * (P.card * (P.card-1)) * 2^k ≤ _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine (halves_count n k).trans (card_le_card ?_)
  intro z hz
  simp only [mem_filter] at hz ⊢
  exact hz
