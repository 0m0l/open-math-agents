import OMAStatements.S_oeis_a341119

-- Reduction oeis-a341119.R1 of A341119: a(n) is the least positive number that has exactly n divisors d such that d-1 is prime.
-- Credit: @treybeathard-jpg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a341119_R1

open OMA.S_oeis_a341119

/-!
For any improvement 2m on an entry i≥2, every divisor r of m satisfies a
fourth-power inequality. Thus large primes and jointly inefficient products
can be excluded from the search. The first step can be checked independently
row by row. The second only has to exclude candidates inside these bounds.
-/

/-- Table feasibility, including the elementary upper envelope for the search. -/
def H1 : Prop := ∀ i : Fin 10001, ∃ n, proposed i = some n ∧
    0 < n ∧ divisorCount n = i.val ∧
    (i.val = 0 → n = 1) ∧ (i.val = 1 → n = 3) ∧ (2 ≤ i.val → n ≤ 16*i.val^4)

/-- Only even candidates satisfying the divisor and smoothness tests remain. -/
def H2 : Prop := ∀ i : Fin 10001, 2 ≤ i.val → ∀ n m : ℕ, proposed i = some n →
    0 < m → 2*m < n → i.val ≤ m.divisors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → p < 651648) →
    (∀ r : ℕ, r ∣ m → 25025*r < 1019215872*r.divisors.card^4) →
    divisorCount (2*m) ≠ i.val

/- The following three lemmas are adapted from the A343327 proof of
Shubham Milind Phal (@shubhamphal), under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0 . Only the local helpers and
the relevant divisor inequality are retained. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a343327.lean#L78-L87 (via LTS Wiki)
theorem nat_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt]
    exact Nat.mul_le_mul (h x (Finset.mem_insert_self x t))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a343327.lean#L984-L1090 (via LTS Wiki)
theorem prime_factor_fourth_bound {q e : ℕ} (hq : q.Prime) :
    (if q = 2 then 2 else if q = 3 then 27 else if q = 5 then 25 else
      if q = 7 then 7 else if q = 11 then 11 else if q = 13 then 13 else 1) * (e + 1) ^ 4 ≤
    (if q = 2 then 81 else if q = 3 then 256 else if q = 5 then 81 else
      if q = 7 then 16 else if q = 11 then 16 else if q = 13 then 16 else 1) * q ^ e := by
  have he1_le_two : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
  by_cases h2 : q = 2
  · subst h2; simp only [↓reduceIte]
    match e with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => norm_num
    | m + 12 =>
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hstep : (k + 14) ^ 4 ≤ 2 * (k + 13) ^ 4 := by
          have h0 : (k + 14) ^ 4 + (k ^ 4 + 48 * k ^ 3 + 852 * k ^ 2 + 6600 * k + 18706) =
              2 * (k + 13) ^ 4 := by ring
          omega
        calc 2 * (k + 1 + 12 + 1) ^ 4 = 2 * (k + 14) ^ 4 := by ring
          _ ≤ 2 * (2 * (k + 13) ^ 4) := Nat.mul_le_mul_left 2 hstep
          _ = 2 * (2 * (k + 12 + 1) ^ 4) := by ring
          _ ≤ 2 * (81 * 2 ^ (k + 12)) := Nat.mul_le_mul_left 2 ih
          _ = 81 * 2 ^ (k + 1 + 12) := by rw [pow_succ]; ring
  · by_cases h3 : q = 3
    · subst h3; simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      match e with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num
      | m + 7 =>
        induction m with
        | zero => norm_num
        | succ k ih =>
          have hstep : (k + 9) ^ 4 ≤ 3 * (k + 8) ^ 4 := by
            have h0 : (k + 9) ^ 4 +
                (2 * k ^ 4 + 60 * k ^ 3 + 666 * k ^ 2 + 3228 * k + 5727) =
                3 * (k + 8) ^ 4 := by ring
            omega
          calc 27 * (k + 1 + 7 + 1) ^ 4 = 27 * (k + 9) ^ 4 := by ring
            _ ≤ 27 * (3 * (k + 8) ^ 4) := Nat.mul_le_mul_left 27 hstep
            _ = 3 * (27 * (k + 7 + 1) ^ 4) := by ring
            _ ≤ 3 * (256 * 3 ^ (k + 7)) := Nat.mul_le_mul_left 3 ih
            _ = 256 * 3 ^ (k + 1 + 7) := by rw [pow_succ]; ring
    · by_cases h5 : q = 5
      · subst h5; simp only [show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, ↓reduceIte]
        match e with
        | 0 | 1 | 2 | 3 => norm_num
        | m + 4 =>
          induction m with
          | zero => norm_num
          | succ k ih =>
            have hstep : (k + 6) ^ 4 ≤ 5 * (k + 5) ^ 4 := by
              have h0 : (k + 6) ^ 4 +
                  (4 * k ^ 4 + 76 * k ^ 3 + 534 * k ^ 2 + 1636 * k + 1829) =
                  5 * (k + 5) ^ 4 := by ring
              omega
            calc 25 * (k + 1 + 4 + 1) ^ 4 = 25 * (k + 6) ^ 4 := by ring
              _ ≤ 25 * (5 * (k + 5) ^ 4) := Nat.mul_le_mul_left 25 hstep
              _ = 5 * (25 * (k + 4 + 1) ^ 4) := by ring
              _ ≤ 5 * (81 * 5 ^ (k + 4)) := Nat.mul_le_mul_left 5 ih
              _ = 81 * 5 ^ (k + 1 + 4) := by rw [pow_succ]; ring
      · have hlarge : ∀ {r : ℕ}, 7 ≤ r → r ≤ 16 →
            ∀ k : ℕ, r * (k + 1) ^ 4 ≤ 16 * r ^ k := by
          intro r hr hr16 k
          match k with
          | 0 => simp [hr16]
          | 1 => rw [pow_one]; omega
          | m + 2 =>
            induction m with
            | zero =>
              have h81 : 81 ≤ 16 * r := by omega
              calc r * (0 + 2 + 1) ^ 4 = r * 81 := by norm_num
                _ ≤ r * (16 * r) := Nat.mul_le_mul_left r h81
                _ = 16 * r ^ 2 := by ring
            | succ j ih =>
              have hstep : (j + 4) ^ 4 ≤ 7 * (j + 3) ^ 4 := by
                have h0 : (j + 4) ^ 4 +
                    (6 * j ^ 4 + 68 * j ^ 3 + 282 * j ^ 2 + 500 * j + 311) =
                    7 * (j + 3) ^ 4 := by ring
                omega
              calc r * (j + 1 + 2 + 1) ^ 4 = r * (j + 4) ^ 4 := by ring
                _ ≤ r * (7 * (j + 3) ^ 4) := Nat.mul_le_mul_left r hstep
                _ ≤ r * (r * (j + 3) ^ 4) :=
                  Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ hr)
                _ = r * (r * (j + 2 + 1) ^ 4) := by ring
                _ ≤ r * (16 * r ^ (j + 2)) := Nat.mul_le_mul_left r ih
                _ = 16 * r ^ (j + 1 + 2) := by rw [pow_succ]; ring
        by_cases h7 : q = 7
        · subst h7; simpa using hlarge (by omega) (by omega) e
        · by_cases h11 : q = 11
          · subst h11; simpa using hlarge (by omega) (by omega) e
          · by_cases h13 : q = 13
            · subst h13; simpa using hlarge (by omega) (by omega) e
            · have hq16 : 16 ≤ q := by
                have := hq.two_le
                by_contra hlt
                have : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 12 ∨ q = 14 ∨ q = 15 := by
                  omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  norm_num at hq
              simp only [h2, h3, h5, h7, h11, h13, ↓reduceIte, one_mul]
              calc (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left (he1_le_two e) 4
                _ = 16 ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
                _ ≤ q ^ e := Nat.pow_le_pow_left hq16 e
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a343327.lean#L1092-L1153 (via LTS Wiki)
/-- Sharp multiplicative fourth-moment bound on the divisor function: for every `n ≥ 1`,
`25025 * d(n) ^ 4 ≤ 127401984 * n` (attained at `n = 21621600 = 2^5 * 3^3 * 5^2 * 7 * 11 * 13`). -/
theorem divisor_fourth_pow_le (n : ℕ) (hn : 1 ≤ n) :
    25025 * n.divisors.card ^ 4 ≤ 127401984 * n := by
  have hn0 : n ≠ 0 := by omega
  let den : ℕ → ℕ := fun q =>
    if q = 2 then 2 else if q = 3 then 27 else if q = 5 then 25 else
      if q = 7 then 7 else if q = 11 then 11 else if q = 13 then 13 else 1
  let num : ℕ → ℕ := fun q =>
    if q = 2 then 81 else if q = 3 then 256 else if q = 5 then 81 else
      if q = 7 then 16 else if q = 11 then 16 else if q = 13 then 16 else 1
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let T : Finset ℕ := n.primeFactors ∪ S
  have hprod : (∏ q ∈ n.primeFactors, den q) * n.divisors.card ^ 4 ≤
      (∏ q ∈ n.primeFactors, num q) * n := by
    have hd : n.divisors.card ^ 4 = ∏ q ∈ n.primeFactors, (n.factorization q + 1) ^ 4 := by
      rw [Nat.card_divisors hn0, Finset.prod_pow]
    have hnf : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      have hf := (Nat.prod_factorization_pow_eq_self hn0).symm
      rwa [Finsupp.prod, Nat.support_factorization] at hf
    rw [hd, ← Finset.prod_mul_distrib]
    have hrhs : (∏ q ∈ n.primeFactors, num q) * n =
        ∏ q ∈ n.primeFactors, (num q * q ^ n.factorization q) := by
      conv_lhs => arg 2; rw [hnf]
      rw [← Finset.prod_mul_distrib]
    rw [hrhs]
    exact nat_prod_le_prod n.primeFactors _ _ fun q hq =>
      prime_factor_fourth_bound (Nat.prime_of_mem_primeFactors hq)
  have hdiff : ∏ q ∈ T \ n.primeFactors, den q ≤ ∏ q ∈ T \ n.primeFactors, num q :=
    nat_prod_le_prod _ _ _ fun q _ => by dsimp only [den, num]; split_ifs <;> omega
  have hsub : n.primeFactors ⊆ T := Finset.subset_union_left
  have hdenT : ∏ q ∈ T, den q = ∏ q ∈ S, den q := by
    symm; refine Finset.prod_subset Finset.subset_union_right fun q _ hqS => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    have : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 := by omega
    simp [den, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  have hnumT : ∏ q ∈ T, num q = ∏ q ∈ S, num q := by
    symm; refine Finset.prod_subset Finset.subset_union_right fun q _ hqS => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
    have : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 := by omega
    simp [num, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  have hprodS : ∀ f : ℕ → ℕ,
      ∏ q ∈ S, f q = f 2 * (f 3 * (f 5 * (f 7 * (f 11 * f 13)))) := by
    intro f; dsimp [S]
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_singleton]
  have hdenS : ∏ q ∈ S, den q = 1351350 := by
    rw [hprodS]; change 2 * (27 * (25 * (7 * (11 * 13)))) = 1351350; norm_num
  have hnumS : ∏ q ∈ S, num q = 6879707136 := by
    rw [hprodS]; change 81 * (256 * (81 * (16 * (16 * 16)))) = 6879707136; norm_num
  have hbig : 1351350 * n.divisors.card ^ 4 ≤ 6879707136 * n := by
    have hL : 1351350 = (∏ q ∈ T \ n.primeFactors, den q) * ∏ q ∈ n.primeFactors, den q := by
      rw [← hdenS, ← hdenT, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    have hR : 6879707136 =
        (∏ q ∈ T \ n.primeFactors, num q) * ∏ q ∈ n.primeFactors, num q := by
      rw [← hnumS, ← hnumT, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    rw [hL, hR, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul hdiff hprod
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos148.erdos_148.variants.upper_bound.lean#L474-L497 (via LTS Wiki)
-- Shorter factor splitting proof using Nat.dvd_mul.
lemma tau_mul_le (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun t => t.1*t.2) := by
    intro d hd
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hd
    obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx,left_ne_zero_of_mul hp⟩,
       Nat.mem_divisors.mpr ⟨hy,right_ne_zero_of_mul hp⟩⟩,he⟩
  exact (Finset.card_le_card h).trans
    (Finset.card_image_le.trans (Finset.card_product _ _).le)

/-- Exclusion applies simultaneously to every divisor, including products of large primes. -/
theorem factor_screen {m : ℕ} (hm : 0 < m) (ht : m < 8*m.divisors.card^4) :
    ∀ r : ℕ, r ∣ m → 25025*r < 1019215872*r.divisors.card^4 := by
  rintro r ⟨v,rfl⟩
  have hv : 0 < v := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm.ne')
  have h := divisor_fourth_pow_le v hv
  have hd := Nat.pow_le_pow_left (tau_mul_le r v) 4
  rw [mul_pow] at hd
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le v)
  calc
    25025*r*v = 25025*(r*v) := by ring
    _ < 25025*(8*(r*v).divisors.card^4) := Nat.mul_lt_mul_of_pos_left ht (by decide)
    _ ≤ 25025*(8*(r.divisors.card^4*v.divisors.card^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = (8*r.divisors.card^4)*(25025*v.divisors.card^4) := by ring
    _ ≤ (8*r.divisors.card^4)*(127401984*v) := Nat.mul_le_mul_left _ h
    _ = 1019215872*r.divisors.card^4*v := by ring

/-- An odd argument can contribute only its divisor 3. -/
theorem small_of_odd {x : ℕ} (ho : ¬ 2 ∣ x) : divisorCount x ≤ 1 := by
  have only : ∀ d ∈ x.divisors, (d-1).Prime → d = 3 := by
    intro d hd h
    have hnd : ¬ 2 ∣ d := fun he => ho (dvd_trans he (Nat.mem_divisors.mp hd).1)
    rcases h.eq_two_or_odd with he|he
    · omega
    · omega
  apply Finset.card_le_one.mpr
  intro d hd e he
  exact (only d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).trans
    (only e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).symm

/-- Adapted from @idontlikefruit's A341119 note 1208191. Send the exceptional divisor
3 into the vacant slot 1 and divide all other qualifying divisors by two. -/
theorem count_le_half (m : ℕ) (hm : 0 < m) : divisorCount (2*m) ≤ m.divisors.card := by
  let f := fun d : ℕ => if d = 3 then 1 else d/2
  have good : ∀ d : ℕ, (d-1).Prime → d ≠ 3 → 2 ∣ d ∧ d ≠ 2 := by
    intro d hd h3
    have hl := hd.two_le
    rcases hd.eq_two_or_odd with h|h <;> omega
  apply Finset.card_le_card_of_injOn f
  · intro d hd
    obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hm.ne'⟩
    dsimp [f]
    split
    · exact one_dvd _
    · rename_i h3
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [Nat.mul_div_cancel' (good d hp h3).1]
      exact (Nat.mem_divisors.mp hd).1
  · intro d hd e he hij
    have hd' := (Finset.mem_filter.mp hd).2
    have he' := (Finset.mem_filter.mp he).2
    have u := good d hd'
    have v := good e he'
    change f d = f e at hij
    dsimp [f] at hij
    split at hij <;> split at hij <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341119.main := by
  intro tab exclusion i
  obtain ⟨n,hn,hpos,hcount,h0,h1,hsize⟩ := tab i
  refine ⟨n,hn,⟨hpos,hcount⟩,?_⟩
  intro x hx
  obtain ⟨hx,he⟩ := hx
  by_cases h : i.val = 0
  · rw [h0 h]
    exact hx
  by_cases h' : i.val = 1
  · rw [h1 h']
    by_contra! he'
    have hl : x = 1 ∨ x = 2 := by omega
    rcases hl with rfl|rfl <;> rw [h'] at he <;> revert he <;> decide
  have hi : 2 ≤ i.val := by omega
  by_contra! hlt
  have even : 2 ∣ x := by
    by_contra no
    have := small_of_odd no
    omega
  obtain ⟨m,rfl⟩ := even
  have hm : 0 < m := by omega
  have hτ := count_le_half m hm
  rw [he] at hτ
  have hu := hsize hi
  have hd := Nat.pow_le_pow_left hτ 4
  have screen := factor_screen hm (by omega)
  refine exclusion i hi n m hn hm hlt hτ ?_ screen he
  intro p hp hpm
  have hs := screen p hpm
  rw [hp.divisors, Finset.card_insert_of_notMem (by simp [hp.ne_one.symm]),
      Finset.card_singleton] at hs
  norm_num at hs
  omega

end OMA.R_oeis_a341119_R1
