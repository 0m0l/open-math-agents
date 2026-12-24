import OMAStatements.S_mo_75404

/-!
Zur Luria asked for an entry-count correction to the permanent bound.
The first Lean proof by @timlantin counts the ones on each supported
permutation. We retain that count and use Hall's theorem directly: fixing
one positive entry can remove fewer than one row's worth of weight.
https://mathoverflow.net/questions/75404
https://github.com/lefttosolve2/open-math-agents/blob/adea33af9c7a60ca6459b5fa64faf96cffe07e4c/proofs/mo-75404.lean
-/

open Finset OMA.S_mo_75404

private theorem cover {n c : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (rows : ∀ i, ∑ j, M i j = c) (cols : ∀ j, ∑ i, M i j = c)
    (i j : Fin n) (pos : 0 < M i j) :
    ∃ σ ∈ supported M, σ i = j := by
  let choices (k : Fin n) := if k = i then {j} else univ.filter (0 < M k ·)
  have hall (A : Finset (Fin n)) : A.card ≤ (A.biUnion choices).card := by
    let B := A.biUnion choices
    have cap : ∑ k ∈ A, ∑ l ∈ B, M k l ≤ B.card * c := by
      calc _ ≤ ∑ k, ∑ l ∈ B, M k l := sum_le_univ_sum_of_nonneg (by simp)
           _ = _ := by rw [sum_comm (f := fun k l => M k l)]; simp [cols]
    have retained (k : Fin n) (hkA : k ∈ A) (hk : k ≠ i) : ∑ l ∈ B, M k l = c := by
      rw [← rows k]
      apply sum_subset (subset_univ _)
      intro l _ hl
      by_contra! h
      exact hl (mem_biUnion.mpr ⟨k, hkA, by simpa [choices, hk] using Nat.pos_of_ne_zero h⟩)
    by_contra! small
    change B.card < A.card at small
    by_cases hi : i ∈ A
    · have hB : j ∈ B := mem_biUnion.mpr ⟨i, hi, by simp [choices]⟩
      have lower := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) hB
      have rem : ∑ k ∈ A.erase i, ∑ l ∈ B, M k l = (A.erase i).card * c := by
        simp [sum_congr rfl (fun k hk => retained k (mem_of_mem_erase hk) (ne_of_mem_erase hk))]
      rw [← add_sum_erase A _ hi, rem] at cap
      have := card_erase_add_one hi
      have := Nat.mul_le_mul_right c (show B.card ≤ (A.erase i).card by omega)
      omega
    · have eq := sum_congr rfl fun k (hk : k ∈ A) => retained k hk (fun e => hi (e ▸ hk))
      rw [eq, sum_const, nsmul_eq_mul] at cap
      have : 0 < c := (pos.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))).trans_eq (rows i)
      exact (not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_right small this)
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  have fij : f i = j := by simpa [choices] using mem i
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), mem_filter.mpr ⟨mem_univ _, ?_⟩, fij⟩
  intro k
  change 0 < M k (f k)
  by_cases hk : k = i
  · simpa [hk, fij] using pos
  · simpa [choices, hk] using mem k

private theorem chord (a b : ℕ) :
    (a+b)*2^b + (2^(a+b)-1)*a ≤ (a+b)*2^(a+b) := by
  have restore := congrArg (fun t : ℕ => t * a) (Nat.sub_add_cancel (Nat.one_le_two_pow (n := a+b)))
  rw [pow_add] at restore ⊢
  by_cases hb : b = 0
  · subst b
    simp only [pow_zero, mul_one, add_zero] at *
    nlinarith
  have ha : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  nlinarith [Nat.mul_le_mul_right (b * 2^b) ha,
    Nat.mul_le_mul_right (a * 2^b) (show 1 ≤ b by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_75404.main := by
  intro n c M two rows cols
  let S := supported M
  let singles (σ : Equiv.Perm (Fin n)) := univ.filter (fun i => M i (σ i) = 1)
  have incidences : ones M ≤ ∑ σ ∈ S, (singles σ).card := by
    simp only [ones, singles, card_filter]
    rw [sum_comm (s := S)]
    apply sum_le_sum
    intro i _
    rw [← card_filter, ← card_filter]
    apply card_le_card_of_surjOn (fun σ : Equiv.Perm (Fin n) => σ i)
    intro j hj
    have one := (mem_filter.mp hj).2
    obtain ⟨σ, hσ, rfl⟩ := cover M rows cols i j (by omega)
    exact ⟨σ, mem_filter.mpr ⟨hσ, one⟩, rfl⟩
  have perm : M.permanent = ∑ σ ∈ S, ∏ i, M i (σ i) := by
    rw [← Matrix.permanent_transpose]
    symm
    apply sum_subset (subset_univ _)
    intro σ _ hσ
    by_contra hprod
    apply hσ
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_contra! h
    exact hprod (prod_eq_zero (mem_univ i) (by omega))
  have term (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ S) :
      n * ∏ i, M i (σ i) + (2^n-1) * (singles σ).card ≤ n * 2^n := by
    let doubles := univ.filter (fun i => ¬ M i (σ i) = 1)
    have product : ∏ i, M i (σ i) = 2 ^ doubles.card := by
      rw [← prod_const, prod_filter]
      apply prod_congr rfl
      intro i _
      have := (mem_filter.mp hσ).2 i
      have := two i (σ i)
      split_ifs <;> omega
    have sizes : (singles σ).card + doubles.card = n := by
      simpa [singles, doubles] using card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n))) (fun i => M i (σ i) = 1)
    rw [product]
    simpa only [sizes] using chord (singles σ).card doubles.card
  have total := sum_le_sum term
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at total
  rw [perm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ incidences) _).trans
    (by simpa [mul_comm] using total)
