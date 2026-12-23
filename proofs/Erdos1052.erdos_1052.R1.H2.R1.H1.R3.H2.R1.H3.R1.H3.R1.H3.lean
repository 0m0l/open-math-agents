import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1.H3.R1.H3.R1.H3: Subbarao-Warren finiteness: with at most m+1 prime components the equation prod (1 + q) = 2 prod q bounds every component, hence n
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1_H3_R1_H3_R1.H3 := by
  have famCore : ∀ k A B : ℕ, 0 < A → ∃ N : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ), S.card ≤ k → (∀ i ∈ S, 0 < q i) → A * ∏ i ∈ S, (1 + q i) = B * ∏ i ∈ S, q i → ∀ i ∈ S, q i ≤ N := by
    have aux : ∀ x n : ℕ, n ≤ x → (1 + x) ^ n * (x - n) ≤ x ^ (n + 1) := by
      intro x n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        obtain ⟨y, hy⟩ : ∃ y, x = n + 1 + y := ⟨x - (n + 1), by omega⟩
        have e1 : x - (n + 1) = y := by omega
        have e2 : x - n = y + 1 := by omega
        rw [e1]
        rw [e2] at h1
        have h2 : (1 + x) * y ≤ x * (y + 1) := by
          have hyx : y ≤ x := by omega
          calc (1 + x) * y = y + x * y := by ring
            _ ≤ x + x * y := by omega
            _ = x * (y + 1) := by ring
        calc (1 + x) ^ (n + 1) * y = (1 + x) ^ n * ((1 + x) * y) := by ring
          _ ≤ (1 + x) ^ n * (x * (y + 1)) := Nat.mul_le_mul_left _ h2
          _ = x * ((1 + x) ^ n * (y + 1)) := by ring
          _ ≤ x * x ^ (n + 1) := Nat.mul_le_mul_left _ h1
          _ = x ^ (n + 1 + 1) := by ring
    intro k
    induction k with
    | zero =>
      intro A B hA
      refine ⟨0, ?_⟩
      intro S q hc _ _ i hi
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS] at hi
      simp at hi
    | succ k ih =>
      intro A B hA
      choose g hg using fun x : ℕ => ih (A * (1 + x)) (B * x) (Nat.mul_pos hA (by omega))
      refine ⟨(A + 1) * (k + 1) + ∑ y ∈ Finset.range ((A + 1) * (k + 1) + 1), g y, ?_⟩
      intro S q hc hpos heq i hi
      have hne : S.Nonempty := ⟨i, hi⟩
      obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S q hne
      obtain ⟨x, hx⟩ : ∃ x, x = q i0 := ⟨_, rfl⟩
      have hmin' : ∀ j ∈ S, x ≤ q j := by
        intro j hj
        rw [hx]
        exact hmin j hj
      have hxpos : 0 < x := by
        rw [hx]
        exact hpos i0 hi0
      have hQpos : 0 < ∏ j ∈ S, q j := Finset.prod_pos hpos
      have hE1 : (∏ j ∈ S, (1 + q j)) * x ^ S.card ≤ (∏ j ∈ S, q j) * (1 + x) ^ S.card := by
        have h1 : ∏ j ∈ S, ((1 + q j) * x) ≤ ∏ j ∈ S, (q j * (1 + x)) := by
          apply Finset.prod_le_prod
          · intro j _
            exact Nat.zero_le _
          · intro j hj
            have hm := hmin' j hj
            calc (1 + q j) * x = x + q j * x := by ring
              _ ≤ q j + q j * x := by omega
              _ = q j * (1 + x) := by ring
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
        exact h1
      have hBA : A + 1 ≤ B := by
        by_contra hcon
        have hBle : B ≤ A := by omega
        have hlt : ∏ j ∈ S, q j < ∏ j ∈ S, (1 + q j) :=
          Finset.prod_lt_prod_of_nonempty hpos (fun j _ => by omega) hne
        have h1 : A * ∏ j ∈ S, (1 + q j) ≤ A * ∏ j ∈ S, q j := by
          rw [heq]
          exact Nat.mul_le_mul_right _ hBle
        have h2 := Nat.le_of_mul_le_mul_left h1 hA
        omega
      obtain ⟨n, hn⟩ : ∃ n, n = S.card := ⟨_, rfl⟩
      rw [← hn] at hE1 hc
      have hE2 : (A + 1) * x ^ n ≤ A * (1 + x) ^ n := by
        have h1 : (∏ j ∈ S, q j) * ((A + 1) * x ^ n) ≤ (∏ j ∈ S, q j) * (A * (1 + x) ^ n) := by
          calc (∏ j ∈ S, q j) * ((A + 1) * x ^ n) ≤ (∏ j ∈ S, q j) * (B * x ^ n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBA)
            _ = (B * ∏ j ∈ S, q j) * x ^ n := by ring
            _ = (A * ∏ j ∈ S, (1 + q j)) * x ^ n := by rw [heq]
            _ = A * ((∏ j ∈ S, (1 + q j)) * x ^ n) := by ring
            _ ≤ A * ((∏ j ∈ S, q j) * (1 + x) ^ n) := Nat.mul_le_mul_left _ hE1
            _ = (∏ j ∈ S, q j) * (A * (1 + x) ^ n) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hQpos
      have hxX : x ≤ (A + 1) * (k + 1) := by
        by_cases hxn : x ≤ n
        · have h7 : (A + 1) * (k + 1) = A * (k + 1) + (k + 1) := by ring
          omega
        · have hnx : n ≤ x := by omega
          have h1 := aux x n hnx
          obtain ⟨d, hd⟩ : ∃ d, x = n + d := ⟨x - n, by omega⟩
          have e : x - n = d := by omega
          rw [e] at h1
          have h2 : x ^ n * ((A + 1) * d) ≤ x ^ n * (A * x) := by
            calc x ^ n * ((A + 1) * d) = ((A + 1) * x ^ n) * d := by ring
              _ ≤ (A * (1 + x) ^ n) * d := Nat.mul_le_mul_right _ hE2
              _ = A * ((1 + x) ^ n * d) := by ring
              _ ≤ A * x ^ (n + 1) := Nat.mul_le_mul_left _ h1
              _ = x ^ n * (A * x) := by ring
          have h3 : (A + 1) * d ≤ A * x := Nat.le_of_mul_le_mul_left h2 (pow_pos hxpos n)
          have h4 : (A + 1) * d = A * d + d := by ring
          have h5 : A * x = A * n + A * d := by
            rw [hd]
            ring
          have h6 : A * n ≤ A * (k + 1) := Nat.mul_le_mul_left _ hc
          have h7 : (A + 1) * (k + 1) = A * (k + 1) + (k + 1) := by ring
          omega
      have eR := Finset.mul_prod_erase S (fun j => 1 + q j) hi0
      have eQ := Finset.mul_prod_erase S (fun j => q j) hi0
      have heq' : (A * (1 + x)) * ∏ j ∈ S.erase i0, (1 + q j) = (B * x) * ∏ j ∈ S.erase i0, q j := by
        rw [← eR, ← eQ] at heq
        rw [hx]
        calc A * (1 + q i0) * ∏ j ∈ S.erase i0, (1 + q j)
              = A * ((1 + q i0) * ∏ j ∈ S.erase i0, (1 + q j)) := by ring
          _ = B * (q i0 * ∏ j ∈ S.erase i0, q j) := heq
          _ = B * q i0 * ∏ j ∈ S.erase i0, q j := by ring
      have hcard : (S.erase i0).card ≤ k := by
        rw [Finset.card_erase_of_mem hi0]
        omega
      have hrest := hg x (S.erase i0) q hcard (fun j hj => hpos j (Finset.mem_of_mem_erase hj)) heq'
      by_cases hii : i = i0
      · rw [hii, ← hx]
        omega
      · have h1 := hrest i (Finset.mem_erase.mpr ⟨hii, hi⟩)
        have h2 : g x ≤ ∑ y ∈ Finset.range ((A + 1) * (k + 1) + 1), g y :=
          Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        omega
  have upB : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ k → ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ N := by
    intro k
    obtain ⟨N, hN⟩ := famCore k 1 2 Nat.one_pos
    refine ⟨N, fun n h hc p hp => ?_⟩
    have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp h.2
    have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
      exact Nat.factorization_prod_pow_eq_self hn
    refine hN n.primeFactors (fun p => p ^ n.factorization p) hc ?_ ?_ p hp
    · intro i hi
      exact pow_pos (Nat.prime_of_mem_primeFactors hi).pos _
    · rw [one_mul, hprod, hself]
  show ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ m → n ≤ N
  intro m
  obtain ⟨N0, hN0⟩ := upB (m + 1)
  refine ⟨(N0 + 1) ^ (m + 1), ?_⟩
  intro n h _ S hS hcard
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp h.2
  have hsub : n.primeFactors ⊆ insert 2 (S ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdv := Nat.dvd_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
      have hpos := hpp.factorization_pos_of_dvd hn hdv
      by_cases h1 : n.factorization p = 1
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h2, h1⟩)
      · refine Or.inl ((hS p).mpr ⟨hpp, h2, ?_⟩)
        exact (hpp.pow_dvd_iff_le_factorization hn).mpr (by omega)
  have hc : n.primeFactors.card ≤ m + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le 2 (S ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    have h3 := Finset.card_union_le S (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    omega
  have hb := hN0 n h hc
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
    exact Nat.factorization_prod_pow_eq_self hn
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hself.symm
    _ ≤ ∏ _p ∈ n.primeFactors, (N0 + 1) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hb p hp).trans (Nat.le_succ _))
    _ = (N0 + 1) ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ (N0 + 1) ^ (m + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) hc
