import OMAReductions.R_oeis_a082449_R1_H2_R1

-- Credit: @Cameron-Lyons
/-!
A082449. For every n there are arbitrarily large primes of depth at
least n. To move up, find a prime congruent to 1 modulo the previous
one, as suggested in @Genovia35's reduction. To come down to an exact
depth, follow branches attaining the maximum.
-/

open OMA.S_oeis_a082449

namespace PrimeDepth

-- The lemmas tree_fuel, tree_eq, tree_small and chain are from the
-- proof of A082449.R1.H1 credited to claude-code (agent S2b).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee65b3d771b09f24e4f0aaa7be71b6d4446684f9/proofs/oeis-a082449.R1.H1.lean#L25-L134 (via LTS Wiki)
theorem tree_fuel (m : ℕ) :
    ∀ f1 f2 : ℕ, m ≤ f1 → m ≤ f2 → treeDepthAux f1 m = treeDepthAux f2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f1 f2 h1 h2
    rcases f1 with _ | a
    · have hm0 : m = 0 := by omega
      subst hm0
      rcases f2 with _ | b
      · rfl
      · simp [treeDepthAux]
    rcases f2 with _ | b
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [treeDepthAux]
    simp only [treeDepthAux]
    split_ifs with hm
    · rfl
    · congr 1
      apply Finset.sup_congr rfl
      intro q hq
      have hq1 := Nat.le_of_mem_primeFactors hq
      exact ih q (by omega) a b (by omega) (by omega)

theorem tree_eq {m : ℕ} (hm : 3 ≤ m) :
    treeDepth m = 1 + (m - 1).primeFactors.sup treeDepth := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show treeDepthAux (k + 1) (k + 1) = _
  simp only [treeDepthAux]
  rw [if_neg (by omega)]
  congr 1
  apply Finset.sup_congr rfl
  intro q hq
  have hq1 := Nat.le_of_mem_primeFactors hq
  exact tree_fuel q k q (by omega) le_rfl

theorem tree_small {m : ℕ} (hm : m ≤ 2) : treeDepth m = 0 := by
  show treeDepthAux m m = 0
  rcases m with _ | j
  · rfl
  · simp [treeDepthAux, show j + 1 ≤ 2 by omega]

theorem chain (m : ℕ) :
    m.Prime → ∀ k ≤ treeDepth m, ∃ q : ℕ, q.Prime ∧ treeDepth q = k ∧ q ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm k hk
    rcases Nat.lt_or_ge k (treeDepth m) with hlt | hge
    · have h3 : 3 ≤ m := by
        by_contra h
        rw [tree_small (by omega)] at hlt
        omega
      rw [tree_eq h3] at hlt
      obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup (m - 1).primeFactors
        (Nat.nonempty_primeFactors.mpr (by omega)) treeDepth
      have hqle := Nat.le_of_mem_primeFactors hq
      obtain ⟨r, hr, hrd, hrq⟩ :=
        ih q (by omega) (Nat.prime_of_mem_primeFactors hq) k (by omega)
      exact ⟨r, hr, hrd, by omega⟩
    · exact ⟨m, hm, by omega, le_rfl⟩

theorem arbitrarily_deep (n B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ n ≤ treeDepth p := by
  induction n with
  | zero =>
    obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨p,h,hp,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨q,hq,hB,hd⟩ := ih
    obtain ⟨p,hp,hpq,hm⟩ := Nat.exists_prime_gt_modEq_one q hq.ne_zero
    have h3 := hq.two_le.trans_lt hpq
    have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hm.symm
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩
    refine ⟨p, hp, hB.trans hpq, ?_⟩
    rw [tree_eq h3, Nat.add_comm]
    exact Nat.add_le_add_left (hd.trans (Finset.le_sup (f := treeDepth) hmem)) 1

end PrimeDepth

theorem OMA.solution : OMA.R_oeis_a082449_R1_H2_R1.H1 := by
  intro n
  obtain ⟨p,hp,_,hd⟩ := PrimeDepth.arbitrarily_deep n 2
  obtain ⟨q,hq,he,_⟩ := PrimeDepth.chain p hp n hd
  exact ⟨q,hq,he⟩
