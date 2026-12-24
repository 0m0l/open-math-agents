import OMAReductions.R_Erdos976_erdos_976_parts_i_R2

-- Reduction Erdos976.erdos_976.parts.i.R2.H2.R2 of step Erdos976.erdos_976.parts.i.R2.H2
-- Credit: @Sovexe
-- Uses LaneC976.eval_ne_zero and LaneC976.natAbs_eval_le from #264470.

namespace OMA.R_Erdos976_erdos_976_parts_i_R2_H2_R2

open Polynomial Finset OMA.R_Erdos976_erdos_976_parts_i_R2

/-- Count inputs with a single prime divisor in the window. -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∀ A : ℕ, 0 < A → ∃ B C k₀ : ℕ, 0 < B ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ j : ℕ, k < A * 2 ^ j → B * j ≤ k →
        let P := fun m : ℕ => (Ioc (2^(k+j)) (2^(k+j+1))).filter
          (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ))
        k * ((Icc 1 (2^k)).filter fun m => (P m).card = 1).card ≤ C * 2^k

/-- Count inputs with multiple distinct prime divisors in the window.
This estimate is needed only in degree at least three. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 3 ≤ f.natDegree →
    ∀ A : ℕ, 0 < A → ∃ B C k₀ : ℕ, 0 < B ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ j : ℕ, k < A * 2 ^ j → B * j ≤ k →
        let P := fun m : ℕ => (Ioc (2^(k+j)) (2^(k+j+1))).filter
          (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ))
        k * ((Icc 1 (2^k)).filter fun m => 2 ≤ (P m).card).card ≤ C * 2^k

lemma few_factors (S d k j : ℕ) (hd : 2 ≤ d) (large : S < 2^j)
    (P : Finset ℕ) (lower : ∀ p ∈ P, 2^(k+j) < p)
    (upper : (∏ p ∈ P, p) ≤ S * (2^k)^d) : P.card < d := by
  by_contra! many
  have lt : S < (2^j)^d := large.trans_le (by
    simpa using Nat.pow_le_pow_right (show 0 < 2^j by positivity) (show 1 ≤ d by omega))
  have bad : S * (2^k)^d < S * (2^k)^d := calc
    _ < (2^j)^d * (2^k)^d := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ = (2^(k+j))^d := by rw [← mul_pow, ← pow_add, Nat.add_comm j k]
    _ ≤ (2^(k+j))^P.card := Nat.pow_le_pow_right (by positivity) many
    _ = ∏ _p ∈ P, 2^(k+j) := by simp
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (lower p hp).le)
    _ ≤ _ := upper
  exact lt_irrefl _ bad

theorem main : H1 → H2 → OMA.R_Erdos976_erdos_976_parts_i_R2.H2 := by
  intro single multi f hf hd A hA
  obtain ⟨S, _, growth⟩ := LaneC976.natAbs_eval_le f
  obtain ⟨B,C,K,hB,hs⟩ := single f hf hd A hA
  have second : ∃ D E L : ℕ, 3 ≤ f.natDegree →
      ∀ k : ℕ, L ≤ k → ∀ j : ℕ, k < A * 2 ^ j → D * j ≤ k →
        let P := fun m : ℕ => (Ioc (2^(k+j)) (2^(k+j+1))).filter
          (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ))
        k * ((Icc 1 (2^k)).filter fun m => 2 ≤ (P m).card).card ≤ E * 2^k := by
    by_cases h : 3 ≤ f.natDegree
    · obtain ⟨D,E,L,_,he⟩ := multi f hf h A hA
      exact ⟨D,E,L,fun _ => he⟩
    · exact ⟨0,0,0,fun hh => (h hh).elim⟩
  obtain ⟨D,E,L,he⟩ := second
  refine ⟨max B D, (C+E)*f.natDegree, max (max K L) (A*S), by omega, ?_⟩
  intro k hk j low high R hR
  let P := fun m : ℕ => (Ioc (2^(k+j)) (2^(k+j+1))).filter
    (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ))
  let I := Icc 1 (2^k : ℕ)
  let U := I.filter fun m => (P m).card = 1
  let V := I.filter fun m => 2 ≤ (P m).card
  have large : S < 2^j := by
    by_contra! h
    have := Nat.mul_le_mul_left A h
    omega
  have few (m : ℕ) (hm : m ∈ I) : (P m).card < f.natDegree := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    have nz := LaneC976.eval_ne_zero hf hd (m : ℤ)
    apply few_factors S _ k j hd large _ (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
    have dvd : (∏ p ∈ P m, p) ∣ (f.eval (m : ℤ)).natAbs :=
      prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.1.prime)
        (fun p hp => Int.natCast_dvd_natCast.mp (by
          rw [Int.natCast_natAbs, dvd_abs]
          exact (mem_filter.mp hp).2.2))
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd).trans
      ((growth m lo).trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hi _)))
  have hu : k * U.card ≤ C * 2^k :=
    hs k (by omega) j low ((Nat.mul_le_mul_right j (le_max_left B D)).trans high)
  have hv : k * V.card ≤ E * 2^k := by
    by_cases e : V = ∅
    · simp [e]
    obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨mem,big⟩ := mem_filter.mp hm
    have := few m mem
    exact he (by omega) k (by omega) j low ((Nat.mul_le_mul_right j (le_max_right B D)).trans high)
  have sub : R ⊆ (U ∪ V).biUnion P := by
    intro p hp
    obtain ⟨prime,lo,hi,m,hm,dvd⟩ := hR p hp
    have hit : p ∈ P m := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,prime,dvd⟩
    refine mem_biUnion.mpr ⟨m,?_,hit⟩
    have pos := card_pos.mpr (show (P m).Nonempty from ⟨p,hit⟩)
    by_cases eq : (P m).card = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,by omega⟩)
  have cnt : R.card ≤ (U.card+V.card)*f.natDegree := calc
    _ ≤ ∑ m ∈ U ∪ V, (P m).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _m ∈ U ∪ V, f.natDegree := by
      apply sum_le_sum
      intro m hm
      apply le_of_lt (few m _)
      rcases mem_union.mp hm with h | h <;> exact (mem_filter.mp h).1
    _ = (U ∪ V).card*f.natDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_union_le _ _)
  calc
    _ ≤ k * ((U.card+V.card)*f.natDegree) := Nat.mul_le_mul_left _ cnt
    _ = (k*U.card+k*V.card)*f.natDegree := by ring
    _ ≤ (C*2^k+E*2^k)*f.natDegree := Nat.mul_le_mul_right _ (Nat.add_le_add hu hv)
    _ = _ := by ring

end OMA.R_Erdos976_erdos_976_parts_i_R2_H2_R2
