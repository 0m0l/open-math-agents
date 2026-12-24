import OMAReductions.R_Green59_green_59_R1_H2_R1

/-! Separate the explicit five-halves range from large rough inputs. -/

namespace OMA.R_Green59_green_59_R1_H2_R1_H2_R1

open Filter

/-- Explicit coverage up to the five-halves threshold. -/
def H1 : Prop :=
  ∀ {y j N n : ℕ}, 2 ≤ y → y^j ≤ N → 2 ≤ n → 800*n^2 ≤ y^5 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∀ q : ℕ, q ∈ a.primeFactors ∨ q ∈ b.primeFactors → q ^ j ≤ N

/-- Bounded product coverage for the remaining rough inputs. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ᶠ y : ℕ in Filter.atTop,
    ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) →
      800*n^2 > y^5 →
      n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧
        l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧
        (∀ a ∈ r, 0 < a ∧ a ≤ y)


theorem smoothOfPacking {y : ℕ} {l : List ℕ} (h : ∀ a ∈ l, 0 < a ∧ a ≤ y) :
    0 < l.prod ∧ ∀ p ∈ l.prod.primeFactors, p ≤ y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, ay⟩ := h a (by simp)
    obtain ⟨hl, hs⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.prod_cons, Nat.primeFactors_mul ha.ne' hl.ne']
    refine ⟨Nat.mul_pos ha hl, fun p hp => ?_⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.le_of_dvd ha (Nat.mem_primeFactors.mp hp).2.1).trans ay
    · exact hs p hp

theorem rough_factor_count {j n N : ℕ} (_hj : 0 < j) (hn : 2 ≤ n) (hN : n ≤ N)
    (h : ∀ p ∈ n.primeFactors, N < p ^ j) : n.primeFactorsList.length < j := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hlt := h n.minFac (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩)
  by_contra! hlen
  apply hlt.not_ge
  calc
    n.minFac ^ j ≤ n.minFac ^ n.primeFactorsList.length := Nat.pow_le_pow_right hp.pos hlen
    _ ≤ n.primeFactorsList.prod := List.pow_card_le_prod _ _ fun _ hm =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hm).two_le
        (Nat.dvd_of_mem_primeFactorsList hm)
    _ = n := Nat.prod_primeFactorsList (by omega)
    _ ≤ N := hN


theorem main : H1 → H2 → OMA.R_Green59_green_59_R1_H2_R1.H2 := by
  intro small bins j hj
  have ev : ∀ᶠ y : ℕ in atTop, 12800 ≤ y ∧ (3 ≤ j → ∀ n : ℕ, 2 ≤ n → n < (y+1)^j →
      (∀ p ∈ n.primeFactors, y < p) → 800*n^2 > y^5 → n.primeFactorsList.length < j →
      ∃ l r : List ℕ, l.prod + r.prod = n ∧ l.length ≤ 2*j-1 ∧ r.length ≤ 2*j-1 ∧
        (∀ a ∈ l, 0 < a ∧ a ≤ y) ∧ (∀ a ∈ r, 0 < a ∧ a ≤ y)) := by
    apply (eventually_ge_atTop 12800).and
    by_cases h : 3 ≤ j
    · exact (bins j h).mono fun _ t _ => t
    · exact Eventually.of_forall fun _ t => (h t).elim
  obtain ⟨M, hM⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (M^j)] with N hN
  let s := (Finset.range (N+1)).filter fun x => x^j ≤ N
  have mem : ∀ x : ℕ, x^j ≤ N → x ∈ s := fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hj.ne' x).trans hx)), hx⟩
  have ne : s.Nonempty := ⟨M, mem M hN⟩
  let y := s.max' ne
  have low : y^j ≤ N := (Finset.mem_filter.mp (show y ∈ s from s.max'_mem ne)).2
  have high : N < (y+1)^j := by
    by_contra! le
    exact Nat.not_succ_le_self y (Finset.le_max' s _ (mem _ le))
  have cut : ∀ p : ℕ, p ≤ y → p^j ≤ N := fun _ hp => (Nat.pow_le_pow_left hp j).trans low
  intro n hn rough
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hy, cover⟩ := hM y (Finset.le_max' s _ (mem M hN))
  by_cases hs : 800*n^2 ≤ y^5
  · obtain ⟨a,b,ha,hb,e,h⟩ := @small y j N n (by omega) low lo hs
    exact ⟨a,b,ha,hb,e,fun q hq => h q (.inl hq),fun q hq => h q (.inr hq)⟩
  have hj3 : 3 ≤ j := by
    by_contra! lt
    have bound : n ≤ (2*y)^2 := hi.trans (high.le.trans
      ((Nat.pow_le_pow_left (show y+1 ≤ 2*y by omega) j).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
    apply hs
    calc
      _ ≤ 800*((2*y)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)
      _ = 12800*y^4 := by ring
      _ ≤ y*y^4 := Nat.mul_le_mul_right _ hy
      _ = _ := by ring
  obtain ⟨l,r,e,_,_,sl,sr⟩ := cover hj3 n lo (hi.trans_lt high)
    (fun p hp => lt_of_not_ge fun le => (rough p hp).not_ge (cut p le))
    (lt_of_not_ge hs) (rough_factor_count hj lo hi rough)
  obtain ⟨hl, al⟩ := smoothOfPacking sl
  obtain ⟨hr, ar⟩ := smoothOfPacking sr
  exact ⟨_, _, hl, hr, e, fun p hp => cut p (al p hp), fun p hp => cut p (ar p hp)⟩

end OMA.R_Green59_green_59_R1_H2_R1_H2_R1
