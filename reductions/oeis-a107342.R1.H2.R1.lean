import OMAReductions.R_oeis_a107342_R1

-- Reduction oeis-a107342.R1.H2.R1 of step oeis-a107342.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_oeis_a107342_R1_H2_R1

open Filter Finset ArithmeticFunction OMA.S_oeis_a107342

/- In each sum p is fixed before the limit, so no threshold uniform in p
   is needed. The least-factor condition makes the sets disjoint. -/

/-- A weighted lower estimate in each fixed least-prime class. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ᶠ m : ℕ in atTop,
    c * (1 / (p : ℝ)) * 3^m ≤
      ∑ n ∈ (Icc 1 (10^m : ℕ)).filter (fun n => n.minFac = p ∧
        ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9), vonMangoldt (n / p)

/-- The contribution where the cofactor is a proper prime power
    is negligible. Other nonprime cofactors have zero weight. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    (∑ n ∈ (Icc 1 (10^m : ℕ)).filter (fun n => n.minFac = p ∧
      ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9),
      if (n / p).Prime then (0 : ℝ) else vonMangoldt (n / p)) ≤ ε * 3^m

theorem primeBlocks (k : ℕ) : ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 7 ≤ p) ∧ (k : ℝ) / 2 ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨P,hP,hk⟩ := ih
    let b := P.sup id + 7
    let T := (4 ^ (b.primesBelow.card + 1)).succ.primesBelow \ b.primesBelow
    have big (p : ℕ) (hp : p ∈ T) : p.Prime ∧ b ≤ p := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      have prime := (Nat.mem_primesBelow.mp h).2
      exact ⟨prime, le_of_not_gt (fun lt => h' (Nat.mem_primesBelow.mpr ⟨lt,prime⟩))⟩
    have dis : Disjoint P T := by
      apply disjoint_left.mpr
      intro p hp ht
      have u : p ≤ P.sup id := le_sup (f := id) hp
      have v := (big p ht).2
      unfold b at v
      omega
    refine ⟨P ∪ T, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h|h
      · exact hP p h
      · exact ⟨(big p h).1, le_trans (by unfold b; omega) (big p h).2⟩
    · rw [sum_union dis, Nat.cast_succ, add_div]
      exact add_le_add hk (one_half_le_sum_primes_ge_one_div b)

theorem weightedFiber {c : ℝ} (hc : 0 < c)
    (low : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ᶠ m : ℕ in atTop,
      c * (1 / (p : ℝ)) * 3^m ≤
        ∑ n ∈ (Icc 1 (10^m : ℕ)).filter (fun n => n.minFac = p ∧
          ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9), vonMangoldt (n / p))
    (err : H2) (p : ℕ) (hp : p.Prime) (large : 7 ≤ p) :
    ∀ᶠ m : ℕ in atTop,
      c / 2 * (1 / (p : ℝ)) * 3^m ≤
        ((((Icc 1 (10^m : ℕ)).filter IsTerm).filter (fun n => n.minFac = p)).card : ℝ) *
          ((m : ℝ) * Real.log 10) := by
  have pp := hp.pos
  filter_upwards [low p hp large, err p hp large (c / 2 * (1 / (p : ℝ))) (by positivity)]
    with m hlo herr
  let S := (Icc 1 (10^m : ℕ)).filter (fun n => n.minFac = p ∧
    ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9)
  let A := S.filter (fun n => (n / p).Prime)
  let T := ((Icc 1 (10^m : ℕ)).filter IsTerm).filter (fun n => n.minFac = p)
  have sub : A ⊆ T := by
    intro n hn
    obtain ⟨hs,hq⟩ := mem_filter.mp hn
    obtain ⟨hi,hmin,digits⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_,digits⟩,hmin⟩
    have hmul : p * (n/p) = n := Nat.mul_div_cancel' (hmin ▸ Nat.minFac_dvd n)
    have hlen := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
    rw [hmul, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at hlen
    exact hlen
  have upper : (∑ n ∈ A, vonMangoldt (n/p)) ≤ (T.card : ℝ) * ((m : ℝ) * Real.log 10) := by
    calc
      _ ≤ ∑ _n ∈ A, (m : ℝ) * Real.log 10 := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hs,hq⟩ := mem_filter.mp hn
        have hle : n / p ≤ 10^m := (Nat.div_le_self n p).trans
          (mem_Icc.mp (mem_filter.mp hs).1).2
        rw [vonMangoldt_apply_prime hq, ← Real.log_pow]
        apply Real.log_le_log (by exact_mod_cast hq.pos)
        exact_mod_cast hle
      _ = (A.card : ℝ) * ((m : ℝ) * Real.log 10) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub)
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  have split : (∑ n ∈ S, vonMangoldt (n/p)) = (∑ n ∈ A, vonMangoldt (n/p)) +
      ∑ n ∈ S, if (n/p).Prime then (0 : ℝ) else vonMangoldt (n/p) := by
    unfold A
    conv_rhs => lhs; rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    split <;> simp
  change c * (1 / (p : ℝ)) * 3^m ≤ ∑ n ∈ S, vonMangoldt (n/p) at hlo
  rw [split] at hlo
  refine le_trans ?_ upper
  linarith only [hlo, herr]

theorem main : H1 → H2 → OMA.R_oeis_a107342_R1.H2 := by
  rintro ⟨c,hc,low⟩ err K hK
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * K * Real.log 10 / (c/2))
  obtain ⟨P,hP,hs⟩ := primeBlocks k
  have mass : K * Real.log 10 ≤ c / 2 * ∑ p ∈ P, (1 : ℝ) / p := by
    have hh := (div_lt_iff₀ (by positivity : 0 < c/2)).mp hk
    exact le_trans (by nlinarith only [hh] : K * Real.log 10 ≤ c / 2 * ((k : ℝ)/2))
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have allp := (eventually_all_finset P).mpr
    (fun p hp => weightedFiber hc low err p (hP p hp).1 (hP p hp).2)
  filter_upwards [allp, eventually_ge_atTop 1] with m hm hpos
  have pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let U := (Icc 1 (10^m : ℕ)).filter IsTerm
  have total : (∑ p ∈ P, (((U.filter (fun n => n.minFac = p)).card : ℝ))) ≤ U.card := by
    norm_cast
    rw [sum_card_fiberwise_eq_card_filter U P Nat.minFac]
    exact card_filter_le _ _
  have bound := sum_le_sum hm
  rw [← sum_mul, ← mul_sum, ← sum_mul] at bound
  apply (div_le_iff₀ pos).mpr
  apply le_of_mul_le_mul_right _ hlog
  calc
    _ = K * Real.log 10 * 3^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity : (0 : ℝ) ≤ 3^m)
    _ ≤ _ := bound
    _ ≤ (U.card : ℝ) * (m * Real.log 10) :=
      mul_le_mul_of_nonneg_right total (by positivity)
    _ = _ := by unfold U countTerms; ring

end OMA.R_oeis_a107342_R1_H2_R1
