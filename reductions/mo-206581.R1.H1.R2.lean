import OMAReductions.R_mo_206581_R1

-- Reduction mo-206581.R1.H1.R2 of step mo-206581.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_206581_R1_H1_R2

open OMA.S_mo_206581 OMA.R_mo_206581_R1 Finset Filter

/- The increase of the first difference pays for each extrapolation
whose whole test window misses the primes. -/
lemma coverage (N t : ℕ) (ht : 0 < t)
    (bound : (p (2*N+1) : ℝ) - p (2*N) ≤ (N : ℝ) * t / 2) :
    (N : ℝ) ≤ 2 * ∑ n ∈ Ico N (2*N), ∑ j ∈ Icc 1 t,
      if (2*p (n+1)-p n+j).Prime then (1 : ℝ) else 0 := by
  let g (n : ℕ) := (p (n+1) : ℝ) - p n
  let A (n : ℕ) := ∑ j ∈ Icc 1 t,
    if (2*p (n+1)-p n+j).Prime then (1 : ℝ) else 0
  have one (n : ℕ) : (t : ℝ) ≤ g (n+1) - g n + t * A n := by
    let j := p (n+2) - (2*p (n+1)-p n)
    obtain ⟨prime, gr, _⟩ := greedy n
    have lt := rising n
    have hj : 1 ≤ j := by unfold j; omega
    have eq : 2*p (n+1)-p n+j = p (n+2) := by unfold j; omega
    have delta : g (n+1) - g n = (j : ℝ) := by
      have ar : p (n+2) + p n = 2*p (n+1) + j := by omega
      have ar' : (p (n+2) : ℝ) + p n = 2*p (n+1) + j := by exact_mod_cast ar
      unfold g
      linarith
    rw [delta]
    by_cases small : j ≤ t
    · have hit : 1 ≤ A n := by
        have h := Finset.single_le_sum
          (f := fun i => if (2*p (n+1)-p n+i).Prime then (1 : ℝ) else 0)
          (fun i _ => by split <;> norm_num) (mem_Icc.mpr ⟨hj,small⟩)
        simpa only [eq, if_pos prime] using h
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hit)
    · have nn : 0 ≤ A n := sum_nonneg fun i _ => by split <;> norm_num
      exact le_add_of_le_of_nonneg (by exact_mod_cast (le_of_not_ge small)) (by positivity)
  have tel (M : ℕ) (hm : N ≤ M) :
      ∑ n ∈ Ico N M, (g (n+1) - g n) = g M - g N := by
    induction M, hm using Nat.le_induction with
    | base => simp
    | succ M hm ih => rw [sum_Ico_succ_top hm, ih]; ring
  have h := Finset.sum_le_sum (s := Ico N (2*N)) (fun n _ => one n)
  rw [sum_const, Nat.card_Ico, show 2*N-N=N by omega, nsmul_eq_mul,
    sum_add_distrib, tel _ (by omega), ← Finset.mul_sum] at h
  have lo : 0 ≤ g N := sub_nonneg.mpr (by exact_mod_cast (rising N).le)
  change g (2*N) ≤ (N : ℝ) * t / 2 at bound
  change (N : ℝ) ≤ 2 * ∑ n ∈ Ico N (2*N), A n
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < t by exact_mod_cast ht)).mp
  linarith

lemma blocks (w : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Summable (fun b : ℕ => ∑ n ∈ Ico (2^b) (2*2^b), w n) := by
  have add (B : ℕ) :
      (∑ b ∈ range B, ∑ n ∈ Ico (2^b) (2*2^b), w n) =
        ∑ n ∈ Ico 1 (2^B), w n := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive w B.one_le_two_pow (by omega),
        pow_succ, mul_comm (2^B) 2]
  apply summable_of_sum_range_le (c := ∑' i, w i) (fun b => sum_nonneg fun i _ => nn i)
  intro B
  rw [add]
  exact hs.sum_le_tsum _ (fun i _ => nn i)

/-- The first difference at the right endpoint is O(N log N). -/
def H1 : Prop := ∃ C : ℕ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
  let N := 2^b
  (p (2*N+1) : ℝ) - p (2*N) ≤ (N : ℝ) * (C*(b+1) : ℕ) / 2

/-- The count for a fixed even shift controls the mean over a
logarithmic window of shifts up to a constant depending on C and k. -/
def H2 : Prop := ∀ C k : ℕ, 0 < C → 1 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop,
  let N := 2^b
  (∑ n ∈ Ico N (2*N), ∑ j ∈ Icc 1 (C*(b+1)),
    if (2*p (n+1)-p n+j).Prime then (1 : ℝ) else 0) ≤
  D * ((b : ℝ)+1) * (∑ n ∈ Ico N (2*N),
    if (2*p (n+1)-p n+2*k).Prime then (1 : ℝ) else 0)

theorem main : H1 → H2 → OMA.R_mo_206581_R1.H1 := by
  rintro ⟨C,hC,growth⟩ compare k hk hs
  obtain ⟨D,hD,mean⟩ := compare C k hC hk
  let w (n : ℕ) := if (2*p (n+1)-p n+2*k).Prime then 1 / ((n : ℝ)+1) else 0
  have hb := blocks w (fun n => by unfold w; split <;> positivity) hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply (hb.mul_left (4*D)).of_norm_bounded_eventually_nat
  filter_upwards [growth, mean] with b hg hm
  let N : ℕ := 2^b
  have hN : (0 : ℝ) < N := by positivity
  have count := (coverage N (C*(b+1)) (by positivity) hg).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  have weigh :
      (∑ n ∈ Ico N (2*N), if (2*p (n+1)-p n+2*k).Prime then (1 : ℝ) else 0) ≤
        (2*(N : ℝ)) * ∑ n ∈ Ico N (2*N), w n := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have h : (n : ℝ)+1 ≤ 2*N := by exact_mod_cast (mem_Ico.mp hn).2
    unfold w
    split
    · rw [← mul_div_assoc, mul_one]
      exact (one_le_div (by positivity)).mpr h
    · simp
  have lower := count.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left weigh (by positivity)) (by norm_num))
  rw [Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hN).mp
  change (N : ℝ) * 1 ≤ N * (4*D * (∑ n ∈ Ico N (2*N), w n) * ((b : ℝ)+1))
  linarith

end OMA.R_mo_206581_R1_H1_R2
