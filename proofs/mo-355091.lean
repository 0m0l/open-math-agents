import OMAStatements.S_mo_355091
import Mathlib

-- Problem: mo-355091
-- Upstream: https://mathoverflow.net/questions/355091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_355091
open Ideal NumberField Finset Real
open scoped Classical
variable (K : Type) [Field K] [NumberField K]

def good (n : ℕ) (P : Ideal (𝓞 K)) : Prop :=
  P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ n

lemma finiteGood (n : ℕ) : Set.Finite {P | good K n P} :=
  (Ideal.finite_setOfPred_absNorm_le n).subset fun _ h => h.2.2

noncomputable def S (n : ℕ) := (finiteGood K n).toFinset

lemma memS {n : ℕ} {P : Ideal (𝓞 K)} : P ∈ S K n ↔ good K n P :=
  Set.Finite.mem_toFinset _

lemma pos {n : ℕ} {P : Ideal (𝓞 K)} (h : P ∈ S K n) : 0 < absNorm P :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ((memS K).mp h).2.1)

noncomputable def A (n : ℕ) := ∑ P ∈ S K n, log (absNorm P : ℝ)
noncomputable def W (n : ℕ) := ∑ P ∈ S K n, log (absNorm P : ℝ) / absNorm P
noncomputable def C := (Module.finrank ℚ K : ℝ) * log 4

lemma bound (n : ℕ) : A K n ≤ C K * n := by
  let g := fun P : Ideal (𝓞 K) => absNorm (P.under ℤ)
  have maps : ∀ P ∈ S K n, g P ∈ (Ioc 0 n).filter Nat.Prime := by
    intro P h
    obtain ⟨hp, hn, hl⟩ := (memS K).mp h
    let : NeZero P := ⟨hn⟩
    have pr := Nat.absNorm_under_prime P
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,
      (Nat.le_of_dvd (pos K h) (Int.absNorm_under_dvd_absNorm P)).trans hl⟩, pr⟩
  apply le_trans (b := (Module.finrank ℚ K : ℝ) * Chebyshev.theta n)
  · unfold A Chebyshev.theta
    rw [Nat.floor_natCast, ← sum_fiberwise_of_maps_to maps, Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    have pp := (mem_filter.mp hp).2.pos
    let T := (S K n).filter fun P => g P = p
    have div : (∏ P ∈ T, P) ∣ Ideal.span {(p : 𝓞 K)} := by
      apply Finset.prod_primes_dvd
      · intro P h
        have a := (memS K).mp (mem_filter.mp h).1
        exact Ideal.prime_of_isPrime a.2.1 a.1
      · intro P h
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← (mem_filter.mp h).2]
        exact Int.absNorm_under_mem P
    have hd := map_dvd Ideal.absNorm div
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
    have le := Nat.le_of_dvd (pow_pos pp _) hd
    have r : (∏ P ∈ T, (absNorm P : ℝ)) ≤ (p : ℝ) ^ Module.finrank ℚ K := by
      exact_mod_cast le
    have nz : ∀ P ∈ T, 0 < (absNorm P : ℝ) := fun P h =>
      Nat.cast_pos.mpr (pos K (mem_filter.mp h).1)
    have l := Real.log_le_log (Finset.prod_pos nz) r
    rw [Real.log_prod (fun P h => (nz P h).ne'), Real.log_pow] at l
    exact l
  · unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by positivity)

lemma step (n : ℕ) :
    W K (n+1) - A K (n+1) / ((n : ℝ)+1) = W K n - A K n / ((n : ℝ)+1) := by
  unfold W A
  rw [Finset.sum_div, Finset.sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  symm
  apply sum_subset
  · intro P h
    obtain ⟨hp, hn, hl⟩ := (memS K).mp h
    exact (memS K).mpr ⟨hp, hn, hl.trans n.le_succ⟩
  · intro P h h'
    obtain ⟨hp, hn, hl⟩ := (memS K).mp h
    have hg : ¬ absNorm P ≤ n := fun le => h' ((memS K).mpr ⟨hp, hn, le⟩)
    have he : absNorm P = n+1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one, sub_self]

lemma weighted (n : ℕ) (hn : 1 ≤ n) :
    W K n - A K n / n ≤ C K * log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : W K 1 = A K 1 := by
      apply sum_congr rfl
      intro P h
      have h1 := pos K h
      have h2 := ((memS K).mp h).2.2
      have he : absNorm P = 1 := by omega
      rw [he, Nat.cast_one, div_one]
    rw [e, Nat.cast_one, div_one, sub_self, log_one, mul_zero]
  | succ n hn ih =>
    have x : 0 < (n : ℝ) := by exact_mod_cast hn
    have y : 0 < (n : ℝ)+1 := by positivity
    have c : 0 ≤ C K := by
      unfold C
      exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have L := Real.one_sub_inv_le_log_of_pos (div_pos y x)
    rw [Real.log_div y.ne' x.ne', inv_div] at L
    have b := div_le_iff₀ x |>.mpr (bound K n)
    have d := mul_le_mul_of_nonneg_right b (show 0 ≤ 1 - (n : ℝ) / (n+1) by
      exact sub_nonneg.mpr ((div_le_iff₀ y).mpr (by linarith)))
    have eq : A K n / n * (1 - (n : ℝ) / (n+1)) =
        A K n / n - A K n / ((n : ℝ)+1) := by field_simp
    rw [eq] at d
    rw [Nat.cast_succ, step]
    linarith [mul_le_mul_of_nonneg_left L c]

lemma convertSum (n : ℕ) (f : Ideal (𝓞 K) → ℝ) :
    (∑ᶠ P, if P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P ≤ n then f P else 0) =
      ∑ P ∈ S K n, f P := by
  rw [finsum_eq_sum_of_support_subset _ (s := S K n)]
  · exact sum_congr rfl fun P h => if_pos ((memS K).mp h)
  · intro P h
    by_contra hn
    exact h (if_neg (fun hg => hn ((memS K).mpr hg)))

end OMA.Aux_mo_355091

open OMA.Aux_mo_355091

theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  refine ⟨finiteGood K, ?_, ?_⟩
  · intro n
    rw [convertSum]
    exact (bound K n).trans (by unfold C; exact le_of_eq (by ring))
  · intro n hn
    rw [convertSum]
    have x : 0 < (n : ℝ) := by exact_mod_cast hn
    have b := (div_le_iff₀ x).mpr (bound K n)
    change W K n ≤ C K * (1 + Real.log n)
    linarith [weighted K n hn]
