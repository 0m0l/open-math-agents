import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1
import Mathlib

open Filter Asymptotics
open scoped Topology Nat.Prime

namespace OMA.P_Erdos950SumPrimesR1H3

theorem h3 : OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H3 := by
  intro h1 h2
  have hpi : Tendsto (fun x : ℕ => ((Nat.primeCounting x : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hev : ∀ᶠ x : ℕ in atTop, ((Nat.primeCounting x : ℕ) : ℝ) ≠ 0 := by
    filter_upwards [hpi.eventually_gt_atTop 0] with x hx using hx.ne'
  have hS1 := (Asymptotics.isLittleO_iff_tendsto' (hev.mono fun x hx h => absurd h hx)).mpr h1
  have hS2 := (Asymptotics.isLittleO_iff_tendsto' (hev.mono fun x hx h => absurd h hx)).mpr h2
  have hcard : ∀ x : ℕ, ((Finset.range x).filter Prime).card = Nat.primeCounting' x := by
    intro x
    rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_range]
    congr 1
    exact Finset.filter_congr (fun p _ => Nat.prime_iff.symm)
  have hb : (fun x : ℕ => (((Finset.range x).filter Prime).card : ℝ) -
      ((Nat.primeCounting x : ℕ) : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [hcard x, Nat.primeCounting_eq_primeCounting'_succ]
    unfold Nat.primeCounting'
    rw [Nat.count_succ]
    split_ifs <;> simp
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun x => ((Nat.primeCounting x : ℕ) : ℝ)) :=
    (isLittleO_one_left_iff (F := ℝ)).mpr (hpi.congr fun x => (Real.norm_natCast _).symm)
  have hdiff := hb.trans_isLittleO hone
  have key : ∀ x : ℕ, ∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p) ^ 2 =
      ∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1) ^ 2 +
        2 * ∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1) +
        (((Finset.range x).filter Prime).card : ℝ) := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [Asymptotics.IsEquivalent]
  refine Asymptotics.IsLittleO.congr_left ((hS2.add (hS1.const_mul_left 2)).add hdiff) (fun x => ?_)
  simp only [Pi.sub_apply]
  rw [key x]
  ring
end OMA.P_Erdos950SumPrimesR1H3

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H3 :=
  OMA.P_Erdos950SumPrimesR1H3.h3
