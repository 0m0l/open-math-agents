import OMAReductions.R_oeis_a373623_R2
import Mathlib

/-!
For a fixed exponent the upstream escape criterion quantifies over all positions.
H1 bounds the position linearly by counting intersections of sets of old odd
multiples of distinct controlling primes. H2 tests the local pattern only in
that window, using a finite greedy search instead of an unbounded infimum.
The existence of arbitrarily large successful powers is still open.

Source: https://oeis.org/A373623
-/
namespace OMA.R_oeis_a373623_R2_H2_R1
open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2 Finset

/-- Linear bound on the waiting time for every even value above the seeds. -/
def H1 : Prop := ∀ m : ℕ, Even m → 4 ≤ m → ∃ n, 1 ≤ n ∧ n ≤ 7*(m-2)+1 ∧ a n = m

/-- Arbitrarily large doubled powers pass a finite test on consecutive triples. -/
def H2 : Prop :=
  let step := fun l : List ℕ =>
    let s := (Icc 1 ((l.sum+1)*target l)).filter fun x => x ∉ l ∧ 1 < x.gcd (target l)
    (if h : s.Nonempty then s.min' h else 0) :: l
  ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ, ∃ j : ℕ, 0 < j ∧ B < 2*p^j ∧
    ∀ k : ℕ, k+4 ≤ 7*(2*p^j-2)+1 →
      let l := step^[k] [3,2,1]
      (step l).headD 0 = 2*p^j → Even (l.headD 0) ∨ Odd ((step (step l)).headD 0)

theorem finite_step (k : ℕ) :
    (let l := terms k
     let s := (Icc 1 ((l.sum+1)*target l)).filter fun x => x ∉ l ∧ 1 < x.gcd (target l)
     (if h : s.Nonempty then s.min' h else 0) :: l) = terms (k+1) := by
  let l := terms k
  let b := (l.sum+1)*target l
  let s := (Icc 1 b).filter fun x => x ∉ l ∧ 1 < x.gcd (target l)
  have ht : 1 < target l := (invariant k).2.1
  have hb : l.sum < b := Nat.lt_succ_self _ |>.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have no : b ∉ l := by
    intro h
    have le : b ≤ l.sum := by
      obtain ⟨u,v,e⟩ := List.append_of_mem h
      rw [e, List.sum_append, List.sum_cons]
      omega
    omega
  have gd : 1 < b.gcd (target l) := by
    rw [Nat.gcd_eq_right (show target l ∣ b from dvd_mul_left _ _)]
    exact ht
  have sn : s.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,no,gd⟩⟩
  have leastL := least ht
  have up := leastL.2 (show 0 < b ∧ b ∉ l ∧ 1 < b.gcd (target l) from ⟨by omega,no,gd⟩)
  change (if h : s.Nonempty then s.min' h else 0) :: l = OMA.S_oeis_a373623.next l :: l
  rw [dif_pos sn]
  congr 1
  apply le_antisymm
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨leastL.1.1,up⟩,leastL.1.2⟩)
  · obtain ⟨h,h'⟩ := mem_filter.mp (min'_mem s sn)
    exact leastL.2 ⟨(mem_Icc.mp h).1,h'⟩

theorem main : H1 → H2 → OMA.R_oeis_a373623_R2.H2 := by
  intro wait test p hp po B
  let step := fun l : List ℕ =>
    let s := (Icc 1 ((l.sum+1)*target l)).filter fun x => x ∉ l ∧ 1 < x.gcd (target l)
    (if h : s.Nonempty then s.min' h else 0) :: l
  have eq (k : ℕ) : step^[k] [3,2,1] = terms k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact finite_step k
  obtain ⟨j,hj,hB,pat⟩ := test p hp po B
  refine ⟨j,hj,hB,?_⟩
  intro n hn val
  have big : 4 ≤ 2*p^j := by have := hp.one_lt.trans_le (Nat.le_self_pow hj.ne' p); omega
  obtain ⟨i,hi,lim,hit⟩ := wait _ (by simp) big
  have same : n = i := a_injective (by exact Nat.le_trans (by decide : 1 ≤ 2) hn) hi (val.trans hit.symm)
  have start : 4 ≤ n := by
    by_contra! h
    rw [a, if_pos (by omega)] at val
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  specialize pat k (by omega)
  change (step (step^[k] [3,2,1])).headD 0 = _ → Even ((step^[k] [3,2,1]).headD 0) ∨
    Odd ((step (step (step^[k] [3,2,1]))).headD 0) at pat
  have st (t : ℕ) : step (terms t) = terms (t+1) := finite_step t
  rw [eq,st,st] at pat
  rw [show k+4-1 = k+3 by omega, show k+4+1 = (k+2)+3 by omega,a_tail,a_tail]
  exact pat ((a_tail (k+1)).symm.trans val)

end OMA.R_oeis_a373623_R2_H2_R1
