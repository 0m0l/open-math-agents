import FormalConjectures.ErdosProblems.«394»
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-
Each k can be treated separately. Search the kth binomial diagonal for its
first multiple of n!/k!. Write this entry as q times that modulus. The
strict gap is equivalent to a single nondivisibility test on q. In particular
there is no search over the preceding diagonal as in the existing R1.
-/

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2
open Nat Finset Erdos394

/-- Exact normalization preserving the quotient of each hit. -/
def H1 : Prop := ∀ n k m q : ℕ, k ≤ n →
  ((m+k-1).choose k = (n.factorial / k.factorial)*q ↔
   m.ascFactorial k = n.factorial*q)

/-- At the first multiple on each diagonal, its quotient misses the row offset. -/
def H2 : Prop := ∀ N : ℕ, ∃ n ≥ N, ∀ k : ℕ, 2 ≤ k → k < n →
  ∃ m q : ℕ, 0 < m ∧ (m+k-1).choose k = (n.factorial / k.factorial)*q ∧
    (∀ u : ℕ, 0 < u → u < m → ¬ n.factorial / k.factorial ∣ (u+k-1).choose k) ∧ ¬ m ∣ q

theorem first_hit {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    0 < t k d ∧ d ∣ (t k d).ascFactorial k := by
  let S := {m : ℕ | 0 < m ∧ d ∣ ∏ i ∈ range k, (m+i)}
  have hS : S.Nonempty := by
    refine ⟨d,hd,?_⟩
    simpa only [add_zero] using Finset.dvd_prod_of_mem (fun i => d+i) (mem_range.mpr hk)
  rw [ascFactorial_eq_prod_range]
  exact Nat.sInf_mem hS

theorem earlier {u k d : ℕ} (hu : 0 < u) (h : d ∣ u.ascFactorial k) : t k d ≤ u := by
  rw [ascFactorial_eq_prod_range] at h
  exact Nat.sInf_le ⟨hu,h⟩

/-- The test is necessary and sufficient at a first hit. -/
theorem gap_iff {d k m q : ℕ} (hd : 0 < d) (hk : 2 ≤ k)
    (hm : m = t k d) (hq : m.ascFactorial k = d*q) :
    m < t (k-1) d - 1 ↔ ¬ m ∣ q := by
  have hm0 : 0 < m := hm.symm ▸ (first_hit hd (by omega : 0 < k)).1
  have shift (u : ℕ) : u.ascFactorial k = u * (u+1).ascFactorial (k-1) := by
    rw [Nat.succ_ascFactorial, ← Nat.ascFactorial_succ, show (k-1).succ = k by omega]
  rw [shift] at hq
  constructor
  · rintro hgap ⟨v,rfl⟩
    have eq : (m+1).ascFactorial (k-1) = d*v := by
      apply Nat.eq_of_mul_eq_mul_left hm0
      rw [hq]
      ring
    have := earlier (by omega : 0 < m+1) (show d ∣ (m+1).ascFactorial (k-1) from ⟨v,eq⟩)
    omega
  · intro hmiss
    let u := t (k-1) d
    obtain ⟨hu,hdiv⟩ := first_hit hd (by omega : 0 < k-1)
    change 0 < u at hu
    change d ∣ u.ascFactorial (k-1) at hdiv
    have hu1 : 1 < u := by
      have hle : m ≤ u := by
        rw [hm]
        refine earlier hu ?_
        have e : u.ascFactorial k = (u+(k-1))*u.ascFactorial (k-1) := by
          rw [← Nat.ascFactorial_succ, show (k-1).succ=k by omega]
        rw [e]
        exact dvd_mul_of_dvd_right hdiv _
      have : m ≠ 1 := by intro h; exact hmiss (h.symm ▸ one_dvd q)
      omega
    have hle : m ≤ u-1 := by
      rw [hm]
      refine earlier (by omega) ?_
      rw [shift, Nat.sub_add_cancel hu]
      exact dvd_mul_of_dvd_right hdiv _
    change m < u-1
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [show u=m+1 by omega] at hdiv
    obtain ⟨v,hv⟩ := hdiv
    apply hmiss
    refine ⟨v, Nat.eq_of_mul_eq_mul_left hd ?_⟩
    rw [← hq,hv]
    ring

theorem main : H1 → H2 → type_of% @Erdos394.erdos_394.variants.factorial_gap_conjecture := by
  intro normalize hits
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n,hn,h⟩ := hits (N+1)
  refine ⟨n, ?_, by omega⟩
  intro k hk hkn
  obtain ⟨m,q,hm,hq,hmin,hmiss⟩ := h k hk hkn
  have hq' := (normalize n k m q hkn.le).mp hq
  have he : m = t k n.factorial := by
    refine le_antisymm ?_ (earlier hm ⟨q,hq'⟩)
    by_contra! hl
    obtain ⟨ht,q',he'⟩ := first_hit (factorial_pos n) (by omega : 0 < k)
    exact hmin _ ht hl ⟨q',(normalize _ _ _ _ hkn.le).mpr he'⟩
  exact he ▸ (gap_iff (factorial_pos n) hk he hq').mpr hmiss

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2
