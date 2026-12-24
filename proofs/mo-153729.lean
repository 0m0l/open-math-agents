import OMAStatements.S_mo_153729
import Mathlib.Tactic

open OMA.S_mo_153729 BigOperators

namespace OMA.P_mo_153729

lemma alternating (n : ℕ) (r : ℕ → ℤ) :
    (∑ j : Fin n, (-1 : ℤ) ^ j.val * (r j.val + r (j.val + 1))) =
      r 0 - (-1 : ℤ) ^ n * r n := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
      neg_one_mul, neg_mul, Finset.sum_neg_distrib]
    rw [ih (fun j => r (j + 1))]
    ring

end OMA.P_mo_153729

theorem OMA.solution : type_of% @OMA.S_mo_153729.main := by
  constructor
  · intro R _ ι A B C _ _ _ _ _ _ f g
    refine ⟨Finsupp.mapRange_injective f f.map_zero, Finsupp.mapRange_surjective g g.map_zero, ?_⟩
    intro h
    ext x
    rw [LinearMap.mem_ker]
    change Finsupp.mapRange g g.map_zero x = 0 ↔
      x ∈ Set.range (Finsupp.mapRange f f.map_zero)
    rw [Finsupp.range_mapRange, Finsupp.ext_iff]
    simp only [Set.mem_setOf_eq, Finsupp.mapRange_apply, Finsupp.zero_apply]
    constructor
    · intro hx i
      change x i ∈ LinearMap.range f
      rw [← h, LinearMap.mem_ker]
      exact hx i
    · intro hx i
      have hi : x i ∈ LinearMap.range f := hx i
      rwa [← h, LinearMap.mem_ker] at hi
  · intro k _ n V _ _ _ M _ _ _ d ε hsurj hzero hlast hfirst hexact
    classical
    let r : ℕ → ℕ := fun j => match j with
      | 0 => Module.finrank k M
      | m + 1 => if hm : m < n then Module.finrank k (LinearMap.range (d ⟨m, hm⟩)) else 0
    have hr (j : ℕ) (hj : j < n) :
        r (j + 1) = Module.finrank k (LinearMap.range (d ⟨j, hj⟩)) := dif_pos hj
    have hend : r (n + 1) = 0 := dif_neg (Nat.lt_irrefl n)
    have hdim (j : Fin (n + 1)) :
        Module.finrank k (V j) = r j.val + r (j.val + 1) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · change Module.finrank k (V 0) = Module.finrank k M + r 1
        have hε := ε.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hε
        by_cases hp : 0 < n
        · rw [hr 0 hp, ← hfirst hp]
          exact hε.symm
        · have hn : n = 0 := by omega
          have hr1 : r 1 = 0 := dif_neg hp
          rw [hr1]
          rw [LinearMap.ker_eq_bot.mpr (hzero hn), finrank_bot] at hε
          exact hε.symm
      · change Module.finrank k (V i.succ) = r (i.val + 1) + r (i.val + 1 + 1)
        rw [hr i.val i.isLt]
        have hi := (d i).finrank_range_add_finrank_ker
        by_cases hp : i.val + 1 < n
        · rw [hr (i.val + 1) hp, ← hexact i hp]
          exact hi.symm
        · have he : i.val + 1 = n := by have := i.isLt; omega
          rw [he, hend]
          rw [LinearMap.ker_eq_bot.mpr (hlast i he), finrank_bot] at hi
          exact hi.symm
    calc
      (Module.finrank k M : ℤ) =
          ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val *
            ((r j.val : ℤ) + (r (j.val + 1) : ℤ)) := by
        rw [OMA.P_mo_153729.alternating (n + 1) (fun j => (r j : ℤ))]
        simp [hend, show r 0 = Module.finrank k M from rfl]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hdim j, Nat.cast_add]
