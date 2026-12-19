import OMAStatements.S_mo_239562
import Mathlib

theorem YW (m k : ℕ) (hk : k ≤ m) :
    OMA.S_mo_239562.w (m + 1) k + OMA.S_mo_239562.w (m + 1) (k + 1) = OMA.S_mo_239562.w m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold OMA.S_mo_239562.w
  rw [show k + d + 1 - k = d + 1 by omega, show k + d + 1 - (k + 1) = d by omega,
    show k + d - k = d by omega]
  rw [Nat.factorial_succ (k + d + 1), Nat.factorial_succ d, Nat.factorial_succ k]
  push_cast
  have h1 : ((k + d + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

theorem Ypart {P : Type*} [DecidableEq P] (v : Finset P → ℝ) (s : Finset P) (i j : P)
    (hj : j ∉ s) :
    OMA.S_mo_239562.payoff v (insert j s) i - OMA.S_mo_239562.payoff v s i =
      OMA.S_mo_239562.edge v s i j := by
  unfold OMA.S_mo_239562.payoff OMA.S_mo_239562.edge
  rw [Finset.card_insert_of_notMem hj, Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_powerset] at ht
  have hjt : j ∉ t := fun h => hj (ht h)
  rw [Finset.card_insert_of_notMem hjt]
  have hk : t.card ≤ s.card := Finset.card_le_card ht
  have := YW s.card t.card hk
  rw [← this]
  ring

theorem Yedge {P : Type*} [DecidableEq P] (v : Finset P → ℝ) (s : Finset P) (i j : P) :
    OMA.S_mo_239562.edge v s j i = OMA.S_mo_239562.edge v s i j := by
  unfold OMA.S_mo_239562.edge
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.insert_comm j i t]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_239562.main := by
  intro P _ v s i j hij hi hj
  exact ⟨Ypart v s i j hj, (Ypart v s j i hi).trans (Yedge v s i j)⟩
