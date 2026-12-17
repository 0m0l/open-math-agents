import OMAStatements.S_mo_470961
import Mathlib

theorem OMA.gen (p q : ℝ) (T : ℤ) (hp : p ≠ 0) : ∀ n : ℕ, ∀ x : ℤ,
    OMA.S_mo_470961.hit p q T n x = ∑ s ∈ (Finset.range n).powerset,
      p^s.card * (1-p)^(n-s.card) * OMA.S_mo_470961.hit 1 (q/p) T s.card x := by
  intro n
  induction n with
  | zero => intro x; simp [OMA.S_mo_470961.hit]
  | succ n ih =>
    intro x
    by_cases hx : x = T
    · subst hx
      have h1 : ∀ k, OMA.S_mo_470961.hit 1 (q/p) x k x = 1 := by
        intro k; cases k <;> simp [OMA.S_mo_470961.hit]
      simp only [h1, mul_one]
      have := Finset.sum_pow_mul_eq_add_pow p (1-p) (Finset.range (n+1))
      rw [Finset.card_range] at this
      rw [this]; simp [OMA.S_mo_470961.hit]
    · have hstep : ∀ k, p * OMA.S_mo_470961.hit 1 (q/p) T (k+1) x
          = (p+q)/2 * OMA.S_mo_470961.hit 1 (q/p) T k (x+1)
            + (p-q)/2 * OMA.S_mo_470961.hit 1 (q/p) T k (x-1) := by
        intro k
        rw [OMA.S_mo_470961.hit, if_neg hx]
        field_simp
        ring
      rw [OMA.S_mo_470961.hit, if_neg hx, ih x, ih (x+1), ih (x-1)]
      rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s ⊆ Finset.range n := Finset.mem_powerset.mp hs
      have hns : n ∉ s := fun h => Finset.notMem_range_self (hsub h)
      have hcard : s.card ≤ n := by simpa using Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hns]
      have e : n + 1 - s.card = (n - s.card) + 1 := by omega
      have e2 : n + 1 - (s.card + 1) = n - s.card := by omega
      rw [e, e2]
      linear_combination (-(p^s.card*(1-p)^(n-s.card))) * hstep s.card

theorem OMA.solution : type_of% @OMA.S_mo_470961.main := by
  intro p q hp _ _ T _ n
  exact OMA.gen p q T hp.ne' n 0
