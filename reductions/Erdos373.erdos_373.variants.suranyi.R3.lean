import FormalConjectures.ErdosProblems.«373»
import Mathlib

/-! Surányi's factorial conjecture reduces to the case where both factors are at least seven. -/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R3

open scoped Nat

-- Credit: @bigdegenenergy.

/-- The small-factor case. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 1 < n → 1 < a → 1 < b → b ≤ a → a + 1 ≠ n → b ≤ 6 →
    n ! = a ! * b ! → (n, a, b) = (10, 7, 6)

/-- The open remainder: exclude a smaller factor of at least seven. -/
def H2 : Prop :=
  ∀ n a b : ℕ, 1 < n → 1 < a → 1 < b → b ≤ a → a + 1 ≠ n → 7 ≤ b →
    n ! ≠ a ! * b !

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.suranyi := by
  intro hsmall hlarge
  ext x
  rcases x with ⟨n, a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨heq, hn, ha, hb, hba, hgap⟩
    by_cases h : b ≤ 6
    · exact hsmall n a b hn ha hb hba hgap h heq
    · exact (hlarge n a b hn ha hb hba hgap (by omega) heq).elim
  · intro h
    cases h
    decide

private theorem small_bounds {n a b : ℕ} (hn : 1 < n) (hb : 1 < b)
    (hgap : a + 1 ≠ n) (hb6 : b ≤ 6) (heq : n ! = a ! * b !) :
    a + 2 ≤ n ∧ n ≤ 27 := by
  have hbgt : 1 < b ! := calc
    1 < 2 ! := by decide
    _ ≤ b ! := Nat.factorial_le (by omega)
  have hlt : a ! < n ! := by
    rw [heq]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hbgt (Nat.factorial_pos a)
  have han : a < n := by
    by_contra! h
    exact (not_lt_of_ge (Nat.factorial_le h)) hlt
  have hgap' : a + 2 ≤ n := by omega
  refine ⟨hgap', ?_⟩
  let k := n - 2
  have hk : n = k + 2 := by dsimp [k]; omega
  have hak : a ≤ k := by omega
  have hmul : (k + 2) * (k + 1) * a ! ≤ b ! * a ! := calc
    _ ≤ (k + 2) * (k + 1) * k ! := Nat.mul_le_mul_left _ (Nat.factorial_le hak)
    _ = n ! := by rw [hk, Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.mul_assoc]
    _ = _ := by rw [heq, Nat.mul_comm (a !)]
  have hprod : (k + 2) * (k + 1) ≤ b ! :=
    Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos a)
  have h720 : b ! ≤ 720 := (Nat.factorial_le hb6).trans (by decide)
  by_contra! hn27
  have h756 : 28 * 27 ≤ (k + 2) * (k + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := h756.trans (hprod.trans h720)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small_search :
    ∀ (n : Fin 28) (a : Fin 26) (b : Fin 7),
      (1 < b.val ∧ b.val ≤ a.val ∧ a.val + 2 ≤ n.val ∧
        n.val ! = a.val ! * b.val !) → (n.val, a.val, b.val) = (10, 7, 6) := by
  decide

/-- The small-factor hypothesis is unconditional: the last two factors of
    `n! / a!` already bound `n`, and the resulting search is finite. -/
theorem small_factor_case : H1 := by
  intro n a b hn _ha hb hba hgap hb6 heq
  obtain ⟨hgap', hn27⟩ := small_bounds hn hb hgap hb6 heq
  exact small_search ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨hb, hba, hgap', heq⟩

end OMA.R_Erdos373_erdos_373_variants_suranyi_R3
