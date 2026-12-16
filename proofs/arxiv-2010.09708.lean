import OMAStatements.S_arxiv_2010_09708
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hmod : ∀ x : ℕ, q ^ (x % n) = q ^ x := by
    intro x
    conv_rhs => rw [← Nat.mod_add_div x n]
    rw [pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  have hpow : ∀ a : ZMod n, q ^ (a + m).val = q ^ m.val * q ^ a.val := by
    intro a
    rw [ZMod.val_add, hmod, ← pow_add, add_comm]
  have hshift : ∑ a ∈ A, q ^ (a + m).val = ∑ a ∈ A, q ^ a.val := by
    apply Finset.sum_nbij' (· + m) (· - m)
    · intro a ha; exact (hA a).2 ha
    · intro a ha; exact (hA (a - m)).1 (by simpa using ha)
    · intro a _; simp
    · intro a _; simp
    · intro a _; rfl
  simp only [hpow, ← Finset.mul_sum] at hshift
  have hne : q ^ m.val ≠ 1 := by
    rw [Ne, hq.pow_eq_one_iff_dvd]
    intro hd
    have h1 : m.val < n := ZMod.val_lt m
    have h2 : m.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) hd
    omega
  have : (q ^ m.val - 1) * ∑ a ∈ A, q ^ a.val = 0 := by rw [sub_mul, hshift]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact h
