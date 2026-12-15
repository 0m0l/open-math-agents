import OMAStatements.S_oeis_a376359

-- Credit: @agchua for the gap from 274332960 to 274332971.
open OMA.S_oeis_a376359

private theorem stable (r b : ℕ) (h : r.sqrt ≤ b) : rep r b = A007961 r := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have hlt := Nat.sqrt_lt'.mp (show r.sqrt < b + 1 by omega)
    simp [rep, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, ih]

-- Dropping the leading square leaves the units digit unchanged.
private def digit : ℕ → ℕ → ℕ
  | 0, n => A007961 n % 10
  | t + 1, n => if n.sqrt < 2 then A007961 n % 10 else digit t (n % n.sqrt ^ 2)

private theorem digit_eq : ∀ t n, digit t n = A007961 n % 10
  | 0, n => rfl
  | t + 1, n => by
    rw [digit]
    split
    · rfl
    · rename_i h
      obtain ⟨b, hb⟩ : ∃ b, n.sqrt = b + 2 := ⟨n.sqrt - 2, by omega⟩
      have hlt := Nat.sqrt_lt'.mpr (Nat.mod_lt n (show 0 < (b + 2) ^ 2 by positivity))
      rw [hb, digit_eq]
      conv_rhs => rw [A007961, hb, rep, stable _ _ (Nat.le_of_lt_succ hlt)]
      rw [pow_succ 10 b, ← Nat.mul_assoc]
      omega

private abbrev good (n : ℕ) := 1 ≤ n ∧ digit 6 n = 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376359.main) := by
  intro h
  let b : ℕ := 274332960
  have lo : good b := by dsimp only [b]; decide +kernel
  have hi : good (b + 11) := by dsimp only [b]; decide +kernel
  have cnt : Nat.count good (b + 11) = Nat.count good b + 1 := by
    rw [Nat.count_add]
    congr 1
    dsimp only [b]; decide +kernel
  have hp : (fun n => 1 ≤ n ∧ A007961 n % 10 = 2) = good := by
    funext n
    simp [good, digit_eq]
  have gap : (11 : ℕ) ∈ {d | ∃ n : ℕ, 1 ≤ n ∧ a (n + 1) - a n = d} := by
    refine ⟨Nat.count good b + 1, by omega, ?_⟩
    simp only [a, hp, Nat.add_sub_cancel]
    rw [← cnt, Nat.nth_count hi, Nat.nth_count lo]
    omega
  rw [h] at gap
  norm_num at gap
