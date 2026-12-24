import OMAReductions.R_mo_461569_R3

-- Credit: @bigdegenenergy.

private def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private theorem ds_digit (r q : ℕ) (hr : r < 10) :
    ds (r + 10 * q) = r + ds q := by
  by_cases h : r = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [ds]
  · have hn : r ≠ 0 ∨ q ≠ 0 := by omega
    unfold ds
    rw [Nat.digits_add 10 (by decide) r q hr hn, List.sum_cons]

private theorem ds_blocks (a x y : ℕ) (hx : x < 10 ^ a) :
    ds (x + 10 ^ a * y) = ds x + ds y := by
  induction a generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst x
    simp [ds]
  | succ a ih =>
    have hq : x / 10 < 10 ^ a := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [pow_succ] using hx
    have hr := Nat.mod_lt x (by decide : 0 < 10)
    have he : x % 10 + 10 * (x / 10) = x := Nat.mod_add_div x 10
    calc
      ds (x + 10 ^ (a + 1) * y) = ds (x % 10 + 10 * (x / 10 + 10 ^ a * y)) := by
        congr 1
        rw [Nat.mul_add, ← Nat.add_assoc, he, pow_succ]
        ring
      _ = x % 10 + ds (x / 10 + 10 ^ a * y) := ds_digit _ _ hr
      _ = ds x + ds y := by
        rw [ih _ hq, ← Nat.add_assoc, ← ds_digit _ _ hr, he]

private theorem ds_step (n : ℕ) : ds n = n % 10 + ds (n / 10) := by
  rw [← ds_digit _ _ (Nat.mod_lt n (by decide : 0 < 10)), Nat.mod_add_div]

private theorem ds_small (n : ℕ) (hn : n < 10) : ds n = n := by
  rw [ds_step, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
  simp [ds]

theorem OMA.solution : OMA.R_mo_461569_R3.H1 := by
  intro a d ha hd hd'
  have hp : 100 ≤ (10 : ℕ) ^ a := by
    calc
      100 = (10 : ℕ) ^ 2 := by decide
      _ ≤ 10 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hsq : d ^ 2 < (10 : ℕ) ^ a := by
    nlinarith [Nat.pow_le_pow_left hd' 2]
  have hmid : 2 * d < (10 : ℕ) ^ a := by omega
  change ds ((10 ^ a + d) ^ 2) = 9 ↔ _
  rw [show (10 ^ a + d) ^ 2 = d ^ 2 + 10 ^ a * (2 * d + 10 ^ a * 1) by ring,
    ds_blocks _ _ _ hsq, ds_blocks _ _ _ hmid, ds_small 1 (by decide)]
  interval_cases d <;>
    norm_num [ds_step, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, ds]
