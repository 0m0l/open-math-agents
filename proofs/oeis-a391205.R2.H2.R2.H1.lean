import OMAReductions.R_oeis_a391205_R2_H2_R2

open OMA.R_oeis_a391205_R2

private def powerTail (w k r : ℕ) : ℕ :=
  5 ^ w * ((5 ^ (3 * k - w) * r ^ k) % 2 ^ w)

private theorem actual_tail {u w k : ℕ} (hw : w ≤ 3 * k) :
    (5 ^ 3 * u) ^ k % 10 ^ w = powerTail w k (u % 2 ^ w) := by
  have factor : (10 : ℕ) ^ w = 5 ^ w * 2 ^ w := by
    calc
      _ = ((5 : ℕ) * 2) ^ w := rfl
      _ = _ := mul_pow _ _ _
  have split : (5 : ℕ) ^ (3 * k) = 5 ^ w * 5 ^ (3 * k - w) := by
    rw [← pow_add, show w + (3 * k - w) = 3 * k by omega]
  have red : (u % 2 ^ w) ^ k % 2 ^ w = u ^ k % 2 ^ w := (Nat.pow_mod ..).symm
  have push :
      (5 ^ (3 * k - w) * u ^ k) % 2 ^ w =
        (5 ^ (3 * k - w) * (u % 2 ^ w) ^ k) % 2 ^ w := by
    calc
      _ = (5 ^ (3 * k - w) % 2 ^ w * (u ^ k % 2 ^ w)) % 2 ^ w := Nat.mul_mod _ _ _
      _ = _ := by conv_rhs => rw [Nat.mul_mod, red]
  rw [mul_pow, ← pow_mul, split, factor, mul_assoc, Nat.mul_mod_mul_left, powerTail, push]

private def goodTail (w r : ℕ) : Bool :=
  (List.range 15).all fun k =>
    if w ≤ 3 * k then powerTail w k r / 10 ^ (w - 1) % 10 != 7 else true

private theorem good_tail {u w : ℕ} (hw : 0 < w)
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 ((5 ^ 3 * u) ^ k)) :
    goodTail w (u % 2 ^ w) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  split
  · rename_i h
    have eq := congrArg (fun x : ℕ => x / 10 ^ (w - 1) % 10) (actual_tail (u := u) h)
    rw [show (10 : ℕ) ^ w = 10 ^ (w - 1) * 10 by
      rw [← pow_succ, show w - 1 + 1 = w by omega],
      Nat.mod_mul_right_div_self, Nat.mod_mod] at eq
    have ne : (5 ^ 3 * u) ^ k / 10 ^ (w - 1) % 10 ≠ 7 :=
      fun z => avoid k (by have := List.mem_range.mp hk; omega) (seven_at z)
    simpa only [← eq, bne_iff_ne] using ne
  · rfl

private def residues : ℕ → List ℕ
  | 0 => [0]
  | w + 1 => (residues w).flatMap fun r =>
    [r, r + 2 ^ w].filter fun x => (x % 2 == 1) && goodTail (w + 1) x

private theorem residue_mem {u : ℕ} (odd : u % 2 = 1)
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 ((5 ^ 3 * u) ^ k)) (w : ℕ) :
    u % 2 ^ w ∈ residues w := by
  induction w with
  | zero => simp [residues, Nat.mod_one]
  | succ w ih =>
    let d := (2 : ℕ) ^ w
    have split : u % (d * 2) = u % d + d * (u / d % 2) := Nat.mod_mul
    have bit : u / d % 2 = 0 ∨ u / d % 2 = 1 := by
      have h := Nat.mod_lt (u / d) (by decide : 0 < 2)
      omega
    have hodd : (u % (d * 2)) % 2 = 1 := by
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    rw [residues, pow_succ]
    apply List.mem_flatMap.mpr
    refine ⟨u % d, ih, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · change u % (d * 2) ∈ [u % d, u % d + d]
      rcases bit with h | h <;> simp [split, h]
    · have good := good_tail (by omega : 0 < w + 1) avoid
      rw [pow_succ] at good
      simp [hodd, good, d]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_empty : residues 22 = [] := by decide +kernel

private theorem checked_small : ∀ t : Fin 3, 0 < t.val →
    ∃ k : Fin 15, 7 ∈ Nat.digits 10 ((5 ^ t.val) ^ k.val) := by decide +kernel

/-- Every odd multiple of 125 is decided using the last twenty-two decimal
digits of its first fourteen powers. -/
theorem odd_multiple_with_seven {u : ℕ} (odd : u % 2 = 1) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((5 ^ 3 * u) ^ k) := by
  by_contra! h
  have mem := residue_mem odd h 22
  simp [checked_empty] at mem

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R2.H1 := by
  intro m hm
  rcases hm with ⟨t, hpos, rfl⟩ | ⟨⟨u, rfl⟩, odd⟩
  · by_cases early : t < 3
    · obtain ⟨k, hit⟩ := checked_small ⟨t, early⟩ hpos
      exact ⟨k.val, by omega, hit⟩
    · let u := 5 ^ (t - 3)
      have eq : (5 : ℕ) ^ t = 5 ^ 3 * u := by
        dsimp only [u]
        rw [← pow_add, show 3 + (t - 3) = t by omega]
      have odd : u % 2 = 1 := by
        dsimp [u]
        rw [Nat.pow_mod]
        simp
      rw [eq]
      exact odd_multiple_with_seven odd
  · have uodd : u % 2 = 1 := by
      rw [Nat.mul_mod] at odd
      simpa using odd
    exact odd_multiple_with_seven uodd
