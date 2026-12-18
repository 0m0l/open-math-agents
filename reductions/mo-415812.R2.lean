import OMAStatements.S_mo_415812

-- Credit: @bigdegenenergy
namespace OMA.R_mo_415812_R2

/-- The part of the classification with an integer cube as the first coordinate. -/
def H1 : Prop :=
  ∀ (t : ℤ) (y : ℚ),
    y ^ 3 = ((t : ℚ) ^ 3) ^ 4 + (t : ℚ) ^ 3 + 1 →
    ((t : ℚ) ^ 3 = -1 ∧ y = 1) ∨ ((t : ℚ) ^ 3 = 0 ∧ y = 1)

/-- The remaining case: neither listed point is possible when the first
coordinate is not an integer cube, so it suffices to exclude all such points. -/
def H2 : Prop :=
  ∀ x y : ℚ, (∀ t : ℤ, x ≠ (t : ℚ) ^ 3) → y ^ 3 ≠ x ^ 4 + x + 1

private lemma cube_den (q : ℚ) : (q ^ 3).den = q.den ^ 3 := by
  have h := congrArg Rat.den (Rat.mk'_pow q.num q.den q.den_nz q.reduced 3)
  rw [Rat.mk'_num_den] at h
  exact h

private lemma int_of_cube_int {y : ℚ} {n : ℤ} (h : y ^ 3 = (n : ℚ)) :
    ∃ z : ℤ, (z : ℚ) = y := by
  have hd : y.den ^ 3 = 1 := by
    rw [← cube_den, h]
    simp
  have hd' : y.den = 1 :=
    Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) (by simpa using hd)
  exact ⟨y.num, (Rat.den_eq_one_iff y).mp hd'⟩

private lemma no_cube_between (a z : ℤ) (hl : a ^ 3 < z ^ 3)
    (hr : z ^ 3 < (a + 1) ^ 3) : False := by
  have hc : StrictMono (fun w : ℤ => w ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have h₁ : a < z := hc.lt_iff_lt.mp hl
  have h₂ : z < a + 1 := hc.lt_iff_lt.mp hr
  omega

private lemma cube_le_fourth (s : ℤ) (hs : 1 ≤ s) : s ^ 3 ≤ s ^ 4 := by
  have h := mul_nonneg (pow_nonneg (show 0 ≤ s by omega) 3)
    (sub_nonneg.mpr hs)
  nlinarith only [h]

private lemma cube_eq_one {y : ℚ} (h : y ^ 3 = 1) : y = 1 := by
  have hc : StrictMono (fun w : ℚ => w ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  exact hc.injective (by simpa using h)

/-- The rational cube root of an integer is integral. Outside `t = 0, -1`,
the right-hand side lies strictly between consecutive integer cubes. -/
theorem cube_case : H1 := by
  intro t y h
  rcases int_of_cube_int (n := (t ^ 3) ^ 4 + t ^ 3 + 1) (by push_cast; exact h)
    with ⟨z, hz⟩
  have hi : z ^ 3 = (t ^ 4) ^ 3 + t ^ 3 + 1 := by
    have he : (t ^ 3) ^ 4 = (t ^ 4) ^ 3 := by ring
    rw [← he]
    rw [← hz] at h
    exact_mod_cast h
  rcases (show t ≤ -2 ∨ t = -1 ∨ t = 0 ∨ 1 ≤ t by omega) with ht | rfl | rfl | ht
  · let s : ℤ := -t
    let a : ℤ := s ^ 4
    have hs : 2 ≤ s := by dsimp [s]; omega
    have hk : 1 < s ^ 3 := by
      have hc : StrictMono (fun w : ℤ => w ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
      simpa using hc (show (1 : ℤ) < s by omega)
    have ha : s ^ 3 ≤ a := cube_le_fourth s (by omega)
    have hh : z ^ 3 = a ^ 3 - s ^ 3 + 1 := by dsimp [a, s]; rw [hi]; ring
    have hp : 0 ≤ (a - 1) * (3 * a - 1) := by
      apply mul_nonneg <;> omega
    exact (no_cube_between (a - 1) z (by nlinarith only [hh, ha, hp]) (by
      rw [sub_add_cancel, hh]; linarith)).elim
  · have hy : y ^ 3 = 1 := by norm_num at h ⊢; exact h
    exact Or.inl ⟨by norm_num, cube_eq_one hy⟩
  · have hy : y ^ 3 = 1 := by norm_num at h ⊢; exact h
    exact Or.inr ⟨by norm_num, cube_eq_one hy⟩
  · let a : ℤ := t ^ 4
    have hk : 1 ≤ t ^ 3 := by
      have hc : StrictMono (fun w : ℤ => w ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
      simpa using hc.monotone ht
    have ha : t ^ 3 ≤ a := cube_le_fourth t ht
    have hh : z ^ 3 = a ^ 3 + t ^ 3 + 1 := hi
    exact (no_cube_between a z (by linarith) (by
      nlinarith only [hh, ha, hk, sq_nonneg a])).elim

theorem main : H1 → H2 → type_of% @OMA.S_mo_415812.main := by
  intro h1 h2 x y h
  by_cases hx : ∃ t : ℤ, x = (t : ℚ) ^ 3
  · obtain ⟨t, rfl⟩ := hx
    exact h1 t y h
  · exact (h2 x y (fun t ht => hx ⟨t, ht⟩) h).elim

end OMA.R_mo_415812_R2
