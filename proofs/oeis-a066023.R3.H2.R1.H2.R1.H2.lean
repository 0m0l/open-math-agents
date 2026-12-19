import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1

private theorem exact_cubic_carry {n m A L D c : ℤ} (hS : A * n ^ 2 + L ≠ 0)
    (hbase : n ^ 7 + 1 = D * (A * n ^ 2 + L))
    (hleft : D * A + m = n ^ 5) (hright : D * L = n ^ 2 * m + 1)
    (hcube : c * (A * n ^ 2 + L) = n * L ^ 3 - A ^ 3) :
    m * ((L * n ^ 5) ^ 2 + (L * n ^ 5) * A + A ^ 2) =
      c * n ^ 14 + A ^ 3 * D * (n ^ 7 - 1) := by
  have hmul : m * (A * n ^ 2 + L) = L * n ^ 5 - A := by
    linear_combination L * hleft - A * hright
  apply mul_left_cancel₀ hS
  calc
    (A * n ^ 2 + L) * (m * ((L * n ^ 5) ^ 2 + (L * n ^ 5) * A + A ^ 2)) =
        (L * n ^ 5) ^ 3 - A ^ 3 := by
      linear_combination ((L * n ^ 5) ^ 2 + (L * n ^ 5) * A + A ^ 2) * hmul
    _ = (A * n ^ 2 + L) * (c * n ^ 14 + A ^ 3 * D * (n ^ 7 - 1)) := by
      linear_combination -n ^ 14 * hcube + A ^ 3 * (n ^ 7 - 1) * hbase

private theorem shifted_remainder_dvd {g : ℕ} {n m A L D c : ℤ}
    (hn : (g : ℤ) ∣ n + 1) (hm : (g : ℤ) ∣ m + 1) (hD : (g : ℤ) ∣ D)
    (hcarry : m * ((L * n ^ 5) ^ 2 + (L * n ^ 5) * A + A ^ 2) =
      c * n ^ 14 + A ^ 3 * D * (n ^ 7 - 1)) :
    (g : ℤ) ∣ A ^ 2 - A * L + L ^ 2 - c * n := by
  have hn' : (n : ZMod g) = -1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    push_cast at h
    exact add_eq_zero_iff_eq_neg.mp h
  have hm' : (m : ZMod g) = -1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
    push_cast at h
    exact add_eq_zero_iff_eq_neg.mp h
  have hD' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  have hZ := congrArg (fun x : ℤ ↦ (x : ZMod g)) hcarry
  push_cast at hZ
  rw [hn', hm', hD'] at hZ
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hn']
  norm_num at hZ
  linear_combination -hZ

/-- The factor `n + 1` divides the positive quadratic remainder of the cubic carry. -/
theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R1_H2_R1.H2 := by
  intro n m p e h A L hChart hCofactor hRange hShift _ _
  obtain ⟨_, _, _, _, _, _, _, _, _, hL, hLA, _, _, _, hBase, hLeft, hRight, _, _⟩ := hChart
  obtain ⟨_, hCube, _, _, _, _, hRem, _, _, _⟩ := hCofactor
  let g := Nat.gcd (n + 1) (m + 1)
  let D := g * p ^ e * h
  change (n + 1) / g = 1 at hShift
  have hg : g = n + 1 := by
    have hdiv : g ∣ n + 1 := Nat.gcd_dvd_left _ _
    simpa only [hShift, mul_one] using Nat.mul_div_cancel' hdiv
  have hm : n + 1 ∣ m + 1 := hg ▸ Nat.gcd_dvd_right (n + 1) (m + 1)
  have hD : n + 1 ∣ D := by
    change n + 1 ∣ g * p ^ e * h
    rw [hg]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  change D * (A * n ^ 2 + L) = n ^ 7 + 1 at hBase
  change D * A + m = n ^ 5 at hLeft
  change D * L = n ^ 2 * m + 1 at hRight
  change 1 * ((A : ℤ) * (n : ℤ) ^ 2 + L) = (n : ℤ) * (L : ℤ) ^ 3 - (A : ℤ) ^ 3 at hCube
  have hS : (A : ℤ) * (n : ℤ) ^ 2 + L ≠ 0 := by positivity
  have hCarry := exact_cubic_carry (m := (m : ℤ)) (D := (D : ℤ)) hS
    (by exact_mod_cast hBase.symm)
    (by exact_mod_cast hLeft) (by exact_mod_cast hRight) hCube
  have hDiv := shifted_remainder_dvd (g := n + 1) (by push_cast; exact dvd_rfl)
    (by exact_mod_cast hm) (by exact_mod_cast hD) hCarry
  push_cast at hDiv
  change 0 < (A : ℤ) ^ 2 - (A : ℤ) * L + (L : ℤ) ^ 2 - 1 * n at hRem
  have hGe := Int.le_of_dvd hRem hDiv
  have hAZ : (A : ℤ) ^ 2 ≤ 2 * n := by exact_mod_cast hRange
  have hCross : 0 < (L : ℤ) * ((A : ℤ) - L) :=
    mul_pos (by exact_mod_cast hL) (sub_pos.mpr (by exact_mod_cast hLA))
  nlinarith only [hGe, hAZ, hCross]
