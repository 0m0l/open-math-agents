import OMAStatements.S_oeis_a295762
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries OMA.S_oeis_a295762

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a295762.main := fun A hA n => by
  let pc2 (F G : PowerSeries (ZMod 2)) := mk fun k => ∑ i ∈ Finset.range (k + 1), coeff i F * coeff k (G ^ i)
  let psp2 (F : PowerSeries (ZMod 2)) (m : ℕ) := mk fun k => if m ∣ k then coeff (k / m) F else 0
  let phi := map (Int.castRingHom (ZMod 2))
  let A2 := phi A
  have mpc (F G) : phi (psComp F G) = pc2 (phi F) (phi G) := by ext k; simp only [phi, coeff_map, psComp, pc2, coeff_mk, map_sum, map_mul, ← map_pow]
  have mpsp (F m) : phi (psSubPow F m) = psp2 (phi F) m := by ext k; simp only [phi, coeff_map, psSubPow, psp2, coeff_mk]; split_ifs <;> simp
  have pcX (F) : pc2 F PowerSeries.X = F := by
    ext k; dsimp [pc2]; rw [coeff_mk]; simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single k (fun i _ hne => by simp [Ne.symm hne]) fun h => absurd (Finset.mem_range.mpr (by omega)) h]; simp
  have t0 : (2 : PowerSeries (ZMod 2)) = 0 := by ext k; rw [show (2 : PowerSeries (ZMod 2)) = C 2 from rfl, coeff_C]; split_ifs <;> simp [show (2 : ZMod 2) = 0 by decide]
  have hA2 : A2 = PowerSeries.X + psp2 A2 2 := by
    have h := congrArg phi hA.2
    rwa [mpc, map_sub, map_mul, map_ofNat, t0, zero_mul, sub_zero, map_add, map_X, mpsp, pcX] at h
  have hcm (k : ℕ) : coeff k A2 = if ∃ j : ℕ, k = 2 ^ j then 1 else 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih => match k with
      | 0 => rw [show coeff 0 A2 = 0 by simp [A2, phi, hA.1], if_neg]; rintro ⟨j, hj⟩; have := Nat.one_le_pow j 2 (by decide); omega
      | 1 => rw [show coeff 1 A2 = 1 by have h := congrArg (coeff 1) hA2; simpa only [map_add, coeff_X, psp2, coeff_mk, ↓reduceIte, show ¬ (2 ∣ 1) by decide, add_zero] using h, if_pos ⟨0, rfl⟩]
      | m + 2 =>
        have h := congrArg (coeff (m + 2)) hA2
        simp only [map_add, coeff_X, psp2, coeff_mk, show m + 2 ≠ 1 by omega, ↓reduceIte, zero_add] at h
        rw [h]; by_cases h2 : 2 ∣ m + 2
        · rw [if_pos h2, ih ((m + 2) / 2) (by omega)]
          have hiff : (∃ j, (m + 2) / 2 = 2 ^ j) ↔ ∃ j, m + 2 = 2 ^ j :=
            ⟨fun ⟨j, hj⟩ => ⟨j + 1, by rw [pow_succ']; omega⟩, fun ⟨j, hj⟩ => match j with | 0 => by norm_num at hj; omega | j' + 1 => ⟨j', by rw [pow_succ'] at hj; omega⟩⟩
          by_cases hex : ∃ j, (m + 2) / 2 = 2 ^ j
          · rw [if_pos hex, if_pos (hiff.mp hex)]
          · rw [if_neg hex, if_neg (mt hiff.mpr hex)]
        · rw [if_neg h2, if_neg]; rintro ⟨j, hj⟩; cases j with | zero => norm_num at hj; omega | succ j' => exact h2 ⟨2 ^ j', by rw [pow_succ'] at hj; omega⟩
  have hmod : coeff n A % 2 = 1 ↔ ((coeff n A : ℤ) : ZMod 2) = 1 := by
    constructor
    · intro h
      have h' : coeff n A ≡ 1 [ZMOD ((2 : ℕ) : ℤ)] := by rw [Int.ModEq]; omega
      simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h'
    · intro h
      have h' : coeff n A ≡ 1 [ZMOD ((2 : ℕ) : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by simpa using h)
      rw [Int.ModEq] at h'; omega
  rw [hmod]; have := hcm n; simp only [A2, phi, coeff_map, Int.coe_castRingHom] at this; rw [this]; split_ifs with hex <;> simp [hex]
