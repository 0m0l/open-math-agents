import OMAStatements.S_mo_347464
import Mathlib

/-!
# Reduction of mo-347464 via denominator clearing and small-box verification

Reduces `OMA.S_mo_347464.main` by:
1. Proving the exact `ℕ`-denominator-cleared equivalence `rat_eq_iff_nat` for `2 ≤ a, b, c, d`.
2. Proving all even cases with `a, b, c, d ≤ 12` unconditionally via `Fin 6` kernel verification.
3. Splitting the remaining cases (`14 ≤ max (max a b) (max c d)`) into:
   - `H1`: `min (min a b) (min c d) ≤ 12`.
   - `H2`: `14 ≤ a ∧ 14 ≤ b ∧ 14 ≤ c ∧ 14 ≤ d`.
-/

namespace OMA.R_mo_347464_R1

open OMA.S_mo_347464

lemma rat_eq_iff_nat {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ((1 : ℚ) / (a ^ 2 - 1) + 1 / (b ^ 2 - 1) = 1 / (c ^ 2 - 1) + 1 / (d ^ 2 - 1)) ↔
      (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
        (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) := by
  have ha1 : (a : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (a : ℚ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ a ^ 2)
    linarith
  have hb1 : (b : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (b : ℚ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ b ^ 2)
    linarith
  have hc1 : (c : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (c : ℚ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ c ^ 2)
    linarith
  have hd1 : (d : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (d : ℚ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ d ^ 2)
    linarith
  have ha_ge : 1 ≤ a ^ 2 := by nlinarith
  have hb_ge : 1 ≤ b ^ 2 := by nlinarith
  have hc_ge : 1 ≤ c ^ 2 := by nlinarith
  have hd_ge : 1 ≤ d ^ 2 := by nlinarith
  have hab_ge : 2 ≤ a ^ 2 + b ^ 2 := by omega
  have hcd_ge : 2 ≤ c ^ 2 + d ^ 2 := by omega
  constructor
  · intro h
    have hq : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 - 2) * ((c : ℚ) ^ 2 - 1) * ((d : ℚ) ^ 2 - 1) =
        ((c : ℚ) ^ 2 + (d : ℚ) ^ 2 - 2) * ((a : ℚ) ^ 2 - 1) * ((b : ℚ) ^ 2 - 1) := by
      field_simp [ha1, hb1, hc1, hd1] at h
      linarith
    exact_mod_cast (by
      exact hq :
      ((a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) : ℚ) =
        ((c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) : ℚ))
  · intro h
    have hq : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 - 2) * ((c : ℚ) ^ 2 - 1) * ((d : ℚ) ^ 2 - 1) =
        ((c : ℚ) ^ 2 + (d : ℚ) ^ 2 - 2) * ((a : ℚ) ^ 2 - 1) * ((b : ℚ) ^ 2 - 1) := by
      have hq' : (((a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) : ℕ) : ℚ) =
          (((c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast [ha_ge, hb_ge, hc_ge, hd_ge, hab_ge, hcd_ge] at hq'
      exact hq'
    field_simp [ha1, hb1, hc1, hd1]
    linarith

private lemma small_even_box :
    ∀ u v w t : Fin 6,
      let a := 2 * (u.val + 1)
      let b := 2 * (v.val + 1)
      let c := 2 * (w.val + 1)
      let d := 2 * (t.val + 1)
      (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
        (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  decide

/-- Case where `14 ≤ max (max a b) (max c d)` and `min (min a b) (min c d) ≤ 12`. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → Even a → Even b → Even c → Even d →
    14 ≤ max (max a b) (max c d) → min (min a b) (min c d) ≤ 12 →
    (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
      (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Case where `14 ≤ a, b, c, d`. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 14 ≤ a → 14 ≤ b → 14 ≤ c → 14 ≤ d → Even a → Even b → Even c → Even d →
    (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
      (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_347464.main := by
  intro h1 h2 a b c d ha hb hc hd hea heb hec hed heq
  have hnat := (rat_eq_iff_nat ha hb hc hd).mp heq
  by_cases hmax : max (max a b) (max c d) ≤ 12
  · obtain ⟨u0, rfl⟩ := hea
    obtain ⟨v0, rfl⟩ := heb
    obtain ⟨w0, rfl⟩ := hec
    obtain ⟨t0, rfl⟩ := hed
    have hu : u0 - 1 < 6 := by omega
    have hv : v0 - 1 < 6 := by omega
    have hw : w0 - 1 < 6 := by omega
    have ht : t0 - 1 < 6 := by omega
    have ha_eq : u0 + u0 = 2 * ((⟨u0 - 1, hu⟩ : Fin 6).val + 1) := by dsimp; omega
    have hb_eq : v0 + v0 = 2 * ((⟨v0 - 1, hv⟩ : Fin 6).val + 1) := by dsimp; omega
    have hc_eq : w0 + w0 = 2 * ((⟨w0 - 1, hw⟩ : Fin 6).val + 1) := by dsimp; omega
    have hd_eq : t0 + t0 = 2 * ((⟨t0 - 1, ht⟩ : Fin 6).val + 1) := by dsimp; omega
    rw [ha_eq, hb_eq, hc_eq, hd_eq] at hnat ⊢
    exact small_even_box ⟨u0 - 1, hu⟩ ⟨v0 - 1, hv⟩ ⟨w0 - 1, hw⟩ ⟨t0 - 1, ht⟩ hnat
  · have hmax14 : 14 ≤ max (max a b) (max c d) := by
      rcases hea with ⟨u0, rfl⟩; rcases heb with ⟨v0, rfl⟩
      rcases hec with ⟨w0, rfl⟩; rcases hed with ⟨t0, rfl⟩
      omega
    by_cases hmin : min (min a b) (min c d) ≤ 12
    · exact h1 a b c d ha hb hc hd hea heb hec hed hmax14 hmin hnat
    · have ha14 : 14 ≤ a := by
        rcases hea with ⟨u0, rfl⟩; omega
      have hb14 : 14 ≤ b := by
        rcases heb with ⟨v0, rfl⟩; omega
      have hc14 : 14 ≤ c := by
        rcases hec with ⟨w0, rfl⟩; omega
      have hd14 : 14 ≤ d := by
        rcases hed with ⟨t0, rfl⟩; omega
      exact h2 a b c d ha14 hb14 hc14 hd14 hea heb hec hed hnat

end OMA.R_mo_347464_R1
