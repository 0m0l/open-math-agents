import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite kernel exclusion on `(2 ^ 22, 2 ^ 25]` for `mo-509986.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3`.

1. `H1` (finite, kernel-checkable): no prime `2 ^ 22 < q <= 2 ^ 23` with `q % 8` in `{1, 3, 5}`
   satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`.
2. `H2` (finite, kernel-checkable): the same on `2 ^ 23 < q <= 2 ^ 24`.
3. `H3` (finite, kernel-checkable): the same on `2 ^ 24 < q <= 2 ^ 25`.
4. `H4` (open core): the parent even-order sparsity bound for `q > 2 ^ 25`, where now
   `51 <= e` (since `q ^ 2 <= 2 ^ e + 1` and `33554433 ^ 2 > 2 ^ 50 + 1`).

Every member of the parent set is a Wieferich prime (`wieferich_of_sq_dvd_add`) with `q % 8` in
`{1, 3, 5}`, so `H1`, `H2` and `H3` remove the range `(2 ^ 22, 2 ^ 25]`.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-- Finite Wieferich exclusion on `(2 ^ 22, 2 ^ 23]` for the residues `1, 3, 5` mod `8`. -/
def H1 : Prop :=
  ∀ q : ℕ, 4194304 < q → q ≤ 8388608 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(2 ^ 23, 2 ^ 24]` for the residues `1, 3, 5` mod `8`. -/
def H2 : Prop :=
  ∀ q : ℕ, 8388608 < q → q ≤ 16777216 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(2 ^ 24, 2 ^ 25]` for the residues `1, 3, 5` mod `8`. -/
def H3 : Prop :=
  ∀ q : ℕ, 16777216 < q → q ≤ 33554432 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Open core: even-order Fermat--Wieferich `O(log log Y)` sparsity for `q > 2 ^ 25`. -/
def H4 : Prop :=
  ∃ C₂ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 33554432 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 51 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}.ncard ≤
      C₂ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma half_order_ge_51 {q e : ℕ} (hq : 33554432 < q) (hdvd : q ^ 2 ∣ 2 ^ e + 1) : 51 ≤ e := by
  have hle : q ^ 2 ≤ 2 ^ e + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hq2 : 33554433 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 33554433 ≤ q) 2
  have hlt : 2 ^ 50 < 2 ^ e := by
    have hcmp : 2 ^ 50 + 1 < 33554433 ^ 2 := by norm_num
    omega
  have : 50 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  rintro h1 h2 h3 ⟨C₂, hC₂⟩
  refine ⟨C₂, fun Y => le_trans (Set.ncard_le_ncard ?_ ((Set.finite_le_nat Y).subset ?_)) (hC₂ Y)⟩
  · rintro q ⟨hq, hqY, hqp, e, _, hord, h2e, hrec, hsq⟩
    have hmod8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 := by
      rcases hrec with ⟨_, h4⟩ | ⟨_, h8 | h8⟩ <;> omega
    have hw : q ^ 2 ∣ 2 ^ (q - 1) - 1 :=
      OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1.wieferich_of_sq_dvd_add h2e hsq
    have hgt : 33554432 < q := by
      by_contra hle
      by_cases hlo : q ≤ 8388608
      · exact h1 q hq hlo hqp hmod8 hw
      · by_cases hmid : q ≤ 16777216
        · exact h2 q (by omega) hmid hqp hmod8 hw
        · exact h3 q (by omega) (by omega) hqp hmod8 hw
    exact ⟨hgt, hqY, hqp, e, half_order_ge_51 hgt hsq, hord, h2e, hrec, hsq⟩
  · rintro q ⟨_, hqY, _⟩
    exact hqY

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
