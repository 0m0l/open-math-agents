import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite kernel exclusion on `(285212672, 335544320]` for
`mo-509986.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4`.

1. `H1` (finite, kernel-checkable): no prime `285212672 < q <= 301989888` with `q % 8` in
   `{1, 3, 5}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`.
2. `H2` (finite, kernel-checkable): the same on `301989888 < q <= 318767104`.
3. `H3` (finite, kernel-checkable): the same on `318767104 < q <= 335544320`.
4. `H4` (open core): the parent even-order sparsity bound for `q > 335544320`, where now
   `55 <= e` (since `q ^ 2 <= 2 ^ e + 1` and `335544321 ^ 2 > 2 ^ 54 + 1`).

Every member of the parent set is a Wieferich prime (`wieferich_of_sq_dvd_add`) with `q % 8` in
`{1, 3, 5}`, so `H1`, `H2` and `H3` remove the range `(285212672, 335544320]`.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Finite Wieferich exclusion on `(285212672, 301989888]` for the residues `1, 3, 5` mod `8`. -/
def H1 : Prop :=
  ∀ q : ℕ, 285212672 < q → q ≤ 301989888 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(301989888, 318767104]` for the residues `1, 3, 5` mod `8`. -/
def H2 : Prop :=
  ∀ q : ℕ, 301989888 < q → q ≤ 318767104 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(318767104, 335544320]` for the residues `1, 3, 5` mod `8`. -/
def H3 : Prop :=
  ∀ q : ℕ, 318767104 < q → q ≤ 335544320 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Open core: even-order Fermat--Wieferich `O(log log Y)` sparsity for `q > 335544320`. -/
def H4 : Prop :=
  ∃ C₂ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 335544320 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 55 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}.ncard ≤
      C₂ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma half_order_ge_55 {q e : ℕ} (hq : 335544320 < q) (hdvd : q ^ 2 ∣ 2 ^ e + 1) : 55 ≤ e := by
  have hle : q ^ 2 ≤ 2 ^ e + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hq2 : 335544321 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 335544321 ≤ q) 2
  have hlt : 2 ^ 54 < 2 ^ e := by
    have hcmp : 2 ^ 54 + 1 < 335544321 ^ 2 := by norm_num
    omega
  have : 54 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  rintro h1 h2 h3 ⟨C₂, hC₂⟩
  refine ⟨C₂, fun Y => le_trans (Set.ncard_le_ncard ?_ ((Set.finite_le_nat Y).subset ?_)) (hC₂ Y)⟩
  · rintro q ⟨hq, hqY, hqp, e, _, hord, h2e, hrec, hsq⟩
    have hmod8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 := by
      rcases hrec with ⟨_, h4⟩ | ⟨_, h8 | h8⟩ <;> omega
    have hw : q ^ 2 ∣ 2 ^ (q - 1) - 1 :=
      OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1.wieferich_of_sq_dvd_add h2e hsq
    have hgt : 335544320 < q := by
      by_contra hle
      by_cases hlo : q ≤ 301989888
      · exact h1 q hq hlo hqp hmod8 hw
      · by_cases hmid : q ≤ 318767104
        · exact h2 q (by omega) hmid hqp hmod8 hw
        · exact h3 q (by omega) (by omega) hqp hmod8 hw
    exact ⟨hgt, hqY, hqp, e, half_order_ge_55 hgt hsq, hord, h2e, hrec, hsq⟩
  · rintro q ⟨_, hqY, _⟩
    exact hqY

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
