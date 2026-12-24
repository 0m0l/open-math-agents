import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite kernel exclusion up to `2 ^ 18` and threshold lift for the even-order
Fermat--Wieferich sparsity leaf `mo-509986.R1.H2.R1.H1.R1.H4`.

1. `H1` (finite Wieferich exclusion, provable by kernel computation): no prime
   `8192 < q <= 262144` with `q % 8` in `{1, 3, 5}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`.
2. `H2` (open core): the even-order Fermat--Wieferich `O(log log Y)` bound for `q > 262144`,
   where now `37 <= e` (since `q ^ 2 <= 2 ^ e + 1` and `262145 ^ 2 > 2 ^ 36 + 1`).

Every element of the parent set is a Wieferich prime (`q ^ 2 ∣ 2 ^ e + 1 ∣ 2 ^ (2 e) - 1
∣ 2 ^ (q - 1) - 1`) with `q % 8` in `{1, 3, 5}`, so `H1` removes the range `(8192, 262144]`.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1

/-- Finite Wieferich exclusion on `(8192, 2 ^ 18]` for the residues `1, 3, 5` mod `8`. -/
def H1 : Prop :=
  ∀ q : ℕ, 8192 < q → q ≤ 262144 → q.Prime → (q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Open core: even-order Fermat--Wieferich `O(log log Y)` sparsity for `q > 2 ^ 18`. -/
def H2 : Prop :=
  ∃ C₂ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 37 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}.ncard ≤
      C₂ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma pow_add_one_dvd_pow_two_mul_sub_one (e : ℕ) : 2 ^ e + 1 ∣ 2 ^ (2 * e) - 1 := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ e = b + 1 := ⟨2 ^ e - 1, by have := Nat.one_le_two_pow (n := e); omega⟩
  have hsq : 2 ^ (2 * e) = (2 ^ e) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hsq, hb]
  have hexp : (b + 1) ^ 2 = (b + 2) * b + 1 := by ring
  rw [hexp, Nat.add_sub_cancel]
  exact ⟨b, by ring⟩

lemma wieferich_of_sq_dvd_add {q e : ℕ} (h2e : 2 * e ∣ q - 1) (hsq : q ^ 2 ∣ 2 ^ e + 1) :
    q ^ 2 ∣ 2 ^ (q - 1) - 1 :=
  dvd_trans hsq (dvd_trans (pow_add_one_dvd_pow_two_mul_sub_one e)
    (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) h2e))

lemma half_order_ge_37 {q e : ℕ} (hq : 262144 < q) (hdvd : q ^ 2 ∣ 2 ^ e + 1) : 37 ≤ e := by
  have hle : q ^ 2 ≤ 2 ^ e + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hq2 : 262145 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 262145 ≤ q) 2
  have hlt : 2 ^ 36 < 2 ^ e := by
    have hcmp : 2 ^ 36 + 1 < 262145 ^ 2 := by decide
    omega
  have : 36 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

theorem main : H1 → H2 → OMA.R_mo_509986_R1_H2_R1_H1_R1.H4 := by
  rintro h1 ⟨C₂, hC₂⟩
  refine ⟨C₂, fun Y => ?_⟩
  let S : Set ℕ :=
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 27 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}
  let S₂ : Set ℕ :=
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 37 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}
  have hfin : S₂.Finite := (Set.finite_le_nat Y).subset (fun _ h => h.2.1)
  have hsub : S ⊆ S₂ := by
    rintro q ⟨hq8192, hqY, hqp, e, _, hord, h2e, hrec, hsq⟩
    have hmod8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 := by
      rcases hrec with ⟨_, h4⟩ | ⟨_, h8 | h8⟩ <;> omega
    have hgt : 262144 < q := by
      by_contra hle
      exact h1 q hq8192 (by omega) hqp hmod8 (wieferich_of_sq_dvd_add h2e hsq)
    exact ⟨hgt, hqY, hqp, e, half_order_ge_37 hgt hsq, hord, h2e, hrec, hsq⟩
  change S.ncard ≤ C₂ * (Nat.log 2 (Nat.log 2 Y) + 1)
  exact le_trans (Set.ncard_le_ncard hsub hfin) (hC₂ Y)

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1
