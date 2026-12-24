import OMAReductions.R_mo_509986_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Multiplicative-order lifting, quadratic-reciprocity split, and range certificate for `mo-509986.R1.H2.R1.H1`

We decompose the `O(log log Y)` Wieferich prime counting bound
`W(Y) ≤ C * (Nat.log 2 (Nat.log 2 Y) + 1)` into four substantive number-theoretic components:

1. `H1` (**Multiplicative-order `p`-adic lifting and Mersenne--Fermat reciprocity dichotomy**):
   For every prime `q ≥ 5` with `q ^ 2 ∣ 2 ^ (q - 1) - 1`, letting `d := orderOf (2 : ZMod q)`,
   either `d` is odd with `d ∣ (q - 1) / 2`, `q % 8 ∈ {1, 7}`, and `q ^ 2 ∣ 2 ^ d - 1`, or
   `d = 2 * e` is even with `2 * e ∣ q - 1`, `((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3)))`,
   and `q ^ 2 ∣ 2 ^ e + 1`.
2. `H2` (**Meissner--Beeger finite range classification up to `2 ^ 13 = 8192`**):
   The only integers `2 ≤ q ≤ 8192` satisfying `q ^ 2 ∣ 2 ^ (q - 1) - 1` are `1093` and `3511`.
3. `H3` (**Odd-order Mersenne--Wieferich `O(log log Y)` sparsity for `q > 8192`**):
   `O(log log Y)` bound for Wieferich primes `q > 8192` with `q % 8 ∈ {1, 7}`, odd multiplicative
   order `d ≥ 27`, `d ∣ (q - 1) / 2`, and `q ^ 2 ∣ 2 ^ d - 1`.
4. `H4` (**Even-order Fermat--Wieferich `O(log log Y)` sparsity for `q > 8192`**):
   `O(log log Y)` bound for Wieferich primes `q > 8192` with even multiplicative order `2 * e`
   (`e ≥ 27`), `2 * e ∣ q - 1`, quadratic-reciprocity congruence mod `4` or `8`, and `q ^ 2 ∣ 2 ^ e + 1`.

Combining `H1..H4` yields the parent bound with the sharp constant `C = C₁ + C₂ + 1` (since
`W(Y) = 0` for `Y < 1093`, while `Nat.log 2 (Nat.log 2 Y) + 1 ≥ 4 ≥ 2` for `Y ≥ 1093`).
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1

/-- Multiplicative-order `p`-adic binomial lifting and quadratic-reciprocity Mersenne--Fermat
dichotomy for Wieferich primes `q ≥ 5`. -/
def H1 : Prop :=
  ∀ q : ℕ, 5 ≤ q → q.Prime → q ^ 2 ∣ 2 ^ (q - 1) - 1 →
    (0 < orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      orderOf (2 : ZMod q) ∣ (q - 1) / 2 ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧
      q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1) ∨
    (∃ e : ℕ, 0 < e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
      ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
      q ^ 2 ∣ 2 ^ e + 1)

/-- Meissner--Beeger finite range classification: the only integers `2 ≤ q ≤ 8192` satisfying
`q ^ 2 ∣ 2 ^ (q - 1) - 1` are `1093` and `3511`. -/
def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ 8192 → q ^ 2 ∣ 2 ^ (q - 1) - 1 → q = 1093 ∨ q = 3511

/-- Asymptotic `O(log log Y)` sparsity for odd-order Mersenne--Wieferich primes `q > 8192`
(`q % 8 ∈ {1, 7}`, `27 ≤ orderOf (2 : ZMod q)`, `q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1`). -/
def H3 : Prop :=
  ∃ C₁ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧
      27 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      orderOf (2 : ZMod q) ∣ (q - 1) / 2 ∧
      q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1}.ncard ≤
      C₁ * (Nat.log 2 (Nat.log 2 Y) + 1)

/-- Asymptotic `O(log log Y)` sparsity for even-order Fermat--Wieferich primes `q > 8192`
(`orderOf (2 : ZMod q) = 2 * e` with `27 ≤ e`, `q ^ 2 ∣ 2 ^ e + 1`). -/
def H4 : Prop :=
  ∃ C₂ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 27 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}.ncard ≤
      C₂ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma log2_log2_ge_three {Y : ℕ} (hY : 1093 ≤ Y) :
    3 ≤ Nat.log 2 (Nat.log 2 Y) := by
  have h1024 : 2 ^ 10 ≤ Y := le_trans (by decide : 2 ^ 10 ≤ 1093) hY
  have hlog1 : 10 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide : 1 < 2) h1024
  have h8 : 2 ^ 3 ≤ Nat.log 2 Y := le_trans (by decide : 2 ^ 3 ≤ 10) hlog1
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) h8

lemma small_wieferich_ncard_le (h2 : H2) (Y : ℕ) :
    {q : ℕ | q ≤ Y ∧ q ≤ 8192 ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard ≤
      Nat.log 2 (Nat.log 2 Y) + 1 := by
  let W₀ : Set ℕ := {q : ℕ | q ≤ Y ∧ q ≤ 8192 ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}
  by_cases hY : Y < 1093
  · have hempty : W₀ = ∅ := by
      ext q
      simp only [W₀, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hqY, hq8192, hqp, hqdvd⟩
      have hcases := h2 q hqp.two_le hq8192 hqdvd
      omega
    change W₀.ncard ≤ Nat.log 2 (Nat.log 2 Y) + 1
    rw [hempty, Set.ncard_empty]
    omega
  · have hY' : 1093 ≤ Y := by omega
    let P : Set ℕ := ({1093} : Set ℕ) ∪ {3511}
    have hPfin : P.Finite := (Set.finite_singleton 1093).union (Set.finite_singleton 3511)
    have hsub : W₀ ⊆ P := by
      rintro q ⟨_, hq8192, hqp, hqdvd⟩
      rcases h2 q hqp.two_le hq8192 hqdvd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hPcard : P.ncard ≤ 2 := by
      calc
        P.ncard ≤ ({1093} : Set ℕ).ncard + ({3511} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ = 1 + 1 := by rw [Set.ncard_singleton, Set.ncard_singleton]
        _ = 2 := rfl
    have hW₀_le : W₀.ncard ≤ 2 := le_trans (Set.ncard_le_ncard hsub hPfin) hPcard
    have hlog : 3 ≤ Nat.log 2 (Nat.log 2 Y) := log2_log2_ge_three hY'
    change W₀.ncard ≤ Nat.log 2 (Nat.log 2 Y) + 1
    omega

lemma order_ge_27_of_sq_dvd_sub {q d : ℕ} (hq : 8192 < q) (hd : 0 < d)
    (hdvd : q ^ 2 ∣ 2 ^ d - 1) : 27 ≤ d := by
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  have hle : q ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hdvd
  have hq2 : 8193 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 8193 ≤ q) 2
  have hlt : 2 ^ 26 < 2 ^ d := by
    have hcmp : 2 ^ 26 < 8193 ^ 2 := by decide
    omega
  have : 26 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

lemma half_order_ge_27_of_sq_dvd_add {q e : ℕ} (hq : 8192 < q)
    (hdvd : q ^ 2 ∣ 2 ^ e + 1) : 27 ≤ e := by
  have hle : q ^ 2 ≤ 2 ^ e + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hq2 : 8193 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 8193 ≤ q) 2
  have hlt : 2 ^ 26 < 2 ^ e := by
    have hcmp : 2 ^ 26 + 1 < 8193 ^ 2 := by decide
    omega
  have : 26 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509986_R1_H2_R1.H1 := by
  rintro h1 h2 ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂ + 1, fun Y => ?_⟩
  let W : Set ℕ := {q : ℕ | q ≤ Y ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}
  let W₀ : Set ℕ := {q : ℕ | q ≤ Y ∧ q ≤ 8192 ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}
  let W₁ : Set ℕ :=
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧
      27 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      orderOf (2 : ZMod q) ∣ (q - 1) / 2 ∧
      q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1}
  let W₂ : Set ℕ :=
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧
      ∃ e : ℕ, 27 ≤ e ∧ orderOf (2 : ZMod q) = 2 * e ∧ 2 * e ∣ q - 1 ∧
        ((Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3))) ∧
        q ^ 2 ∣ 2 ^ e + 1}
  have hUfin : (W₀ ∪ (W₁ ∪ W₂)).Finite := by
    refine (Set.finite_le_nat Y).subset ?_
    rintro q (hq₀ | hq₁ | hq₂)
    · exact hq₀.1
    · exact hq₁.2.1
    · exact hq₂.2.1
  have hsub : W ⊆ W₀ ∪ (W₁ ∪ W₂) := by
    rintro q ⟨hqY, hqp, hqdvd⟩
    by_cases hq8192 : q ≤ 8192
    · exact Or.inl ⟨hqY, hq8192, hqp, hqdvd⟩
    · have hgt : 8192 < q := by omega
      have hq5 : 5 ≤ q := by omega
      rcases h1 q hq5 hqp hqdvd with
        ⟨hd_pos, hd_odd, hd_div, hmod8, hsq_sub⟩ |
        ⟨e, _, hd_eq, h2e_div, hrec, hsq_add⟩
      · have hd27 : 27 ≤ orderOf (2 : ZMod q) := order_ge_27_of_sq_dvd_sub hgt hd_pos hsq_sub
        exact Or.inr (Or.inl ⟨hgt, hqY, hqp, hmod8, hd27, hd_odd, hd_div, hsq_sub⟩)
      · have he27 : 27 ≤ e := half_order_ge_27_of_sq_dvd_add hgt hsq_add
        exact Or.inr (Or.inr ⟨hgt, hqY, hqp, e, he27, hd_eq, h2e_div, hrec, hsq_add⟩)
  have hW_le : W.ncard ≤ W₀.ncard + W₁.ncard + W₂.ncard := by
    have hstep1 : W.ncard ≤ (W₀ ∪ (W₁ ∪ W₂)).ncard := Set.ncard_le_ncard hsub hUfin
    have hstep2 : (W₀ ∪ (W₁ ∪ W₂)).ncard ≤ W₀.ncard + (W₁ ∪ W₂).ncard := Set.ncard_union_le _ _
    have hstep3 : (W₁ ∪ W₂).ncard ≤ W₁.ncard + W₂.ncard := Set.ncard_union_le _ _
    omega
  have hb₀ : W₀.ncard ≤ Nat.log 2 (Nat.log 2 Y) + 1 := small_wieferich_ncard_le h2 Y
  have hb₁ : W₁.ncard ≤ C₁ * (Nat.log 2 (Nat.log 2 Y) + 1) := hC₁ Y
  have hb₂ : W₂.ncard ≤ C₂ * (Nat.log 2 (Nat.log 2 Y) + 1) := hC₂ Y
  change W.ncard ≤ (C₁ + C₂ + 1) * (Nat.log 2 (Nat.log 2 Y) + 1)
  calc
    W.ncard ≤ W₀.ncard + W₁.ncard + W₂.ncard := hW_le
    _ ≤ (Nat.log 2 (Nat.log 2 Y) + 1) + C₁ * (Nat.log 2 (Nat.log 2 Y) + 1) +
          C₂ * (Nat.log 2 (Nat.log 2 Y) + 1) := by omega
    _ = (C₁ + C₂ + 1) * (Nat.log 2 (Nat.log 2 Y) + 1) := by ring

end OMA.R_mo_509986_R1_H2_R1_H1_R1
