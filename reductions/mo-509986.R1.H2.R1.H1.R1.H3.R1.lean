import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Cyclotomic square lifting, extended finite kernel exclusion, and unconditional small-order
sparsity decomposition for odd-order Mersenne--Wieferich primes (`mo-509986.R1.H2.R1.H1.R1.H3`).

We decompose the odd-order Mersenne--Wieferich `O(log log Y)` counting bound into four
number-theoretic components (three unconditionally provable, isolating the super-logarithmic
primitive cyclotomic open core):

1. Primitive cyclotomic square lifting and modulo-`8 * d` congruence dichotomy:
   For any prime `q >= 5` with `q % 8` in `{1, 7}`, odd `d := orderOf (2 : ZMod q)`,
   `d ∣ (q - 1) / 2`, and `q ^ 2 ∣ 2 ^ d - 1`, `q` is coprime to all proper cyclotomic divisors
   of `2 ^ d - 1` so `q ^ 2 ∣ ((Polynomial.cyclotomic d ℤ).eval 2).natAbs`, and `q` lies in the
   prescribed residue classes modulo `8 * d`.
2. Extended finite Wieferich exclusion up to `2 ^ 16 = 65536`:
   No prime `8192 < q <= 65536` with `q % 8` in `{1, 7}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`
   (raising the minimum possible odd multiplicative order from `27` to `33`).
3. Unconditional asymptotic `O(log log Y)` sparsity for the logarithmic small-order regime:
   Across all `Y : ℕ`, the number of primes `65536 < q <= Y` whose multiplicative order
   `d = orderOf (2 : ZMod q) > 0` satisfies `d ^ 2 <= 64 * (Nat.log 2 (Nat.log 2 Y) + 1)` and
   `q ^ 2 ∣ ((Polynomial.cyclotomic d ℤ).eval 2).natAbs` is at most `Nat.log 2 (Nat.log 2 Y) + 1`
   (proved unconditionally via pairwise coprime prime-square products dividing `2 ^ d - 1`).
4. Super-logarithmic primitive cyclotomic odd-order sparsity core (`d >= 33`,
   `64 * (Nat.log 2 (Nat.log 2 Y) + 1) < d ^ 2`, `q > 65536`).
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1

/-- Primitive cyclotomic square lifting (`q ^ 2 ∣ |Φ_d(2)|`) and modulo-`8 * d` congruence
dichotomy for odd-order Mersenne--Wieferich primes `q >= 5`. -/
def H1 : Prop :=
  ∀ q : ℕ, 5 ≤ q → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    Odd (orderOf (2 : ZMod q)) →
    orderOf (2 : ZMod q) ∣ (q - 1) / 2 →
    q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1 →
    q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs ∧
    ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
     (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                   8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1)))

/-- Extended finite range exclusion: no prime `8192 < q <= 65536` with `q % 8` in `{1, 7}`
satisfies the Wieferich divisibility `q ^ 2 ∣ 2 ^ (q - 1) - 1`. -/
def H2 : Prop :=
  ∀ q : ℕ, 8192 < q → q ≤ 65536 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Unconditional `O(log log Y)` counting bound for all primes `65536 < q <= Y` in the growing
small-order regime `(orderOf (2 : ZMod q)) ^ 2 <= 64 * (Nat.log 2 (Nat.log 2 Y) + 1)`. -/
def H3 : Prop :=
  ∀ Y : ℕ,
    {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      0 < orderOf (2 : ZMod q) ∧
      (orderOf (2 : ZMod q)) ^ 2 ≤ 64 * (Nat.log 2 (Nat.log 2 Y) + 1) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}.ncard ≤
      Nat.log 2 (Nat.log 2 Y) + 1

/-- Super-logarithmic primitive cyclotomic odd-order sparsity core (`q > 65536`, `d >= 33`,
`64 * (Nat.log 2 (Nat.log 2 Y) + 1) < d ^ 2`). -/
def H4 : Prop :=
  ∃ C₀ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      33 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      64 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}.ncard ≤
      C₀ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma order_ge_33_of_sq_dvd_sub {q d : ℕ} (hq : 65536 < q) (hd : 0 < d)
    (hdvd : q ^ 2 ∣ 2 ^ d - 1) : 33 ≤ d := by
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  have hle : q ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hdvd
  have hq2 : 65537 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 65537 ≤ q) 2
  have hlt : 2 ^ 32 < 2 ^ d := by
    have hcmp : 2 ^ 32 < 65537 ^ 2 := by decide
    omega
  have : 32 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

lemma wieferich_of_order_dvd_half {q d : ℕ} (hmod8 : q % 8 = 1 ∨ q % 8 = 7)
    (hd_div : d ∣ (q - 1) / 2) (hsq : q ^ 2 ∣ 2 ^ d - 1) :
    q ^ 2 ∣ 2 ^ (q - 1) - 1 := by
  have hd_q1 : d ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hd_div
    refine ⟨2 * k, ?_⟩
    have : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [this, hk]
    ring
  exact dvd_trans hsq (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hd_q1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509986_R1_H2_R1_H1_R1.H3 := by
  rintro h1 h2 h3 ⟨C₀, hC₀⟩
  refine ⟨C₀ + 1, fun Y => ?_⟩
  let S : Set ℕ :=
    {q : ℕ | 8192 < q ∧ q ≤ Y ∧ q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧
      27 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      orderOf (2 : ZMod q) ∣ (q - 1) / 2 ∧
      q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1}
  let S₁ : Set ℕ :=
    {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      0 < orderOf (2 : ZMod q) ∧
      (orderOf (2 : ZMod q)) ^ 2 ≤ 64 * (Nat.log 2 (Nat.log 2 Y) + 1) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  let S₂ : Set ℕ :=
    {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      33 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      64 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  have hUfin : (S₁ ∪ S₂).Finite := by
    refine (Set.finite_le_nat Y).subset ?_
    rintro q (hq₁ | hq₂)
    · exact hq₁.2.1
    · exact hq₂.2.1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    rintro q ⟨hq8192, hqY, hqp, hmod8, hd27, hd_odd, hd_div, hsq_sub⟩
    have hgt65536 : 65536 < q := by
      by_contra hle
      have hq_le : q ≤ 65536 := by omega
      have hw : q ^ 2 ∣ 2 ^ (q - 1) - 1 := wieferich_of_order_dvd_half hmod8 hd_div hsq_sub
      exact h2 q hq8192 hq_le hqp hmod8 hw
    have hd_pos : 0 < orderOf (2 : ZMod q) := by omega
    have hd33 : 33 ≤ orderOf (2 : ZMod q) := order_ge_33_of_sq_dvd_sub hgt65536 hd_pos hsq_sub
    obtain ⟨hsq_cyc, hcongr⟩ :=
      h1 q (by omega : 5 ≤ q) hqp hmod8 hd_odd hd_div hsq_sub
    by_cases hreg : (orderOf (2 : ZMod q)) ^ 2 ≤ 64 * (Nat.log 2 (Nat.log 2 Y) + 1)
    · exact Or.inl ⟨hgt65536, hqY, hqp, hd_pos, hreg, hsq_cyc⟩
    · have hreg_gt : 64 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 := by omega
      exact Or.inr ⟨hgt65536, hqY, hqp, hd33, hd_odd, hreg_gt, hcongr, hsq_cyc⟩
  have hS_le : S.ncard ≤ S₁.ncard + S₂.ncard :=
    le_trans (Set.ncard_le_ncard hsub hUfin) (Set.ncard_union_le S₁ S₂)
  have hb₁ : S₁.ncard ≤ Nat.log 2 (Nat.log 2 Y) + 1 := h3 Y
  have hb₂ : S₂.ncard ≤ C₀ * (Nat.log 2 (Nat.log 2 Y) + 1) := hC₀ Y
  change S.ncard ≤ (C₀ + 1) * (Nat.log 2 (Nat.log 2 Y) + 1)
  calc
    S.ncard ≤ S₁.ncard + S₂.ncard := hS_le
    _ ≤ (Nat.log 2 (Nat.log 2 Y) + 1) + C₀ * (Nat.log 2 (Nat.log 2 Y) + 1) := by omega
    _ = (C₀ + 1) * (Nat.log 2 (Nat.log 2 Y) + 1) := by ring

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
