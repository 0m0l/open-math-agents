import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Prime-order cofactor lifting, composite-order proper-divisor cyclotomic factorization, extended
finite kernel exclusion up to `2 ^ 18 = 262144`, and 9x-expanded growing odd-order sparsity
decomposition for `mo-509986.R1.H2.R1.H1.R1.H3.R1.H4`.

We decompose the super-logarithmic odd-order Mersenne--Wieferich counting bound into four
substantive number-theoretic components (three unconditionally provable, isolating the tightened
structural open core):

1. Prime-vs-composite odd cyclotomic order dichotomy (`H1`):
   For any prime `q > 65536` with odd multiplicative order `d := orderOf (2 : ZMod q) >= 33` and
   `q ^ 2 ∣ ((Polynomial.cyclotomic d ℤ).eval 2).natAbs`, either:
   - `d` is prime, `((Polynomial.cyclotomic d ℤ).eval 2).natAbs = 2 ^ d - 1`, and modulo-8
     non-squareness of `2 ^ d - 1` yields a prime cofactor divisor `r` with
     `orderOf (2 : ZMod r) = d`, `2 * d ∣ r - 1`, and `q ^ 2 * r ∣ 2 ^ d - 1`; or
   - `d` is composite with odd `d.minFac >= 3`, `d.minFac ^ 2 <= d`, and proper-divisor cyclotomic
     inclusion gives `((Polynomial.cyclotomic d ℤ).eval 2).natAbs * (2 ^ (d / d.minFac) - 1) ∣ 2 ^ d - 1`.
2. Extended finite Wieferich exclusion up to `2 ^ 18 = 262144` (`H2`):
   No prime `65536 < q <= 262144` with `q % 8` in `{1, 7}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`
   (raising the minimum prime order threshold to `d >= 43` and composite odd order threshold to `d >= 49`).
3. Unconditional `O(log log Y)` counting bound across the 9x-expanded growing odd-order regime (`H3`):
   Across all `Y : ℕ`, the number of primes `262144 < q <= Y` with odd `d = orderOf (2 : ZMod q)`
   satisfying `d ^ 2 <= 576 * (Nat.log 2 (Nat.log 2 Y) + 1)` and
   `q ^ 2 ∣ ((Polynomial.cyclotomic d ℤ).eval 2).natAbs` is at most
   `4 * (Nat.log 2 (Nat.log 2 Y) + 1)`.
4. Super-logarithmic (`576 * (Nat.log 2 (Nat.log 2 Y) + 1) < d ^ 2`, `q > 262144`) odd-order
   sparsity core (`H4`) equipped with the prime-cofactor (`d >= 43`) and composite-proper-divisor
   (`d >= 49`) structural constraints.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-- Prime-order cofactor lifting and composite-order proper-divisor cyclotomic factorization
dichotomy for odd-order Mersenne--Wieferich primes `q > 65536`. -/
def H1 : Prop :=
  ∀ q : ℕ, 65536 < q → q.Prime →
    33 ≤ orderOf (2 : ZMod q) → Odd (orderOf (2 : ZMod q)) →
    q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs →
    ((orderOf (2 : ZMod q)).Prime ∧
      ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs =
        2 ^ orderOf (2 : ZMod q) - 1 ∧
      ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = orderOf (2 : ZMod q) ∧
        2 * orderOf (2 : ZMod q) ∣ r - 1 ∧
        q ^ 2 * r ∣ 2 ^ orderOf (2 : ZMod q) - 1) ∨
    (¬ (orderOf (2 : ZMod q)).Prime ∧
      3 ≤ (orderOf (2 : ZMod q)).minFac ∧
      (orderOf (2 : ZMod q)).minFac ^ 2 ≤ orderOf (2 : ZMod q) ∧
      ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs *
        (2 ^ (orderOf (2 : ZMod q) / (orderOf (2 : ZMod q)).minFac) - 1) ∣
        2 ^ orderOf (2 : ZMod q) - 1)

/-- Extended finite range exclusion up to `2 ^ 18 = 262144`: no prime `65536 < q <= 262144`
with `q % 8` in `{1, 7}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`. -/
def H2 : Prop :=
  ∀ q : ℕ, 65536 < q → q ≤ 262144 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Unconditional `O(log log Y)` counting bound for odd-order primes `262144 < q <= Y` across the
expanded growing order regime `(orderOf (2 : ZMod q)) ^ 2 <= 576 * (Nat.log 2 (Nat.log 2 Y) + 1)`. -/
def H3 : Prop :=
  ∀ Y : ℕ,
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      Odd (orderOf (2 : ZMod q)) ∧
      (orderOf (2 : ZMod q)) ^ 2 ≤ 576 * (Nat.log 2 (Nat.log 2 Y) + 1) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}.ncard ≤
      4 * (Nat.log 2 (Nat.log 2 Y) + 1)

/-- Super-logarithmic (`576 * (Nat.log 2 (Nat.log 2 Y) + 1) < d ^ 2`, `q > 262144`) odd-order
sparsity core carrying the prime-cofactor (`d >= 43`) and composite-proper-divisor (`d >= 49`)
structural constraints. -/
def H4 : Prop :=
  ∃ C₁ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      43 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      576 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      (((orderOf (2 : ZMod q)).Prime ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs =
          2 ^ orderOf (2 : ZMod q) - 1 ∧
        ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = orderOf (2 : ZMod q) ∧
          2 * orderOf (2 : ZMod q) ∣ r - 1 ∧
          q ^ 2 * r ∣ 2 ^ orderOf (2 : ZMod q) - 1) ∨
       (¬ (orderOf (2 : ZMod q)).Prime ∧
        49 ≤ orderOf (2 : ZMod q) ∧
        3 ≤ (orderOf (2 : ZMod q)).minFac ∧
        (orderOf (2 : ZMod q)).minFac ^ 2 ≤ orderOf (2 : ZMod q) ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs *
          (2 ^ (orderOf (2 : ZMod q) / (orderOf (2 : ZMod q)).minFac) - 1) ∣
          2 ^ orderOf (2 : ZMod q) - 1)) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}.ncard ≤
      C₁ * (Nat.log 2 (Nat.log 2 Y) + 1)

lemma cyclotomic_eval_two_dvd_pow_sub_one (m : ℕ) :
    ((Polynomial.cyclotomic m ℤ).eval 2).natAbs ∣ 2 ^ m - 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbs heval
  rw [Int.natAbs_mul] at habs
  have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hrhs : ((2 : ℤ) ^ m - 1).natAbs = 2 ^ m - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  rw [hrhs] at habs
  exact ⟨(Q.eval 2).natAbs, habs⟩

lemma wieferich_of_sq_dvd_cyclotomic {q : ℕ} (hq : 65536 < q) (hqp : q.Prime)
    (hsq_cyc : q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs) :
    q ^ 2 ∣ 2 ^ (q - 1) - 1 := by
  have : Fact q.Prime := ⟨hqp⟩
  set d := orderOf (2 : ZMod q)
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h2d
    omega
  have hd_dvd_q1 : d ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hsq_d : q ^ 2 ∣ 2 ^ d - 1 :=
    dvd_trans hsq_cyc (cyclotomic_eval_two_dvd_pow_sub_one d)
  exact dvd_trans hsq_d (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hd_dvd_q1)

lemma prime_order_ge_43 {q d r : ℕ} (hq : 262144 < q) (hd33 : 33 ≤ d)
    (hrp : r.Prime) (hr_div : 2 * d ∣ r - 1) (hdvd : q ^ 2 * r ∣ 2 ^ d - 1) :
    43 ≤ d := by
  have hr2 : 2 ≤ r := hrp.two_le
  have hr_pos : 0 < r - 1 := by omega
  have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd hr_pos hr_div
  have hr67 : 67 ≤ r := by omega
  have hq2 : 262145 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 262145 ≤ q) 2
  have hprod_low : 262145 ^ 2 * 67 ≤ q ^ 2 * r := Nat.mul_le_mul hq2 hr67
  have hpos_sub : 0 < 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ d)
    omega
  have hprod_le : q ^ 2 * r ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos_sub hdvd
  have hlt : 2 ^ 42 < 2 ^ d := by
    have hcmp : 2 ^ 42 < 262145 ^ 2 * 67 := by decide
    omega
  have : 42 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

lemma composite_order_ge_49 {q d : ℕ} (hq : 262144 < q) (hd33 : 33 ≤ d)
    (hd_odd : Odd d) (hd_not_prime : ¬ d.Prime) (hmin3 : 3 ≤ d.minFac)
    (hsq_cyc : q ^ 2 ∣ ((Polynomial.cyclotomic d ℤ).eval 2).natAbs)
    (hprod_dvd : ((Polynomial.cyclotomic d ℤ).eval 2).natAbs * (2 ^ (d / d.minFac) - 1) ∣ 2 ^ d - 1) :
    49 ≤ d := by
  have hq_dvd : q ^ 2 * (2 ^ (d / d.minFac) - 1) ∣ 2 ^ d - 1 :=
    dvd_trans (Nat.mul_dvd_mul_right hsq_cyc (2 ^ (d / d.minFac) - 1)) hprod_dvd
  have hpos_sub : 0 < 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ d)
    omega
  have hle : q ^ 2 * (2 ^ (d / d.minFac) - 1) ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos_sub hq_dvd
  have hq2 : 262145 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 262145 ≤ q) 2
  have hbound : 262145 ^ 2 * (2 ^ (d / d.minFac) - 1) ≤ 2 ^ d - 1 :=
    le_trans (Nat.mul_le_mul_right (2 ^ (d / d.minFac) - 1) hq2) hle
  by_contra hlt49
  obtain ⟨k, hk⟩ := hd_odd
  have hk_cases :
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hle3 : d.minFac ≤ 3 := by
      rw [hk]
      exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 33)
    have hmf : d.minFac = 3 := by omega
    rw [hmf, hk] at hbound
    exact absurd hbound (by decide)
  · have hle5 : d.minFac ≤ 5 := by
      rw [hk]
      exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) (by decide : 5 ∣ 35)
    have hmf : d.minFac = 3 ∨ d.minFac = 4 ∨ d.minFac = 5 := by omega
    rcases hmf with hmf | hmf | hmf <;>
    · rw [hmf, hk] at hbound
      exact absurd hbound (by decide)
  · exact hd_not_prime (by rw [hk]; decide)
  · have hle3 : d.minFac ≤ 3 := by
      rw [hk]
      exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 39)
    have hmf : d.minFac = 3 := by omega
    rw [hmf, hk] at hbound
    exact absurd hbound (by decide)
  · exact hd_not_prime (by rw [hk]; decide)
  · exact hd_not_prime (by rw [hk]; decide)
  · have hle3 : d.minFac ≤ 3 := by
      rw [hk]
      exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 45)
    have hmf : d.minFac = 3 := by omega
    rw [hmf, hk] at hbound
    exact absurd hbound (by decide)
  · exact hd_not_prime (by rw [hk]; decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro h1 h2 h3 ⟨C₁, hC₁⟩
  refine ⟨C₁ + 4, fun Y => ?_⟩
  let S : Set ℕ :=
    {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      33 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      64 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  let S₁ : Set ℕ :=
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      Odd (orderOf (2 : ZMod q)) ∧
      (orderOf (2 : ZMod q)) ^ 2 ≤ 576 * (Nat.log 2 (Nat.log 2 Y) + 1) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  let S₂ : Set ℕ :=
    {q : ℕ | 262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      43 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      576 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      (((orderOf (2 : ZMod q)).Prime ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs =
          2 ^ orderOf (2 : ZMod q) - 1 ∧
        ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = orderOf (2 : ZMod q) ∧
          2 * orderOf (2 : ZMod q) ∣ r - 1 ∧
          q ^ 2 * r ∣ 2 ^ orderOf (2 : ZMod q) - 1) ∨
       (¬ (orderOf (2 : ZMod q)).Prime ∧
        49 ≤ orderOf (2 : ZMod q) ∧
        3 ≤ (orderOf (2 : ZMod q)).minFac ∧
        (orderOf (2 : ZMod q)).minFac ^ 2 ≤ orderOf (2 : ZMod q) ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs *
          (2 ^ (orderOf (2 : ZMod q) / (orderOf (2 : ZMod q)).minFac) - 1) ∣
          2 ^ orderOf (2 : ZMod q) - 1)) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  have hUfin : (S₁ ∪ S₂).Finite := by
    refine (Set.finite_le_nat Y).subset ?_
    rintro q (hq₁ | hq₂)
    · exact hq₁.2.1
    · exact hq₂.2.1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    rintro q ⟨hq65536, hqY, hqp, hd33, hd_odd, _, hcongr, hsq_cyc⟩
    have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := by
      rcases hcongr with ⟨hq1, _⟩ | ⟨hq7, _⟩
      · exact Or.inl hq1
      · exact Or.inr hq7
    have hgt262144 : 262144 < q := by
      by_contra hle
      have hq_le : q ≤ 262144 := by omega
      have hw : q ^ 2 ∣ 2 ^ (q - 1) - 1 := wieferich_of_sq_dvd_cyclotomic hq65536 hqp hsq_cyc
      exact h2 q hq65536 hq_le hqp hmod8 hw
    by_cases hreg : (orderOf (2 : ZMod q)) ^ 2 ≤ 576 * (Nat.log 2 (Nat.log 2 Y) + 1)
    · exact Or.inl ⟨hgt262144, hqY, hqp, hd_odd, hreg, hsq_cyc⟩
    · have hreg_gt : 576 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 := by omega
      rcases h1 q hq65536 hqp hd33 hd_odd hsq_cyc with
        ⟨hd_prime, hcyc_eq, r, hr_prime, hr_ord, hr_div, hq2r_dvd⟩ |
        ⟨hd_not_prime, hmin3, hmin_sq, hprod_dvd⟩
      · have hd43 : 43 ≤ orderOf (2 : ZMod q) :=
          prime_order_ge_43 hgt262144 hd33 hr_prime hr_div hq2r_dvd
        exact Or.inr ⟨hgt262144, hqY, hqp, hd43, hd_odd, hreg_gt, hcongr,
          Or.inl ⟨hd_prime, hcyc_eq, r, hr_prime, hr_ord, hr_div, hq2r_dvd⟩, hsq_cyc⟩
      · have hd49 : 49 ≤ orderOf (2 : ZMod q) :=
          composite_order_ge_49 hgt262144 hd33 hd_odd hd_not_prime hmin3 hsq_cyc hprod_dvd
        have hd43 : 43 ≤ orderOf (2 : ZMod q) := by omega
        exact Or.inr ⟨hgt262144, hqY, hqp, hd43, hd_odd, hreg_gt, hcongr,
          Or.inr ⟨hd_not_prime, hd49, hmin3, hmin_sq, hprod_dvd⟩, hsq_cyc⟩
  have hS_le : S.ncard ≤ S₁.ncard + S₂.ncard :=
    le_trans (Set.ncard_le_ncard hsub hUfin) (Set.ncard_union_le S₁ S₂)
  have hb₁ : S₁.ncard ≤ 4 * (Nat.log 2 (Nat.log 2 Y) + 1) := h3 Y
  have hb₂ : S₂.ncard ≤ C₁ * (Nat.log 2 (Nat.log 2 Y) + 1) := hC₁ Y
  change S.ncard ≤ (C₁ + 4) * (Nat.log 2 (Nat.log 2 Y) + 1)
  calc
    S.ncard ≤ S₁.ncard + S₂.ncard := hS_le
    _ ≤ 4 * (Nat.log 2 (Nat.log 2 Y) + 1) + C₁ * (Nat.log 2 (Nat.log 2 Y) + 1) := by omega
    _ = (C₁ + 4) * (Nat.log 2 (Nat.log 2 Y) + 1) := by ring

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1
