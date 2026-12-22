import OMAStatements.S_mo_491525
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace OMA.S_mo_491525.Proof

open scoped BigOperators

/-! ### Basic helpers: `IsOddPrime`, `sumN`, `modInv`, `IsPrimAddChar` -/

private lemma natPrime_of_isOddPrime {p : ℕ} (hp : IsOddPrime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt']
  exact ⟨by have := hp.1; omega, fun m hm1 hmlt hdvd => by
    rcases hp.2.2 m hdvd with h1 | hp' <;> omega⟩

private lemma sumN_eq_finset (g : ℕ → ℂ) (n : ℕ) :
    sumN g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => rw [sumN, ih, Finset.sum_range_succ]

private lemma modInv_mul_mod {x M : ℕ} (hM : 0 < M) (hcop : Nat.gcd x M = 1) :
    ((x : ℤ) * (modInv x M : ℤ)) % (M : ℤ) = 1 % (M : ℤ) := by
  have hM_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  have hnonneg : 0 ≤ Int.gcdA (x : ℤ) (M : ℤ) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
  have hcast : (modInv x M : ℤ) = Int.gcdA (x : ℤ) (M : ℤ) % (M : ℤ) := by
    simp [modInv, Int.toNat_of_nonneg hnonneg]
  rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hbez : (Int.gcd (x : ℤ) (M : ℤ) : ℤ) = (x : ℤ) * Int.gcdA (x : ℤ) (M : ℤ) + (M : ℤ) * Int.gcdB (x : ℤ) (M : ℤ) :=
    Int.gcd_eq_gcd_ab (x : ℤ) (M : ℤ)
  have hgcd : Int.gcd (x : ℤ) (M : ℤ) = 1 := by simpa [Int.gcd] using hcop
  rw [hgcd, Nat.cast_one] at hbez
  have h1 : (x : ℤ) * Int.gcdA (x : ℤ) (M : ℤ) = 1 - (M : ℤ) * Int.gcdB (x : ℤ) (M : ℤ) := by linarith
  rw [h1]
  simp [Int.sub_emod]

private lemma primAddChar_neg {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) :
    ψ (-x) * ψ x = 1 := by
  rw [← hψ.2.1, neg_add_cancel, hψ.1]

private lemma primAddChar_ne_zero {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) :
    ψ x ≠ 0 := by
  intro h0
  have h := primAddChar_neg hψ x
  rw [h0, mul_zero] at h
  exact zero_ne_one h

private lemma primAddChar_zsmul {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) (n : ℕ) :
    ψ ((n : ℤ) * x) = (ψ x) ^ n := by
  induction n with
  | zero => simp [hψ.1]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, hψ.2.1, ih, pow_succ]

private lemma primAddChar_zmul {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ) (x : ℤ) (n : ℤ) :
    ψ (n * x) = (ψ x) ^ n := by
  cases n with
  | ofNat k =>
    simpa [zpow_natCast] using primAddChar_zsmul hψ x k
  | negSucc k =>
    have h1 : (Int.negSucc k) * x = -(((k + 1 : ℕ) : ℤ) * x) := by
      simp [Int.negSucc_eq]; ring
    rw [h1, zpow_negSucc]
    have h2 := primAddChar_neg hψ (((k + 1 : ℕ) : ℤ) * x)
    rw [primAddChar_zsmul hψ x (k + 1)] at h2
    exact eq_inv_of_mul_eq_one_left h2

private lemma primAddChar_periodic {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    {x y : ℤ} (h : x % ((p ^ m : ℕ) : ℤ) = y % ((p ^ m : ℕ) : ℤ)) :
    ψ x = ψ y := by
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (x - y) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, h, sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hx : x = y + q * ((p ^ m : ℕ) : ℤ) := by linarith
  rw [hx, hψ.2.1, primAddChar_zmul hψ _ q, hψ.2.2.1, one_zpow, mul_one]

private lemma primAddChar_normSq {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    (hp : 0 < p) (x : ℤ) :
    Complex.normSq (ψ x) = 1 := by
  have hpow : (ψ x) ^ (p ^ m) = 1 := by
    rw [← primAddChar_zsmul hψ x (p ^ m), mul_comm, primAddChar_zmul hψ _ x, hψ.2.2.1, one_zpow]
  have hns : (Complex.normSq (ψ x)) ^ (p ^ m) = 1 := by
    rw [← map_pow, hpow, map_one]
  have hpos : 0 < p ^ m := pow_pos hp m
  have hnn : 0 ≤ Complex.normSq (ψ x) := Complex.normSq_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (Complex.normSq (ψ x)) ^ (p ^ m) < 1 ^ (p ^ m) := pow_lt_pow_left₀ hlt hnn (ne_of_gt hpos)
    simp [hns] at this
  · have : (1 : ℝ) ^ (p ^ m) < (Complex.normSq (ψ x)) ^ (p ^ m) := pow_lt_pow_left₀ hgt zero_le_one (ne_of_gt hpos)
    simp [hns] at this

private lemma primAddChar_conj {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    (hp : 0 < p) (x : ℤ) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  have h1 : ψ x * starRingEnd ℂ (ψ x) = (Complex.normSq (ψ x) : ℂ) := Complex.mul_conj (ψ x)
  rw [primAddChar_normSq hψ hp x, Complex.ofReal_one] at h1
  have h2 : ψ x * ψ (-x) = 1 := by rw [mul_comm]; exact primAddChar_neg hψ x
  exact mul_left_cancel₀ (primAddChar_ne_zero hψ x) (h1.trans h2.symm)

private lemma primAddChar_ne_one_of_not_dvd {p m : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    (hp : IsOddPrime p) (hm : 1 ≤ m) {d : ℕ} (hd : d < m) {c : ℤ} (hc : ¬ ((p ^ (m - d) : ℕ) : ℤ) ∣ c) :
    ψ (((p ^ d : ℕ) : ℤ) * c) ≠ 1 := by
  intro h1
  -- Let g = gcd(c, p^(m - d)). Since p^(m-d) ∤ c, g | p^(m - d - 1), so p^(m-1) | p^d * g!
  -- Actually, simpler: let v = padicValInt / just take maximal power of p dividing c, or Bézout!
  -- Even simpler: gcd(|c|, p^(m-d)) is a divisor of p^(m-d) strictly less than p^(m-d), so it divides p^(m-d-1)!
  have hprime := natPrime_of_isOddPrime hp
  have hg_dvd : Int.gcd c ((p ^ (m - d) : ℕ) : ℤ) ∣ p ^ (m - d) := by
    have := Nat.gcd_dvd_right c.natAbs (p ^ (m - d))
    simpa [Int.gcd] using this
  rcases (Nat.dvd_prime_pow hprime).mp hg_dvd with ⟨j, hjle, hj_eq⟩
  have hjlt : j < m - d := by
    by_contra hge
    have hjeq : j = m - d := by omega
    rw [hjeq] at hj_eq
    have hdvd_abs : p ^ (m - d) ∣ c.natAbs := by
      rw [← hj_eq]
      exact Nat.gcd_dvd_left c.natAbs (p ^ (m - d))
    exact hc (Int.natCast_dvd.mpr hdvd_abs)
  -- By Bézout, p^j = c * A + p^(m - d) * B
  have hbez := Int.gcd_eq_gcd_ab c ((p ^ (m - d) : ℕ) : ℤ)
  rw [hj_eq] at hbez
  -- Multiply by p^(m - 1 - j) = p^d * p^(m - 1 - d - j)
  have hpow_eq : ((p ^ (m - 1) : ℕ) : ℤ) =
      ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * (((p ^ d : ℕ) : ℤ) * c) * Int.gcdA c ((p ^ (m - d) : ℕ) : ℤ) +
      ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) * Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ) := by
    have h1' : p ^ (m - 1) = p ^ (m - 1 - d - j) * p ^ d * p ^ j := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have h2' : p ^ (m - 1 - d - j) * p ^ d * p ^ (m - d) = p ^ (m - 1 - d - j) * p ^ m := by
      rw [mul_assoc, ← pow_add, show d + (m - d) = m by omega]
    have hbez' : ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) =
        ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) *
          (c * Int.gcdA c ((p ^ (m - d) : ℕ) : ℤ) + ((p ^ (m - d) : ℕ) : ℤ) * Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ)) := by
      rw [← hbez]
    have h1Z : ((p ^ (m - 1) : ℕ) : ℤ) = ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) := by
      exact_mod_cast h1'
    have h2Z : ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) * ((p ^ (m - d) : ℕ) : ℤ) =
        ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) := by
      exact_mod_cast h2'
    rw [h1Z, hbez', mul_add]
    linear_combination h2Z * Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ)
  have hψ1 : ψ ((p ^ (m - 1) : ℕ) : ℤ) = 1 := by
    rw [hpow_eq, hψ.2.1]
    have ha : ψ (((p ^ (m - 1 - d - j) : ℕ) : ℤ) * (((p ^ d : ℕ) : ℤ) * c) *
        Int.gcdA c ((p ^ (m - d) : ℕ) : ℤ)) = 1 := by
      rw [show ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * (((p ^ d : ℕ) : ℤ) * c) *
          Int.gcdA c ((p ^ (m - d) : ℕ) : ℤ) =
          (((p ^ (m - 1 - d - j) : ℕ) : ℤ) * Int.gcdA c ((p ^ (m - d) : ℕ) : ℤ)) *
          (((p ^ d : ℕ) : ℤ) * c) by ring]
      rw [primAddChar_zmul hψ, h1, one_zpow]
    have hb : ψ (((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) *
        Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ)) = 1 := by
      rw [show ((p ^ (m - 1 - d - j) : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) *
          Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ) =
          (((p ^ (m - 1 - d - j) : ℕ) : ℤ) * Int.gcdB c ((p ^ (m - d) : ℕ) : ℤ)) *
          ((p ^ m : ℕ) : ℤ) by ring]
      rw [primAddChar_zmul hψ, hψ.2.2.1, one_zpow]
    rw [ha, hb, mul_one]
  exact hψ.2.2.2 hψ1

private lemma geom_sum_char {p m d : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p m ψ)
    (hp : IsOddPrime p) (hm : 1 ≤ m) (hd : d < m) (c : ℤ) :
    (∑ t ∈ Finset.range (p ^ (m - d)), ψ (((p ^ d : ℕ) : ℤ) * c * (t : ℤ))) =
      if ((p ^ (m - d) : ℕ) : ℤ) ∣ c then ((p ^ (m - d) : ℕ) : ℂ) else 0 := by
  by_cases hdvd : ((p ^ (m - d) : ℕ) : ℤ) ∣ c
  · rw [if_pos hdvd]
    have hterm : ∀ t ∈ Finset.range (p ^ (m - d)),
        ψ (((p ^ d : ℕ) : ℤ) * c * (t : ℤ)) = 1 := by
      intro t _
      rcases hdvd with ⟨q, rfl⟩
      have hpow : ((p ^ d : ℕ) : ℤ) * (((p ^ (m - d) : ℕ) : ℤ) * q) * (t : ℤ) =
          (q * (t : ℤ)) * ((p ^ m : ℕ) : ℤ) := by
        have h1 : p ^ d * p ^ (m - d) = p ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h1Z : ((p ^ d : ℕ) : ℤ) * ((p ^ (m - d) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := by
          exact_mod_cast h1
        linear_combination (q * (t : ℤ)) * h1Z
      rw [hpow, primAddChar_zmul hψ, hψ.2.2.1, one_zpow]
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [if_neg hdvd]
    set z := ψ (((p ^ d : ℕ) : ℤ) * c)
    have hz_ne : z ≠ 1 := primAddChar_ne_one_of_not_dvd hψ hp hm hd hdvd
    have hsum_eq : (∑ t ∈ Finset.range (p ^ (m - d)), ψ (((p ^ d : ℕ) : ℤ) * c * (t : ℤ))) =
        ∑ t ∈ Finset.range (p ^ (m - d)), z ^ t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm (((p ^ d : ℕ) : ℤ) * c) (t : ℤ), primAddChar_zsmul hψ]
    rw [hsum_eq]
    have hpow : z ^ (p ^ (m - d)) = 1 := by
      rw [← primAddChar_zsmul hψ]
      have h1 : p ^ (m - d) * p ^ d = p ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h1Z : ((p ^ (m - d) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := by
        exact_mod_cast h1
      have h2 : ((p ^ (m - d) : ℕ) : ℤ) * (((p ^ d : ℕ) : ℤ) * c) = c * ((p ^ m : ℕ) : ℤ) := by
        rw [← mul_assoc, h1Z, mul_comm]
      rw [h2, primAddChar_zmul hψ, hψ.2.2.1, one_zpow]
    have hgeom := geom_sum_mul z (p ^ (m - d))
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-! ### Quadratic Gauss sum norm identity: `|G_p(c)|^2 = p` -/

private lemma quadGaussSum_normSq {p r : ℕ} {ψ : ℤ → ℂ} (hψ : IsPrimAddChar p (2 * r + 1) ψ)
    (hp : IsOddPrime p) (c : ℤ) (hc : Int.gcd c p = 1) :
    Complex.normSq (quadGaussSum p (2 * r + 1) ψ c) = (p : ℝ) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hmul : quadGaussSum p (2 * r + 1) ψ c * starRingEnd ℂ (quadGaussSum p (2 * r + 1) ψ c) =
      (p : ℂ) := by
    simp only [quadGaussSum, sumN_eq_finset, map_sum, primAddChar_conj hψ hp_pos]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← hψ.2.1]
    -- Change of variables: for each t, sum over s ∈ range p is same as sum over h ∈ range p with s = (t + h) % p
    have hshift : ∀ t ∈ Finset.range p,
        (∑ s ∈ Finset.range p,
          ψ (((p ^ (2 * r) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ)) +
             -(((p ^ (2 * r) : ℕ) : ℤ) * c * ((t : ℤ) * (t : ℤ))))) =
        ∑ h ∈ Finset.range p,
          ψ (((p ^ (2 * r) : ℕ) : ℤ) * (c * ((h : ℤ) * (h : ℤ)))) *
          ψ (((p ^ (2 * r) : ℕ) : ℤ) * (2 * c * (h : ℤ)) * (t : ℤ)) := by
      intro t _
      refine Finset.sum_bij (fun s _ => (s + p - t % p) % p) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_range] at hs₁ hs₂
        have ht : t % p < p := Nat.mod_lt t hp_pos
        have hcalc : ∀ s, s < p → (s + p - t % p) % p = if t % p ≤ s then s - t % p else s + p - t % p := by
          intro s hs
          split_ifs with hle
          · have : s + p - t % p = (s - t % p) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega)]
        rw [hcalc s₁ hs₁, hcalc s₂ hs₂] at heq
        split_ifs at heq <;> omega
      · intro h hh
        simp only [Finset.mem_range] at hh
        have ht : t % p < p := Nat.mod_lt t hp_pos
        refine ⟨(t % p + h) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
        by_cases hlt : t % p + h < p
        · rw [Nat.mod_eq_of_lt hlt]
          have : t % p + h + p - t % p = h + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hh]
        · have hmod : (t % p + h) % p = t % p + h - p := by
            have heq : t % p + h = (t % p + h - p) + p := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : t % p + h - p + p - t % p = h := by omega
          rw [this, Nat.mod_eq_of_lt hh]
      · intro s hs
        simp only [Finset.mem_range] at hs
        set h := (s + p - t % p) % p
        rw [← hψ.2.1]
        apply primAddChar_periodic hψ
        have hcong : ((s : ℤ) - ((t : ℤ) + (h : ℤ))) % (p : ℤ) = 0 := by
          have ht : t % p < p := Nat.mod_lt t hp_pos
          have hdiv : (t : ℤ) = (p : ℤ) * ((t / p : ℕ) : ℤ) + ((t % p : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod t p).symm
          apply Int.emod_eq_zero_of_dvd
          by_cases hle : t % p ≤ s
          · have hh_eq : h = s - t % p := by
              have : s + p - t % p = (s - t % p) + p := by omega
              dsimp [h]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            refine ⟨-((t / p : ℕ) : ℤ), ?_⟩
            have : (h : ℤ) = (s : ℤ) - ((t % p : ℕ) : ℤ) := by rw [hh_eq]; omega
            linarith
          · have hh_eq : h = s + p - t % p := by
              dsimp [h]; rw [Nat.mod_eq_of_lt (by omega)]
            refine ⟨-((t / p : ℕ) : ℤ) - 1, ?_⟩
            have : (h : ℤ) = (s : ℤ) + (p : ℤ) - ((t % p : ℕ) : ℤ) := by rw [hh_eq]; omega
            linarith
        rcases Int.dvd_of_emod_eq_zero hcong with ⟨q, hq⟩
        have hs_eq : (s : ℤ) = (t : ℤ) + (h : ℤ) + (p : ℤ) * q := by linarith
        have hdiff : ((p ^ (2 * r) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ)) +
            -(((p ^ (2 * r) : ℕ) : ℤ) * c * ((t : ℤ) * (t : ℤ))) -
            (((p ^ (2 * r) : ℕ) : ℤ) * (c * ((h : ℤ) * (h : ℤ))) +
             ((p ^ (2 * r) : ℕ) : ℤ) * (2 * c * (h : ℤ)) * (t : ℤ)) =
            ((p ^ (2 * r + 1) : ℕ) : ℤ) * (c * q * (2 * (t : ℤ) + 2 * (h : ℤ) + (p : ℤ) * q)) := by
          have hpow : ((p ^ (2 * r + 1) : ℕ) : ℤ) = ((p ^ (2 * r) : ℕ) : ℤ) * (p : ℤ) := by
            push_cast [pow_succ]; rfl
          rw [hs_eq, hpow]
          ring
        have hdvd : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣
            (((p ^ (2 * r) : ℕ) : ℤ) * c * ((s : ℤ) * (s : ℤ)) +
             -(((p ^ (2 * r) : ℕ) : ℤ) * c * ((t : ℤ) * (t : ℤ))) -
             (((p ^ (2 * r) : ℕ) : ℤ) * (c * ((h : ℤ) * (h : ℤ))) +
              ((p ^ (2 * r) : ℕ) : ℤ) * (2 * c * (h : ℤ)) * (t : ℤ))) :=
          ⟨c * q * (2 * (t : ℤ) + 2 * (h : ℤ) + (p : ℤ) * q), hdiff⟩
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [Finset.sum_comm]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range p,
        (∑ t ∈ Finset.range p,
          ψ (((p ^ (2 * r) : ℕ) : ℤ) * (c * ((h : ℤ) * (h : ℤ)))) *
          ψ (((p ^ (2 * r) : ℕ) : ℤ) * (2 * c * (h : ℤ)) * (t : ℤ))) =
        if h = 0 then (p : ℂ) else 0 := by
      intro h hh
      simp only [Finset.mem_range] at hh
      rw [← Finset.mul_sum]
      have hgeom := geom_sum_char (d := 2 * r) hψ hp (by omega) (by omega) (2 * c * (h : ℤ))
      have hexp : 2 * r + 1 - 2 * r = 1 := by omega
      rw [hexp, pow_one] at hgeom
      rw [hgeom]
      by_cases hh0 : h = 0
      · subst hh0
        rw [if_pos rfl, Nat.cast_zero, mul_zero, mul_zero, mul_zero, mul_zero, hψ.1, one_mul, if_pos (dvd_zero _)]
      · rw [if_neg hh0, if_neg, mul_zero]
        intro hdvd
        have hprime := natPrime_of_isOddPrime hp
        have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
        have hdvd1 : (p : ℤ) ∣ 2 * c ∨ (p : ℤ) ∣ (h : ℤ) := hp_primeZ.dvd_or_dvd hdvd
        rcases hdvd1 with h2c | hh_dvd
        · rcases hp_primeZ.dvd_or_dvd h2c with h2 | hc_dvd
          · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
            have : p ≤ 2 := Nat.le_of_dvd (by decide) this
            have := hp.1; omega
          · have : p ∣ Int.gcd c p := Nat.dvd_gcd (Int.natCast_dvd.mp hc_dvd) dvd_rfl
            rw [hc] at this
            have : p ≤ 1 := Nat.le_of_dvd (by decide) this
            have := hp.1; omega
        · have : p ∣ h := Int.natCast_dvd_natCast.mp hh_dvd
          have : p ≤ h := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) this
          omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hp_pos)]
  have hns : (Complex.normSq (quadGaussSum p (2 * r + 1) ψ c) : ℂ) = (p : ℂ) := by
    rw [← Complex.mul_conj, hmul]
  exact_mod_cast hns

/-! ### Hensel lifting for `a * u^2 ≡ b (mod p^m)` -/

private lemma hensel_lift {p : ℕ} (hp : IsOddPrime p) {a b : ℤ}
    (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1)
    (hstat : HasStationaryPointModP p a b) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ u : ℕ, 1 ≤ u ∧ u < p ^ m ∧ Nat.gcd u p = 1 ∧
        (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ m : ℕ) : ℤ) = 0 := by
  intro m hm
  have hp_pos : 0 < p := by have := hp.1; omega
  have hprime := natPrime_of_isOddPrime hp
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rcases hstat with ⟨w, hw⟩
      refine ⟨w % p, ?_, by simpa using Nat.mod_lt w hp_pos, ?_, ?_⟩
      · by_contra hlt
        have hw0 : w % p = 0 := by omega
        have hdvd_w : (p : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hw0)
        have hdvd_b : (p : ℤ) ∣ b := by
          have h1 : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b := Int.dvd_of_emod_eq_zero hw
          have h2 : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_w _) _
          have h3 : (p : ℤ) ∣ (a * ((w : ℤ) * (w : ℤ)) - (a * ((w : ℤ) * (w : ℤ)) - b)) := dvd_sub h2 h1
          simpa using h3
        have : p ∣ Int.gcd b p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd_b) dvd_rfl
        rw [hb] at this
        have : p ≤ 1 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      · exact Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_comm.mp (hprime.coprime_iff_not_dvd.mpr fun hdvd => by
          have hlt := Nat.mod_lt w hp_pos
          have hpos : 0 < w % p := by
            by_contra h0
            have hw0 : w % p = 0 := by omega
            have hdvd_w : (p : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hw0)
            have hdvd_b : (p : ℤ) ∣ b := by
              have h1 : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) - b := Int.dvd_of_emod_eq_zero hw
              have h2 : (p : ℤ) ∣ a * ((w : ℤ) * (w : ℤ)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_w _) _
              simpa using dvd_sub h2 h1
            have : p ∣ Int.gcd b p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd_b) dvd_rfl
            rw [hb] at this
            have : p ≤ 1 := Nat.le_of_dvd (by decide) this
            have := hp.1; omega
          have : p ≤ w % p := Nat.le_of_dvd hpos hdvd
          omega))
      · rw [pow_one]
        have hmod : ((w % p : ℕ) : ℤ) % (p : ℤ) = (w : ℤ) % (p : ℤ) := by simp
        rw [Int.sub_emod, Int.mul_emod a, Int.mul_emod ((w % p : ℕ) : ℤ), hmod, ← Int.mul_emod (w : ℤ), ← Int.mul_emod a, ← Int.sub_emod]
        exact hw
    | succ k =>
      rcases ih (by omega) with ⟨u, hu1, hult, hucop, humod⟩
      -- Lift u from mod p^(k+1) to mod p^(k+2): u' = u + t * p^(k+1)
      -- a(u + t p^(k+1))^2 - b = (a u^2 - b) + 2 a u t p^(k+1) + a t^2 p^(2k+2)
      -- Choose t so that (a u^2 - b) / p^(k+1) + 2 a u t ≡ 0 (mod p)
      set M := p ^ (k + 1)
      have hM_pos : 0 < M := pow_pos hp_pos (k + 1)
      rcases Int.dvd_of_emod_eq_zero humod with ⟨q, hq⟩
      -- Since gcd(2 a u, p) = 1, find t ∈ [0, p) with (q + 2 a u t) % p = 0
      have h2au_cop : Int.gcd (2 * a * (u : ℤ)) p = 1 := by
        have h2 : ¬ (p : ℤ) ∣ 2 := fun h => by
          have : p ∣ 2 := Int.natCast_dvd_natCast.mp h
          have : p ≤ 2 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
        have ha' : ¬ (p : ℤ) ∣ a := fun h => by
          have : p ∣ Int.gcd a p := Nat.dvd_gcd (Int.natCast_dvd.mp h) dvd_rfl
          rw [ha] at this
          have : p ≤ 1 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
        have hu' : ¬ (p : ℤ) ∣ (u : ℤ) := fun h => by
          have : p ∣ Nat.gcd u p := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h) dvd_rfl
          rw [hucop] at this
          have : p ≤ 1 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
        have hndvd : ¬ (p : ℤ) ∣ 2 * a * (u : ℤ) := fun h => by
          rcases hp_primeZ.dvd_or_dvd h with h2a | hu_d
          · rcases hp_primeZ.dvd_or_dvd h2a with h2_d | ha_d
            · exact h2 h2_d
            · exact ha' ha_d
          · exact hu' hu_d
        exact Nat.coprime_iff_gcd_eq_one.mp
          (Nat.coprime_comm.mp (hprime.coprime_iff_not_dvd.mpr fun h => hndvd (Int.natCast_dvd.mpr h)))
      have hbez := Int.gcd_eq_gcd_ab (2 * a * (u : ℤ)) (p : ℤ)
      rw [h2au_cop, Nat.cast_one] at hbez
      let tZ : ℤ := (-q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ)) % (p : ℤ)
      have htZ_nn : 0 ≤ tZ := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hp_pos)
      let t : ℕ := tZ.toNat
      have ht_lt : t < p := by
        have : tZ < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
        omega
      have ht_cast : (t : ℤ) = tZ := Int.toNat_of_nonneg htZ_nn
      let u' : ℕ := u + t * M
      refine ⟨u', by omega, ?_, ?_, ?_⟩
      · have : u + t * M < M + (p - 1) * M := by
          have : t ≤ p - 1 := by omega
          nlinarith
        have hMp : M + (p - 1) * M = p ^ (k + 1 + 1) := by
          have : 1 + (p - 1) = p := by omega
          calc M + (p - 1) * M = (1 + (p - 1)) * M := by ring
            _ = p * M := by rw [this]
            _ = p ^ (k + 1 + 1) := by simp [M, pow_succ, mul_comm]
        omega
      · have hmodp : u' % p = u % p := by
          have hdvd : p ∣ t * M := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
          rcases hdvd with ⟨s, hs⟩
          simp [u', hs]
        rw [Nat.gcd_comm, Nat.gcd_rec, hmodp, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hucop
      · apply Int.emod_eq_zero_of_dvd
        have hexp : a * ((u' : ℤ) * (u' : ℤ)) - b =
            (M : ℤ) * (q + 2 * a * (u : ℤ) * (t : ℤ)) +
            a * ((t : ℤ) * (t : ℤ)) * ((M : ℤ) * (M : ℤ)) := by
          have hu'Z : (u' : ℤ) = (u : ℤ) + (t : ℤ) * (M : ℤ) := by push_cast [u']; rfl
          rw [hu'Z]
          linarith [hq]
        have hdvd1 : (p : ℤ) ∣ (q + 2 * a * (u : ℤ) * (t : ℤ)) := by
          apply Int.dvd_of_emod_eq_zero
          rw [ht_cast]
          have h1 : (q + 2 * a * (u : ℤ) * ((-q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ)) % (p : ℤ))) % (p : ℤ) =
              (q + 2 * a * (u : ℤ) * (-q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ))) % (p : ℤ) := by
            rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
          rw [h1]
          have h2 : q + 2 * a * (u : ℤ) * (-q * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ)) =
              q * (1 - 2 * a * (u : ℤ) * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ)) := by ring
          rw [h2]
          have h3 : 1 - 2 * a * (u : ℤ) * Int.gcdA (2 * a * (u : ℤ)) (p : ℤ) =
              (p : ℤ) * Int.gcdB (2 * a * (u : ℤ)) (p : ℤ) := by linarith
          rw [h3]
          simp [Int.mul_emod]
        have hdvd_pow : ((p ^ (k + 2) : ℕ) : ℤ) ∣ (M : ℤ) * (q + 2 * a * (u : ℤ) * (t : ℤ)) := by
          rcases hdvd1 with ⟨s, hs⟩
          refine ⟨s, ?_⟩
          rw [hs]
          have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (M : ℤ) * (p : ℤ) := by
            push_cast [M, pow_succ]; rfl
          rw [hpow]; ring
        have hdvd_sq : ((p ^ (k + 2) : ℕ) : ℤ) ∣ a * ((t : ℤ) * (t : ℤ)) * ((M : ℤ) * (M : ℤ)) := by
          have h1 : p ^ (k + 2) ∣ M * M := by
            have : M * M = p ^ (k + 2) * p ^ k := by
              simp only [M, ← pow_add]; congr 1; omega
            exact ⟨p ^ k, this⟩
          have h1Z : ((p ^ (k + 2) : ℕ) : ℤ) ∣ (M : ℤ) * (M : ℤ) := by exact_mod_cast h1
          exact dvd_mul_of_dvd_right h1Z _
        rw [hexp]
        exact dvd_add hdvd_pow hdvd_sq

/-! ### Uniqueness of square roots mod `p^r` and Taylor expansions of `modInv` -/

private lemma sol_unique_mod_pow {p r : ℕ} (hp : IsOddPrime p) (hr : 1 ≤ r)
    {a b : ℤ} (ha : Int.gcd a p = 1) {u u0 : ℕ}
    (hu0_cop : Nat.gcd u0 p = 1)
    (hu : (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0)
    (hu0 : (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0) :
    ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) ∨ ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) + (u0 : ℤ)) := by
  have hprime := natPrime_of_isOddPrime hp
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
  have hdiff : ((p ^ r : ℕ) : ℤ) ∣ a * (((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ))) := by
    have h1 := Int.dvd_of_emod_eq_zero hu
    have h2 := Int.dvd_of_emod_eq_zero hu0
    have hsub := dvd_sub h1 h2
    have heq : a * ((u : ℤ) * (u : ℤ)) - b - (a * ((u0 : ℤ) * (u0 : ℤ)) - b) =
        a * (((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ))) := by ring
    rwa [heq] at hsub
  have ha_cop : IsCoprime ((p ^ r : ℕ) : ℤ) a := by
    have hcop_nat : Nat.Coprime (p ^ r) a.natAbs := by
      rw [Nat.coprime_comm]
      exact (by simpa [Int.gcd] using ha : Nat.Coprime a.natAbs p).pow_right r
    have hbez := Int.gcd_eq_gcd_ab ((p ^ r : ℕ) : ℤ) a
    have hgcd1 : Int.gcd ((p ^ r : ℕ) : ℤ) a = 1 := by
      simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using hcop_nat
    rw [hgcd1, Nat.cast_one] at hbez
    exact ⟨Int.gcdA ((p ^ r : ℕ) : ℤ) a, Int.gcdB ((p ^ r : ℕ) : ℤ) a, by linarith⟩
  have hprod : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ)) :=
    ha_cop.dvd_of_dvd_mul_left hdiff
  -- p cannot divide both u - u0 and u + u0
  by_cases hsub_p : (p : ℤ) ∣ ((u : ℤ) - (u0 : ℤ))
  · left
    have hadd_ndvd : ¬ (p : ℤ) ∣ ((u : ℤ) + (u0 : ℤ)) := by
      intro hadd_p
      have h2u0 : (p : ℤ) ∣ 2 * (u0 : ℤ) := by
        have := dvd_sub hadd_p hsub_p
        simpa [show (u : ℤ) + (u0 : ℤ) - ((u : ℤ) - (u0 : ℤ)) = 2 * (u0 : ℤ) by ring] using this
      rcases hp_primeZ.dvd_or_dvd h2u0 with h2 | hu0_d
      · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        have : p ≤ 2 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      · have : p ∣ Nat.gcd u0 p := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hu0_d) dvd_rfl
        rw [hu0_cop] at this
        have : p ≤ 1 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
    have hcop_add : IsCoprime ((p ^ r : ℕ) : ℤ) ((u : ℤ) + (u0 : ℤ)) := by
      have hcop_nat : Nat.Coprime (p ^ r) ((u : ℤ) + (u0 : ℤ)).natAbs := by
        refine (hprime.coprime_iff_not_dvd.mpr fun h => hadd_ndvd (Int.natCast_dvd.mpr h)).pow_left r
      have hbez := Int.gcd_eq_gcd_ab ((p ^ r : ℕ) : ℤ) ((u : ℤ) + (u0 : ℤ))
      have hgcd1 : Int.gcd ((p ^ r : ℕ) : ℤ) ((u : ℤ) + (u0 : ℤ)) = 1 := by
        simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using hcop_nat
      rw [hgcd1, Nat.cast_one] at hbez
      exact ⟨Int.gcdA ((p ^ r : ℕ) : ℤ) ((u : ℤ) + (u0 : ℤ)),
        Int.gcdB ((p ^ r : ℕ) : ℤ) ((u : ℤ) + (u0 : ℤ)), by linarith⟩
    exact hcop_add.dvd_of_dvd_mul_right hprod
  · right
    have hcop_sub : IsCoprime ((p ^ r : ℕ) : ℤ) ((u : ℤ) - (u0 : ℤ)) := by
      have hcop_nat : Nat.Coprime (p ^ r) ((u : ℤ) - (u0 : ℤ)).natAbs := by
        refine (hprime.coprime_iff_not_dvd.mpr fun h => hsub_p (Int.natCast_dvd.mpr h)).pow_left r
      have hbez := Int.gcd_eq_gcd_ab ((p ^ r : ℕ) : ℤ) ((u : ℤ) - (u0 : ℤ))
      have hgcd1 : Int.gcd ((p ^ r : ℕ) : ℤ) ((u : ℤ) - (u0 : ℤ)) = 1 := by
        simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using hcop_nat
      rw [hgcd1, Nat.cast_one] at hbez
      exact ⟨Int.gcdA ((p ^ r : ℕ) : ℤ) ((u : ℤ) - (u0 : ℤ)),
        Int.gcdB ((p ^ r : ℕ) : ℤ) ((u : ℤ) - (u0 : ℤ)), by linarith⟩
    exact hcop_sub.dvd_of_dvd_mul_left hprod

private lemma gcd_pow_eq_one {p m x : ℕ} (hp : IsOddPrime p) (hcop : Nat.gcd x p = 1) :
    Nat.gcd x (p ^ m) = 1 := by
  have h1 : Nat.Coprime x p := Nat.coprime_iff_gcd_eq_one.mpr hcop
  exact Nat.coprime_iff_gcd_eq_one.mp (h1.pow_right m)

private lemma dvd_of_mul_coprime_dvd {p m : ℕ} (hp : IsOddPrime p) {x : ℕ}
    (hcop : Nat.gcd x p = 1) {z : ℤ}
    (hdvd : ((p ^ m : ℕ) : ℤ) ∣ (x : ℤ) * z) : ((p ^ m : ℕ) : ℤ) ∣ z := by
  have hcop_nat : Nat.Coprime (p ^ m) x :=
    (Nat.coprime_iff_gcd_eq_one.mpr (gcd_pow_eq_one hp hcop)).symm
  have hbez := Int.gcd_eq_gcd_ab ((p ^ m : ℕ) : ℤ) (x : ℤ)
  have hgcd1 : Int.gcd ((p ^ m : ℕ) : ℤ) (x : ℤ) = 1 := by
    simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using hcop_nat
  rw [hgcd1, Nat.cast_one] at hbez
  have hcopZ : IsCoprime ((p ^ m : ℕ) : ℤ) (x : ℤ) :=
    ⟨Int.gcdA ((p ^ m : ℕ) : ℤ) (x : ℤ), Int.gcdB ((p ^ m : ℕ) : ℤ) (x : ℤ), by linarith⟩
  exact hcopZ.dvd_of_dvd_mul_left hdvd

private lemma taylor_modInv_1 {p m d : ℕ} (hp : IsOddPrime p) (hd : m ≤ 2 * d)
    {u t : ℕ} (hcop : Nat.gcd u p = 1) :
    let M := p ^ m
    let x := u + t * p ^ d
    let v := (modInv u M : ℤ)
    ((M : ℤ)) ∣ ((modInv x M : ℤ) - (v - v * v * (t : ℤ) * ((p ^ d : ℕ) : ℤ))) := by
  intro M x v
  by_cases hd0 : d = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [M]
  have hp_pos : 0 < p := by have := hp.1; omega
  have hM_pos : 0 < M := pow_pos hp_pos m
  have hx_cop : Nat.gcd x p = 1 := by
    have hmod : x % p = u % p := by
      have hdvd : p ∣ t * p ^ d := dvd_mul_of_dvd_right (dvd_pow_self p hd0) t
      rcases hdvd with ⟨s, hs⟩
      simp [x, hs]
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  apply dvd_of_mul_coprime_dvd hp hx_cop
  have hxm : ((M : ℤ)) ∣ ((x : ℤ) * (modInv x M : ℤ) - 1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, modInv_mul_mod hM_pos (gcd_pow_eq_one hp hx_cop), sub_self, Int.zero_emod]
  have hum : ((M : ℤ)) ∣ ((u : ℤ) * v - 1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, modInv_mul_mod hM_pos (gcd_pow_eq_one hp hcop), sub_self, Int.zero_emod]
  rcases hum with ⟨q, hq⟩
  have huv : (u : ℤ) * v = 1 + (M : ℤ) * q := by linarith
  have hM_dvd_sq : ((M : ℤ)) ∣ ((p ^ d : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) := by
    have h1 : p ^ m ∣ p ^ d * p ^ d := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow p (by omega)
    exact_mod_cast h1
  have hx_cast : (x : ℤ) = (u : ℤ) + (t : ℤ) * ((p ^ d : ℕ) : ℤ) := by push_cast [x]; rfl
  have halg : (x : ℤ) * ((modInv x M : ℤ) - (v - v * v * (t : ℤ) * ((p ^ d : ℕ) : ℤ))) =
      ((x : ℤ) * (modInv x M : ℤ) - 1) -
      (M : ℤ) * q * (1 - v * (t : ℤ) * ((p ^ d : ℕ) : ℤ)) +
      (v * v * ((t : ℤ) * (t : ℤ))) * (((p ^ d : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ)) := by
    rw [hx_cast]
    linear_combination (v * (t : ℤ) * ((p ^ d : ℕ) : ℤ) - 1) * huv
  rw [halg]
  exact dvd_add (dvd_sub hxm (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_right hM_dvd_sq _)

private lemma taylor_modInv_2 {p r : ℕ} (hp : IsOddPrime p) (hr : 1 ≤ r)
    {u0 s : ℕ} (hcop : Nat.gcd u0 p = 1) :
    let M := p ^ (2 * r + 1)
    let x := u0 + s * p ^ r
    let v := (modInv u0 M : ℤ)
    ((M : ℤ)) ∣ ((modInv x M : ℤ) -
      (v - v * v * (s : ℤ) * ((p ^ r : ℕ) : ℤ) +
       v * v * v * ((s : ℤ) * (s : ℤ)) * ((p ^ (2 * r) : ℕ) : ℤ))) := by
  intro M x v
  have hp_pos : 0 < p := by have := hp.1; omega
  have hM_pos : 0 < M := pow_pos hp_pos (2 * r + 1)
  have hx_cop : Nat.gcd x p = 1 := by
    have hmod : x % p = u0 % p := by
      have hdvd : p ∣ s * p ^ r := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) s
      rcases hdvd with ⟨q, hq⟩
      simp [x, hq]
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  apply dvd_of_mul_coprime_dvd hp hx_cop
  have hxm : ((M : ℤ)) ∣ ((x : ℤ) * (modInv x M : ℤ) - 1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, modInv_mul_mod hM_pos (gcd_pow_eq_one hp hx_cop), sub_self, Int.zero_emod]
  have hum : ((M : ℤ)) ∣ ((u0 : ℤ) * v - 1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, modInv_mul_mod hM_pos (gcd_pow_eq_one hp hcop), sub_self, Int.zero_emod]
  rcases hum with ⟨q, hq⟩
  have huv : (u0 : ℤ) * v = 1 + (M : ℤ) * q := by linarith
  have hpow2 : ((p ^ (2 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
    have : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
    exact_mod_cast this
  have hM_dvd_cube : ((M : ℤ)) ∣ ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
    have h1 : p ^ (2 * r + 1) ∣ p ^ r * p ^ r * p ^ r := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_dvd_pow p (by omega)
    exact_mod_cast h1
  have hx_cast : (x : ℤ) = (u0 : ℤ) + (s : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast [x]; rfl
  have halg : (x : ℤ) * ((modInv x M : ℤ) -
        (v - v * v * (s : ℤ) * ((p ^ r : ℕ) : ℤ) +
         v * v * v * ((s : ℤ) * (s : ℤ)) * ((p ^ (2 * r) : ℕ) : ℤ))) =
      ((x : ℤ) * (modInv x M : ℤ) - 1) -
      (M : ℤ) * q * (1 - v * (s : ℤ) * ((p ^ r : ℕ) : ℤ) +
        v * v * ((s : ℤ) * (s : ℤ)) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ)) -
      (v * v * v * ((s : ℤ) * (s : ℤ) * (s : ℤ))) *
        (((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ)) := by
    rw [hx_cast, hpow2]
    linear_combination (-1 + v * (s : ℤ) * ((p ^ r : ℕ) : ℤ) -
      v * v * ((s : ℤ) * (s : ℤ)) * ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ)) * huv
  rw [halg]
  exact dvd_sub (dvd_sub hxm (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_right hM_dvd_cube _)

private lemma normSq_add_le (z1 z2 : ℂ) :
    Complex.normSq (z1 + z2) ≤ 2 * (Complex.normSq z1 + Complex.normSq z2) := by
  have hnn : 0 ≤ Complex.normSq (z1 - z2) := Complex.normSq_nonneg _
  have hid : Complex.normSq (z1 + z2) + Complex.normSq (z1 - z2) =
      2 * (Complex.normSq z1 + Complex.normSq z2) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  linarith

/-! ### Even conductor (`m = 2r`) and Odd conductor (`m = 2r + 1`) evaluations -/

private lemma even_case {p k r : ℕ} {f : ℕ → ℂ} {a b : ℤ} {C : ℝ}
    (hp : IsOddPrime p) (hk : 1 ≤ k) (hkr : k ≤ r)
    (hf : IsLocallyConst p k f) (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1)
    (hC : 0 ≤ C) (hf_bd : ∀ x : ℕ, Nat.gcd x p = 1 → Complex.normSq (f x) ≤ C * C)
    (ψ : ℤ → ℂ) (hψ : IsPrimAddChar p (2 * r) ψ) :
    (¬ HasStationaryPointModP p a b →
      kloostermanIntegral p (2 * r) f ψ a b = 0) ∧
    (HasStationaryPointModP p a b →
      ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ r ∧ Nat.gcd u0 p = 1 ∧
        (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 ∧
        kloostermanIntegral p (2 * r) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
             f (p ^ (2 * r) - u0) *
               ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                  b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ∧
        Complex.normSq (kloostermanIntegral p (2 * r) f ψ a b) ≤
          4 * ((p ^ (2 * r) : ℕ) : ℝ) * (C * C)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hr : 1 ≤ r := by omega
  have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
  have hp2r_pos : 0 < p ^ (2 * r) := pow_pos hp_pos (2 * r)
  -- Express kloostermanIntegral as sum over u < p^r, where each u contributes p^r * f u * ψ(...) if p^r | a u^2 - b else 0
  have hK_eq : kloostermanIntegral p (2 * r) f ψ a b =
      ((p ^ r : ℕ) : ℂ) *
        ∑ u ∈ Finset.range (p ^ r),
          if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
            f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ))
          else 0 := by
    simp only [kloostermanIntegral, sumN_eq_finset]
    -- Split range (p^(2r)) = range (p^r) × range (p^r) via x = u + t * p^r
    have hpow : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
    have hsplit : (∑ x ∈ Finset.range (p ^ (2 * r)),
        if Nat.gcd x p = 1 then
          f x * ψ (a * (x : ℤ) + b * (modInv x (p ^ (2 * r)) : ℤ))
        else 0) =
        ∑ u ∈ Finset.range (p ^ r), ∑ t ∈ Finset.range (p ^ r),
          if Nat.gcd (u + t * p ^ r) p = 1 then
            f (u + t * p ^ r) * ψ (a * ((u + t * p ^ r : ℕ) : ℤ) +
              b * (modInv (u + t * p ^ r) (p ^ (2 * r)) : ℤ))
          else 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x % p ^ r, x / p ^ r⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_range, Finset.mem_sigma] at hx ⊢
        exact ⟨Nat.mod_lt x hpr_pos, Nat.div_lt_of_lt_mul (by rwa [← hpow])⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁ % p ^ r = x₂ % p ^ r := congr_arg Sigma.fst heq
        have h2 : x₁ / p ^ r = x₂ / p ^ r := congr_arg Sigma.snd heq
        rw [← Nat.div_add_mod x₁ (p ^ r), ← Nat.div_add_mod x₂ (p ^ r), h1, h2]
      · intro ⟨u, t⟩ hut
        simp only [Finset.mem_sigma, Finset.mem_range] at hut
        refine ⟨u + t * p ^ r, Finset.mem_range.mpr (by
          rw [hpow]
          have : t + 1 ≤ p ^ r := hut.2
          have : (t + 1) * p ^ r ≤ p ^ r * p ^ r := Nat.mul_le_mul_right _ this
          linarith), ?_⟩
        ext
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hut.1]
        · simp [Nat.add_mul_div_right _ _ hpr_pos, Nat.div_eq_of_lt hut.1]
      · intro x _
        have hEq : x % p ^ r + x / p ^ r * p ^ r = x := by
          rw [mul_comm, add_comm]; exact Nat.div_add_mod x (p ^ r)
        simp [hEq]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have hgcd_eq : ∀ t, Nat.gcd (u + t * p ^ r) p = Nat.gcd u p := by
      intro t
      have hmod : (u + t * p ^ r) % p = u % p := by
        rcases dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r ≠ 0)) t with ⟨s, hs⟩
        simp [hs]
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    by_cases hucop : Nat.gcd u p = 1
    · have hf_eq : ∀ t, f (u + t * p ^ r) = f u := by
        intro t
        apply hf
        rcases Nat.pow_dvd_pow p hkr with ⟨s, hs⟩
        have : (u + t * p ^ r) % p ^ k = (u + (t * s) * p ^ k) % p ^ k := by
          rw [hs]; ring_nf
        rw [this, Nat.add_mul_mod_self_right]
      have hinner : ∀ t ∈ Finset.range (p ^ r),
          (if Nat.gcd (u + t * p ^ r) p = 1 then
            f (u + t * p ^ r) * ψ (a * ((u + t * p ^ r : ℕ) : ℤ) +
              b * (modInv (u + t * p ^ r) (p ^ (2 * r)) : ℤ))
          else 0) =
          (f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ))) *
            ψ (((p ^ r : ℕ) : ℤ) * (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) * (t : ℤ)) := by
        intro t _
        rw [if_pos (by rw [hgcd_eq t]; exact hucop), hf_eq t, mul_assoc, ← hψ.2.1]
        congr 1
        apply primAddChar_periodic hψ
        have htay := taylor_modInv_1 (m := 2 * r) (d := r) hp (by omega) hucop (t := t)
        rcases htay with ⟨q, hq⟩
        have hdiff : (a * ((u + t * p ^ r : ℕ) : ℤ) + b * (modInv (u + t * p ^ r) (p ^ (2 * r)) : ℤ)) -
            (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ) +
             ((p ^ r : ℕ) : ℤ) * (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) * (t : ℤ)) =
            ((p ^ (2 * r) : ℕ) : ℤ) * (b * q) := by
          have hcast : ((u + t * p ^ r : ℕ) : ℤ) = (u : ℤ) + (t : ℤ) * ((p ^ r : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hcast]
          linear_combination b * hq
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨b * q, hdiff⟩)
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hgeom := geom_sum_char (m := 2 * r) (d := r) hψ hp (by omega) (by omega)
        (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ)))
      have hexp : 2 * r - r = r := by omega
      rw [hexp] at hgeom
      rw [hgeom]
      -- Show p^r | (a - b * v^2) ↔ (a * u^2 - b) % p^r = 0
      have hiff : ((p ^ r : ℕ) : ℤ) ∣ (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) ↔
          (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 := by
        have hum : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) * (modInv u (p ^ (2 * r)) : ℤ) - 1) := by
          have h2r : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((u : ℤ) * (modInv u (p ^ (2 * r)) : ℤ) - 1) := by
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, modInv_mul_mod hp2r_pos (gcd_pow_eq_one hp hucop), sub_self, Int.zero_emod]
          have hdiv : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (2 * r) : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r by omega)
          exact dvd_trans hdiv h2r
        rcases hum with ⟨q, hq⟩
        have huv : (u : ℤ) * (modInv u (p ^ (2 * r)) : ℤ) = 1 + ((p ^ r : ℕ) : ℤ) * q := by linarith
        have hmul_eq : ((u : ℤ) * (u : ℤ)) *
            (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) =
            (a * ((u : ℤ) * (u : ℤ)) - b) -
            ((p ^ r : ℕ) : ℤ) * (b * q * (2 + ((p ^ r : ℕ) : ℤ) * q)) := by
          rw [show ((u : ℤ) * (u : ℤ)) *
              (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) =
              a * ((u : ℤ) * (u : ℤ)) -
              b * (((u : ℤ) * (modInv u (p ^ (2 * r)) : ℤ)) * ((u : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) by ring, huv]
          ring
        constructor
        · intro hdvd
          apply Int.emod_eq_zero_of_dvd
          have h1 := dvd_mul_of_dvd_right hdvd ((u : ℤ) * (u : ℤ))
          rw [hmul_eq] at h1
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * (b * q * (2 + ((p ^ r : ℕ) : ℤ) * q)) :=
            dvd_mul_right _ _
          simpa using dvd_add h1 h2
        · intro hmod
          have h1 := Int.dvd_of_emod_eq_zero hmod
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) * (u : ℤ)) *
              (a - b * ((modInv u (p ^ (2 * r)) : ℤ) * (modInv u (p ^ (2 * r)) : ℤ))) := by
            rw [hmul_eq]
            exact dvd_sub h1 (dvd_mul_right _ _)
          have hcop_u2 : Nat.gcd (u * u) p = 1 := by
            have h1' : Nat.Coprime u p := Nat.coprime_iff_gcd_eq_one.mpr hucop
            exact Nat.coprime_iff_gcd_eq_one.mp (h1'.mul_left h1')
          have hcast_u2 : ((u * u : ℕ) : ℤ) = (u : ℤ) * (u : ℤ) := by push_cast; rfl
          rw [← hcast_u2] at h2
          exact dvd_of_mul_coprime_dvd hp hcop_u2 h2
      by_cases hcond : (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0
      · rw [if_pos (hiff.mpr hcond), if_pos ⟨hucop, hcond⟩, mul_comm]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg (fun h => hcond h.2), mul_zero, mul_zero]
    · rw [if_neg (fun h => hucop h.1), mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (by rw [hgcd_eq t]; exact hucop)]
  constructor
  · intro hnostat
    rw [hK_eq]
    have hzero : ∑ u ∈ Finset.range (p ^ r),
        (if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
          f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ))
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      rintro ⟨_, hmod⟩
      apply hnostat
      refine ⟨u, Int.emod_eq_zero_of_dvd ?_⟩
      have hdvd_p : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      exact dvd_trans hdvd_p (Int.dvd_of_emod_eq_zero hmod)
    rw [hzero, mul_zero]
  · intro hstat
    rcases hensel_lift hp ha hb hstat r hr with ⟨u0, hu0_1, hu0_lt, hu0_cop, hu0_mod⟩
    refine ⟨u0, hu0_1, hu0_lt, hu0_cop, hu0_mod, by
      have hne : u0 ≠ p ^ r - u0 := by
        intro heq
        have h2u : 2 * u0 = p ^ r := by omega
        have hodd : ∀ m, p ^ m % 2 = 1 := by
          intro m
          induction m with
          | zero => rfl
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn, hp.2.1]
        have := hodd r
        omega
      have hu0'_lt : p ^ r - u0 < p ^ r := by omega
      have hu0'_cop : Nat.gcd (p ^ r - u0) p = 1 := by
        have hcop_nat : Nat.Coprime (p ^ r - u0) p := by
          have hprime := natPrime_of_isOddPrime hp
          rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]
          intro hdvd
          have hdvd_pr : p ∣ p ^ r := dvd_pow_self p (by omega)
          have hdvd_u0 : p ∣ u0 := by
            have := Nat.dvd_sub hdvd_pr hdvd
            rwa [Nat.sub_sub_self (le_of_lt hu0_lt)] at this
          have : p ∣ Nat.gcd u0 p := Nat.dvd_gcd hdvd_u0 dvd_rfl
          rw [hu0_cop] at this
          have : p ≤ 1 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
        exact Nat.coprime_iff_gcd_eq_one.mp hcop_nat
      have hu0'_mod : (a * (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 := by
        have hcast : ((p ^ r - u0 : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) - (u0 : ℤ) := by omega
        rw [hcast]
        apply Int.emod_eq_zero_of_dvd
        have heq : a * ((((p ^ r : ℕ) : ℤ) - (u0 : ℤ)) * (((p ^ r : ℕ) : ℤ) - (u0 : ℤ))) - b =
            (a * ((u0 : ℤ) * (u0 : ℤ)) - b) +
            ((p ^ r : ℕ) : ℤ) * (a * (((p ^ r : ℕ) : ℤ) - 2 * (u0 : ℤ))) := by ring
        rw [heq]
        exact dvd_add (Int.dvd_of_emod_eq_zero hu0_mod) (dvd_mul_right _ _)
      have hsum_two : (∑ u ∈ Finset.range (p ^ r),
          if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
            f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r)) : ℤ))
          else 0) =
          f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
          f (p ^ r - u0) * ψ (a * ((p ^ r - u0 : ℕ) : ℤ) + b * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ)) := by
        have hsub : ({u0, p ^ r - u0} : Finset ℕ) ⊆ Finset.range (p ^ r) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne, if_pos ⟨hu0_cop, hu0_mod⟩, if_pos ⟨hu0'_cop, hu0'_mod⟩]
        · intro u hu hnot
          simp only [Finset.mem_range] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [if_neg]
          rintro ⟨_, hmod⟩
          have huZ : (u : ℤ) < ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hu
          have hu0Z : (u0 : ℤ) < ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hu0_lt
          have hu0Z1 : (1 : ℤ) ≤ (u0 : ℤ) := by exact_mod_cast hu0_1
          rcases sol_unique_mod_pow hp hr ha hu0_cop hmod hu0_mod with hd1 | hd2
          · rcases hd1 with ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            rw [hq0, mul_zero] at hq
            omega
          · rcases hd2 with ⟨q, hq⟩
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq
            omega
      have hshift_eq : p ^ (2 * r) - u0 = (p ^ r - u0) + (p ^ r - 1) * p ^ r := by
        have hpow : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
        have h1 : (p ^ r - 1) * p ^ r + p ^ r = p ^ r * p ^ r := by
          calc (p ^ r - 1) * p ^ r + p ^ r = (p ^ r - 1 + 1) * p ^ r := by ring
            _ = p ^ r * p ^ r := by rw [Nat.sub_add_cancel hpr_pos]
        omega
      have hf_eq' : f (p ^ r - u0) = f (p ^ (2 * r) - u0) := by
        rw [hshift_eq]
        symm
        apply hf
        rcases Nat.pow_dvd_pow p hkr with ⟨s, hs⟩
        have : ((p ^ r - u0) + (p ^ r - 1) * p ^ r) % p ^ k =
            ((p ^ r - u0) + ((p ^ r - 1) * s) * p ^ k) % p ^ k := by
          rw [hs]; ring_nf
        rw [this, Nat.add_mul_mod_self_right]
      have hψ_eq' : ψ (a * ((p ^ r - u0 : ℕ) : ℤ) + b * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ)) =
          ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) + b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ)) := by
        rw [hshift_eq]
        symm
        apply primAddChar_periodic hψ
        have htay := taylor_modInv_1 (m := 2 * r) (d := r) hp (by omega) hu0'_cop (t := p ^ r - 1)
        rcases htay with ⟨q, hq⟩
        have hstat' : ((p ^ r : ℕ) : ℤ) ∣
            (a - b * ((modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ))) := by
          have hum : ((p ^ r : ℕ) : ℤ) ∣ (((p ^ r - u0 : ℕ) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) - 1) := by
            have h2r : ((p ^ (2 * r) : ℕ) : ℤ) ∣ (((p ^ r - u0 : ℕ) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) - 1) := by
              apply Int.dvd_of_emod_eq_zero
              rw [Int.sub_emod, modInv_mul_mod hp2r_pos (gcd_pow_eq_one hp hu0'_cop), sub_self, Int.zero_emod]
            exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r by omega)) h2r
          rcases hum with ⟨q', hq'⟩
          have huv : ((p ^ r - u0 : ℕ) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) =
              1 + ((p ^ r : ℕ) : ℤ) * q' := by linarith
          have hmul_eq : (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) *
              (a - b * ((modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ))) =
              (a * (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) - b) -
              ((p ^ r : ℕ) : ℤ) * (b * q' * (2 + ((p ^ r : ℕ) : ℤ) * q')) := by
            rw [show (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) *
                (a - b * ((modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ))) =
                a * (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) -
                b * ((((p ^ r - u0 : ℕ) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ)) *
                     (((p ^ r - u0 : ℕ) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ))) by ring, huv]
            ring
          have h1 := Int.dvd_of_emod_eq_zero hu0'_mod
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ (((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ)) *
              (a - b * ((modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ) * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ))) := by
            rw [hmul_eq]; exact dvd_sub h1 (dvd_mul_right _ _)
          have hcop_u2 : Nat.gcd ((p ^ r - u0) * (p ^ r - u0)) p = 1 := by
            have h1' : Nat.Coprime (p ^ r - u0) p := Nat.coprime_iff_gcd_eq_one.mpr hu0'_cop
            exact Nat.coprime_iff_gcd_eq_one.mp (h1'.mul_left h1')
          have hcast_u2 : (((p ^ r - u0) * (p ^ r - u0) : ℕ) : ℤ) =
              ((p ^ r - u0 : ℕ) : ℤ) * ((p ^ r - u0 : ℕ) : ℤ) := by push_cast; rfl
          rw [← hcast_u2] at h2
          exact dvd_of_mul_coprime_dvd hp hcop_u2 h2
        rcases hstat' with ⟨s, hs⟩
        have hdiff : (a * (((p ^ r - u0) + (p ^ r - 1) * p ^ r : ℕ) : ℤ) +
              b * (modInv ((p ^ r - u0) + (p ^ r - 1) * p ^ r) (p ^ (2 * r)) : ℤ)) -
            (a * ((p ^ r - u0 : ℕ) : ℤ) + b * (modInv (p ^ r - u0) (p ^ (2 * r)) : ℤ)) =
            ((p ^ (2 * r) : ℕ) : ℤ) * (b * q + s * ((p ^ r - 1 : ℕ) : ℤ)) := by
          have hcast : (((p ^ r - u0) + (p ^ r - 1) * p ^ r : ℕ) : ℤ) =
              ((p ^ r - u0 : ℕ) : ℤ) + ((p ^ r - 1 : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast; rfl
          have hpow : ((p ^ (2 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
            have : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          rw [hcast]
          linear_combination b * hq + ((p ^ r - 1 : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) * hs -
            (s * ((p ^ r - 1 : ℕ) : ℤ)) * hpow
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
      have heval : kloostermanIntegral p (2 * r) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)) +
             f (p ^ (2 * r) - u0) *
               ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) +
                  b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) := by
        rw [hK_eq, hsum_two, hf_eq', hψ_eq']
      refine ⟨heval, ?_⟩
      rw [heval, map_mul]
      have hcop2 : Nat.gcd (p ^ (2 * r) - u0) p = 1 := by
        have hprime := natPrime_of_isOddPrime hp
        rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hprime.coprime_iff_not_dvd]
        intro hdvd
        have hdvd_p2r : p ∣ p ^ (2 * r) := dvd_pow_self p (by omega)
        have hdvd_u0 : p ∣ u0 := by
          have hlt2 : u0 ≤ p ^ (2 * r) := le_trans (le_of_lt hu0_lt) (Nat.pow_le_pow_right hp_pos (by omega))
          have := Nat.dvd_sub hdvd_p2r hdvd
          rwa [Nat.sub_sub_self hlt2] at this
        have : p ∣ Nat.gcd u0 p := Nat.dvd_gcd hdvd_u0 dvd_rfl
        rw [hu0_cop] at this
        have : p ≤ 1 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      have hns1 : Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ))) ≤ C * C := by
        rw [map_mul, primAddChar_normSq hψ hp_pos, mul_one]
        exact hf_bd u0 hu0_cop
      have hns2 : Complex.normSq (f (p ^ (2 * r) - u0) *
          ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) + b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ))) ≤ C * C := by
        rw [map_mul, primAddChar_normSq hψ hp_pos, mul_one]
        exact hf_bd _ hcop2
      have hpr_ns : Complex.normSq ((p ^ r : ℕ) : ℂ) = ((p ^ (2 * r) : ℕ) : ℝ) := by
        rw [Complex.normSq_natCast]
        have : p ^ r * p ^ r = p ^ (2 * r) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast this
      rw [hpr_ns]
      have hadd := normSq_add_le
        (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r)) : ℤ)))
        (f (p ^ (2 * r) - u0) * ψ (a * ((p ^ (2 * r) - u0 : ℕ) : ℤ) + b * (modInv (p ^ (2 * r) - u0) (p ^ (2 * r)) : ℤ)))
      have hpr_nn : (0 : ℝ) ≤ ((p ^ (2 * r) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith⟩

private lemma odd_case {p k r : ℕ} {f : ℕ → ℂ} {a b : ℤ} {C : ℝ}
    (hp : IsOddPrime p) (hk : 1 ≤ k) (hkr : k ≤ r)
    (hf : IsLocallyConst p k f) (ha : Int.gcd a p = 1) (hb : Int.gcd b p = 1)
    (hC : 0 ≤ C) (hf_bd : ∀ x : ℕ, Nat.gcd x p = 1 → Complex.normSq (f x) ≤ C * C)
    (ψ : ℤ → ℂ) (hψ : IsPrimAddChar p (2 * r + 1) ψ) :
    (∀ c : ℤ, Int.gcd c p = 1 →
      Complex.normSq (quadGaussSum p (2 * r + 1) ψ c) = (p : ℝ)) ∧
    (¬ HasStationaryPointModP p a b →
      kloostermanIntegral p (2 * r + 1) f ψ a b = 0) ∧
    (HasStationaryPointModP p a b →
      ∃ u0 : ℕ, 1 ≤ u0 ∧ u0 < p ^ (2 * r + 1) ∧ Nat.gcd u0 p = 1 ∧
        (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ (2 * r + 1) : ℕ) : ℤ) = 0 ∧
        kloostermanIntegral p (2 * r + 1) f ψ a b =
          ((p ^ r : ℕ) : ℂ) *
            (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
             f (p ^ (2 * r + 1) - u0) *
               ψ (a * ((p ^ (2 * r + 1) - u0 : ℕ) : ℤ) +
                  b * (modInv (p ^ (2 * r + 1) - u0) (p ^ (2 * r + 1)) : ℤ)) *
               quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ∧
        Complex.normSq (kloostermanIntegral p (2 * r + 1) f ψ a b) ≤
          4 * ((p ^ (2 * r + 1) : ℕ) : ℝ) * (C * C)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hr : 1 ≤ r := by omega
  have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
  have hpr1_pos : 0 < p ^ (r + 1) := pow_pos hp_pos (r + 1)
  have hp2r1_pos : 0 < p ^ (2 * r + 1) := pow_pos hp_pos (2 * r + 1)
  -- Express kloostermanIntegral as p^r * ∑_{u < p^(r+1), gcd(u,p)=1, p^r | a u^2 - b} f u * ψ(a u + b modInv u p^(2r+1))
  have hK_eq : kloostermanIntegral p (2 * r + 1) f ψ a b =
      ((p ^ r : ℕ) : ℂ) *
        ∑ u ∈ Finset.range (p ^ (r + 1)),
          if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
            f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ))
          else 0 := by
    simp only [kloostermanIntegral, sumN_eq_finset]
    have hpow : p ^ (2 * r + 1) = p ^ (r + 1) * p ^ r := by rw [← pow_add]; congr 1; omega
    have hsplit : (∑ x ∈ Finset.range (p ^ (2 * r + 1)),
        if Nat.gcd x p = 1 then
          f x * ψ (a * (x : ℤ) + b * (modInv x (p ^ (2 * r + 1)) : ℤ))
        else 0) =
        ∑ u ∈ Finset.range (p ^ (r + 1)), ∑ t ∈ Finset.range (p ^ r),
          if Nat.gcd (u + t * p ^ (r + 1)) p = 1 then
            f (u + t * p ^ (r + 1)) * ψ (a * ((u + t * p ^ (r + 1) : ℕ) : ℤ) +
              b * (modInv (u + t * p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ))
          else 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x % p ^ (r + 1), x / p ^ (r + 1)⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_range, Finset.mem_sigma] at hx ⊢
        exact ⟨Nat.mod_lt x hpr1_pos, Nat.div_lt_of_lt_mul (by rwa [← hpow])⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁ % p ^ (r + 1) = x₂ % p ^ (r + 1) := congr_arg Sigma.fst heq
        have h2 : x₁ / p ^ (r + 1) = x₂ / p ^ (r + 1) := congr_arg Sigma.snd heq
        rw [← Nat.div_add_mod x₁ (p ^ (r + 1)), ← Nat.div_add_mod x₂ (p ^ (r + 1)), h1, h2]
      · intro ⟨u, t⟩ hut
        simp only [Finset.mem_sigma, Finset.mem_range] at hut
        refine ⟨u + t * p ^ (r + 1), Finset.mem_range.mpr (by
          rw [hpow]
          have : t + 1 ≤ p ^ r := hut.2
          have : (t + 1) * p ^ (r + 1) ≤ p ^ r * p ^ (r + 1) := Nat.mul_le_mul_right _ this
          linarith [mul_comm (p ^ r) (p ^ (r + 1))]), ?_⟩
        ext
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hut.1]
        · simp [Nat.add_mul_div_right _ _ hpr1_pos, Nat.div_eq_of_lt hut.1]
      · intro x _
        have hEq : x % p ^ (r + 1) + x / p ^ (r + 1) * p ^ (r + 1) = x := by
          rw [mul_comm, add_comm]; exact Nat.div_add_mod x (p ^ (r + 1))
        simp [hEq]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have hgcd_eq : ∀ t, Nat.gcd (u + t * p ^ (r + 1)) p = Nat.gcd u p := by
      intro t
      have hmod : (u + t * p ^ (r + 1)) % p = u % p := by
        rcases dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r + 1 ≠ 0)) t with ⟨s, hs⟩
        simp [hs]
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    by_cases hucop : Nat.gcd u p = 1
    · have hf_eq : ∀ t, f (u + t * p ^ (r + 1)) = f u := by
        intro t
        apply hf
        rcases Nat.pow_dvd_pow p (show k ≤ r + 1 by omega) with ⟨s, hs⟩
        have : (u + t * p ^ (r + 1)) % p ^ k = (u + (t * s) * p ^ k) % p ^ k := by
          rw [hs]; ring_nf
        rw [this, Nat.add_mul_mod_self_right]
      have hinner : ∀ t ∈ Finset.range (p ^ r),
          (if Nat.gcd (u + t * p ^ (r + 1)) p = 1 then
            f (u + t * p ^ (r + 1)) * ψ (a * ((u + t * p ^ (r + 1) : ℕ) : ℤ) +
              b * (modInv (u + t * p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ))
          else 0) =
          (f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ))) *
            ψ (((p ^ (r + 1) : ℕ) : ℤ) * (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) * (t : ℤ)) := by
        intro t _
        rw [if_pos (by rw [hgcd_eq t]; exact hucop), hf_eq t, mul_assoc, ← hψ.2.1]
        congr 1
        apply primAddChar_periodic hψ
        have htay := taylor_modInv_1 (m := 2 * r + 1) (d := r + 1) hp (by omega) hucop (t := t)
        rcases htay with ⟨q, hq⟩
        have hdiff : (a * ((u + t * p ^ (r + 1) : ℕ) : ℤ) + b * (modInv (u + t * p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ)) -
            (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ) +
             ((p ^ (r + 1) : ℕ) : ℤ) * (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) * (t : ℤ)) =
            ((p ^ (2 * r + 1) : ℕ) : ℤ) * (b * q) := by
          have hcast : ((u + t * p ^ (r + 1) : ℕ) : ℤ) = (u : ℤ) + (t : ℤ) * ((p ^ (r + 1) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hcast]
          linear_combination b * hq
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨b * q, hdiff⟩)
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hgeom := geom_sum_char (m := 2 * r + 1) (d := r + 1) hψ hp (by omega) (by omega)
        (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ)))
      have hexp : 2 * r + 1 - (r + 1) = r := by omega
      rw [hexp] at hgeom
      rw [hgeom]
      have hiff : ((p ^ r : ℕ) : ℤ) ∣ (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) ↔
          (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 := by
        have hum : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ) - 1) := by
          have h2r1 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((u : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ) - 1) := by
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hucop), sub_self, Int.zero_emod]
          exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega)) h2r1
        rcases hum with ⟨q, hq⟩
        have huv : (u : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ) = 1 + ((p ^ r : ℕ) : ℤ) * q := by linarith
        have hmul_eq : ((u : ℤ) * (u : ℤ)) *
            (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) =
            (a * ((u : ℤ) * (u : ℤ)) - b) -
            ((p ^ r : ℕ) : ℤ) * (b * q * (2 + ((p ^ r : ℕ) : ℤ) * q)) := by
          rw [show ((u : ℤ) * (u : ℤ)) *
              (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) =
              a * ((u : ℤ) * (u : ℤ)) -
              b * (((u : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ)) * ((u : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) by ring, huv]
          ring
        constructor
        · intro hdvd
          apply Int.emod_eq_zero_of_dvd
          have h1 := dvd_mul_of_dvd_right hdvd ((u : ℤ) * (u : ℤ))
          rw [hmul_eq] at h1
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ r : ℕ) : ℤ) * (b * q * (2 + ((p ^ r : ℕ) : ℤ) * q)) :=
            dvd_mul_right _ _
          simpa using dvd_add h1 h2
        · intro hmod
          have h1 := Int.dvd_of_emod_eq_zero hmod
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) * (u : ℤ)) *
              (a - b * ((modInv u (p ^ (2 * r + 1)) : ℤ) * (modInv u (p ^ (2 * r + 1)) : ℤ))) := by
            rw [hmul_eq]; exact dvd_sub h1 (dvd_mul_right _ _)
          have hcop_u2 : Nat.gcd (u * u) p = 1 := by
            have h1' : Nat.Coprime u p := Nat.coprime_iff_gcd_eq_one.mpr hucop
            exact Nat.coprime_iff_gcd_eq_one.mp (h1'.mul_left h1')
          have hcast_u2 : ((u * u : ℕ) : ℤ) = (u : ℤ) * (u : ℤ) := by push_cast; rfl
          rw [← hcast_u2] at h2
          exact dvd_of_mul_coprime_dvd hp hcop_u2 h2
      by_cases hcond : (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0
      · rw [if_pos (hiff.mpr hcond), if_pos ⟨hucop, hcond⟩, mul_comm]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg (fun h => hcond h.2), mul_zero, mul_zero]
    · rw [if_neg (fun h => hucop h.1), mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (by rw [hgcd_eq t]; exact hucop)]
  refine ⟨fun c hc => quadGaussSum_normSq hψ hp c hc, ?_, ?_⟩
  · intro hnostat
    rw [hK_eq]
    have hzero : ∑ u ∈ Finset.range (p ^ (r + 1)),
        (if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
          f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ))
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      rintro ⟨_, hmod⟩
      apply hnostat
      refine ⟨u, Int.emod_eq_zero_of_dvd ?_⟩
      have hdvd_p : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      exact dvd_trans hdvd_p (Int.dvd_of_emod_eq_zero hmod)
    rw [hzero, mul_zero]
  · intro hstat
    rcases hensel_lift hp ha hb hstat (2 * r + 1) (by omega) with ⟨u0, hu0_1, hu0_lt, hu0_cop, hu0_mod⟩
    refine ⟨u0, hu0_1, hu0_lt, hu0_cop, hu0_mod, ?_⟩
    -- Helper: for any stationary point w0 mod p^(2r+1) with gcd(w0, p) = 1,
    -- ∑_{s < p} f((w0 + s * p^r) % p^(r+1)) * ψ(a * ((w0 + s * p^r) % p^(r+1)) + b * modInv ...)
    -- = f w0 * ψ(a w0 + b modInv w0) * quadGaussSum p (2r+1) ψ (a * modInv w0)
    have hbranch : ∀ (w0 : ℕ), Nat.gcd w0 p = 1 →
        (a * ((w0 : ℤ) * (w0 : ℤ)) - b) % ((p ^ (2 * r + 1) : ℕ) : ℤ) = 0 →
        (∑ s ∈ Finset.range p,
          f ((w0 + s * p ^ r) % p ^ (r + 1)) *
            ψ (a * (((w0 + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ) +
               b * (modInv ((w0 + s * p ^ r) % p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ))) =
        f w0 * ψ (a * (w0 : ℤ) + b * (modInv w0 (p ^ (2 * r + 1)) : ℤ)) *
          quadGaussSum p (2 * r + 1) ψ (a * (modInv w0 (p ^ (2 * r + 1)) : ℤ)) := by
      intro w0 hw0_cop hw0_mod
      simp only [quadGaussSum, sumN_eq_finset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hf_w : f ((w0 + s * p ^ r) % p ^ (r + 1)) = f w0 := by
        apply hf
        have h1 : p ^ k ∣ p ^ (r + 1) := Nat.pow_dvd_pow p (by omega)
        have h2 : p ^ k ∣ s * p ^ r := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hkr) s
        rw [Nat.mod_mod_of_dvd _ h1]
        rcases h2 with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
      rw [hf_w, mul_assoc, ← hψ.2.1]
      congr 1
      -- First: shifting x = (w0 + s * p^r) % p^(r+1) to w0 + s * p^r adds a multiple of p^(r+1),
      -- and since p^r | a x^2 - b, shifting by a multiple of p^(r+1) preserves a x + b x⁻¹ mod p^(2r+1)!
      set x0 := (w0 + s * p ^ r) % p ^ (r + 1)
      have hx0_eq : w0 + s * p ^ r = x0 + ((w0 + s * p ^ r) / p ^ (r + 1)) * p ^ (r + 1) := by
        have h := Nat.div_add_mod (w0 + s * p ^ r) (p ^ (r + 1))
        dsimp [x0]
        linarith
      have hx0_cop : Nat.gcd x0 p = 1 := by
        have hmod : x0 % p = w0 % p := by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
          rcases dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r ≠ 0)) s with ⟨q, hq⟩
          simp [hq]
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hw0_cop
      have hψ_shift : ψ (a * (x0 : ℤ) + b * (modInv x0 (p ^ (2 * r + 1)) : ℤ)) =
          ψ (a * ((w0 + s * p ^ r : ℕ) : ℤ) + b * (modInv (w0 + s * p ^ r) (p ^ (2 * r + 1)) : ℤ)) := by
        rw [hx0_eq]
        symm
        apply primAddChar_periodic hψ
        have htay := taylor_modInv_1 (m := 2 * r + 1) (d := r + 1) hp (by omega) hx0_cop
          (t := (w0 + s * p ^ r) / p ^ (r + 1))
        rcases htay with ⟨q, hq⟩
        -- Show p^r | a - b * (modInv x0)^2
        have hx0_stat : ((p ^ r : ℕ) : ℤ) ∣
            (a - b * ((modInv x0 (p ^ (2 * r + 1)) : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ))) := by
          have hum : ((p ^ r : ℕ) : ℤ) ∣ ((x0 : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ) - 1) := by
            have h2r1 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((x0 : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ) - 1) := by
              apply Int.dvd_of_emod_eq_zero
              rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hx0_cop), sub_self, Int.zero_emod]
            exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega)) h2r1
          rcases hum with ⟨q', hq'⟩
          have huv : (x0 : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ) = 1 + ((p ^ r : ℕ) : ℤ) * q' := by linarith
          have hx0_mod : ((p ^ r : ℕ) : ℤ) ∣ (a * ((x0 : ℤ) * (x0 : ℤ)) - b) := by
            have hx0_cong : ((p ^ r : ℕ) : ℤ) ∣ ((w0 : ℤ) - (x0 : ℤ)) := by
              have h1 : x0 % p ^ r = w0 % p ^ r := by
                rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.add_mul_mod_self_right]
              have h1Z : (x0 : ℤ) % ((p ^ r : ℕ) : ℤ) = (w0 : ℤ) % ((p ^ r : ℕ) : ℤ) := by exact_mod_cast h1
              exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1Z, sub_self, Int.zero_emod])
            rcases hx0_cong with ⟨m', hm'⟩
            have hw0_pr : ((p ^ r : ℕ) : ℤ) ∣ (a * ((w0 : ℤ) * (w0 : ℤ)) - b) :=
              dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega))
                (Int.dvd_of_emod_eq_zero hw0_mod)
            have heq : a * ((x0 : ℤ) * (x0 : ℤ)) - b =
                (a * ((w0 : ℤ) * (w0 : ℤ)) - b) -
                ((p ^ r : ℕ) : ℤ) * (a * m' * ((w0 : ℤ) + (x0 : ℤ))) := by
              linear_combination -a * ((w0 : ℤ) + (x0 : ℤ)) * hm'
            rw [heq]; exact dvd_sub hw0_pr (dvd_mul_right _ _)
          have hmul_eq : ((x0 : ℤ) * (x0 : ℤ)) *
              (a - b * ((modInv x0 (p ^ (2 * r + 1)) : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ))) =
              (a * ((x0 : ℤ) * (x0 : ℤ)) - b) -
              ((p ^ r : ℕ) : ℤ) * (b * q' * (2 + ((p ^ r : ℕ) : ℤ) * q')) := by
            rw [show ((x0 : ℤ) * (x0 : ℤ)) *
                (a - b * ((modInv x0 (p ^ (2 * r + 1)) : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ))) =
                a * ((x0 : ℤ) * (x0 : ℤ)) -
                b * (((x0 : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ)) *
                     ((x0 : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ))) by ring, huv]
            ring
          have h2 : ((p ^ r : ℕ) : ℤ) ∣ ((x0 : ℤ) * (x0 : ℤ)) *
              (a - b * ((modInv x0 (p ^ (2 * r + 1)) : ℤ) * (modInv x0 (p ^ (2 * r + 1)) : ℤ))) := by
            rw [hmul_eq]; exact dvd_sub hx0_mod (dvd_mul_right _ _)
          have hcop_u2 : Nat.gcd (x0 * x0) p = 1 := by
            have h1' : Nat.Coprime x0 p := Nat.coprime_iff_gcd_eq_one.mpr hx0_cop
            exact Nat.coprime_iff_gcd_eq_one.mp (h1'.mul_left h1')
          have hcast_u2 : ((x0 * x0 : ℕ) : ℤ) = (x0 : ℤ) * (x0 : ℤ) := by push_cast; rfl
          rw [← hcast_u2] at h2
          exact dvd_of_mul_coprime_dvd hp hcop_u2 h2
        rcases hx0_stat with ⟨t', ht'⟩
        have hdiff : (a * ((x0 + ((w0 + s * p ^ r) / p ^ (r + 1)) * p ^ (r + 1) : ℕ) : ℤ) +
              b * (modInv (x0 + ((w0 + s * p ^ r) / p ^ (r + 1)) * p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ)) -
            (a * (x0 : ℤ) + b * (modInv x0 (p ^ (2 * r + 1)) : ℤ)) =
            ((p ^ (2 * r + 1) : ℕ) : ℤ) * (b * q + t' * (((w0 + s * p ^ r) / p ^ (r + 1) : ℕ) : ℤ)) := by
          have hcast : ((x0 + ((w0 + s * p ^ r) / p ^ (r + 1)) * p ^ (r + 1) : ℕ) : ℤ) =
              (x0 : ℤ) + (((w0 + s * p ^ r) / p ^ (r + 1) : ℕ) : ℤ) * ((p ^ (r + 1) : ℕ) : ℤ) := by
            push_cast; rfl
          have hpow : ((p ^ (2 * r + 1) : ℕ) : ℤ) = ((p ^ (r + 1) : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
            have : p ^ (2 * r + 1) = p ^ (r + 1) * p ^ r := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          rw [hcast]
          linear_combination b * hq + (((w0 + s * p ^ r) / p ^ (r + 1) : ℕ) : ℤ) * ((p ^ (r + 1) : ℕ) : ℤ) * ht' -
            (t' * (((w0 + s * p ^ r) / p ^ (r + 1) : ℕ) : ℤ)) * hpow
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
      rw [hψ_shift]
      apply primAddChar_periodic hψ
      -- Now use taylor_modInv_2 at w0
      set v0 : ℤ := (modInv w0 (p ^ (2 * r + 1)) : ℤ)
      have htay2 := taylor_modInv_2 hp hr hw0_cop (s := s)
      rcases htay2 with ⟨q, hq⟩
      have hw0_inv : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((w0 : ℤ) * v0 - 1) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hw0_cop), sub_self, Int.zero_emod]
      rcases hw0_inv with ⟨q1, hq1⟩
      have hwv : (w0 : ℤ) * v0 = 1 + ((p ^ (2 * r + 1) : ℕ) : ℤ) * q1 := by linarith
      -- Show p^(2r+1) | (a - b * v0^2) and p | (b * v0^3 - a * v0)
      have hstat_v0 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ (a - b * (v0 * v0)) := by
        have hmul_eq : ((w0 : ℤ) * (w0 : ℤ)) * (a - b * (v0 * v0)) =
            (a * ((w0 : ℤ) * (w0 : ℤ)) - b) -
            ((p ^ (2 * r + 1) : ℕ) : ℤ) * (b * q1 * (2 + ((p ^ (2 * r + 1) : ℕ) : ℤ) * q1)) := by
          rw [show ((w0 : ℤ) * (w0 : ℤ)) * (a - b * (v0 * v0)) =
              a * ((w0 : ℤ) * (w0 : ℤ)) - b * (((w0 : ℤ) * v0) * ((w0 : ℤ) * v0)) by ring, hwv]
          ring
        have h2 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((w0 : ℤ) * (w0 : ℤ)) * (a - b * (v0 * v0)) := by
          rw [hmul_eq]; exact dvd_sub (Int.dvd_of_emod_eq_zero hw0_mod) (dvd_mul_right _ _)
        have hcop_w2 : Nat.gcd (w0 * w0) p = 1 := by
          have h1' : Nat.Coprime w0 p := Nat.coprime_iff_gcd_eq_one.mpr hw0_cop
          exact Nat.coprime_iff_gcd_eq_one.mp (h1'.mul_left h1')
        have hcast_w2 : ((w0 * w0 : ℕ) : ℤ) = (w0 : ℤ) * (w0 : ℤ) := by push_cast; rfl
        rw [← hcast_w2] at h2
        exact dvd_of_mul_coprime_dvd hp hcop_w2 h2
      rcases hstat_v0 with ⟨q2, hq2⟩
      have hdiff : (a * ((w0 + s * p ^ r : ℕ) : ℤ) + b * (modInv (w0 + s * p ^ r) (p ^ (2 * r + 1)) : ℤ)) -
          (a * (w0 : ℤ) + b * v0 + ((p ^ (2 * r) : ℕ) : ℤ) * (a * v0) * ((s : ℤ) * (s : ℤ))) =
          ((p ^ (2 * r + 1) : ℕ) : ℤ) * (b * q + q2 * ((s : ℤ) * ((p ^ r : ℕ) : ℤ) -
            v0 * ((s : ℤ) * (s : ℤ)) * ((p ^ (2 * r) : ℕ) : ℤ))) := by
        have hcast : ((w0 + s * p ^ r : ℕ) : ℤ) = (w0 : ℤ) + (s : ℤ) * ((p ^ r : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast]
        linear_combination b * hq + ((s : ℤ) * ((p ^ r : ℕ) : ℤ) -
          v0 * ((s : ℤ) * (s : ℤ)) * ((p ^ (2 * r) : ℕ) : ℤ)) * hq2
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
    -- Apply hbranch to u0 and p^(2r+1) - u0
    set u0' := p ^ (2 * r + 1) - u0
    have hu0'_cop : Nat.gcd u0' p = 1 := by
      have hprime := natPrime_of_isOddPrime hp
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hprime.coprime_iff_not_dvd]
      intro hdvd
      have hdvd_p2r1 : p ∣ p ^ (2 * r + 1) := dvd_pow_self p (by omega)
      have hdvd_u0 : p ∣ u0 := by
        have := Nat.dvd_sub hdvd_p2r1 hdvd
        rwa [Nat.sub_sub_self (le_of_lt hu0_lt)] at this
      have : p ∣ Nat.gcd u0 p := Nat.dvd_gcd hdvd_u0 dvd_rfl
      rw [hu0_cop] at this
      have : p ≤ 1 := Nat.le_of_dvd (by decide) this
      have := hp.1; omega
    have hu0'_mod : (a * ((u0' : ℤ) * (u0' : ℤ)) - b) % ((p ^ (2 * r + 1) : ℕ) : ℤ) = 0 := by
      have hcast : (u0' : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) := by omega
      rw [hcast]
      apply Int.emod_eq_zero_of_dvd
      have heq : a * ((((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ)) * (((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ))) - b =
          (a * ((u0 : ℤ) * (u0 : ℤ)) - b) +
          ((p ^ (2 * r + 1) : ℕ) : ℤ) * (a * (((p ^ (2 * r + 1) : ℕ) : ℤ) - 2 * (u0 : ℤ))) := by ring
      rw [heq]
      exact dvd_add (Int.dvd_of_emod_eq_zero hu0_mod) (dvd_mul_right _ _)
    have hgauss_neg : quadGaussSum p (2 * r + 1) ψ (a * (modInv u0' (p ^ (2 * r + 1)) : ℤ)) =
        quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) := by
      simp only [quadGaussSum, sumN_eq_finset]
      refine Finset.sum_congr rfl fun s _ => ?_
      apply primAddChar_periodic hψ
      -- Show p | (modInv u0' + modInv u0)
      have hsum_inv : (p : ℤ) ∣ ((modInv u0' (p ^ (2 * r + 1)) : ℤ) + (modInv u0 (p ^ (2 * r + 1)) : ℤ)) := by
        have h1 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((u0' : ℤ) * (modInv u0' (p ^ (2 * r + 1)) : ℤ) - 1) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hu0'_cop), sub_self, Int.zero_emod]
        have h2 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) - 1) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hu0_cop), sub_self, Int.zero_emod]
        have hcast : (u0' : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) := by omega
        rw [hcast] at h1
        have h3 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ (u0 : ℤ) * ((modInv u0' (p ^ (2 * r + 1)) : ℤ) + (modInv u0 (p ^ (2 * r + 1)) : ℤ)) := by
          have heq : (u0 : ℤ) * ((modInv u0' (p ^ (2 * r + 1)) : ℤ) + (modInv u0 (p ^ (2 * r + 1)) : ℤ)) =
              ((u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) - 1) -
              ((((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ)) * (modInv u0' (p ^ (2 * r + 1)) : ℤ) - 1) +
              ((p ^ (2 * r + 1) : ℕ) : ℤ) * (modInv u0' (p ^ (2 * r + 1)) : ℤ) := by ring
          rw [heq]
          exact dvd_add (dvd_sub h2 h1) (dvd_mul_right _ _)
        have h4 := dvd_of_mul_coprime_dvd hp hu0_cop h3
        exact dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : 2 * r + 1 ≠ 0)) h4
      rcases hsum_inv with ⟨q, hq⟩
      have hdiff : ((p ^ (2 * r) : ℕ) : ℤ) * (a * (modInv u0' (p ^ (2 * r + 1)) : ℤ)) * ((s : ℤ) * (s : ℤ)) -
          ((p ^ (2 * r) : ℕ) : ℤ) * (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) * ((s : ℤ) * (s : ℤ)) =
          ((p ^ (2 * r + 1) : ℕ) : ℤ) * (a * q * ((s : ℤ) * (s : ℤ))) := by
        have hpow : ((p ^ (2 * r + 1) : ℕ) : ℤ) = ((p ^ (2 * r) : ℕ) : ℤ) * (p : ℤ) := by
          push_cast [pow_succ]; rfl
        rw [hpow]
        linear_combination ((p ^ (2 * r) : ℕ) : ℤ) * a * ((s : ℤ) * (s : ℤ)) * hq
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
    -- Now partition the nonzero terms of ∑_{u < p^(r+1)} into the two branches
    have hsum_split : (∑ u ∈ Finset.range (p ^ (r + 1)),
        if Nat.gcd u p = 1 ∧ (a * ((u : ℤ) * (u : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 then
          f u * ψ (a * (u : ℤ) + b * (modInv u (p ^ (2 * r + 1)) : ℤ))
        else 0) =
        (∑ s ∈ Finset.range p,
          f ((u0 + s * p ^ r) % p ^ (r + 1)) *
            ψ (a * (((u0 + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ) +
               b * (modInv ((u0 + s * p ^ r) % p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ))) +
        (∑ s ∈ Finset.range p,
          f ((u0' + s * p ^ r) % p ^ (r + 1)) *
            ψ (a * (((u0' + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ) +
               b * (modInv ((u0' + s * p ^ r) % p ^ (r + 1)) (p ^ (2 * r + 1)) : ℤ))) := by
      let S1 : Finset ℕ := (Finset.range p).image (fun s => (u0 + s * p ^ r) % p ^ (r + 1))
      let S2 : Finset ℕ := (Finset.range p).image (fun s => (u0' + s * p ^ r) % p ^ (r + 1))
      have hinj : ∀ (w0 : ℕ), Set.InjOn (fun s => (w0 + s * p ^ r) % p ^ (r + 1)) (Finset.range p) := by
        intro w0 s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
        have h1 : ((w0 + s₁ * p ^ r : ℕ) : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) =
            ((w0 + s₂ * p ^ r : ℕ) : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) := by exact_mod_cast heq
        have hdvd : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (((s₁ : ℤ) - (s₂ : ℤ)) * ((p ^ r : ℕ) : ℤ)) := by
          have hsub := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
          have heq' : ((w0 + s₁ * p ^ r : ℕ) : ℤ) - ((w0 + s₂ * p ^ r : ℕ) : ℤ) =
              ((s₁ : ℤ) - (s₂ : ℤ)) * ((p ^ r : ℕ) : ℤ) := by push_cast; ring
          rwa [heq'] at hsub
        rcases hdvd with ⟨q, hq⟩
        have hpow : ((p ^ (r + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ r : ℕ) : ℤ) := by
          push_cast [pow_succ]; ring
        rw [hpow] at hq
        have hq' : (s₁ : ℤ) - (s₂ : ℤ) = (p : ℤ) * q := by
          have hne0 : ((p ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hpr_pos
          exact mul_right_cancel₀ hne0 (by linarith)
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq'
        omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [S1, S2, Finset.mem_image, Finset.mem_range] at hu1 hu2
        rcases hu1 with ⟨s1, _, rfl⟩
        rcases hu2 with ⟨s2, _, heq⟩
        -- Modulo p^r, (u0 + s1 p^r) % p^(r+1) ≡ u0 and (u0' + s2 p^r) % p^(r+1) ≡ -u0
        have hmod1 : ((u0 + s1 * p ^ r) % p ^ (r + 1)) % p ^ r = u0 % p ^ r := by
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.add_mul_mod_self_right]
        have hmod2 : ((u0' + s2 * p ^ r) % p ^ (r + 1)) % p ^ r = u0' % p ^ r := by
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.add_mul_mod_self_right]
        have hEq_mod : u0 % p ^ r = u0' % p ^ r := by rw [← hmod1, ← heq, hmod2]
        have hdvd_2u0 : (p : ℤ) ∣ 2 * (u0 : ℤ) := by
          have hEq_modZ : (u0 : ℤ) % ((p ^ r : ℕ) : ℤ) = (u0' : ℤ) % ((p ^ r : ℕ) : ℤ) := by
            exact_mod_cast hEq_mod
          have hpr_dvd : ((p ^ r : ℕ) : ℤ) ∣ ((u0 : ℤ) - (u0' : ℤ)) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hEq_modZ, sub_self, Int.zero_emod])
          have hcast : (u0' : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) := by omega
          rw [hcast] at hpr_dvd
          have hp_dvd1 : (p : ℤ) ∣ ((u0 : ℤ) - (((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ))) :=
            dvd_trans (by exact_mod_cast dvd_pow_self p (by omega)) hpr_dvd
          have hp_dvd2 : (p : ℤ) ∣ ((p ^ (2 * r + 1) : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega)
          have heq' : 2 * (u0 : ℤ) = (u0 : ℤ) - (((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ)) +
              ((p ^ (2 * r + 1) : ℕ) : ℤ) := by ring
          rw [heq']
          exact dvd_add hp_dvd1 hp_dvd2
        have hprime := natPrime_of_isOddPrime hp
        have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
        rcases hp_primeZ.dvd_or_dvd hdvd_2u0 with h2 | hu0_d
        · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
          have : p ≤ 2 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
        · have : p ∣ Nat.gcd u0 p := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hu0_d) dvd_rfl
          rw [hu0_cop] at this
          have : p ≤ 1 := Nat.le_of_dvd (by decide) this
          have := hp.1; omega
      have hsub : S1 ∪ S2 ⊆ Finset.range (p ^ (r + 1)) := by
        intro u hu
        simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu ⊢
        rcases hu with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> exact Nat.mod_lt _ hpr1_pos
      rw [← Finset.sum_subset hsub, Finset.sum_union hdisj]
      · congr 1
        · rw [Finset.sum_image (hinj u0)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [if_pos]
          refine ⟨?_, ?_⟩
          · have hmod : ((u0 + s * p ^ r) % p ^ (r + 1)) % p = u0 % p := by
              rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
              rcases dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r ≠ 0)) s with ⟨q, hq⟩
              simp [hq]
            rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]; exact hu0_cop
          · have hmod : ((u0 + s * p ^ r) % p ^ (r + 1)) % p ^ r = u0 % p ^ r := by
              rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.add_mul_mod_self_right]
            have hu0_pr : (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 :=
              Int.emod_eq_zero_of_dvd (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega))
                (Int.dvd_of_emod_eq_zero hu0_mod))
            rw [Int.sub_emod, Int.mul_emod a, Int.mul_emod (((u0 + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ)]
            have hmodZ : (((u0 + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ) % ((p ^ r : ℕ) : ℤ) =
                (u0 : ℤ) % ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hmod
            rw [hmodZ, ← Int.mul_emod (u0 : ℤ), ← Int.mul_emod a, ← Int.sub_emod]
            exact hu0_pr
        · rw [Finset.sum_image (hinj u0')]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [if_pos]
          refine ⟨?_, ?_⟩
          · have hmod : ((u0' + s * p ^ r) % p ^ (r + 1)) % p = u0' % p := by
              rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
              rcases dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r ≠ 0)) s with ⟨q, hq⟩
              simp [hq]
            rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]; exact hu0'_cop
          · have hmod : ((u0' + s * p ^ r) % p ^ (r + 1)) % p ^ r = u0' % p ^ r := by
              rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.add_mul_mod_self_right]
            have hu0'_pr : (a * ((u0' : ℤ) * (u0' : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 :=
              Int.emod_eq_zero_of_dvd (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega))
                (Int.dvd_of_emod_eq_zero hu0'_mod))
            rw [Int.sub_emod, Int.mul_emod a, Int.mul_emod (((u0' + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ)]
            have hmodZ : (((u0' + s * p ^ r) % p ^ (r + 1) : ℕ) : ℤ) % ((p ^ r : ℕ) : ℤ) =
                (u0' : ℤ) % ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hmod
            rw [hmodZ, ← Int.mul_emod (u0' : ℤ), ← Int.mul_emod a, ← Int.sub_emod]
            exact hu0'_pr
      · intro u hu hnot
        simp only [Finset.mem_range] at hu
        rw [if_neg]
        rintro ⟨_, hmod⟩
        have hu0_pr : (a * ((u0 : ℤ) * (u0 : ℤ)) - b) % ((p ^ r : ℕ) : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega))
            (Int.dvd_of_emod_eq_zero hu0_mod))
        rcases sol_unique_mod_pow hp hr ha hu0_cop hmod hu0_pr with hd1 | hd2
        · -- p^r | u - u0, so u = (u0 + s * p^r) % p^(r+1) for some s < p
          rcases hd1 with ⟨q, hq⟩
          let s := ((q % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat
          have hs_lt : s < p := by
            have h1 : (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) < (p : ℤ) :=
              Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
            omega
          have hs_eq : (u0 + s * p ^ r) % p ^ (r + 1) = u := by
            have hs_mod : ((s : ℤ) - q) % (p : ℤ) = 0 := by
              have hnn : 0 ≤ (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hp_pos)
              have hsc : (s : ℤ) = (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hnn
              rw [hsc, Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, Int.emod_emod, sub_self, Int.zero_emod]
            rcases Int.dvd_of_emod_eq_zero hs_mod with ⟨m', hm'⟩
            have hdvd_diff : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (((u0 + s * p ^ r : ℕ) : ℤ) - (u : ℤ)) := by
              refine ⟨m', ?_⟩
              have hpow : ((p ^ (r + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast [pow_succ]; ring
              have hcast : ((u0 + s * p ^ r : ℕ) : ℤ) = (u0 : ℤ) + (s : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast; rfl
              rw [hpow, hcast]
              linear_combination -hq + ((p ^ r : ℕ) : ℤ) * hm'
            have hmod_eq : ((u0 + s * p ^ r : ℕ) : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) = (u : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff)
            have hnat : (u0 + s * p ^ r) % p ^ (r + 1) = u % p ^ (r + 1) := by exact_mod_cast hmod_eq
            rwa [Nat.mod_eq_of_lt hu] at hnat
          exact hnot (Finset.mem_union_left S2 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, hs_eq⟩))
        · -- p^r | u + u0, so p^r | u - u0', hence u ∈ S2
          have hd2' : ((p ^ r : ℕ) : ℤ) ∣ ((u : ℤ) - (u0' : ℤ)) := by
            have hcast : (u0' : ℤ) = ((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ) := by omega
            rw [hcast]
            have h1 : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (2 * r + 1) : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow p (show r ≤ 2 * r + 1 by omega)
            have heq : (u : ℤ) - (((p ^ (2 * r + 1) : ℕ) : ℤ) - (u0 : ℤ)) =
                (u : ℤ) + (u0 : ℤ) - ((p ^ (2 * r + 1) : ℕ) : ℤ) := by ring
            rw [heq]
            exact dvd_sub hd2 h1
          rcases hd2' with ⟨q, hq⟩
          let s := ((q % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat
          have hs_lt : s < p := by
            have h1 : (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) < (p : ℤ) :=
              Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
            omega
          have hs_eq : (u0' + s * p ^ r) % p ^ (r + 1) = u := by
            have hs_mod : ((s : ℤ) - q) % (p : ℤ) = 0 := by
              have hnn : 0 ≤ (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hp_pos)
              have hsc : (s : ℤ) = (q % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.toNat_of_nonneg hnn
              rw [hsc, Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, Int.emod_emod, sub_self, Int.zero_emod]
            rcases Int.dvd_of_emod_eq_zero hs_mod with ⟨m', hm'⟩
            have hdvd_diff : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (((u0' + s * p ^ r : ℕ) : ℤ) - (u : ℤ)) := by
              refine ⟨m', ?_⟩
              have hpow : ((p ^ (r + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast [pow_succ]; ring
              have hcast : ((u0' + s * p ^ r : ℕ) : ℤ) = (u0' : ℤ) + (s : ℤ) * ((p ^ r : ℕ) : ℤ) := by push_cast; rfl
              rw [hpow, hcast]
              linear_combination -hq + ((p ^ r : ℕ) : ℤ) * hm'
            have hmod_eq : ((u0' + s * p ^ r : ℕ) : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) = (u : ℤ) % ((p ^ (r + 1) : ℕ) : ℤ) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff)
            have hnat : (u0' + s * p ^ r) % p ^ (r + 1) = u % p ^ (r + 1) := by exact_mod_cast hmod_eq
            rwa [Nat.mod_eq_of_lt hu] at hnat
          exact hnot (Finset.mem_union_right S1 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, hs_eq⟩))
    have heval : kloostermanIntegral p (2 * r + 1) f ψ a b =
        ((p ^ r : ℕ) : ℂ) *
          (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
             quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) +
           f u0' * ψ (a * (u0' : ℤ) + b * (modInv u0' (p ^ (2 * r + 1)) : ℤ)) *
             quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) := by
      rw [hK_eq, hsum_split, hbranch u0 hu0_cop hu0_mod, hbranch u0' hu0'_cop hu0'_mod, hgauss_neg]
    refine ⟨heval, ?_⟩
    rw [heval, map_mul]
    -- Show gcd(a * modInv u0, p) = 1
    have hcop_av0 : Int.gcd (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) p = 1 := by
      have hprime := natPrime_of_isOddPrime hp
      have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hprime
      have hv0_ndvd : ¬ (p : ℤ) ∣ (modInv u0 (p ^ (2 * r + 1)) : ℤ) := by
        intro hdvd
        have h1 : (p : ℤ) ∣ ((u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) - 1) := by
          have h2r1 : ((p ^ (2 * r + 1) : ℕ) : ℤ) ∣ ((u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) - 1) := by
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, modInv_mul_mod hp2r1_pos (gcd_pow_eq_one hp hu0_cop), sub_self, Int.zero_emod]
          exact dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : 2 * r + 1 ≠ 0)) h2r1
        have h2 : (p : ℤ) ∣ (u0 : ℤ) * (modInv u0 (p ^ (2 * r + 1)) : ℤ) := dvd_mul_of_dvd_right hdvd _
        have h3 : (p : ℤ) ∣ 1 := by simpa using dvd_sub h2 h1
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp h3
        have : p ≤ 1 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      have ha_ndvd : ¬ (p : ℤ) ∣ a := by
        intro hdvd
        have : p ∣ Int.gcd a p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
        rw [ha] at this
        have : p ≤ 1 := Nat.le_of_dvd (by decide) this
        have := hp.1; omega
      have hndvd : ¬ (p : ℤ) ∣ a * (modInv u0 (p ^ (2 * r + 1)) : ℤ) := fun h =>
        (hp_primeZ.dvd_or_dvd h).elim ha_ndvd hv0_ndvd
      exact Nat.coprime_iff_gcd_eq_one.mp
        (Nat.coprime_comm.mp (hprime.coprime_iff_not_dvd.mpr fun h => hndvd (Int.natCast_dvd.mpr h)))
    have hcop_neg : Int.gcd (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) p = 1 := by
      simpa [Int.gcd] using hcop_av0
    have hns1 : Complex.normSq (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))) ≤ C * C * (p : ℝ) := by
      rw [map_mul, map_mul, primAddChar_normSq hψ hp_pos, mul_one, quadGaussSum_normSq hψ hp _ hcop_av0]
      exact mul_le_mul_of_nonneg_right (hf_bd u0 hu0_cop) (Nat.cast_nonneg p)
    have hns2 : Complex.normSq (f u0' * ψ (a * (u0' : ℤ) + b * (modInv u0' (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))) ≤ C * C * (p : ℝ) := by
      rw [map_mul, map_mul, primAddChar_normSq hψ hp_pos, mul_one, quadGaussSum_normSq hψ hp _ hcop_neg]
      exact mul_le_mul_of_nonneg_right (hf_bd u0' hu0'_cop) (Nat.cast_nonneg p)
    have hpr_ns : Complex.normSq ((p ^ r : ℕ) : ℂ) = ((p ^ (2 * r) : ℕ) : ℝ) := by
      rw [Complex.normSq_natCast]
      have : p ^ r * p ^ r = p ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast this
    have hp2r1_eq : ((p ^ (2 * r + 1) : ℕ) : ℝ) = ((p ^ (2 * r) : ℕ) : ℝ) * (p : ℝ) := by
      push_cast [pow_succ]; rfl
    rw [hpr_ns, hp2r1_eq]
    have hadd := normSq_add_le
      (f u0 * ψ (a * (u0 : ℤ) + b * (modInv u0 (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (a * (modInv u0 (p ^ (2 * r + 1)) : ℤ)))
      (f u0' * ψ (a * (u0' : ℤ) + b * (modInv u0' (p ^ (2 * r + 1)) : ℤ)) *
        quadGaussSum p (2 * r + 1) ψ (-(a * (modInv u0 (p ^ (2 * r + 1)) : ℤ))))
    have hpr_nn : (0 : ℝ) ≤ ((p ^ (2 * r) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

end OMA.S_mo_491525.Proof

theorem OMA.solution : type_of% @OMA.S_mo_491525.main := by
  intro p k r f a b C hp hk hkr hf ha hb hC hf_bd
  exact ⟨fun ψ hψ => OMA.S_mo_491525.Proof.even_case hp hk hkr hf ha hb hC hf_bd ψ hψ,
         fun ψ hψ => OMA.S_mo_491525.Proof.odd_case hp hk hkr hf ha hb hC hf_bd ψ hψ⟩


