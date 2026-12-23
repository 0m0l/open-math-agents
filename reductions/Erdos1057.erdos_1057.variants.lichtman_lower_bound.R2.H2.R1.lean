import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2
import Mathlib

/-!
# Reduction of the Lichtman integer core
`Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2`

The step asks for a threshold `N` such that for every natural `m ≥ N`,
`(m + 1) ^ 3389 < C(m) ^ 10000`, where `C(m)` counts the Carmichael numbers `n ≤ m`
as a natural number. This is the integer core of Lichtman's lower bound
`C(x) > x ^ 0.3389` for the Carmichael counting function (reduction
`reductions/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.lean`); its
converse floor bridge is the already-merged sibling step
`proofs/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H1.lean`.

Both hypotheses below are published statements, exactly `H1` and `H2` of the merged
reduction `reductions/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.lean`
(`H2` keeps its general `β`, as published):

* `H1` is Theorem 1.1 of J. D. Lichtman, *Primes in arithmetic progressions to large
  moduli, and shifted primes without large prime factors*, arXiv:2211.09641, taken
  with `a = 1` at the exponent `β = 0.2844 > 15 / (32 √e)`: there are `C ≥ 1` and
  `c > 0` such that for all large real `x` at least `c * x / (log x) ^ C` primes
  `x < p ≤ 2x` have `p - 1` with every prime factor at most `x ^ 0.2844`.
* `H2` is the Carmichael construction of Alford, Granville and Pomerance
  (Annals of Mathematics 139 (1994)) at Harman's level `0.4736`, in the form Lichtman
  quotes right after Corollary 1.2 of arXiv:2211.09641: if smooth shifted primes at
  exponent `β ∈ (0, 1)` admit such a lower bound, then for every `ε > 0` and all large
  `x`, `C(x) ≥ x ^ (0.4736 * (1 - β) - ε)`.

Proof of `main`: combine the two at `β = 0.2844` and `ε = 1 / 1000000` to get
`x ^ e ≤ C(x)` eventually, where `e = 0.4736 * (1 - 0.2844) - 1 / 1000000 =
0.33890716 > 0.3389`. Suppose the core fails at some large `m`: then
`C(m) ^ 10000 ≤ (m + 1) ^ 3389`, so `C(m) ≤ (m + 1) ^ 0.3389` and
`y := C(m) ^ (1 / e) ≤ (m + 1) ^ (0.3389 / e) < m + 1`. Any `x` with
`max y m < x < m + 1` lies in `[m, m + 1)`, so it counts the same Carmichael numbers
as `m`, yet `x ^ e > y ^ e = C(m) ≥ C(x)` contradicts the eventual bound. The
rpow bookkeeping is `Real.rpow_mul`, `Real.rpow_le_rpow` and
`Real.rpow_lt_rpow_of_exponent_lt`; the numeric facts are `norm_num`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1

open Filter Real

/-- Lichtman, Theorem 1.1 of arXiv:2211.09641 (with `a = 1`) at the exponent
`β = 0.2844`: shifted primes `p - 1` without prime factors above `x ^ 0.2844`
occur with density `≫ x / (log x) ^ C`. This is `H1` of the merged R1 reduction,
fixed at the exponent the bridge uses. -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c * x / Real.log x ^ C ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ)

/-- Alford–Granville–Pomerance (Annals 139 (1994)) at Harman's level `0.4736`, in the
form quoted by Lichtman after Corollary 1.2 of arXiv:2211.09641: smooth shifted primes
at exponent `β ∈ (0, 1)` force `C(x) ≥ x ^ (0.4736 * (1 - β) - ε)`. Verbatim `H2` of
the merged R1 reduction. -/
def H2 : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 →
    (∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x / Real.log x ^ C ≤
        (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      x ^ ((0.4736 : ℝ) * (1 - β) - ε) ≤ Erdos1057.carmichaelCounting x

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H2 := by
  intro hsmooth hlevel
  set e := (0.4736 : ℝ) * (1 - (0.2844 : ℝ)) - (1 : ℝ) / 1000000 with he
  have he0 : 0 < e := by rw [he]; norm_num
  have he3389 : (0.3389 : ℝ) < e := by rw [he]; norm_num
  have hcomb : ∀ᶠ x : ℝ in atTop, x ^ e ≤ Erdos1057.carmichaelCounting x :=
    hlevel (0.2844 : ℝ) (by norm_num) (by norm_num) hsmooth
      ((1 : ℝ) / 1000000) (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hcomb
  refine ⟨max ⌈X⌉₊ 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmX : X ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil X)
      (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
  by_contra hcore
  have hcore' : ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard) ^ 10000 ≤ (m + 1) ^ 3389 :=
    not_lt.mp hcore
  set Cm := ({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard : ℝ) with hCm
  have hsetm : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (m : ℝ)}
      = {n : ℕ | IsCarmichael n ∧ n ≤ m} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  have hcm : Erdos1057.carmichaelCounting (m : ℝ) = Cm := by
    show (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (m : ℝ)}.ncard : ℕ) : ℝ) = Cm
    rw [hsetm]
  have hpow : Cm ^ (10000 : ℕ) ≤ ((m + 1 : ℕ) : ℝ) ^ (3389 : ℕ) := by
    rw [hCm, ← Nat.cast_pow, ← Nat.cast_pow]
    exact_mod_cast hcore'
  have hCmpos : 0 < Cm := by
    have hb := hX (m : ℝ) hmX
    rw [hcm] at hb
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) e) hb
  have hle : Cm ≤ ((m + 1 : ℕ) : ℝ) ^ (0.3389 : ℝ) := by
    have h1 : Cm = (Cm ^ (10000 : ℕ)) ^ ((1 : ℝ) / 10000) := by
      have h := Real.rpow_mul hCmpos.le ((10000 : ℕ) : ℝ) ((1 : ℝ) / 10000)
      rw [show ((10000 : ℕ) : ℝ) * ((1 : ℝ) / 10000) = 1 by norm_num, Real.rpow_one,
        Real.rpow_natCast] at h
      exact h
    have h2 : (((m + 1 : ℕ) : ℝ) ^ (3389 : ℕ)) ^ ((1 : ℝ) / 10000)
        = ((m + 1 : ℕ) : ℝ) ^ ((3389 : ℝ) / 10000) := by
      have hb : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) 3389, ← Real.rpow_mul hb]
      congr 1
      ring
    calc Cm = (Cm ^ (10000 : ℕ)) ^ ((1 : ℝ) / 10000) := h1
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ (3389 : ℕ)) ^ ((1 : ℝ) / 10000) :=
        Real.rpow_le_rpow (pow_nonneg hCmpos.le _) hpow (by norm_num)
      _ = ((m + 1 : ℕ) : ℝ) ^ ((3389 : ℝ) / 10000) := h2
      _ = ((m + 1 : ℕ) : ℝ) ^ (0.3389 : ℝ) := by
        rw [show (3389 : ℝ) / 10000 = (0.3389 : ℝ) by norm_num]
  set y := Cm ^ ((1 : ℝ) / e) with hy
  have hye : y ^ e = Cm := by
    rw [hy, ← Real.rpow_mul hCmpos.le,
      show ((1 : ℝ) / e) * e = 1 by rw [one_div, inv_mul_cancel₀ (ne_of_gt he0)],
      Real.rpow_one]
  have hypos : 0 < y := Real.rpow_pos_of_pos hCmpos _
  have hylt : y < (m : ℝ) + 1 := by
    have h1 : y ≤ (((m + 1 : ℕ) : ℝ) ^ (0.3389 : ℝ)) ^ ((1 : ℝ) / e) :=
      Real.rpow_le_rpow hCmpos.le hle (div_nonneg zero_le_one (le_of_lt he0))
    have h2 : (((m + 1 : ℕ) : ℝ) ^ (0.3389 : ℝ)) ^ ((1 : ℝ) / e)
        = ((m + 1 : ℕ) : ℝ) ^ ((0.3389 : ℝ) / e) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    have h3 : ((m + 1 : ℕ) : ℝ) ^ ((0.3389 : ℝ) / e) < ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt
        (by exact_mod_cast (by omega : 1 < m + 1))
        ((div_lt_one he0).mpr he3389)
    calc y ≤ (((m + 1 : ℕ) : ℝ) ^ (0.3389 : ℝ)) ^ ((1 : ℝ) / e) := h1
      _ = ((m + 1 : ℕ) : ℝ) ^ ((0.3389 : ℝ) / e) := h2
      _ < ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) := h3
      _ = ((m + 1 : ℕ) : ℝ) := Real.rpow_one _
      _ = (m : ℝ) + 1 := by simp
  set x := (max y (m : ℝ) + ((m : ℝ) + 1)) / 2 with hx
  have hxm : (m : ℝ) ≤ x := by
    rw [hx]; linarith [le_max_right y (m : ℝ)]
  have hxlt : x < (m : ℝ) + 1 := by
    rw [hx]
    have hmax : max y (m : ℝ) < (m : ℝ) + 1 := max_lt hylt (by linarith)
    linarith
  have hgt : y < x := by
    rw [hx]; linarith [le_max_left y (m : ℝ), hylt]
  have hsetx : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}
      = {n : ℕ | IsCarmichael n ∧ n ≤ m} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hn
      have h1 : n < m + 1 := by
        have : (n : ℝ) < (m : ℝ) + 1 := hn.2.trans_lt hxlt
        exact_mod_cast this
      exact ⟨hn.1, by omega⟩
    · intro hn
      exact ⟨hn.1, (Nat.cast_le.mpr hn.2).trans hxm⟩
  have hcx : Erdos1057.carmichaelCounting x = Cm := by
    show (({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℕ) : ℝ) = Cm
    rw [hsetx]
  have hge : x ^ e ≤ Erdos1057.carmichaelCounting x := hX x (le_trans hmX hxm)
  have hgt' : y ^ e < x ^ e :=
    Real.rpow_lt_rpow hypos.le hgt he0
  rw [hcx] at hge
  rw [hye] at hgt'
  exact lt_irrefl _ (hgt'.trans_le hge)

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R1