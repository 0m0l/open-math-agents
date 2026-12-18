-- Credit: zhoubobby’s 2026-12-06 brief note, which supplied the odd-base fixed-point construction and the composite/even sum-of-two-squares strategy used here; the small-base reuse is already credited.
-- Credit: @MBimrose
import OMAStatements.S_oeis_a336744
import Mathlib

/-!
# A336744, reduction R2 — the odd half and the composite even half are proved

The conjecture (`OMA.S_oeis_a336744.main`): the only bases with exactly one cycle of the
digit-square-sum map are `2` and `4`, i.e. `L(x^2,1) = {2,4}`.

This file reduces it to two named steps, splitting the thin residual — the even bases with
`b ^ 2 + 1` prime, for which no two-digit fixed point can exist:

* `H1` — every even base `b ≥ 6` with `b ≡ 2 (mod 4)` and `b ^ 2 + 1` prime admits a periodic point
  other than `1`.
* `H2` — the same with `4 ∣ b`.

Everything else is proved here:

* `odd_second_cycle`: every odd base `b ≥ 3` has the two-digit fixed point `a * b + a` with
  `a = (b + 1) / 2` (`a * b + a = 2 * a ^ 2 = a ^ 2 + a ^ 2`), hence a second cycle.
* `even_composite`: every even base `b ≥ 6` with `b ^ 2 + 1` **composite** has a second cycle.
  Proof: `b ^ 2 + 1 = p * m` with `1 < p, m`; every prime factor of `b ^ 2 + 1` is `1 mod 4`
  (as `x ^ 2 ≡ -1`), so `p` and `m` are sums of two squares; Brahmagupta composition gives two
  representations of `b ^ 2 + 1`, at least one of them non-trivial
  (`exists_nontrivial_rep`), and a non-trivial representation `(u,v)` of `b ^ 2 + 1` yields the
  two-digit fixed point `x = (u + b) / 2`, `y = (v + 1) / 2` (`second_cycle_of_nontrivial_rep`).

So `main` follows from `H_small` and `H_evenprime` alone.
-/

namespace OMA.R_oeis_a336744_R2

open OMA.S_oeis_a336744

/-! ## The digit-square sum of a two-digit number -/

/-- The digit-square sum of a two-digit number is the sum of the squares of the two digits. -/
theorem ssq_mul_add (b x y : ℕ) (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    Ssq b (x * b + y) = x ^ 2 + y ^ 2 := by
  unfold Ssq
  have hm : x * b + y = y + b * x := by ring
  rw [hm]
  rcases eq_or_ne y 0 with hy0 | hy0
  · subst hy0
    rcases eq_or_ne x 0 with hx0 | hx0
    · subst hx0; simp
    · rw [Nat.digits_add b hb 0 x (by omega) (Or.inr hx0), Nat.digits_of_lt b x hx0 hx]
      simp
  · rcases eq_or_ne x 0 with hx0 | hx0
    · subst hx0
      rw [Nat.digits_add b hb y 0 hy (Or.inl hy0)]
      simp
    · rw [Nat.digits_add b hb y x hy (Or.inl hy0), Nat.digits_of_lt b x hx0 hx]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-! ## The odd half -/

/-- Every odd base `b ≥ 3` has a second cycle: writing `b = 2 * a + 1` (`a = b / 2`), the number
`a * b + (a + 1)` is a two-digit fixed point with digits `(a, a + 1)`, since
`a * b + a + 1 = 2 * a ^ 2 + 2 * a + 1 = a ^ 2 + (a + 1) ^ 2`; it is not `1`. -/
theorem odd_second_cycle (b : ℕ) (hb : 2 ≤ b) (hbodd : b % 2 = 1) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨a, ha⟩ : ∃ a, b = 2 * a + 1 := ⟨b / 2, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  have hab2 : a + 1 < b := by omega
  have hfix : Ssq b (a * b + (a + 1)) = a * b + (a + 1) := by
    rw [ssq_mul_add b a (a + 1) hb hab hab2]
    have hsq : a * b + (a + 1) = a ^ 2 + (a + 1) ^ 2 := by rw [ha]; ring
    rw [← hsq]
  refine ⟨a * b + (a + 1), ?_, ?_, 1, le_rfl, by simpa using hfix⟩
  · rw [ha]; nlinarith
  · rw [ha]; nlinarith

/-! ## The even composite half: the number-theoretic glue

`b` even, `n = b ^ 2 + 1` composite: take a prime `p ∣ n`, `p ≠ n`, put `m = n / p` (`1 < m`), and
observe `(b : ZMod n) ^ 2 = -1`. Every divisor of `n` is therefore a sum of two squares
(`Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`), in particular `p` and `m`. -/

/-- The number-theoretic glue: a composite `b ^ 2 + 1` (`b` even) splits into `1 < p, m` that are
both sums of two squares. -/
theorem composite_split (b : ℕ) (hb2 : b % 2 = 0) (hb : 6 ≤ b) (hc : ¬ Nat.Prime (b ^ 2 + 1)) :
    ∃ (p m r s c d : ℕ), 1 < p ∧ 1 < m ∧ m % 2 = 1 ∧ p * m = b ^ 2 + 1 ∧
      p = r ^ 2 + s ^ 2 ∧ m = c ^ 2 + d ^ 2 := by
  have hn1 : b ^ 2 + 1 ≠ 1 := by nlinarith
  have hs_n : IsSquare (-1 : ZMod (b ^ 2 + 1)) := by
    refine ⟨(b : ZMod (b ^ 2 + 1)), ?_⟩
    have h1 : ((b ^ 2 + 1 : ℕ) : ZMod (b ^ 2 + 1)) = 0 := ZMod.natCast_self _
    have h2 : ((b : ZMod (b ^ 2 + 1)) ^ 2 + 1) = 0 := by
      rw [← h1]; push_cast; ring
    have h3 : ((b : ZMod (b ^ 2 + 1)) ^ 2) = -1 := by linear_combination h2
    simpa [← sq] using h3.symm
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
  have hpne : p ≠ b ^ 2 + 1 := fun h => hc (h ▸ hpp)
  have hp1 : 1 < p := hpp.one_lt
  obtain ⟨m, hm⟩ : ∃ m, p * m = b ^ 2 + 1 := ⟨(b ^ 2 + 1) / p, Nat.mul_div_cancel' hpdvd⟩
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [Nat.mul_zero] at hm; omega
      · rw [Nat.mul_one] at hm; exact absurd hm hpne
    · exact h
  have hbE : Even b := Nat.even_iff.mpr hb2
  have hnO : Odd (b ^ 2 + 1) := (hbE.pow_of_ne_zero (by norm_num)).add_one
  have hpmO : Odd (p * m) := by rw [hm]; exact hnO
  have hmO : Odd m := Nat.Odd.of_mul_right hpmO
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmO
  have hmm : m ∣ b ^ 2 + 1 := ⟨p, by rw [Nat.mul_comm]; exact hm.symm⟩
  obtain ⟨r, s, hrs⟩ :=
    Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hpdvd hs_n)
  obtain ⟨c, d, hcd⟩ :=
    Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hmm hs_n)
  exact ⟨p, m, r, s, c, d, hp1, hm1, hm2, hm, hrs, hcd⟩

/-- A periodic point other than `1` rules out "exactly one cycle". -/
theorem not_one_cycle_of_second (b m : ℕ) (hm1 : m ≠ 1) (hper : PerPt b m) :
    Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  intro hcyc
  have hmem : Orb b m ∈ Cycles b := ⟨m, hper, rfl⟩
  rw [hcyc] at hmem
  have hm : m ∈ Orb b m := ⟨0, rfl⟩
  rw [hmem] at hm
  exact hm1 (Set.mem_singleton_iff.mp hm)

/-- Step 1: every even base `b ≥ 6` with `b ≡ 2 (mod 4)` and `b ^ 2 + 1` prime has a periodic
point other than `1`. -/
def H1 : Prop :=
  ∀ b : ℕ, b % 2 = 0 → b % 4 = 2 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Step 2: every even base `b ≥ 6` with `4 ∣ b` and `b ^ 2 + 1` prime has a periodic point other
than `1`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 2 = 0 → b % 4 = 0 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-! ## The bases `2` and `4`: exactly one cycle

Descent `Ssq b m < m` above a threshold, finite kernel-checked tables below it, and the general
argument "everything reaches `1` ⇒ the only cycle is `{1}`". The descent-and-table route is reused
from the merged `proofs/oeis-a336744.R1.H1.lean` by @eltociear. -/

variable {b : ℕ}

/-! ### 1. The digit-square sum of a large number is smaller than the number -/

/-- Every base-`b` digit is `< b`, so its square is at most `(b-1)^2`. -/
theorem digit_sq_le (b : ℕ) (hb : 2 ≤ b) {m d : ℕ} (hd : d ∈ Nat.digits b m) :
    d ^ 2 ≤ (b - 1) ^ 2 := by
  have hlt : d < b := Nat.digits_lt_base (by omega) hd
  exact Nat.pow_le_pow_left (by omega) 2

/-- `Ssq b m` is at most the number of base-`b` digits of `m` times `(b-1)^2`. -/
theorem ssq_le_log (b m : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0) :
    Ssq b m ≤ (Nat.log b m + 1) * (b - 1) ^ 2 := by
  have hlen : (Nat.digits b m).length = Nat.log b m + 1 :=
    Nat.length_digits b m (by omega) hm
  have hcard : ((Nat.digits b m).map (· ^ 2)).sum ≤ (Nat.digits b m).length * (b - 1) ^ 2 := by
    have h := List.sum_le_card_nsmul ((Nat.digits b m).map (· ^ 2)) ((b - 1) ^ 2) (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact digit_sq_le b hb hd)
    simpa [nsmul_eq_mul] using h
  calc Ssq b m = ((Nat.digits b m).map (· ^ 2)).sum := rfl
    _ ≤ (Nat.digits b m).length * (b - 1) ^ 2 := hcard
    _ = (Nat.log b m + 1) * (b - 1) ^ 2 := by rw [hlen]

/-- If `(L+1)*(b-1)^2 < b^L` holds for every `L ≥ L0`, then `Ssq b m < m` for every `m ≥ b^L0`. -/
theorem desc_of_growth (b : ℕ) (hb : 2 ≤ b) (L0 : ℕ)
    (hgrow : ∀ L, L0 ≤ L → (L + 1) * (b - 1) ^ 2 < b ^ L) :
    ∀ m, b ^ L0 ≤ m → Ssq b m < m := by
  intro m hm
  have hb1 : 1 < b := by omega
  have hb0 : 0 < b := by omega
  have hm0 : m ≠ 0 := by
    have : 0 < b ^ L0 := Nat.pow_pos hb0
    omega
  have hlog : L0 ≤ Nat.log b m := Nat.le_log_of_pow_le hb1 hm
  have hsq := ssq_le_log b m hb hm0
  have hpow := Nat.pow_log_le_self b hm0
  have hgr := hgrow (Nat.log b m) hlog
  omega

/-- `L + 1 < 2 ^ L` for every `L ≥ 2`. -/
theorem grow_two : ∀ L, 2 ≤ L → L + 1 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih => rw [pow_succ]; nlinarith

/-- `(L + 1) * 9 < 4 ^ L` for every `L ≥ 3`. -/
theorem grow_four : ∀ L, 3 ≤ L → (L + 1) * 9 < 4 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih => rw [pow_succ]; nlinarith

/-- Base `2`: the digit-square sum drops for every `m ≥ 4`. -/
theorem desc_two : ∀ m, 4 ≤ m → Ssq 2 m < m := by
  have hg : ∀ L, 2 ≤ L → (L + 1) * (2 - 1) ^ 2 < 2 ^ L := by
    intro L hL
    simpa using grow_two L hL
  have h := desc_of_growth (b := 2) (by norm_num) 2 hg
  norm_num at h
  exact h

/-- Base `4`: the digit-square sum drops for every `m ≥ 64`. -/
theorem desc_four : ∀ m, 64 ≤ m → Ssq 4 m < m := by
  have hg : ∀ L, 3 ≤ L → (L + 1) * (4 - 1) ^ 2 < 4 ^ L := by
    intro L hL
    simpa using grow_four L hL
  have h := desc_of_growth (b := 4) (by norm_num) 3 hg
  norm_num at h
  exact h

/-! ### 2. Every positive number reaches `1` -/

/-- `Ssq b m ≥ 1` for `m ≥ 1`: the leading base-`b` digit is nonzero. -/
theorem one_le_ssq (b m : ℕ) (hm : 1 ≤ m) : 1 ≤ Ssq b m := by
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits b m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have hlast : 1 ≤ (Nat.digits b m).getLast hne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b hm0)
  have hmem : (Nat.digits b m).getLast hne ^ 2 ∈ (Nat.digits b m).map (· ^ 2) :=
    List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩
  have h1 : 1 ≤ (Nat.digits b m).getLast hne ^ 2 := Nat.one_le_pow _ _ hlast
  have h2 : (Nat.digits b m).getLast hne ^ 2 ≤ Ssq b m := List.le_sum_of_mem hmem
  omega

/-- Finite table for base `2`: every `1 ≤ m < 4` reaches `1` within `4` steps. -/
theorem small_two : ∀ m, m < 4 → 1 ≤ m → ∃ t < 4, (Ssq 2)^[t] m = 1 := by
  decide +kernel

/-- Finite table for base `4`: every `1 ≤ m < 64` reaches `1` within `12` steps. -/
theorem small_four : ∀ m, m < 64 → 1 ≤ m → ∃ t < 12, (Ssq 4)^[t] m = 1 := by
  decide +kernel

/-- Strong induction: if `Ssq b` drops above `B` and the positive values below `B` reach `1`, then
every positive number reaches `1`. -/
theorem reaches_one (b : ℕ) (B : ℕ)
    (hdesc : ∀ m, B ≤ m → Ssq b m < m)
    (hsmall : ∀ m, m < B → 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1) :
    ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases lt_or_ge m B with hmB | hmB
    · exact hsmall m hmB hm
    · have hlt : Ssq b m < m := hdesc m hmB
      obtain ⟨t, ht⟩ := ih (Ssq b m) hlt (one_le_ssq b m hm)
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

/-! ### 3. From "everything reaches `1`" to the single cycle `{1}` -/

/-- If `Ssq b 1 = 1` and every positive `m` reaches `1`, then the only cycle of `Ssq b` is `{1}`. -/
theorem cycles_eq_singleton (b : ℕ) (h1 : Ssq b 1 = 1)
    (hreach : ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1) :
    Cycles b = {({1} : Set ℕ)} := by
  ext O
  constructor
  · rintro ⟨m, ⟨hm1, t, ht1, ht⟩, rfl⟩
    -- `m` is periodic with period `t`, and it reaches `1` after `s` steps
    have hper : ∀ k, (Ssq b)^[t * k] m = m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, ht, ih]
    obtain ⟨s, hs⟩ := hreach m hm1
    have hts : s ≤ t * s := Nat.le_mul_of_pos_left s ht1
    ext x
    constructor
    · -- every `f^[j] m` equals `f^[j + t*s] m`, and the latter is `f^[⋯] 1 = 1`
      rintro ⟨j, rfl⟩
      have hge : s ≤ j + t * s := by omega
      have hshift : (Ssq b)^[j] m = (Ssq b)^[j + t * s] m := by
        rw [Function.iterate_add_apply, hper s]
      have hsplit : (Ssq b)^[j + t * s] m =
          (Ssq b)^[j + t * s - s] ((Ssq b)^[s] m) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
      rw [hshift, hsplit, hs]
      exact Function.iterate_fixed h1 _
    · intro hx
      rw [hx]
      exact ⟨s, hs⟩
  · -- `{1}` itself is the orbit of the periodic point `1`
    intro hO
    rw [hO]
    have hOrb : Orb b 1 = {1} := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact Function.iterate_fixed h1 j
      · intro hx
        have hx1 : x = 1 := by simpa using hx
        rw [hx1]
        exact ⟨0, rfl⟩
    exact ⟨1, ⟨le_rfl, 1, le_rfl, by simpa using h1⟩, hOrb.symm⟩

/-- **A336744, bases 2 and 4**: both have exactly one cycle, the `{1}` cycle. -/
theorem small_bases_only_one_cycle :
    Cycles 2 = ({({1} : Set ℕ)} : Set (Set ℕ)) ∧ Cycles 4 = ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  constructor
  · refine cycles_eq_singleton (b := 2) (by decide) ?_
    refine reaches_one (b := 2) 4 desc_two ?_
    intro m hmB hm
    obtain ⟨t, -, ht⟩ := small_two m hmB hm
    exact ⟨t, ht⟩
  · refine cycles_eq_singleton (b := 4) (by decide) ?_
    refine reaches_one (b := 4) 64 desc_four ?_
    intro m hmB hm
    obtain ⟨t, -, ht⟩ := small_four m hmB hm
    exact ⟨t, ht⟩


/-- Bases `2` and `4` have exactly one cycle: the `H_small` part of the conjecture is proved. -/
theorem small_bases :
    Cycles 2 = ({({1} : Set ℕ)} : Set (Set ℕ)) ∧ Cycles 4 = ({({1} : Set ℕ)} : Set (Set ℕ)) :=
  small_bases_only_one_cycle

/-! ## Assembling `main` -/

/-- The even composite half, from the two step lemmas plus the number-theoretic glue. -/
theorem even_composite_of (b : ℕ) (hb2 : b % 2 = 0) (hb : 6 ≤ b) (hc : ¬ Nat.Prime (b ^ 2 + 1))
    (hrep : ∀ (p m r s c d : ℕ), 1 < p → 1 < m → m % 2 = 1 → p * m = b ^ 2 + 1 →
      p = r ^ 2 + s ^ 2 → m = c ^ 2 + d ^ 2 →
      ∃ u v : ℤ, u ^ 2 + v ^ 2 = (b : ℤ) ^ 2 + 1 ∧
        ¬ (u ^ 2 = (b : ℤ) ^ 2 ∧ v ^ 2 = 1) ∧ ¬ (u ^ 2 = 1 ∧ v ^ 2 = (b : ℤ) ^ 2))
    (hcyc : ∀ u v : ℤ, u ^ 2 + v ^ 2 = (b : ℤ) ^ 2 + 1 →
      ¬ (u ^ 2 = (b : ℤ) ^ 2 ∧ v ^ 2 = 1) → ¬ (u ^ 2 = 1 ∧ v ^ 2 = (b : ℤ) ^ 2) →
      ∃ m : ℕ, m ≠ 1 ∧ PerPt b m) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨p, m, r, s, c, d, hp1, hm1, hm2, hpm, hrs, hcd⟩ := composite_split b hb2 hb hc
  obtain ⟨u, v, huv, h1, h2⟩ := hrep p m r s c d hp1 hm1 hm2 hpm hrs hcd
  exact hcyc u v huv h1 h2

/-- A second cycle contradicts `Cycles b = {{1}}`. -/
theorem not_one_cycle_of_exists (b : ℕ) (h : ∃ m : ℕ, m ≠ 1 ∧ PerPt b m) :
    Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  obtain ⟨m, hm1, hper⟩ := h
  exact not_one_cycle_of_second b m hm1 hper

/-- `main` follows from the even-prime halves `H1`, `H2` and the (proved) odd, small-base and
even-composite halves. -/
theorem main_of (hevenprime : ∀ b : ℕ, b % 2 = 0 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) →
      ∃ m : ℕ, m ≠ 1 ∧ PerPt b m)
    (hevencomp : ∀ b : ℕ, b % 2 = 0 → 6 ≤ b → ¬ Nat.Prime (b ^ 2 + 1) →
      ∃ m : ℕ, m ≠ 1 ∧ PerPt b m) :
    type_of% @OMA.S_oeis_a336744.main := by
  apply Set.ext
  intro b
  change (2 ≤ b ∧ Cycles b = {({1} : Set ℕ)}) ↔ b = 2 ∨ b = 4
  constructor
  · rintro ⟨hb, hc⟩
    rcases Nat.lt_or_ge b 5 with hlt | hge
    · interval_cases b
      · exact Or.inl rfl
      · exact absurd hc (not_one_cycle_of_exists 3 (odd_second_cycle 3 (by decide) (by decide)))
      · exact Or.inr rfl
    · rcases Nat.even_or_odd b with hev | hod
      · have hb2 : b % 2 = 0 := Nat.even_iff.mp hev
        have hb6 : 6 ≤ b := by omega
        by_cases hp : Nat.Prime (b ^ 2 + 1)
        · exact absurd hc (not_one_cycle_of_exists b (hevenprime b hb2 hb6 hp))
        · exact absurd hc (not_one_cycle_of_exists b (hevencomp b hb2 hb6 hp))
      · exact absurd hc (not_one_cycle_of_exists b
          (odd_second_cycle b hb (Nat.odd_iff.mp hod)))
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, small_bases.1⟩
    · exact ⟨by norm_num, small_bases.2⟩

end OMA.R_oeis_a336744_R2
namespace OMA.Swf411W3

/-- If `2 ≤ k` then `(k * y) ^ 2 ≠ 1`, for all `y : ℕ` (read in `ℤ`). -/
lemma sq_mul_ne_one (k y : ℕ) (hk : 2 ≤ k) : (((k * y : ℕ)) : ℤ) ^ 2 ≠ 1 := by
  intro h
  have h1 : (k * y) ^ 2 = 1 := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy
    simp at h1
  · have h2 : 2 ≤ k * y := by
      have h := Nat.mul_le_mul hk (show 1 ≤ y from hy)
      simpa using h
    have h3 : 2 * 2 ≤ (k * y) * (k * y) := Nat.mul_le_mul h2 h2
    rw [pow_two] at h1
    omega

set_option maxHeartbeats 1600000 in
theorem exists_nontrivial_rep (b p m r s c d : ℕ) (hb : 6 ≤ b) (hb2 : b % 2 = 0)
    (hp : 1 < p) (hm : 1 < m) (hm2 : m % 2 = 1) (hn : p * m = b ^ 2 + 1)
    (hr : p = r ^ 2 + s ^ 2) (hc : m = c ^ 2 + d ^ 2) :
    ∃ u v : ℤ, u ^ 2 + v ^ 2 = (b : ℤ) ^ 2 + 1 ∧
      ¬ (u ^ 2 = (b : ℤ) ^ 2 ∧ v ^ 2 = 1) ∧
      ¬ (u ^ 2 = 1 ∧ v ^ 2 = (b : ℤ) ^ 2) := by
  -- ------------------------------------------------------------------ parity bookkeeping
  have hbsq2 : b ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, hb2]
  have hnodd : (b ^ 2 + 1) % 2 = 1 := by omega
  have hpodd : p % 2 = 1 := by
    have h1 : (p % 2) * (m % 2) = p % 2 := by rw [hm2, Nat.mul_one]
    have h2 : (p * m) % 2 = p % 2 := by
      rw [Nat.mul_mod, h1, Nat.mod_eq_of_lt (Nat.mod_lt p (by norm_num))]
    omega
  have hb6 : (6 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hb2ge : (36 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
  -- ------------------------------------------------------- the two Brahmagupta representations
  set U1 : ℤ := (r : ℤ) * (c : ℤ) - (s : ℤ) * (d : ℤ) with hU1
  set V1 : ℤ := (r : ℤ) * (d : ℤ) + (s : ℤ) * (c : ℤ) with hV1
  set U2 : ℤ := (r : ℤ) * (c : ℤ) + (s : ℤ) * (d : ℤ) with hU2
  set V2 : ℤ := (r : ℤ) * (d : ℤ) - (s : ℤ) * (c : ℤ) with hV2
  have hpz : (p : ℤ) = (r : ℤ) ^ 2 + (s : ℤ) ^ 2 := by rw [hr]; push_cast; ring
  have hcz : (m : ℤ) = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  have hnm : ((p * m : ℕ) : ℤ) = ((b ^ 2 + 1 : ℕ) : ℤ) := by rw [hn]
  push_cast at hnm
  have hU1V1 : U1 ^ 2 + V1 ^ 2 = (b : ℤ) ^ 2 + 1 := by
    rw [hU1, hV1, ← hnm, hpz, hcz]; ring
  have hU2V2 : U2 ^ 2 + V2 ^ 2 = (b : ℤ) ^ 2 + 1 := by
    rw [hU2, hV2, ← hnm, hpz, hcz]; ring
  set R : ℤ := (r : ℤ) * (s : ℤ) * (c : ℤ) * (d : ℤ) with hR
  have hU2sq : U2 ^ 2 = U1 ^ 2 + 4 * R := by rw [hU1, hU2, hR]; ring
  have hV2sq : V2 ^ 2 = V1 ^ 2 - 4 * R := by rw [hV1, hV2, hR]; ring
  have hRnn : 0 ≤ R := by rw [hR]; positivity
  -- ------------------------------------------- `Rep1` and `Rep2` cannot both be trivial
  have key : ¬ (((U1 ^ 2 = (b : ℤ) ^ 2 ∧ V1 ^ 2 = 1) ∨ (U1 ^ 2 = 1 ∧ V1 ^ 2 = (b : ℤ) ^ 2)) ∧
      ((U2 ^ 2 = (b : ℤ) ^ 2 ∧ V2 ^ 2 = 1) ∨ (U2 ^ 2 = 1 ∧ V2 ^ 2 = (b : ℤ) ^ 2))) := by
    rintro ⟨h1, h2⟩
    -- in the trivial case one of the two squares of `Rep1` equals `1`
    have hone : U1 ^ 2 = 1 ∨ V1 ^ 2 = 1 := by
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    -- `R ≠ 0`: otherwise one of `r, s, c, d` vanishes and `Rep1` cannot be trivial
    have hRne : R ≠ 0 := by
      intro hR0
      have hcast : ((r * s * c * d : ℕ) : ℤ) = R := by rw [hR]; push_cast; ring
      have hnat0 : r * s * c * d = 0 := by
        have h0 : ((r * s * c * d : ℕ) : ℤ) = 0 := by rw [hcast, hR0]
        exact_mod_cast h0
      have h4 : r = 0 ∨ s = 0 ∨ c = 0 ∨ d = 0 := by
        rcases Nat.mul_eq_zero.mp hnat0 with h | h
        · rcases Nat.mul_eq_zero.mp h with h' | h'
          · rcases Nat.mul_eq_zero.mp h' with h'' | h''
            · exact Or.inl h''
            · exact Or.inr (Or.inl h'')
          · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases h4 with hr0 | hs0 | hc0 | hd0
      · -- `r = 0`: then `p = s^2` with `s ≥ 2`, and `s^2` divides both `U1^2` and `V1^2`
        subst hr0
        have hs : 2 ≤ s := by nlinarith
        have hu : U1 ^ 2 = (((s * d : ℕ)) : ℤ) ^ 2 := by rw [hU1]; push_cast; ring
        have hv : V1 ^ 2 = (((s * c : ℕ)) : ℤ) ^ 2 := by rw [hV1]; push_cast; ring
        rcases hone with h | h
        · exact sq_mul_ne_one s d hs (hu ▸ h)
        · exact sq_mul_ne_one s c hs (hv ▸ h)
      · -- `s = 0`: then `p = r^2` with `r ≥ 2`
        subst hs0
        have hr2 : 2 ≤ r := by nlinarith
        have hu : U1 ^ 2 = (((r * c : ℕ)) : ℤ) ^ 2 := by rw [hU1]; push_cast; ring
        have hv : V1 ^ 2 = (((r * d : ℕ)) : ℤ) ^ 2 := by rw [hV1]; push_cast; ring
        rcases hone with h | h
        · exact sq_mul_ne_one r c hr2 (hu ▸ h)
        · exact sq_mul_ne_one r d hr2 (hv ▸ h)
      · -- `c = 0`: then `m = d^2` with `d ≥ 2`
        subst hc0
        have hd : 2 ≤ d := by nlinarith
        have hu : U1 ^ 2 = (((d * s : ℕ)) : ℤ) ^ 2 := by rw [hU1]; push_cast; ring
        have hv : V1 ^ 2 = (((d * r : ℕ)) : ℤ) ^ 2 := by rw [hV1]; push_cast; ring
        rcases hone with h | h
        · exact sq_mul_ne_one d s hd (hu ▸ h)
        · exact sq_mul_ne_one d r hd (hv ▸ h)
      · -- `d = 0`: then `m = c^2` with `c ≥ 2`
        subst hd0
        have hc2 : 2 ≤ c := by nlinarith
        have hu : U1 ^ 2 = (((c * r : ℕ)) : ℤ) ^ 2 := by rw [hU1]; push_cast; ring
        have hv : V1 ^ 2 = (((c * s : ℕ)) : ℤ) ^ 2 := by rw [hV1]; push_cast; ring
        rcases hone with h | h
        · exact sq_mul_ne_one c r hc2 (hu ▸ h)
        · exact sq_mul_ne_one c s hc2 (hv ▸ h)
    -- case analysis on the triviality alternatives of the two representations
    rcases h1 with ⟨hu1, -⟩ | ⟨hu1, -⟩
    · -- `Rep1 = (b, 1)`: `U2^2 ≥ U1^2 = b^2 ≥ 36`
      rcases h2 with ⟨hu2, -⟩ | ⟨hu2, -⟩
      · exact hRne (by linarith [hU2sq])
      · have hle : U1 ^ 2 ≤ U2 ^ 2 := by linarith [hU2sq, hRnn]
        rw [hu1] at hle
        linarith
    · -- `Rep1 = (1, b)`
      rcases h2 with ⟨-, hv2⟩ | ⟨hu2, -⟩
      · -- the only surviving combination: `(1, b^2)` for `Rep1` and `(b^2, 1)` for `Rep2`
        have hzero : U1 ^ 2 - V2 ^ 2 = 0 := by rw [hu1, hv2]; norm_num
        have hfac : U1 ^ 2 - V2 ^ 2 = ((r : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((c : ℤ) ^ 2 - (d : ℤ) ^ 2) := by
          rw [hU1, hV2]; ring
        rw [hfac] at hzero
        rcases mul_eq_zero.mp hzero with h | h
        · have hnat : r ^ 2 = s ^ 2 := by
            have hz : (r : ℤ) ^ 2 = (s : ℤ) ^ 2 := by linarith
            exact_mod_cast hz
          have hp2 : p = r ^ 2 + r ^ 2 := by rw [hr, hnat]
          omega
        · have hnat : c ^ 2 = d ^ 2 := by
            have hz : (c : ℤ) ^ 2 = (d : ℤ) ^ 2 := by linarith
            exact_mod_cast hz
          have hm2' : m = c ^ 2 + c ^ 2 := by rw [hc, hnat]
          omega
      · exact hRne (by linarith [hU2sq])
  -- ----------------------------------------------------------------- pick the good witness
  by_cases h1 : (U1 ^ 2 = (b : ℤ) ^ 2 ∧ V1 ^ 2 = 1) ∨ (U1 ^ 2 = 1 ∧ V1 ^ 2 = (b : ℤ) ^ 2)
  · refine ⟨U2, V2, hU2V2, ?_, ?_⟩
    · intro h; exact key ⟨h1, Or.inl h⟩
    · intro h; exact key ⟨h1, Or.inr h⟩
  · refine ⟨U1, V1, hU1V1, ?_, ?_⟩
    · intro h; exact h1 (Or.inl h)
    · intro h; exact h1 (Or.inr h)

end OMA.Swf411W3

namespace OMA.Swf411W4

open OMA.S_oeis_a336744

/-- The digit-square sum of a two-digit number is the sum of the squares of the two digits. -/
theorem ssq_mul_add (b x y : ℕ) (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    Ssq b (x * b + y) = x ^ 2 + y ^ 2 := by
  unfold Ssq
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    rcases eq_or_ne y 0 with hy0 | hy0
    · subst hy0
      simp
    · rw [Nat.zero_mul, Nat.zero_add, Nat.digits_of_lt b y hy0 hy]
      simp
  · have hb1 : 1 < b := by omega
    have hm : x * b + y ≠ 0 := by
      have hpos : 0 < x * b := Nat.mul_pos (Nat.pos_of_ne_zero hx0) (by omega)
      omega
    have hmod : (x * b + y) % b = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have hdiv : (x * b + y) / b = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right y x (by omega),
        Nat.div_eq_of_lt hy, Nat.zero_add]
    rw [Nat.digits_eq_cons_digits_div hb1 hm, hmod, hdiv,
      Nat.digits_of_lt b x hx0 hx]
    simp
    omega

/-- A two-digit fixed point other than `(0, 1)` gives a cycle different from the `{1}` cycle. -/
theorem cycles_ne_singleton (b x y : ℕ) (hb : 2 ≤ b) (hx : x < b) (hy1 : 1 ≤ y) (hy : y < b)
    (hfix : x * b + y = x ^ 2 + y ^ 2) (hne : ¬ (x = 0 ∧ y = 1)) :
    Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  have hS : Ssq b (x * b + y) = x * b + y := by
    rw [ssq_mul_add b x y hb hx hy, hfix]
  have hmpos : 1 ≤ x * b + y := by
    rcases Nat.eq_zero_or_pos x with h | h
    · have hy1' : 1 ≤ y := hy1
      subst h
      omega
    · have hpos : 0 < x * b := Nat.mul_pos h (by omega)
      omega
  have hper : PerPt b (x * b + y) :=
    ⟨hmpos, 1, le_refl 1, by simpa using hS⟩
  have hmem : Orb b (x * b + y) ∈ Cycles b := ⟨x * b + y, hper, rfl⟩
  intro hcyc
  rw [hcyc] at hmem
  have horb : Orb b (x * b + y) = ({1} : Set ℕ) := by simpa using hmem
  have hmem1 : x * b + y ∈ Orb b (x * b + y) := ⟨0, rfl⟩
  have hm1 : x * b + y = 1 := by
    rw [horb] at hmem1
    simpa using hmem1
  have hx0 : x = 0 := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exact h
    · have : b ≤ x * b := by
        calc b = 1 * b := by ring
          _ ≤ x * b := Nat.mul_le_mul_right b h
      omega
  exact hne ⟨hx0, by omega⟩

/-- Parity helper: if `u` is even and `u ^ 2 + v ^ 2` is odd then `v` is odd. -/
theorem odd_of_even_of_odd_sum (u v : ℤ) (hu : Even u) (h : Odd (u ^ 2 + v ^ 2)) : Odd v := by
  have hu2 : Even (u ^ 2) := by
    rw [Int.even_pow]
    exact ⟨hu, by norm_num⟩
  have hv2 : Odd (v ^ 2) := by
    have := h.sub_even hu2
    simpa [add_sub_cancel_left] using this
  rcases Int.odd_pow.mp hv2 with h' | h'
  · exact h'
  · exact absurd h' (by norm_num)

/-- Parity helper: if `u` is odd and `u ^ 2 + v ^ 2` is odd then `v` is even. -/
theorem even_of_odd_of_odd_sum (u v : ℤ) (hu : Odd u) (h : Odd (u ^ 2 + v ^ 2)) : Even v := by
  have hu2 : Odd (u ^ 2) := hu.pow
  have hv2 : Even (v ^ 2) := by
    have := h.sub_odd hu2
    simpa [add_sub_cancel_left] using this
  exact (Int.even_pow.mp hv2).1

/-- The arithmetic core: an even `u`, a nonnegative odd `v` and the nontriviality of the
representation produce a two-digit fixed point other than `(0, 1)`, hence a second cycle. -/
theorem key (b : ℕ) (hb : 3 ≤ b) (u v : ℤ) (hbE : Even (b : ℤ)) (huE : Even u)
    (hvnn : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = (b : ℤ) ^ 2 + 1)
    (h1 : ¬ (u ^ 2 = (b : ℤ) ^ 2 ∧ v ^ 2 = 1)) :
    Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  have hb3Z : (3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hbZ : (0 : ℤ) < (b : ℤ) := by linarith
  have hb2Z : (2 : ℤ) ≤ (b : ℤ) := by linarith
  -- parity: `b ^ 2` is even, so `b ^ 2 + 1` and hence `u ^ 2 + v ^ 2` is odd
  have hb2E : Even ((b : ℤ) ^ 2) := by
    rw [Int.even_pow]
    exact ⟨hbE, by norm_num⟩
  have hOdd : Odd ((b : ℤ) ^ 2 + 1) := hb2E.add_one
  have hvO : Odd v := by
    refine odd_of_even_of_odd_sum u v huE ?_
    rw [huv]
    exact hOdd
  -- extract witnesses
  obtain ⟨a, rfl⟩ : ∃ a, u = a + a := huE
  obtain ⟨d, rfl⟩ : ∃ d, v = 2 * d + 1 := hvO
  obtain ⟨c, hc⟩ : ∃ c, (b : ℤ) = c + c := hbE
  -- the two digits, as integers
  have hvnn' : (0 : ℤ) ≤ 2 * d + 1 := by linarith
  have hXu : (a + a) + (b : ℤ) = 2 * (a + c) := by linarith
  have hYv : (2 * d + 1) + 1 = 2 * (d + 1) := by ring
  have hY1 : (1 : ℤ) ≤ d + 1 := by linarith
  have hv1 : (1 : ℤ) ≤ 2 * d + 1 := by linarith
  have hv2ge : (1 : ℤ) ≤ (2 * d + 1) ^ 2 := by nlinarith [sq_nonneg (2 * d + 1 - 1)]
  -- the fixed point equation: `4 * (x ^ 2 + y ^ 2) = 4 * (x * b + y)`
  have hkey : 4 * (a ^ 2 + d ^ 2 + d) = (b : ℤ) ^ 2 := by nlinarith [huv]
  have hc2 : c ^ 2 = a ^ 2 + d ^ 2 + d := by
    have hb2' : (b : ℤ) ^ 2 = 4 * c ^ 2 := by rw [hc]; ring
    nlinarith [hkey, hb2']
  have hfixZ : (a + c) * (b : ℤ) + (d + 1) = (a + c) ^ 2 + (d + 1) ^ 2 := by
    have hstep : (a + c) * (b : ℤ) = 2 * (a + c) * c := by rw [hc]; ring
    rw [hstep]
    nlinarith [hc2]
  -- `u ≠ 0`: `b ^ 2 + 1` is not a perfect square
  have hu_ne : a + a ≠ 0 := by
    intro h0
    have h0' : (a + a) ^ 2 = 0 := by rw [h0]; ring
    have hv2 : (2 * d + 1) ^ 2 = (b : ℤ) ^ 2 + 1 := by nlinarith [huv, h0']
    have hun : (b : ℤ) ^ 2 < (2 * d + 1) ^ 2 := by nlinarith [hv2]
    have hb_lt_v : (b : ℤ) < 2 * d + 1 := by
      have h := sq_lt_sq.mp hun
      rwa [abs_of_pos hbZ, abs_of_nonneg hvnn'] at h
    have hup : (2 * d + 1) ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith [hv2, hbZ]
    have hv_lt : 2 * d + 1 < (b : ℤ) + 1 := by
      have h := sq_lt_sq.mp hup
      rwa [abs_of_nonneg hvnn', abs_of_pos (by linarith : (0 : ℤ) < (b : ℤ) + 1)] at h
    omega
  have hu2ge : (1 : ℤ) ≤ (a + a) ^ 2 := by
    have h : (0 : ℤ) < (a + a) ^ 2 := sq_pos_of_ne_zero hu_ne
    linarith
  -- bounds on the first digit
  have hu2le : (a + a) ^ 2 ≤ (b : ℤ) ^ 2 := by nlinarith [huv, hv2ge]
  have hu2ne : (a + a) ^ 2 ≠ (b : ℤ) ^ 2 := by
    intro h
    refine h1 ⟨h, ?_⟩
    nlinarith [huv, h]
  have hu2lt : (a + a) ^ 2 < (b : ℤ) ^ 2 := lt_of_le_of_ne hu2le hu2ne
  have hbounds : -(b : ℤ) < a + a ∧ a + a < (b : ℤ) := abs_lt_of_sq_lt_sq' hu2lt (le_of_lt hbZ)
  have hX0 : (0 : ℤ) < a + c := by linarith [hXu, hbounds.1]
  have hXb : a + c < (b : ℤ) := by linarith [hXu, hbounds.2]
  -- bounds on the second digit
  have hv2le : (2 * d + 1) ^ 2 ≤ (b : ℤ) ^ 2 := by nlinarith [huv, hu2ge]
  have hvb : 2 * d + 1 ≤ (b : ℤ) := by
    have h := sq_le_sq.mp hv2le
    rwa [abs_of_nonneg hvnn', abs_of_pos hbZ] at h
  have hYb : d + 1 < (b : ℤ) := by linarith [hYv, hvb, hb3Z]
  -- the two digits are not `(0, 1)`
  have hne : ¬ (a + c = 0 ∧ d + 1 = 1) := by
    rintro ⟨h0, h1'⟩
    refine h1 ⟨?_, ?_⟩
    · have hu_eq : a + a = -(b : ℤ) := by linarith
      show (a + a) ^ 2 = (b : ℤ) ^ 2
      rw [hu_eq]; ring
    · have hv_eq : 2 * d + 1 = 1 := by linarith
      show (2 * d + 1) ^ 2 = 1
      rw [hv_eq]; norm_num
  -- convert back to natural numbers
  have hx0 : (0 : ℤ) ≤ a + c := le_of_lt hX0
  have hy0 : (0 : ℤ) ≤ d + 1 := by linarith
  have hxcast : (((a + c).toNat : ℕ) : ℤ) = a + c := Int.toNat_of_nonneg hx0
  have hycast : (((d + 1).toNat : ℕ) : ℤ) = d + 1 := Int.toNat_of_nonneg hy0
  refine cycles_ne_singleton b ((a + c).toNat) ((d + 1).toNat) (by omega) ?_ ?_ ?_ ?_ ?_
  · have : (((a + c).toNat : ℕ) : ℤ) < (b : ℤ) := by rw [hxcast]; exact hXb
    exact_mod_cast this
  · have : (1 : ℤ) ≤ (((d + 1).toNat : ℕ) : ℤ) := by rw [hycast]; exact hY1
    exact_mod_cast this
  · have : (((d + 1).toNat : ℕ) : ℤ) < (b : ℤ) := by rw [hycast]; exact hYb
    exact_mod_cast this
  · have hcast : ((((a + c).toNat) * b + ((d + 1).toNat) : ℕ) : ℤ) =
        ((((a + c).toNat) ^ 2 + ((d + 1).toNat) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [hxcast, hycast]
      exact hfixZ
    exact Nat.cast_injective hcast
  · rintro ⟨hx', hy'⟩
    refine hne ⟨?_, ?_⟩
    · have : ((((a + c).toNat : ℕ)) : ℤ) = 0 := by rw [hx']; norm_num
      rw [← hxcast]
      exact this
    · have : ((((d + 1).toNat : ℕ)) : ℤ) = 1 := by rw [hy']; norm_num
      rw [← hycast]
      exact this

/-- A336744: a nontrivial representation of `b ^ 2 + 1` as a sum of two squares, for even `b ≥ 3`,
yields a cycle of the digit-square-sum map other than `{1}`. -/
theorem second_cycle_of_nontrivial_rep (b : ℕ) (hb : 3 ≤ b) (hb2 : b % 2 = 0) (u v : ℤ)
    (huv : u ^ 2 + v ^ 2 = (b : ℤ) ^ 2 + 1)
    (h1 : ¬ (u ^ 2 = (b : ℤ) ^ 2 ∧ v ^ 2 = 1))
    (h2 : ¬ (u ^ 2 = 1 ∧ v ^ 2 = (b : ℤ) ^ 2)) :
    Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ)) := by
  have hbE : Even (b : ℤ) := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hb2
    exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
  have hb2E : Even ((b : ℤ) ^ 2) := by
    rw [Int.even_pow]
    exact ⟨hbE, by norm_num⟩
  have hOdd : Odd ((b : ℤ) ^ 2 + 1) := hb2E.add_one
  rcases Int.even_or_odd u with huE | huO
  · -- `u` is even: use `|v|`
    refine key b hb u |v| hbE huE (abs_nonneg v) ?_ ?_
    · rw [sq_abs]; exact huv
    · rw [sq_abs]; exact h1
  · -- `u` is odd, so `v` is even: swap the roles of `u` and `v`
    have hvE : Even v := by
      refine even_of_odd_of_odd_sum u v huO ?_
      rw [huv]
      exact hOdd
    refine key b hb v |u| hbE hvE (abs_nonneg u) ?_ ?_
    · rw [sq_abs]
      linarith
    · rw [sq_abs]
      rintro ⟨hvb, hubs⟩
      exact h2 ⟨hubs, hvb⟩

end OMA.Swf411W4

/-! ## The composite half of the even case, proved

`composite_split` factors a composite `b ^ 2 + 1` into `p * m` with `p`, `m` sums of two squares;
Brahmagupta composition (`exists_nontrivial_rep`) turns that into a *nontrivial* representation of
`b ^ 2 + 1`, and any such representation gives the two-digit fixed point `x = (u+b)/2`,
`y = (v+1)/2` (`second_cycle_of_nontrivial_rep`). -/

namespace OMA.R_oeis_a336744_R2

open OMA.S_oeis_a336744

/-- Contrapositive bookkeeping: if `Cycles b` is more than the `{1}` cycle, some periodic point is
not `1`. -/
theorem exists_of_ne_singleton (b : ℕ) (hb : 2 ≤ b)
    (h : Cycles b ≠ ({({1} : Set ℕ)} : Set (Set ℕ))) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hS1 : Ssq b 1 = 1 := by
    unfold Ssq
    rw [Nat.digits_of_lt b 1 (by norm_num) (by omega)]
    rfl
  have hper1 : PerPt b 1 := ⟨le_rfl, 1, le_rfl, by simpa using hS1⟩
  have hOrb1 : Orb b 1 = ({1} : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Function.iterate_fixed hS1 j
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨0, rfl⟩
  by_contra hcon
  apply h
  ext O
  constructor
  · rintro ⟨m, hper, rfl⟩
    have hm1 : m = 1 := by
      by_contra hmn
      exact hcon ⟨m, hmn, hper⟩
    subst hm1
    exact hOrb1
  · intro hO
    rw [hO]
    exact ⟨1, hper1, hOrb1.symm⟩

/-- The even composite half of `main`, from the number-theoretic glue and the two composition
lemmas. -/
theorem even_composite : ∀ b : ℕ, b % 2 = 0 → 6 ≤ b → ¬ Nat.Prime (b ^ 2 + 1) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  intro b hb2 hb6 hc
  refine even_composite_of b hb2 hb6 hc ?_ ?_
  · intro p m r s c d hp hm hm2 hpm hrs hcd
    exact OMA.Swf411W3.exists_nontrivial_rep b p m r s c d hb6 hb2 hp hm hm2 hpm hrs hcd
  · intro u v huv h1 h2
    exact exists_of_ne_singleton b (by omega)
      (OMA.Swf411W4.second_cycle_of_nontrivial_rep b (by omega) hb2 u v huv h1 h2)

/-- The two even-prime halves together cover every even base `b ≥ 6` with `b ^ 2 + 1` prime. -/
theorem evenprime_of (h1 : H1) (h2 : H2) :
    ∀ b : ℕ, b % 2 = 0 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  intro b hb2 hb6 hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = 2 * k := ⟨b / 2, by omega⟩
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h4 : b % 4 = 0 := by omega
    exact h2 b hb2 h4 hb6 hp
  · have h4 : b % 4 = 2 := by omega
    exact h1 b hb2 h4 hb6 hp

/-- **A336744, reduction R2**: the conjecture follows from the two even-prime steps `H1`, `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336744.main := fun h1 h2 =>
  main_of (evenprime_of h1 h2) even_composite

end OMA.R_oeis_a336744_R2
