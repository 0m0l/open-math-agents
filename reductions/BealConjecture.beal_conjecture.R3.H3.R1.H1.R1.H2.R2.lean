import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

/-!
Complete Diagonal Fermat Reduction of `BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2`:
Unconditional Elimination of `k = 5` (Dirichlet-Legendre 1825 `FermatLastTheoremFor 5` in `ℤ[φ]`),
Pushing Case II to `11 ≤ k` (`2048 ∣ a + b` on `Even s`), Cyclotomic `2 * k ∣ q - 1` Support,
Chebyshev Height Bounds, and Zero-`set_option` Sophie Germain / Legendre Case I Elimination
for All Six Multipliers `m ∈ {2, 4, 8, 10, 14, 16}` (Pushing Case I to `197 ≤ k`).

Proves unconditionally in `main` from `a + b = s ^ k` and `(a ^ k + b ^ k) / (a + b) = t ^ k`
(`k.Prime`, `Odd k`, `k ≠ 3`, `k ≠ 7`, `¬ k ∣ a + b`, `2 ≤ t`):
1. **Unconditional `k = 5` elimination (`FermatLastTheoremFor 5`):** Complete self-contained
   Dirichlet-Legendre (1825) descent in `ℤ[φ]` encapsulated inside `golden_pow5_coords` (zero
   top-level `structure`/`def`/`instance`), raising the prime floor from `5 ≤ k` to **`11 ≤ k`**.
2. Full coprimality `a.Coprime s`, `b.Coprime s`, `s.Coprime t`, `¬ k ∣ s`, `¬ k ∣ t`,
   cyclotomic prime support `∀ q.Prime ∣ t → 2 * k ∣ q - 1`, `t % (2 * k) = 1`, `Odd t`,
   `2 * k + 1 ≤ t < s ^ (k - 1)`, and Chebyshev bound `(s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k`.
3. Sharpened 2-adic parity dichotomy: either `Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b`,
   or `Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b))`.
4. Full zero-`set_option` Sophie Germain / Legendre Case I elimination (`m ∈ {2, 4, 8, 10, 14, 16}`)
   pushing Case I to `197 ≤ k`, splitting cleanly into:
   * `H1`: Case II (`k ∣ a ∨ k ∣ b`) with **`11 ≤ k`** and all arithmetic, cyclotomic, height,
     and sharpened `2048 ∣ a + b` 2-adic bounds.
   * `H2`: Case I (`¬ k ∣ a ∧ ¬ k ∣ b`) with **`197 ≤ k`**, all six SG non-primality exclusions,
     and all arithmetic, cyclotomic, height, and sharpened `2048 ∣ a + b` 2-adic bounds.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2

/-- Case II diagonal Fermat residual (`k ∣ a ∨ k ∣ b`) pushed to prime `11 ≤ k` (`k = 5`
unconditionally eliminated in `main` via Dirichlet-Legendre 1825 `FermatLastTheoremFor 5`), with
`a + b = s ^ k`, `¬ k ∣ a + b`, full coprimality, cyclotomic `2 * k ∣ q - 1` support,
`t % (2 * k) = 1`, `2 * k + 1 ≤ t < s ^ (k - 1)`, Chebyshev height bound, and sharpened
`2048 ∣ a + b` 2-adic parity dichotomy. -/
def H1 : Prop :=
  ∀ a b k s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 11 ≤ k →
    ¬ k ∣ a + b → (k ∣ a ∨ k ∣ b) → 2 ≤ s → 2 * k + 1 ≤ t → Odd t → t % (2 * k) = 1 →
    a.Coprime s → b.Coprime s → s.Coprime t → ¬ k ∣ s → ¬ k ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = s ^ k → (a ^ k + b ^ k) / (a + b) ≠ t ^ k

/-- Case I diagonal Fermat residual (`¬ k ∣ a ∧ ¬ k ∣ b`) pushed to `197 ≤ k` with all six
Sophie Germain / Legendre non-primality exclusions (`m ∈ {2, 4, 8, 10, 14, 16}`), full
coprimality, cyclotomic `2 * k ∣ q - 1` support, `t % (2 * k) = 1`, `2 * k + 1 ≤ t < s ^ (k - 1)`,
Chebyshev height bound, and sharpened `2048 ∣ a + b` 2-adic parity dichotomy. -/
def H2 : Prop :=
  ∀ a b k s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 197 ≤ k →
    ¬ k ∣ a + b → ¬ k ∣ a → ¬ k ∣ b →
    ¬ (2 * k + 1).Prime → ¬ (4 * k + 1).Prime → ¬ (8 * k + 1).Prime →
    ¬ (10 * k + 1).Prime → ¬ (14 * k + 1).Prime → ¬ (16 * k + 1).Prime →
    2 ≤ s → 2 * k + 1 ≤ t → Odd t → t % (2 * k) = 1 →
    a.Coprime s → b.Coprime s → s.Coprime t → ¬ k ∣ s → ¬ k ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = s ^ k → (a ^ k + b ^ k) / (a + b) ≠ t ^ k

section Helpers

private theorem sq_eq_five_mul_sq_zero : ∀ n : ℕ, ∀ u v : ℤ,
    v.natAbs = n → u ^ 2 = 5 * v ^ 2 → v = 0 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih u v hvn heq
  by_cases hv : v = 0
  · exact hv
  · exfalso
    have h5u2 : (5 : ℤ) ∣ u ^ 2 := ⟨v ^ 2, heq⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h5u : (5 : ℤ) ∣ u := hp5.dvd_of_dvd_pow h5u2
    obtain ⟨u', rfl⟩ := h5u
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      refine ⟨u' ^ 2, ?_⟩
      have h1 : 5 * v ^ 2 = 5 * (5 * u' ^ 2) := by linear_combination -heq
      linarith only [h1]
    have h5v : (5 : ℤ) ∣ v := hp5.dvd_of_dvd_pow h5v2
    obtain ⟨v', rfl⟩ := h5v
    have heq' : u' ^ 2 = 5 * v' ^ 2 := by
      have h1 : 25 * u' ^ 2 = 25 * (5 * v' ^ 2) := by linear_combination heq
      linarith only [h1]
    have hlt : v'.natAbs < n := by
      have hpos : 0 < v'.natAbs := by
        apply Int.natAbs_pos.mpr
        intro h0; exact hv (by rw [h0]; ring)
      have hmul : (5 * v').natAbs = 5 * v'.natAbs := by
        rw [Int.natAbs_mul]; rfl
      omega
    have hv'0 : v' = 0 := ih v'.natAbs hlt u' v' rfl heq'
    exact hv (by rw [hv'0]; ring)

private theorem golden_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 + a * b - b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hn
    have hsq : (2 * a + b) ^ 2 = 5 * b ^ 2 := by linear_combination 4 * hn
    have hb : b = 0 := sq_eq_five_mul_sq_zero b.natAbs (2 * a + b) b rfl hsq
    rw [hb] at hn
    exact ⟨by nlinarith only [hn], hb⟩
  · rintro ⟨rfl, rfl⟩; ring

private theorem golden_rounded_bound (a : ℤ) (m : ℕ) (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * (a - (m : ℤ) * a.bdiv m) ∧ 2 * (a - (m : ℤ) * a.bdiv m) ≤ (m : ℤ) := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  omega

private theorem golden_division {a1 b1 a2 b2 : ℤ} (hy : ¬ (a2 = 0 ∧ b2 = 0)) :
    ∃ q1 q2 : ℤ,
      ((a1 - (a2 * q1 + b2 * q2)) ^ 2 +
        (a1 - (a2 * q1 + b2 * q2)) * (b1 - (a2 * q2 + b2 * q1 + b2 * q2)) -
        (b1 - (a2 * q2 + b2 * q1 + b2 * q2)) ^ 2).natAbs <
      (a2 ^ 2 + a2 * b2 - b2 ^ 2).natAbs := by
  set ny : ℤ := a2 ^ 2 + a2 * b2 - b2 ^ 2
  have hyn : ny ≠ 0 := mt (golden_norm_eq_zero_iff a2 b2).mp hy
  set m : ℕ := ny.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hyn
  let s : ℤ := if 0 < ny then 1 else -1
  have hsy : ny * s = (m : ℤ) := by
    dsimp only [s, m]
    rcases Int.natAbs_eq ny with h | h <;> split_ifs <;> omega
  set ea : ℤ := a1 * (a2 + b2) + b1 * (-b2)
  set eb : ℤ := a1 * (-b2) + b1 * a2
  let q1 : ℤ := s * ea.bdiv m
  let q2 : ℤ := s * eb.bdiv m
  refine ⟨q1, q2, ?_⟩
  set da : ℤ := a1 - (a2 * q1 + b2 * q2)
  set db : ℤ := b1 - (a2 * q2 + b2 * q1 + b2 * q2)
  set ra : ℤ := ea - (m : ℤ) * ea.bdiv m
  set rb : ℤ := eb - (m : ℤ) * eb.bdiv m
  have hra : da * (a2 + b2) - db * b2 = ra := by
    have hq1 : ny * q1 = (m : ℤ) * ea.bdiv m := by
      dsimp only [q1]; linear_combination ea.bdiv m * hsy
    dsimp only [da, db, ea, ra, ny] at hq1 ⊢
    linear_combination -hq1
  have hrb : db * a2 - da * b2 = rb := by
    have hq2 : ny * q2 = (m : ℤ) * eb.bdiv m := by
      dsimp only [q2]; linear_combination eb.bdiv m * hsy
    dsimp only [da, db, eb, rb, ny] at hq2 ⊢
    linear_combination -hq2
  have hmul : (da ^ 2 + da * db - db ^ 2) * ny = ra ^ 2 + ra * rb - rb ^ 2 := by
    rw [← hra, ← hrb]
    dsimp only [ny]
    ring
  obtain ⟨ha_lo, ha_hi⟩ := golden_rounded_bound ea m hm_pos
  obtain ⟨hb_lo, hb_hi⟩ := golden_rounded_bound eb m hm_pos
  change -(m : ℤ) ≤ 2 * ra at ha_lo
  change 2 * ra ≤ (m : ℤ) at ha_hi
  change -(m : ℤ) ≤ 2 * rb at hb_lo
  change 2 * rb ≤ (m : ℤ) at hb_hi
  set rn : ℤ := ra ^ 2 + ra * rb - rb ^ 2
  have hup : 16 * rn ≤ 9 * (m : ℤ) ^ 2 := by
    have h1 : 16 * rn = (4 * ra + 2 * rb) ^ 2 - 5 * (2 * rb) ^ 2 := by dsimp only [rn]; ring
    have h2 : (4 * ra + 2 * rb) ^ 2 ≤ (3 * (m : ℤ)) ^ 2 := by
      nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
    nlinarith only [h1, h2, sq_nonneg (2 * rb)]
  have hlo : -16 * rn ≤ 9 * (m : ℤ) ^ 2 := by
    have h1 : -16 * rn = (4 * rb - 2 * ra) ^ 2 - 5 * (2 * ra) ^ 2 := by dsimp only [rn]; ring
    have h2 : (4 * rb - 2 * ra) ^ 2 ≤ (3 * (m : ℤ)) ^ 2 := by
      nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
    nlinarith only [h1, h2, sq_nonneg (2 * ra)]
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have hr_lt : rn.natAbs < m * m := by
    have h1 : (rn.natAbs : ℤ) < (m : ℤ) ^ 2 := by
      rcases Int.natAbs_eq rn with h | h <;> nlinarith only [h, hup, hlo, hm2_pos]
    have h2 : (rn.natAbs : ℤ) < ((m * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; nlinarith only [h1]
    exact Int.ofNat_lt.mp h2
  have hmul_abs : (da ^ 2 + da * db - db ^ 2).natAbs * m = rn.natAbs := by
    have h1 := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at h1
    exact h1
  exact Nat.lt_of_mul_lt_mul_right (hmul_abs.symm ▸ hr_lt)

private theorem golden_pow5_coords {a0 b0 d M N K : ℤ}
    (hnorm : a0 ^ 2 + a0 * b0 - b0 ^ 2 = d ^ 5)
    (hM : 2 * a0 + b0 = M) (hN : 5 * b0 = N)
    (hbez : ∃ s t : ℤ, s * M + t * N = K)
    (hcop : IsCoprime d K)
    (h5b : (5 : ℤ) ∣ b0) (h5a : ¬ (5 : ℤ) ∣ a0) :
    ∃ r s n : ℤ,
      16 * (2 * a0 + b0) =
        (2 * r + s) * ((2 * r + s) ^ 4 + 50 * (2 * r + s) ^ 2 * s ^ 2 + 125 * s ^ 4) ∧
      16 * b0 =
        5 * s * ((2 * r + s) ^ 4 + 10 * (2 * r + s) ^ 2 * s ^ 2 + 5 * s ^ 4) ∧
      4 * n = (2 * r + s) ^ 2 - 5 * s ^ 2 ∧
      n ^ 5 = d ^ 5 := by
  let : Zero (PLift (ℤ × ℤ)) := ⟨PLift.up (0, 0)⟩
  let : One (PLift (ℤ × ℤ)) := ⟨PLift.up (1, 0)⟩
  let : Add (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 + y.down.1, x.down.2 + y.down.2)⟩
  let : Neg (PLift (ℤ × ℤ)) :=
    ⟨fun x => PLift.up (-x.down.1, -x.down.2)⟩
  let : Mul (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 * y.down.1 + x.down.2 * y.down.2,
      x.down.1 * y.down.2 + x.down.2 * y.down.1 + x.down.2 * y.down.2)⟩
  have hext : ∀ {x y : PLift (ℤ × ℤ)}, x.down.1 = y.down.1 → x.down.2 = y.down.2 → x = y := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ h1 h2
    dsimp only at h1 h2
    rw [h1, h2]
  have h0a : ((0 : PLift (ℤ × ℤ))).down.1 = 0 := rfl
  have h0b : ((0 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have h1a : ((1 : PLift (ℤ × ℤ))).down.1 = 1 := rfl
  have h1b : ((1 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have hadda : ∀ x y : PLift (ℤ × ℤ), (x + y).down.1 = x.down.1 + y.down.1 := fun _ _ => rfl
  have haddb : ∀ x y : PLift (ℤ × ℤ), (x + y).down.2 = x.down.2 + y.down.2 := fun _ _ => rfl
  have hnega : ∀ x : PLift (ℤ × ℤ), (-x).down.1 = -x.down.1 := fun _ => rfl
  have hnegb : ∀ x : PLift (ℤ × ℤ), (-x).down.2 = -x.down.2 := fun _ => rfl
  have hmula : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.1 = x.down.1 * y.down.1 + x.down.2 * y.down.2 := fun _ _ => rfl
  have hmulb : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.2 = x.down.1 * y.down.2 + x.down.2 * y.down.1 + x.down.2 * y.down.2 :=
    fun _ _ => rfl
  let : CommRing (PLift (ℤ × ℤ)) := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun x y z => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    zero_add := fun x =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    add_zero := fun x =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    neg_add_cancel := fun x =>
      hext (by simp only [hadda, hnega, h0a]; ring) (by simp only [haddb, hnegb, h0b]; ring)
    add_comm := fun x y => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    left_distrib := fun x y z =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    right_distrib := fun x y z =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    zero_mul := fun x =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_zero := fun x =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_assoc := fun x y z =>
      hext (by simp only [hmula, hmulb]; ring) (by simp only [hmula, hmulb]; ring)
    one_mul := fun x =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_one := fun x =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_comm := fun x y => hext (by simp only [hmula]; ring) (by simp only [hmulb]; ring)
  }
  let : Nontrivial (PLift (ℤ × ℤ)) :=
    ⟨⟨0, 1, fun h => by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) h
      rw [h0a, h1a] at h1
      norm_num at h1⟩⟩
  have hsuba : ∀ x y : PLift (ℤ × ℤ), (x - y).down.1 = x.down.1 - y.down.1 := fun x y => by
    rw [sub_eq_add_neg, hadda, hnega]; ring
  have hsubb : ∀ x y : PLift (ℤ × ℤ), (x - y).down.2 = x.down.2 - y.down.2 := fun x y => by
    rw [sub_eq_add_neg, haddb, hnegb]; ring
  have hint : ∀ k : ℤ, (k : PLift (ℤ × ℤ)) = PLift.up (k, 0) := fun k => by
    refine Int.induction_on k ?_ ?_ ?_
    · rw [Int.cast_zero]; rfl
    · intro i ih
      rw [Int.cast_add, Int.cast_one, ih]
      exact hext (by rw [hadda, h1a]) (by rw [haddb, h1b]; ring)
    · intro i ih
      rw [Int.cast_sub, Int.cast_one, ih]
      exact hext (by rw [hsuba, h1a]) (by rw [hsubb, h1b]; ring)
  let conj (x : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) := PLift.up (x.down.1 + x.down.2, -x.down.2)
  let norm (x : PLift (ℤ × ℤ)) : ℤ := x.down.1 ^ 2 + x.down.1 * x.down.2 - x.down.2 ^ 2
  have hnorm_one : norm 1 = 1 := by dsimp only [norm]; rw [h1a, h1b]; ring
  have hnorm_mul : ∀ x y : PLift (ℤ × ℤ), norm (x * y) = norm x * norm y := fun x y => by
    dsimp only [norm]; rw [hmula, hmulb]; ring
  have hnorm_conj : ∀ x : PLift (ℤ × ℤ), (norm x : PLift (ℤ × ℤ)) = x * conj x := fun x => by
    rw [hint]
    exact hext (by rw [hmula]; dsimp only [norm, conj]; ring)
      (by rw [hmulb]; dsimp only [conj]; ring)
  have hnorm_zero : ∀ x : PLift (ℤ × ℤ), norm x = 0 ↔ x = 0 := fun x => by
    constructor
    · intro hn
      obtain ⟨ha, hb⟩ := (golden_norm_eq_zero_iff x.down.1 x.down.2).mp hn
      exact hext ha hb
    · intro hx; rw [hx]; dsimp only [norm]; rw [h0a, h0b]; ring
  have hdiv : ∀ x y : PLift (ℤ × ℤ), y ≠ 0 →
      ∃ q : PLift (ℤ × ℤ), (norm (x - y * q)).natAbs < (norm y).natAbs := by
    intro x y hy
    have hyn : ¬ (y.down.1 = 0 ∧ y.down.2 = 0) := fun ⟨h1, h2⟩ => hy (hext h1 h2)
    obtain ⟨q1, q2, hlt⟩ := golden_division (a1 := x.down.1) (b1 := x.down.2) hyn
    refine ⟨PLift.up (q1, q2), ?_⟩
    have h1 : (x - y * PLift.up (q1, q2)).down.1 = x.down.1 - (y.down.1 * q1 + y.down.2 * q2) := by
      rw [hsuba, hmula]
    have h2 : (x - y * PLift.up (q1, q2)).down.2 =
        x.down.2 - (y.down.1 * q2 + y.down.2 * q1 + y.down.2 * q2) := by
      rw [hsubb, hmulb]
    dsimp only [norm]
    rw [h1, h2]
    exact hlt
  let : EuclideanDomain (PLift (ℤ × ℤ)) := by
    classical
    let q (x y : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) :=
      if h : y = 0 then 0 else (hdiv x y h).choose
    exact {
      quotient := q
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x - y * q x y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => (norm x).natAbs < (norm y).natAbs
      r_wellFounded := (measure fun x : PLift (ℤ × ℤ) => (norm x).natAbs).wf
      remainder_lt := by
        intro x y hy
        simp only [q, dif_neg hy]
        exact (hdiv x y hy).choose_spec
      mul_left_not_lt := by
        intro x y hy
        rw [hnorm_mul, Int.natAbs_mul]
        have hz : 0 < (norm y).natAbs := Int.natAbs_pos.mpr (mt (hnorm_zero y).mp hy)
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left (norm x).natAbs hz)
    }
  let := IsBezout.toGCDDomain (PLift (ℤ × ℤ))
  let phi : PLift (ℤ × ℤ) := PLift.up (0, 1)
  let phiInv : PLift (ℤ × ℤ) := PLift.up (-1, 1)
  have hphi_inv : phi * phiInv = 1 :=
    hext (by simp [hmula, h1a, phi, phiInv]) (by simp [hmulb, h1b, phi, phiInv])
  have hunit_mod5 : ∀ m : ℕ, ∀ u : PLift (ℤ × ℤ),
      u.down.1.natAbs + 2 * u.down.2.natAbs = m →
      (norm u = 1 ∨ norm u = -1) →
      ∃ (r : ℕ) (v : PLift (ℤ × ℤ)), r < 5 ∧ u = phi ^ r * v ^ 5 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih u hmeas hun
    have step_pos : ∀ w : PLift (ℤ × ℤ), w.down.1.natAbs + 2 * w.down.2.natAbs = m →
        (norm w = 1 ∨ norm w = -1) → 0 ≤ w.down.2 →
        ∃ (r : ℕ) (v : PLift (ℤ × ℤ)), r < 5 ∧ w = phi ^ r * v ^ 5 := by
      intro w hmw hwn hwb
      by_cases hb0 : w.down.2 = 0
      · dsimp only [norm] at hwn
        rw [hb0] at hwn
        have hwa : w.down.1 = 1 ∨ w.down.1 = -1 := by
          rcases hwn with h1 | h1
          · have hfac : (w.down.1 - 1) * (w.down.1 + 1) = 0 := by linear_combination h1
            rcases mul_eq_zero.mp hfac with h | h <;> omega
          · nlinarith only [h1, sq_nonneg w.down.1]
        rcases hwa with ha1 | ha1
        · refine ⟨0, 1, by decide, ?_⟩
          rw [pow_zero, one_mul, one_pow]
          exact hext ha1 hb0
        · refine ⟨0, -1, by decide, ?_⟩
          rw [pow_zero, one_mul]
          have hneg5 : (-1 : PLift (ℤ × ℤ)) ^ 5 = -1 := by ring
          rw [hneg5]
          exact hext (by rw [hnega, h1a]; exact ha1) (by rw [hnegb, h1b]; omega)
      · have hb_pos : 0 < w.down.2 := by omega
        by_cases ha_nonneg : 0 ≤ w.down.1
        · set w' : PLift (ℤ × ℤ) := w * phiInv
          have hw'a : w'.down.1 = w.down.2 - w.down.1 := by
            dsimp only [w']; rw [hmula]; dsimp only [phiInv]; ring
          have hw'b : w'.down.2 = w.down.1 := by
            dsimp only [w']; rw [hmulb]; dsimp only [phiInv]; ring
          have hwa_le : w.down.1 ≤ w.down.2 := by
            by_contra hgt; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hgt, hb_pos]
          have hlt : w'.down.1.natAbs + 2 * w'.down.2.natAbs < m := by
            rw [hw'a, hw'b]
            have h1 : ((w.down.2 - w.down.1).natAbs : ℤ) = w.down.2 - w.down.1 :=
              Int.natAbs_of_nonneg (by omega)
            have h2 : (w.down.1.natAbs : ℤ) = w.down.1 := Int.natAbs_of_nonneg ha_nonneg
            have h3 : (w.down.2.natAbs : ℤ) = w.down.2 := Int.natAbs_of_nonneg hwb
            omega
          have hw'n : norm w' = 1 ∨ norm w' = -1 := by
            dsimp only [w']; rw [hnorm_mul]
            have hpi : norm phiInv = -1 := by dsimp only [norm, phiInv]; ring
            rw [hpi]; rcases hwn with h1 | h1 <;> [right; left] <;> linarith only [h1]
          obtain ⟨r, v, hr5, hv⟩ := ih _ hlt w' rfl hw'n
          have hw_eq : w = w' * phi := by
            dsimp only [w']; rw [mul_assoc, mul_comm phiInv phi, hphi_inv, mul_one]
          rw [hv] at hw_eq
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hrc with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨2, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨3, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨4, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨0, phi * v, by decide, by rw [hw_eq]; ring⟩
        · set w' : PLift (ℤ × ℤ) := w * phi
          have hw'a : w'.down.1 = w.down.2 := by
            dsimp only [w']; rw [hmula]; dsimp only [phi]; ring
          have hw'b : w'.down.2 = w.down.1 + w.down.2 := by
            dsimp only [w']; rw [hmulb]; dsimp only [phi]; ring
          have hsum_le : w.down.1 + w.down.2 ≤ 0 := by
            by_contra hpos; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hpos, ha_nonneg, hb_pos]
          have hlt_3b : -w.down.1 < 3 * w.down.2 := by
            by_contra hge; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hge, hb_pos]
          have hlt : w'.down.1.natAbs + 2 * w'.down.2.natAbs < m := by
            rw [hw'a, hw'b]
            have h1 : (w.down.1.natAbs : ℤ) = -w.down.1 := by
              rcases Int.natAbs_eq w.down.1 with h | h <;> omega
            have h2 : (w.down.2.natAbs : ℤ) = w.down.2 := Int.natAbs_of_nonneg hwb
            have h3 : ((w.down.1 + w.down.2).natAbs : ℤ) = -(w.down.1 + w.down.2) := by
              rcases Int.natAbs_eq (w.down.1 + w.down.2) with h | h <;> omega
            omega
          have hw'n : norm w' = 1 ∨ norm w' = -1 := by
            dsimp only [w']; rw [hnorm_mul]
            have hp : norm phi = -1 := by dsimp only [norm, phi]; ring
            rw [hp]; rcases hwn with h1 | h1 <;> [right; left] <;> linarith only [h1]
          obtain ⟨r, v, hr5, hv⟩ := ih _ hlt w' rfl hw'n
          have hw_eq : w = w' * phiInv := by
            dsimp only [w']; rw [mul_assoc, hphi_inv, mul_one]
          rw [hv] at hw_eq
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hrc with rfl | rfl | rfl | rfl | rfl
          · refine ⟨4, phiInv * v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 0 * v ^ 5 * phiInv = (phi * phiInv) ^ 4 * (phiInv * v ^ 5) := by
                rw [hphi_inv]; ring
              _ = phi ^ 4 * (phiInv * v) ^ 5 := by ring
          · refine ⟨0, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 1 * v ^ 5 * phiInv = (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 0 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨1, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 2 * v ^ 5 * phiInv = phi * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 1 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨2, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 3 * v ^ 5 * phiInv = phi ^ 2 * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 2 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨3, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 4 * v ^ 5 * phiInv = phi ^ 3 * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 3 * v ^ 5 := by rw [hphi_inv]; ring
    by_cases hub : 0 ≤ u.down.2
    · exact step_pos u hmeas hun hub
    · have hmn : (-u).down.1.natAbs + 2 * (-u).down.2.natAbs = m := by
        rw [hnega, hnegb, Int.natAbs_neg, Int.natAbs_neg]; exact hmeas
      have hnn : norm (-u) = 1 ∨ norm (-u) = -1 := by
        have : norm (-u) = norm u := by dsimp only [norm]; rw [hnega, hnegb]; ring
        rw [this]; exact hun
      obtain ⟨r, v, hr5, hv⟩ := step_pos (-u) hmn hnn (by rw [hnegb]; omega)
      refine ⟨r, -v, hr5, ?_⟩
      have h1 : u = -(-u) := by ring
      rw [h1, hv]; ring
  let α : PLift (ℤ × ℤ) := PLift.up (a0, b0)
  have hα_norm : norm α = d ^ 5 := hnorm
  have hrel : ∀ z : PLift (ℤ × ℤ), z ∣ α → z ∣ conj α → IsUnit z := by
    intro z hza hzc
    have hzd : z ∣ (d : PLift (ℤ × ℤ)) ^ 5 := by
      rw [← Int.cast_pow, ← hα_norm, hnorm_conj]
      exact dvd_mul_of_dvd_left hza (conj α)
    have hα_add : α + conj α = (M : PLift (ℤ × ℤ)) := by
      rw [hint]
      exact hext (by rw [hadda]; dsimp only [α, conj]; linarith only [hM])
        (by rw [haddb]; dsimp only [α, conj]; ring)
    have hα_sub : (α - conj α) * PLift.up (-1, 2) = (N : PLift (ℤ × ℤ)) := by
      rw [hint]
      exact hext (by rw [hmula, hsuba, hsubb]; dsimp only [α, conj]; linarith only [hN])
        (by rw [hmulb, hsuba, hsubb]; dsimp only [α, conj]; ring)
    have hzM : z ∣ (M : PLift (ℤ × ℤ)) := by rw [← hα_add]; exact dvd_add hza hzc
    have hzN : z ∣ (N : PLift (ℤ × ℤ)) := by
      rw [← hα_sub]; exact dvd_mul_of_dvd_left (dvd_sub hza hzc) _
    obtain ⟨s0, t0, hst0⟩ := hbez
    have hzK : z ∣ (K : PLift (ℤ × ℤ)) := by
      have h1 : (K : PLift (ℤ × ℤ)) =
          (s0 : PLift (ℤ × ℤ)) * (M : PLift (ℤ × ℤ)) +
          (t0 : PLift (ℤ × ℤ)) * (N : PLift (ℤ × ℤ)) := by
        rw [← hst0]; push_cast; ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hzM _) (dvd_mul_of_dvd_right hzN _)
    have hcop5 : IsCoprime ((d : PLift (ℤ × ℤ)) ^ 5) (K : PLift (ℤ × ℤ)) := by
      have h1 : IsCoprime (d ^ 5) K := hcop.pow_left
      simpa using h1.map (Int.castRingHom (PLift (ℤ × ℤ)))
    exact hcop5.isRelPrime hzd hzK
  have hp : α * conj α = (d : PLift (ℤ × ℤ)) ^ 5 := by
    rw [← hnorm_conj, hα_norm, Int.cast_pow]
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hp
  have hun : norm (u : PLift (ℤ × ℤ)) = 1 ∨ norm (u : PLift (ℤ × ℤ)) = -1 := by
    have hmul : norm (u.val * u.inv) = 1 := by rw [u.val_inv, hnorm_one]
    rw [hnorm_mul] at hmul
    have habs : (norm u.val).natAbs * (norm u.inv).natAbs = 1 := by
      have h1 := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using h1
    have h1 : (norm u.val).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, habs.symm⟩
    rcases Int.natAbs_eq (norm u.val) with h | h <;> [left; right] <;> omega
  obtain ⟨r, v, hr5, hv⟩ := hunit_mod5 _ (u : PLift (ℤ × ℤ)) rfl hun
  set β : PLift (ℤ × ℤ) := w * v
  have hα : α = phi ^ r * β ^ 5 := by
    rw [← hu, hv]; dsimp only [β]; rw [mul_pow]; ring
  have hpow5_expand : (β ^ 5).down.1 =
        β.down.1 ^ 5 + 10 * β.down.1 ^ 3 * β.down.2 ^ 2 + 10 * β.down.1 ^ 2 * β.down.2 ^ 3 +
        10 * β.down.1 * β.down.2 ^ 4 + 3 * β.down.2 ^ 5 ∧
      (β ^ 5).down.2 =
        5 * (β.down.1 ^ 4 * β.down.2 + 2 * β.down.1 ^ 3 * β.down.2 ^ 2 +
        4 * β.down.1 ^ 2 * β.down.2 ^ 3 + 3 * β.down.1 * β.down.2 ^ 4 + β.down.2 ^ 5) := by
    have hp5 : β ^ 5 = β * (β * (β * (β * β))) := by ring
    rw [hp5]
    constructor <;> simp only [hmula, hmulb] <;> ring
  have h5y : (5 : ℤ) ∣ (β ^ 5).down.2 := ⟨_, hpow5_expand.2⟩
  set x := (β ^ 5).down.1
  set y := (β ^ 5).down.2
  have hβ_eq : α = β ^ 5 := by
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl
    · rw [hα, pow_zero, one_mul]
    · exfalso
      have ha_eq : a0 = y := by
        change α.down.1 = y; rw [hα, pow_one, hmula]; dsimp only [phi, y]; ring
      rw [ha_eq] at h5a; exact h5a h5y
    · exfalso
      have hp2 : phi ^ 2 = PLift.up (1, 1) := by
        rw [sq]; exact hext (by simp [hmula, phi]) (by simp [hmulb, phi])
      have ha_eq : a0 = x + y := by
        change α.down.1 = x + y; rw [hα, hp2, hmula]; dsimp only [x, y]; ring
      have hb_eq : b0 = x + 2 * y := by
        change α.down.2 = x + 2 * y; rw [hα, hp2, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      exact h5a ⟨k2 - k1, by omega⟩
    · exfalso
      have hp3 : phi ^ 3 = PLift.up (1, 2) := by
        rw [show phi ^ 3 = phi * (phi * phi) by ring]
        exact hext (by simp [hmula, hmulb, phi]) (by simp [hmula, hmulb, phi])
      have ha_eq : a0 = x + 2 * y := by
        change α.down.1 = x + 2 * y; rw [hα, hp3, hmula]; dsimp only [x, y]; ring
      have hb_eq : b0 = 2 * x + 3 * y := by
        change α.down.2 = 2 * x + 3 * y; rw [hα, hp3, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      have h5x : (5 : ℤ) ∣ x := ⟨3 * k2 - 9 * k1 - x, by omega⟩
      obtain ⟨k3, hk3⟩ := h5x
      exact h5a ⟨k3 + 2 * k1, by omega⟩
    · exfalso
      have hp4 : phi ^ 4 = PLift.up (2, 3) := by
        rw [show phi ^ 4 = (phi * phi) * (phi * phi) by ring]
        exact hext (by simp [hmula, hmulb, phi]) (by simp [hmula, hmulb, phi])
      have ha_eq : a0 = 2 * x + 3 * y := by
        change α.down.1 = 2 * x + 3 * y; rw [hα, hp4, hmula]
      have hb_eq : b0 = 3 * x + 5 * y := by
        change α.down.2 = 3 * x + 5 * y; rw [hα, hp4, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      have h5x : (5 : ℤ) ∣ x := ⟨2 * k2 - 2 * y - x, by omega⟩
      obtain ⟨k3, hk3⟩ := h5x
      exact h5a ⟨2 * k3 + 3 * k1, by omega⟩
  have ha0_eq : a0 = (β ^ 5).down.1 := by change α.down.1 = (β ^ 5).down.1; rw [hβ_eq]
  have hb0_eq : b0 = (β ^ 5).down.2 := by change α.down.2 = (β ^ 5).down.2; rw [hβ_eq]
  have hN_pow5 : (norm β) ^ 5 = d ^ 5 := by
    have h1 := congrArg norm hβ_eq
    rw [hα_norm] at h1
    have hpow : norm (β ^ 5) = (norm β) ^ 5 := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        hnorm_mul, hnorm_mul, hnorm_mul, hnorm_mul]
      ring
    rw [hpow] at h1
    exact h1.symm
  dsimp only [x, y] at hpow5_expand
  refine ⟨β.down.1, β.down.2, norm β, ?_, ?_, ?_, hN_pow5⟩
  · rw [ha0_eq, hb0_eq, hpow5_expand.1, hpow5_expand.2]; ring
  · rw [hb0_eq, hpow5_expand.2]; ring
  · dsimp only [norm]; ring

-- Section 3: Reusable arithmetic, parity, coprimality, and mod-32 helpers

private theorem int_dvd_of_natAbs_dvd {n : ℕ} {z : ℤ} (h : n ∣ z.natAbs) : (n : ℤ) ∣ z := by
  obtain ⟨k, hk⟩ := h
  rcases Int.natAbs_eq z with hz | hz
  · exact ⟨(k : ℤ), by rw [hz, hk]; push_cast; ring⟩
  · exact ⟨-(k : ℤ), by rw [hz, hk]; push_cast; ring⟩

private theorem int_two_dvd_or_odd (x : ℤ) : (∃ k : ℤ, x = 2 * k) ∨ Odd x := by
  by_cases h : x % 2 = 0
  · exact Or.inl ⟨x / 2, by omega⟩
  · exact Or.inr ⟨x / 2, by omega⟩

private theorem int_isCoprime_prime {x : ℤ} {p : ℕ} (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ x) :
    IsCoprime x (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hd : Int.gcd x (p : ℤ) ∣ p := by
    have h1 := Int.gcd_dvd_right x (p : ℤ)
    exact Int.ofNat_dvd.mp (by simpa using h1)
  rcases (Nat.dvd_prime hp).mp hd with h1 | hp_eq
  · exact h1
  · exfalso
    have hpx : (p : ℤ) ∣ x := by
      have h1 := Int.gcd_dvd_left x (p : ℤ)
      rwa [hp_eq] at h1
    exact hnd hpx

private theorem int_odd_iff_not_two_dvd (x : ℤ) : Odd x ↔ ¬ (2 : ℤ) ∣ x := by
  constructor
  · rintro ⟨k, rfl⟩ ⟨m, hm⟩; omega
  · intro h
    rcases int_two_dvd_or_odd x with ⟨k, rfl⟩ | ho
    · exact absurd ⟨k, rfl⟩ h
    · exact ho

private theorem int_sq_mod8_of_odd {x : ℤ} (hx : Odd x) : ∃ r : ℤ, x ^ 2 = 8 * r + 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases int_two_dvd_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩

private theorem odd_quartic_A_mod32 {A B : ℤ} (hA : Odd A) (hB : Odd B) :
    ∃ q : ℤ, A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 32 * q + 16 := by
  obtain ⟨r, hr⟩ := int_sq_mod8_of_odd hA
  obtain ⟨s, hs⟩ := int_sq_mod8_of_odd hB
  refine ⟨2 * r ^ 2 + 3 * r + 20 * r * s + 10 * s ^ 2 + 5 * s, ?_⟩
  have hA4 : A ^ 4 = (A ^ 2) ^ 2 := by ring
  have hB4 : B ^ 4 = (B ^ 2) ^ 2 := by ring
  rw [hA4, hB4, hr, hs]
  ring

private theorem odd_quartic_v_mod32 {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    ∃ q : ℤ, v ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * u ^ 4 = 32 * q + 16 := by
  obtain ⟨r, hr⟩ := int_sq_mod8_of_odd hv
  obtain ⟨s, hs⟩ := int_sq_mod8_of_odd hu
  refine ⟨2 * r ^ 2 + 13 * r + 100 * r * s + 250 * s ^ 2 + 75 * s + 5, ?_⟩
  have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
  have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
  rw [hv4, hu4, hr, hs]
  ring

private theorem nat_pow5_factor_split {x y c e2 e5 : ℕ} (hcop : x.Coprime y)
    (hy2 : ¬ 2 ∣ y) (hy5 : ¬ 5 ∣ y)
    (hmul : x * y = 2 ^ e2 * 5 ^ e5 * c ^ 5) :
    ∃ m w : ℕ, x = 2 ^ e2 * 5 ^ e5 * m ^ 5 ∧ y = w ^ 5 := by
  have hcop2 : y.Coprime (2 ^ e2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hy2).symm).pow_right e2
  have hcop5 : y.Coprime (5 ^ e5) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hy5).symm).pow_right e5
  have h2x : 2 ^ e2 ∣ x :=
    hcop2.symm.dvd_of_dvd_mul_right ⟨5 ^ e5 * c ^ 5, by linarith only [hmul]⟩
  have h5x : 5 ^ e5 ∣ x :=
    hcop5.symm.dvd_of_dvd_mul_right ⟨2 ^ e2 * c ^ 5, by linarith only [hmul]⟩
  have hcop25 : (2 ^ e2).Coprime (5 ^ e5) := (by decide : Nat.Coprime 2 5).pow e2 e5
  have h25x : 2 ^ e2 * 5 ^ e5 ∣ x := hcop25.mul_dvd_of_dvd_of_dvd h2x h5x
  obtain ⟨x', hx'⟩ := h25x
  have hpos : 0 < 2 ^ e2 * 5 ^ e5 := by positivity
  have hmul' : x' * y = c ^ 5 := by
    have h1 : (2 ^ e2 * 5 ^ e5) * (x' * y) = (2 ^ e2 * 5 ^ e5) * c ^ 5 := by
      calc
        (2 ^ e2 * 5 ^ e5) * (x' * y) = (2 ^ e2 * 5 ^ e5 * x') * y := by ring
        _ = x * y := by rw [← hx']
        _ = (2 ^ e2 * 5 ^ e5) * c ^ 5 := hmul
    exact Nat.eq_of_mul_eq_mul_left hpos h1
  have hcop' : x'.Coprime y := hcop.coprime_dvd_left ⟨2 ^ e2 * 5 ^ e5, by rw [hx']; ring⟩
  obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop'.gcd_eq_one) hmul'
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop'.symm.gcd_eq_one)
    ((Nat.mul_comm y x').trans hmul')
  exact ⟨m, w, by rw [hx', hm], hw⟩

private theorem coprime_of_mul_quartic {a b : ℤ} (hcop : IsCoprime a b) :
    IsCoprime b (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
  have hlb : (l : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
  have hlq : (l : ℤ) ∣ a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
    dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
  have hla4 : (l : ℤ) ∣ a ^ 4 := by
    have hrest : (l : ℤ) ∣ 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
      dvd_add (dvd_mul_of_dvd_right (dvd_pow hlb (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right (dvd_pow hlb (by decide : 4 ≠ 0)) _)
    have h1 := dvd_sub hlq hrest
    simpa [add_sub_cancel_right] using h1
  have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla4
  have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
  rw [hgcd1] at hlg
  exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

private theorem quartic_odd_of_sq_diff_odd {a b : ℤ} (hN : Odd (a ^ 2 - 5 * b ^ 2)) :
    Odd (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) := by
  obtain ⟨k, hk⟩ := hN
  rcases int_two_dvd_or_odd a with ⟨ja, rfl⟩ | ⟨ja, rfl⟩
  · rcases int_two_dvd_or_odd b with ⟨jb, rfl⟩ | ⟨jb, rfl⟩
    · have h1 : (2 * ja) ^ 2 - 5 * (2 * jb) ^ 2 = 2 * (2 * ja ^ 2 - 10 * jb ^ 2) := by ring
      omega
    · exact ⟨8 * ja ^ 4 + 20 * ja ^ 2 * (2 * jb + 1) ^ 2 +
        5 * (8 * jb ^ 4 + 16 * jb ^ 3 + 12 * jb ^ 2 + 4 * jb) + 2, by ring⟩
  · rcases int_two_dvd_or_odd b with ⟨jb, rfl⟩ | ⟨jb, rfl⟩
    · exact ⟨8 * ja ^ 4 + 16 * ja ^ 3 + 12 * ja ^ 2 + 4 * ja +
        20 * (2 * ja + 1) ^ 2 * jb ^ 2 + 40 * jb ^ 4, by ring⟩
    · have h1 : (2 * ja + 1) ^ 2 - 5 * (2 * jb + 1) ^ 2 =
          2 * (2 * ja ^ 2 + 2 * ja - 10 * jb ^ 2 - 10 * jb - 2) := by ring
      omega

-- Section 4: Infinite descent IIa (even b)

private theorem descent_even_step {a b w : ℤ} {m e2 e5 : ℕ}
    (hb : b ≠ 0) (hcop : IsCoprime a b) (ha_odd : Odd a)
    (he2 : 1 ≤ e2) (he5 : 1 ≤ e5)
    (hb_form : b.natAbs = 2 ^ e2 * 5 ^ e5 * m ^ 5)
    (heq : a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 = w ^ 5) :
    ∃ (a1 b1 w1 : ℤ) (m1 e2' e5' : ℕ),
      b1 ≠ 0 ∧ b1.natAbs < b.natAbs ∧ IsCoprime a1 b1 ∧ Odd a1 ∧
      1 ≤ e2' ∧ 1 ≤ e5' ∧ b1.natAbs = 2 ^ e2' * 5 ^ e5' * m1 ^ 5 ∧
      a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 = w1 ^ 5 := by
  have h2b : (2 : ℤ) ∣ b := by
    have h1 : 2 ∣ b.natAbs := by
      rw [hb_form]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
    exact int_dvd_of_natAbs_dvd h1
  have h5b : (5 : ℤ) ∣ b := by
    have h1 : 5 ∣ b.natAbs := by
      rw [hb_form]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _
    exact int_dvd_of_natAbs_dvd h1
  have h5na : ¬ (5 : ℤ) ∣ a := by
    intro h5a
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have h5g : 5 ∣ Int.gcd a b := Int.dvd_gcd h5a h5b
    rw [hgcd1] at h5g
    omega
  have hw_odd : Odd w := by
    rw [int_odd_iff_not_two_dvd]
    intro h2w
    have h2w5 : (2 : ℤ) ∣ w ^ 5 := dvd_pow h2w (by decide : 5 ≠ 0)
    rw [← heq] at h2w5
    obtain ⟨k, rfl⟩ := h2b
    obtain ⟨j, rfl⟩ := ha_odd
    obtain ⟨t, ht⟩ := h2w5
    have h1 : (2 * j + 1) ^ 4 + 10 * (2 * j + 1) ^ 2 * (2 * k) ^ 2 + 5 * (2 * k) ^ 4 =
        2 * (8 * j ^ 4 + 16 * j ^ 3 + 12 * j ^ 2 + 4 * j +
          20 * (2 * j + 1) ^ 2 * k ^ 2 + 40 * k ^ 4) + 1 := by ring
    omega
  have h5nw : ¬ (5 : ℤ) ∣ w := by
    intro h5w
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := dvd_pow h5w (by decide : 5 ≠ 0)
    rw [← heq] at h5w5
    have h5a4 : (5 : ℤ) ∣ a ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
        ⟨2 * a ^ 2 * b ^ 2 + b ^ 4, by ring⟩
      have h1 := dvd_sub h5w5 hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na (hp5.dvd_of_dvd_pow h5a4)
  have hbez : ∃ s t : ℤ, s * (2 * (a ^ 2 + 5 * b ^ 2)) + t * (20 * b ^ 2) = 20 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (a ^ 2) (b ^ 2) := (hcop.pow_left).pow_right
    exact ⟨10 * s0, t0 - 5 * s0, by linear_combination 20 * hst0⟩
  have hcop20 : IsCoprime w 20 := by
    have h2 := int_isCoprime_prime Nat.prime_two ((int_odd_iff_not_two_dvd w).mp hw_odd)
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nw
    have h := (h2.pow_right (n := 2)).mul_right h5
    simpa using h
  have h5αb : (5 : ℤ) ∣ 4 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow h5b (by decide : 2 ≠ 0)) 4
  have h5αa : ¬ (5 : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by
    intro h5a'
    have h5a2 : (5 : ℤ) ∣ a ^ 2 := by
      have h1 := dvd_sub h5a' (dvd_mul_of_dvd_right (dvd_pow h5b (by decide : 2 ≠ 0)) 3)
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na (hp5.dvd_of_dvd_pow h5a2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hN1_pow5⟩ := golden_pow5_coords
    (a0 := a ^ 2 + 3 * b ^ 2) (b0 := 4 * b ^ 2) (d := w)
    (by linear_combination heq) (by ring) (by ring) hbez hcop20 h5αb h5αa
  set A : ℤ := 2 * βa + βb
  set B : ℤ := βb
  have hQ5_eq : 64 * b ^ 2 = 5 * B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4) := by
    linear_combination hQ5
  have hP5_eq : 32 * (a ^ 2 + 5 * b ^ 2) = A * (A ^ 4 + 50 * A ^ 2 * B ^ 2 + 125 * B ^ 4) := by
    linear_combination hP5
  have h2B : (2 : ℤ) ∣ B := by
    by_contra h2nB
    have hB_odd : Odd B := (int_odd_iff_not_two_dvd B).mpr h2nB
    have hA_odd : Odd A := by
      obtain ⟨k, hk⟩ := hB_odd
      exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
    obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA_odd hB_odd
    rw [hq32] at hQ5_eq
    obtain ⟨kb, rfl⟩ := h2b
    obtain ⟨kB, hkB⟩ := hB_odd
    rw [hkB] at hQ5_eq
    have hL : 64 * (2 * kb) ^ 2 = 32 * (8 * kb ^ 2) := by ring
    have hR : 5 * (2 * kB + 1) * (32 * q32 + 16) =
        32 * (10 * kB * q32 + 5 * kB + 5 * q32 + 2) + 16 := by ring
    omega
  have h2A : (2 : ℤ) ∣ A := by
    obtain ⟨k, hk⟩ := h2B
    exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
  obtain ⟨a1, ha1_eq⟩ := h2A
  obtain ⟨b1, hb1_eq⟩ := h2B
  have hmul_eq : 2 * b ^ 2 = 5 * b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hQ5_eq
    have h1 : 32 * (2 * b ^ 2) = 32 * (5 * b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) := by
      linear_combination hQ5_eq
    linarith only [h1]
  have hP1_eq : a ^ 2 + 5 * b ^ 2 = a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hP5_eq
    have h1 : 32 * (a ^ 2 + 5 * b ^ 2) =
        32 * (a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4)) := by
      linear_combination hP5_eq
    linarith only [h1]
  have hN1_eq : βn = a1 ^ 2 - 5 * b1 ^ 2 := by
    rw [ha1_eq, hb1_eq] at hNβ
    have h1 : 4 * βn = 4 * (a1 ^ 2 - 5 * b1 ^ 2) := by linear_combination hNβ
    linarith only [h1]
  have hb1_ne : b1 ≠ 0 := by
    intro h0; rw [h0] at hmul_eq
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith only [hmul_eq, hb2_pos]
  have hcop1 : IsCoprime a1 b1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hla1 : (l : ℤ) ∣ a1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlb1 : (l : ℤ) ∣ b1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlP : (l : ℤ) ∣ a ^ 2 + 5 * b ^ 2 := by
      rw [hP1_eq]; exact dvd_mul_of_dvd_left hla1 _
    have hlQ : (l : ℤ) ∣ 2 * b ^ 2 := by
      rw [hmul_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlb1 5) _
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlP
      obtain ⟨ka, rfl⟩ := ha_odd
      obtain ⟨kb, rfl⟩ := h2b
      obtain ⟨t, ht⟩ := hlP
      have h1 : (2 * ka + 1) ^ 2 + 5 * (2 * kb) ^ 2 =
          2 * (2 * ka ^ 2 + 2 * ka + 10 * kb ^ 2) + 1 := by ring
      omega
    have hlb2 : (l : ℤ) ∣ b ^ 2 := by
      have hcl2 : IsCoprime (l : ℤ) 2 := by
        simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
      exact hcl2.dvd_of_dvd_mul_left hlQ
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlb : (l : ℤ) ∣ b := hl_int.dvd_of_dvd_pow hlb2
    have hla2 : (l : ℤ) ∣ a ^ 2 := by
      have h1 := dvd_sub hlP (dvd_mul_of_dvd_right hlb2 5)
      simpa [add_sub_cancel_right] using h1
    have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla2
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
    rw [hgcd1] at hlg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5na1 : ¬ (5 : ℤ) ∣ a1 := by
    intro h5a1
    have h5N : (5 : ℤ) ∣ βn := by
      rw [hN1_eq]
      exact dvd_sub (dvd_pow h5a1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := by
      rw [← hN1_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nw (hp5.dvd_of_dvd_pow h5w5)
  have hq1_pos : 0 < a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 := by
    have hb4 : 0 < b1 ^ 4 := by
      have : 0 < b1 ^ 2 := sq_pos_of_ne_zero hb1_ne
      nlinarith only [this]
    have ha4 : 0 ≤ a1 ^ 4 := by nlinarith only [sq_nonneg (a1 ^ 2)]
    have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
    linarith only [hb4, ha4, hab]
  have hq1_odd : Odd (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    apply quartic_odd_of_sq_diff_odd
    rw [← hN1_eq, int_odd_iff_not_two_dvd]
    intro h2N
    have h2w5 : (2 : ℤ) ∣ w ^ 5 := by
      rw [← hN1_pow5]; exact dvd_pow h2N (by decide : 5 ≠ 0)
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact (int_odd_iff_not_two_dvd w).mp hw_odd (hp2.dvd_of_dvd_pow h2w5)
  have h5nq1 : ¬ (5 : ℤ) ∣ a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 := by
    intro h5q
    have h5a14 : (5 : ℤ) ∣ a1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 :=
        ⟨2 * a1 ^ 2 * b1 ^ 2 + b1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na1 (hp5.dvd_of_dvd_pow h5a14)
  set Q1 : ℤ := a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4
  have hnat_mul : b1.natAbs * Q1.natAbs = 2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5 := by
    have h5mul : 5 * (b1.natAbs * Q1.natAbs) = 2 * b.natAbs ^ 2 := by
      have h1 := congrArg Int.natAbs hmul_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      change 2 * b.natAbs ^ 2 = 5 * b1.natAbs * Q1.natAbs at h1
      linarith only [h1]
    have h5rhs : 2 * b.natAbs ^ 2 = 5 * (2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
      rw [hb_form]
      have h5pow : 5 * 5 ^ (2 * e5 - 1) = 5 ^ (2 * e5) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        2 * (2 ^ e2 * 5 ^ e5 * m ^ 5) ^ 2
            = 2 * ((2 ^ e2) ^ 2 * (5 ^ e5) ^ 2 * (m ^ 5) ^ 2) := by ring
        _ = 2 * (2 ^ (2 * e2) * 5 ^ (2 * e5) * (m ^ 2) ^ 5) := by
              rw [← pow_mul 2 e2 2, ← pow_mul 5 e5 2, ← pow_mul m 5 2,
                Nat.mul_comm e2 2, Nat.mul_comm e5 2, Nat.mul_comm 5 2, pow_mul m 2 5]
        _ = 2 ^ (2 * e2 + 1) * 5 ^ (2 * e5) * (m ^ 2) ^ 5 := by
              rw [pow_succ' 2 (2 * e2)]; ring
        _ = 5 * (2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
              rw [← h5pow]; ring
    omega
  have hcop_nat : b1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_mul_quartic hcop1)
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    exact (int_odd_iff_not_two_dvd Q1).mp hq1_odd (int_dvd_of_natAbs_dvd h2)
  have hQ1_n5 : ¬ 5 ∣ Q1.natAbs := by
    intro h5
    exact h5nq1 (int_dvd_of_natAbs_dvd h5)
  obtain ⟨m1, w1n, hb1_form, hQ1_form⟩ :=
    nat_pow5_factor_split hcop_nat hQ1_n2 hQ1_n5 hnat_mul
  have ha1_odd : Odd a1 := by
    have h2b1 : (2 : ℤ) ∣ b1 := by
      have h1 : 2 ∣ b1.natAbs := by
        rw [hb1_form]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
      exact int_dvd_of_natAbs_dvd h1
    rw [int_odd_iff_not_two_dvd]
    intro h2a1
    have hgcd1 : Int.gcd a1 b1 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop1
    have h2g : 2 ∣ Int.gcd a1 b1 := Int.dvd_gcd h2a1 h2b1
    rw [hgcd1] at h2g
    omega
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hq1_pos)
    rw [← h1, hQ1_form]
    push_cast; rfl
  have hlt : b1.natAbs < b.natAbs := by
    have h5b4 : 5 * b1.natAbs ^ 4 < Q1.natAbs := by
      have h1 : 5 * b1 ^ 4 < Q1 := by
        dsimp only [Q1]
        have ha1_ne : a1 ≠ 0 := by obtain ⟨k, hk⟩ := ha1_odd; omega
        have ha4 : 0 < a1 ^ 4 := by
          have : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1_ne
          nlinarith only [this]
        have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
        linarith only [ha4, hab]
      have h2 : ((5 * b1.natAbs ^ 4 : ℕ) : ℤ) < (Q1.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg (le_of_lt hq1_pos)]
        have hb4_eq : ((b1.natAbs : ℤ)) ^ 4 = b1 ^ 4 := by
          have : ((b1.natAbs : ℤ)) ^ 2 = b1 ^ 2 := Int.natAbs_sq b1
          calc
            ((b1.natAbs : ℤ)) ^ 4 = (((b1.natAbs : ℤ)) ^ 2) ^ 2 := by ring
            _ = (b1 ^ 2) ^ 2 := by rw [this]
            _ = b1 ^ 4 := by ring
        rw [Nat.cast_mul, Nat.cast_pow, hb4_eq]
        simpa using h1
      exact Int.ofNat_lt.mp h2
    have h2b2 : 2 * b.natAbs ^ 2 = 5 * b1.natAbs * Q1.natAbs := by
      have h1 := congrArg Int.natAbs hmul_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      exact h1
    have hb1_pos : 0 < b1.natAbs := Int.natAbs_pos.mpr hb1_ne
    have hge : 25 * b1.natAbs ^ 2 ≤ 5 * b1.natAbs * (5 * b1.natAbs ^ 4) := by
      have h1 : b1.natAbs ≤ b1.natAbs ^ 4 := by
        calc
          b1.natAbs = b1.natAbs ^ 1 := (pow_one _).symm
          _ ≤ b1.natAbs ^ 4 := Nat.pow_le_pow_right hb1_pos (by decide)
      calc
        25 * b1.natAbs ^ 2 = 25 * b1.natAbs * b1.natAbs := by ring
        _ ≤ 25 * b1.natAbs * b1.natAbs ^ 4 := Nat.mul_le_mul_left (25 * b1.natAbs) h1
        _ = 5 * b1.natAbs * (5 * b1.natAbs ^ 4) := by ring
    have hstrict : 5 * b1.natAbs * (5 * b1.natAbs ^ 4) < 5 * b1.natAbs * Q1.natAbs :=
      Nat.mul_lt_mul_of_pos_left h5b4 (by omega)
    have hsq_lt : b1.natAbs ^ 2 < b.natAbs ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_lt
  exact ⟨a1, b1, (w1n : ℤ), m1, 2 * e2 + 1, 2 * e5 - 1,
    hb1_ne, hlt, hcop1, ha1_odd, by omega, by omega, hb1_form, hQ1_eq_w1⟩

private theorem no_sol_even : ∀ n : ℕ, ∀ (a b w : ℤ) (m e2 e5 : ℕ),
    b.natAbs = n → b ≠ 0 → IsCoprime a b → Odd a →
    1 ≤ e2 → 1 ≤ e5 → b.natAbs = 2 ^ e2 * 5 ^ e5 * m ^ 5 →
    a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 = w ^ 5 → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b w m e2 e5 hbn hb hcop ha_odd he2 he5 hbf heq
  obtain ⟨a1, b1, w1, m1, e2', e5', hb1, hlt, hcop1, ha1_odd, he2', he5', hbf1, heq1⟩ :=
    descent_even_step hb hcop ha_odd he2 he5 hbf heq
  exact ih b1.natAbs (hbn ▸ hlt) a1 b1 w1 m1 e2' e5' rfl hb1 hcop1 ha1_odd he2' he5' hbf1 heq1

-- Section 5: Infinite descent IIb (odd A, B)

private theorem descent_odd_step {A B w : ℤ} {m e5 : ℕ}
    (hB : B ≠ 0) (hcop : IsCoprime A B) (hA_odd : Odd A) (hB_odd : Odd B)
    (he5 : 1 ≤ e5) (hB_form : B.natAbs = 5 ^ e5 * m ^ 5)
    (heq : A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 16 * w ^ 5) :
    ∃ (A1 B1 w1 : ℤ) (m1 e5' : ℕ),
      B1 ≠ 0 ∧ B1.natAbs < B.natAbs ∧ IsCoprime A1 B1 ∧ Odd A1 ∧ Odd B1 ∧
      1 ≤ e5' ∧ B1.natAbs = 5 ^ e5' * m1 ^ 5 ∧
      A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * w1 ^ 5 := by
  have h5B : (5 : ℤ) ∣ B := by
    have h1 : 5 ∣ B.natAbs := by
      rw [hB_form]
      exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    exact int_dvd_of_natAbs_dvd h1
  have h5nA : ¬ (5 : ℤ) ∣ A := by
    intro h5A
    have hgcd1 : Int.gcd A B = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have h5g : 5 ∣ Int.gcd A B := Int.dvd_gcd h5A h5B
    rw [hgcd1] at h5g
    omega
  have h5nw : ¬ (5 : ℤ) ∣ w := by
    intro h5w
    have h5w5 : (5 : ℤ) ∣ 16 * w ^ 5 :=
      dvd_mul_of_dvd_right (dvd_pow h5w (by decide : 5 ≠ 0)) 16
    rw [← heq] at h5w5
    have h5A4 : (5 : ℤ) ∣ A ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 :=
        ⟨2 * A ^ 2 * B ^ 2 + B ^ 4, by ring⟩
      have h1 := dvd_sub h5w5 hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA (hp5.dvd_of_dvd_pow h5A4)
  have h4div : (4 : ℤ) ∣ A ^ 2 + 3 * B ^ 2 := by
    obtain ⟨rA, hrA⟩ := int_sq_mod8_of_odd hA_odd
    obtain ⟨rB, hrB⟩ := int_sq_mod8_of_odd hB_odd
    exact ⟨2 * rA + 6 * rB + 1, by linarith only [hrA, hrB]⟩
  obtain ⟨r0, hr0⟩ := h4div
  have hα_norm : r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2 = w ^ 5 := by
    have h16 : 16 * (r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2) = A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 := by
      calc
        16 * (r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2)
            = (4 * r0) ^ 2 + 4 * (4 * r0) * B ^ 2 - 16 * B ^ 4 := by ring
        _ = (A ^ 2 + 3 * B ^ 2) ^ 2 + 4 * (A ^ 2 + 3 * B ^ 2) * B ^ 2 - 16 * B ^ 4 := by
          rw [← hr0]
        _ = A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 := by ring
    linarith only [h16, heq]
  have hbez : ∃ s t : ℤ, s * (2 * r0 + B ^ 2) + t * (5 * B ^ 2) = 5 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (A ^ 2) (B ^ 2) := (hcop.pow_left).pow_right
    have hM2 : 2 * (2 * r0 + B ^ 2) = A ^ 2 + 5 * B ^ 2 := by linarith only [hr0]
    exact ⟨10 * s0, t0 - 5 * s0, by linear_combination 5 * s0 * hM2 + 5 * hst0⟩
  have hcop5 : IsCoprime w 5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nw
  have h5αb : (5 : ℤ) ∣ B ^ 2 := dvd_pow h5B (by decide : 2 ≠ 0)
  have h5αa : ¬ (5 : ℤ) ∣ r0 := by
    intro h5r0
    have h5A2 : (5 : ℤ) ∣ A ^ 2 := by
      have h1 : A ^ 2 = 4 * r0 - 3 * B ^ 2 := by linarith only [hr0]
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right h5r0 4)
        (dvd_mul_of_dvd_right (dvd_pow h5B (by decide : 2 ≠ 0)) 3)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA (hp5.dvd_of_dvd_pow h5A2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hNβ_pow5⟩ := golden_pow5_coords
    (a0 := r0) (b0 := B ^ 2) (d := w) hα_norm rfl rfl hbez hcop5 h5αb h5αa
  set A1 : ℤ := 2 * βa + βb
  set B1 : ℤ := βb
  have hQ5_eq : 16 * B ^ 2 = 5 * B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4) := by
    linear_combination hQ5
  have hP5_eq : 8 * (A ^ 2 + 5 * B ^ 2) = A1 * (A1 ^ 4 + 50 * A1 ^ 2 * B1 ^ 2 + 125 * B1 ^ 4) := by
    linear_combination hP5 + 8 * hr0
  have hB1_odd : Odd B1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2B1
    have h2A1 : (2 : ℤ) ∣ A1 := by
      obtain ⟨k, hk⟩ := h2B1
      exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
    obtain ⟨a1', ha1'⟩ := h2A1
    obtain ⟨b1', hb1'⟩ := h2B1
    rw [ha1', hb1'] at hQ5_eq
    obtain ⟨kB, rfl⟩ := hB_odd
    have hL : 16 * (2 * kB + 1) ^ 2 = 32 * (2 * kB ^ 2 + 2 * kB) + 16 := by ring
    have hR : 5 * (2 * b1') * ((2 * a1') ^ 4 + 10 * (2 * a1') ^ 2 * (2 * b1') ^ 2 + 5 * (2 * b1') ^ 4) =
        32 * (5 * b1' * (a1' ^ 4 + 10 * a1' ^ 2 * b1' ^ 2 + 5 * b1' ^ 4)) := by ring
    omega
  have hA1_odd : Odd A1 := by
    obtain ⟨k, hk⟩ := hB1_odd
    exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
  have hB1_ne : B1 ≠ 0 := by obtain ⟨k, hk⟩ := hB1_odd; omega
  have hcop1 : IsCoprime A1 B1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlA1 : (l : ℤ) ∣ A1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlB1 : (l : ℤ) ∣ B1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlB1
      exact (int_odd_iff_not_two_dvd B1).mp hB1_odd hlB1
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hlP : (l : ℤ) ∣ 8 * (A ^ 2 + 5 * B ^ 2) := by
      rw [hP5_eq]; exact dvd_mul_of_dvd_left hlA1 _
    have hlQ : (l : ℤ) ∣ 16 * B ^ 2 := by
      rw [hQ5_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlB1 5) _
    have hlB2 : (l : ℤ) ∣ B ^ 2 :=
      (hcl2.pow_right (n := 4)).dvd_of_dvd_mul_left (by simpa using hlQ)
    have hlP' : (l : ℤ) ∣ A ^ 2 + 5 * B ^ 2 :=
      (hcl2.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hlP)
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlB : (l : ℤ) ∣ B := hl_int.dvd_of_dvd_pow hlB2
    have hlA2 : (l : ℤ) ∣ A ^ 2 := by
      have h1 := dvd_sub hlP' (dvd_mul_of_dvd_right hlB2 5)
      simpa [add_sub_cancel_right] using h1
    have hlA : (l : ℤ) ∣ A := hl_int.dvd_of_dvd_pow hlA2
    have hgcd1 : Int.gcd A B = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hlg : l ∣ Int.gcd A B := Int.dvd_gcd hlA hlB
    rw [hgcd1] at hlg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

  have h5nA1 : ¬ (5 : ℤ) ∣ A1 := by
    intro h5A1
    have h5N4 : (5 : ℤ) ∣ 4 * βn := by
      rw [hNβ]
      exact dvd_sub (dvd_pow h5A1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5N : (5 : ℤ) ∣ βn :=
      ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 4)).symm).dvd_of_dvd_mul_left h5N4
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := by
      rw [← hNβ_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nw (hp5.dvd_of_dvd_pow h5w5)
  obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA1_odd hB1_odd
  set Q1 : ℤ := 2 * q32 + 1
  have hQ1_def : A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * Q1 := by
    dsimp only [Q1]; linarith only [hq32]
  have hQ1_pos : 0 < Q1 := by
    have hB4 : 0 < B1 ^ 4 := by
      have : 0 < B1 ^ 2 := sq_pos_of_ne_zero hB1_ne
      nlinarith only [this]
    have hA4 : 0 ≤ A1 ^ 4 := by nlinarith only [sq_nonneg (A1 ^ 2)]
    have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
    linarith only [hQ1_def, hB4, hA4, hAB]
  have hmul1 : B ^ 2 = 5 * B1 * Q1 := by
    rw [hQ1_def] at hQ5_eq
    have h1 : 16 * B ^ 2 = 16 * (5 * B1 * Q1) := by linear_combination hQ5_eq
    linarith only [h1]
  have hcop_BQ : IsCoprime B1 Q1 := by
    have h1 := coprime_of_mul_quartic hcop1
    rw [hQ1_def] at h1
    exact h1.of_mul_right_right
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5Q1
    have h5q : (5 : ℤ) ∣ A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 := by
      rw [hQ1_def]; exact dvd_mul_of_dvd_right h5Q1 16
    have h5A14 : (5 : ℤ) ∣ A1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 :=
        ⟨2 * A1 ^ 2 * B1 ^ 2 + B1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA1 (hp5.dvd_of_dvd_pow h5A14)
  have hnat_mul : B1.natAbs * Q1.natAbs = 2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5 := by
    have h5mul : 5 * (B1.natAbs * Q1.natAbs) = B.natAbs ^ 2 := by
      have h1 := congrArg Int.natAbs hmul1
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      change B.natAbs ^ 2 = 5 * B1.natAbs * Q1.natAbs at h1
      linarith only [h1]
    have h5rhs : B.natAbs ^ 2 = 5 * (2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
      rw [hB_form]
      have h5pow : 5 * 5 ^ (2 * e5 - 1) = 5 ^ (2 * e5) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        (5 ^ e5 * m ^ 5) ^ 2 = (5 ^ e5) ^ 2 * (m ^ 5) ^ 2 := by ring
        _ = 5 ^ (2 * e5) * (m ^ 2) ^ 5 := by
              rw [← pow_mul 5 e5 2, ← pow_mul m 5 2, Nat.mul_comm e5 2, Nat.mul_comm 5 2,
                pow_mul m 2 5]
        _ = 5 * (2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
              rw [pow_zero, one_mul, ← h5pow]; ring
    omega
  have hcop_nat : B1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_BQ
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q1 := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q1] at hk
    omega
  have hQ1_n5 : ¬ 5 ∣ Q1.natAbs := by
    intro h5; exact h5nQ1 (int_dvd_of_natAbs_dvd h5)
  obtain ⟨m1, w1n, hB1_form0, hQ1_form⟩ :=
    nat_pow5_factor_split hcop_nat hQ1_n2 hQ1_n5 hnat_mul
  have hB1_form : B1.natAbs = 5 ^ (2 * e5 - 1) * m1 ^ 5 := by
    simpa [pow_zero, one_mul] using hB1_form0
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  have hlt : B1.natAbs < B.natAbs := by
    have h5B4 : 5 * B1 ^ 4 < 16 * Q1 := by
      rw [← hQ1_def]
      have hA1_ne : A1 ≠ 0 := by obtain ⟨k, hk⟩ := hA1_odd; omega
      have hA4 : 0 < A1 ^ 4 := by
        have : 0 < A1 ^ 2 := sq_pos_of_ne_zero hA1_ne
        nlinarith only [this]
      have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
      linarith only [hA4, hAB]
    have hB1_pos : 0 < B1.natAbs := Int.natAbs_pos.mpr hB1_ne
    have hB1_abs_pos : (0 : ℤ) < (B1.natAbs : ℤ) := by exact_mod_cast hB1_pos
    have h16B2 : 16 * (B.natAbs : ℤ) ^ 2 = 5 * (B1.natAbs : ℤ) * (16 * Q1) := by
      have h1 : 16 * B ^ 2 = 5 * B1 * (16 * Q1) := by linarith only [hmul1]
      have hB1_posZ : 0 < B1 := by nlinarith only [h1, hQ1_pos, sq_pos_of_ne_zero hB]
      rw [Int.natAbs_sq, Int.natAbs_of_nonneg (le_of_lt hB1_posZ)]
      exact h1
    have hge : 25 * (B1.natAbs : ℤ) ^ 2 ≤ 5 * (B1.natAbs : ℤ) * (5 * B1 ^ 4) := by
      have hB1_sq : (B1.natAbs : ℤ) ^ 2 = B1 ^ 2 := Int.natAbs_sq B1
      have h1 : (B1.natAbs : ℤ) ≤ B1 ^ 4 := by
        have hle1 : (B1.natAbs : ℤ) ≤ (B1.natAbs : ℤ) ^ 2 := by nlinarith only [hB1_abs_pos]
        have hle2 : (B1.natAbs : ℤ) ^ 2 ≤ ((B1.natAbs : ℤ) ^ 2) ^ 2 := by
          nlinarith only [hle1, hB1_abs_pos]
        have h4 : ((B1.natAbs : ℤ) ^ 2) ^ 2 = B1 ^ 4 := by rw [hB1_sq]; ring
        linarith only [hle1, hle2, h4]
      nlinarith only [h1, hB1_abs_pos]
    have hstrict : 5 * (B1.natAbs : ℤ) * (5 * B1 ^ 4) < 5 * (B1.natAbs : ℤ) * (16 * Q1) :=
      mul_lt_mul_of_pos_left h5B4 (by linarith only [hB1_abs_pos])
    have hsq_lt : (B1.natAbs : ℤ) ^ 2 < (B.natAbs : ℤ) ^ 2 := by
      linarith only [h16B2, hge, hstrict, sq_nonneg (B1.natAbs : ℤ)]
    have hnat_lt : B1.natAbs ^ 2 < B.natAbs ^ 2 := by exact_mod_cast hsq_lt
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hnat_lt
  exact ⟨A1, B1, (w1n : ℤ), m1, 2 * e5 - 1,
    hB1_ne, hlt, hcop1, hA1_odd, hB1_odd, by omega, hB1_form,
    by rw [hQ1_def, hQ1_eq_w1]⟩

private theorem no_sol_odd : ∀ n : ℕ, ∀ (A B w : ℤ) (m e5 : ℕ),
    B.natAbs = n → B ≠ 0 → IsCoprime A B → Odd A → Odd B →
    1 ≤ e5 → B.natAbs = 5 ^ e5 * m ^ 5 →
    A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 16 * w ^ 5 → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih A B w m e5 hBn hB hcop hA_odd hB_odd he5 hBf heq
  obtain ⟨A1, B1, w1, m1, e5', hB1, hlt, hcop1, hA1_odd, hB1_odd, he5', hBf1, heq1⟩ :=
    descent_odd_step hB hcop hA_odd hB_odd he5 hBf heq
  exact ih B1.natAbs (hBn ▸ hlt) A1 B1 w1 m1 e5' rfl hB1 hcop1 hA1_odd hB1_odd he5' hBf1 heq1

-- Section 6: Entry into Case IIa (2 | z, 5 | z) and Case IIb (Odd z, 5 | z)

private theorem five_dvd_add_of_five_dvd_sum_pow5 {x y z : ℤ}
    (h5z : (5 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : (5 : ℤ) ∣ x + y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz0 : (z : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mpr h5z
  have hmod : (x : ZMod 5) ^ 5 + (y : ZMod 5) ^ 5 = 0 := by
    have h := congrArg (fun n : ℤ => (n : ZMod 5)) heq
    push_cast at h
    rw [hz0, zero_pow (by decide : 5 ≠ 0), add_zero] at h
    exact h
  rw [ZMod.pow_card (x : ZMod 5), ZMod.pow_card (y : ZMod 5)] at hmod
  have hxy0 : ((x + y : ℤ) : ZMod 5) = 0 := by push_cast; exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 5).mp hxy0

private theorem not_eq_of_coprime_sum_pow5 {x y z : ℤ} (hxy : IsCoprime x y)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : x ≠ y := by
  intro hxeq
  rw [hxeq] at hxy heq
  have h1 : y.natAbs = 1 := by
    have hgcd1 : Int.gcd y y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hd : y.natAbs ∣ Int.gcd y y :=
      Int.dvd_gcd (int_dvd_of_natAbs_dvd dvd_rfl) (int_dvd_of_natAbs_dvd dvd_rfl)
    rw [hgcd1] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hy5 : y ^ 5 = 1 ∨ y ^ 5 = -1 := by
    rcases Int.natAbs_eq y with hy | hy <;> rw [h1] at hy <;> [left; right] <;>
      rw [hy] <;> norm_num
  have hz5 : z.natAbs ^ 5 = 2 := by
    have h2 : z ^ 5 = -(2 * y ^ 5) := by linarith only [heq]
    have h3 := congrArg Int.natAbs h2
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_mul] at h3
    rcases hy5 with hy1 | hy1 <;> rw [hy1] at h3 <;> simpa using h3
  have hz_le : z.natAbs ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ z.natAbs := by omega
    have h32 : 2 ^ 5 ≤ z.natAbs ^ 5 := Nat.pow_le_pow_left h2 5
    omega
  have h01 : z.natAbs = 0 ∨ z.natAbs = 1 := by omega
  rcases h01 with h0 | h0 <;> rw [h0] at hz5 <;> norm_num at hz5

private theorem case2a {x y z : ℤ} (_hx : x ≠ 0) (_hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5z : (5 : ℤ) ∣ z) (h2z : (2 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hx_odd : Odd x := by
    rw [int_odd_iff_not_two_dvd]
    intro h2x
    have hgcd1 : Int.gcd z x = 1 := Int.isCoprime_iff_gcd_eq_one.mp hzx
    have h2g : 2 ∣ Int.gcd z x := Int.dvd_gcd h2z h2x
    rw [hgcd1] at h2g; omega
  have hy_odd : Odd y := by
    rw [int_odd_iff_not_two_dvd]
    intro h2y
    have hgcd1 : Int.gcd y z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hyz
    have h2g : 2 ∣ Int.gcd y z := Int.dvd_gcd h2y h2z
    rw [hgcd1] at h2g; omega
  obtain ⟨kx, hkx⟩ := hx_odd
  obtain ⟨ky, hky⟩ := hy_odd
  set u : ℤ := kx + ky + 1
  set v : ℤ := kx - ky
  have hx_eq : x = u + v := by dsimp only [u, v]; linarith only [hkx, hky]
  have hy_eq : y = u - v := by dsimp only [u, v]; linarith only [hkx, hky]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hxy0 : x + y = 0 := by linarith only [hx_eq, hy_eq, h0]
    have hpow0 : x ^ 5 + y ^ 5 = 0 := by
      have : y = -x := by linarith only [hxy0]
      rw [this]; ring
    have hz0 : z ^ 5 = 0 := by linarith only [heq, hpow0]
    exact hz (eq_zero_of_pow_eq_zero hz0)
  have hv_ne : v ≠ 0 := by
    intro h0
    exact not_eq_of_coprime_sum_pow5 hxy heq (by linarith only [hx_eq, hy_eq, h0])
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlv : (l : ℤ) ∣ v := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlx : (l : ℤ) ∣ x := by rw [hx_eq]; exact dvd_add hlu hlv
    have hly : (l : ℤ) ∣ y := by rw [hy_eq]; exact dvd_sub hlu hlv
    have hgcd1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hlg : l ∣ Int.gcd x y := Int.dvd_gcd hlx hly
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5u : (5 : ℤ) ∣ u := by
    have h5xy := five_dvd_add_of_five_dvd_sum_pow5 h5z heq
    have h52u : (5 : ℤ) ∣ 2 * u := by
      have : 2 * u = x + y := by linarith only [hx_eq, hy_eq]
      rw [this]; exact h5xy
    exact ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 2)).symm).dvd_of_dvd_mul_left h52u
  obtain ⟨u1, hu1_eq⟩ := h5u
  have hu1_ne : u1 ≠ 0 := by intro h0; exact hu_ne (by rw [hu1_eq, h0]; ring)
  have h5nv : ¬ (5 : ℤ) ∣ v := by
    intro h5v
    have hgcd1 : Int.gcd u v = 1 := Int.isCoprime_iff_gcd_eq_one.mp huv_cop
    have h5g : 5 ∣ Int.gcd u v := Int.dvd_gcd ⟨u1, hu1_eq⟩ h5v
    rw [hgcd1] at h5g; omega
  have hu1v_cop : IsCoprime u1 v := by
    rw [hu1_eq] at huv_cop
    exact huv_cop.of_mul_left_right
  have huv_opp : Odd (u1 + v) := by
    have : x = 5 * u1 + v := by linarith only [hx_eq, hu1_eq]
    rw [this] at hkx
    exact ⟨kx - 2 * u1, by linarith only [hkx]⟩
  have h10z : (10 : ℤ) ∣ -z := by
    obtain ⟨a, ha⟩ := h2z
    obtain ⟨b, hb⟩ := h5z
    exact ⟨2 * b - a, by omega⟩
  obtain ⟨z0, hz0_eq⟩ := h10z
  have hfactor : u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) = 2 ^ 4 * 5 ^ 3 * z0 ^ 5 := by
    have h1 : 50 * u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) = (-z) ^ 5 := by
      have h2 : (u + v) ^ 5 + (u - v) ^ 5 = 2 * u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by ring
      rw [← hx_eq, ← hy_eq, hu1_eq] at h2
      linear_combination heq - h2
    rw [hz0_eq] at h1
    have h3 : 50 * (u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4)) =
        50 * (2 ^ 4 * 5 ^ 3 * z0 ^ 5) := by linear_combination h1
    linarith only [h3]
  set Q : ℤ := v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    have hv4 : 0 < v ^ 4 := by
      have : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
      nlinarith only [this]
    have hu4 : 0 ≤ u1 ^ 4 := by nlinarith only [sq_nonneg (u1 ^ 2)]
    have huv : 0 ≤ u1 ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg u1) (sq_nonneg v)
    linarith only [hv4, hu4, huv]
  have hQ_odd : Odd Q := by
    obtain ⟨k, hk⟩ := huv_opp
    rcases int_two_dvd_or_odd u1 with ⟨ju, hju⟩ | ⟨ju, hju⟩
    · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
      · omega
      · refine ⟨8 * jv ^ 4 + 16 * jv ^ 3 + 12 * jv ^ 2 + 4 * jv +
          100 * ju ^ 2 * (2 * jv + 1) ^ 2 + 1000 * ju ^ 4, ?_⟩
        dsimp only [Q]; rw [hju, hjv]; ring
    · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
      · refine ⟨8 * jv ^ 4 + 100 * (2 * ju + 1) ^ 2 * jv ^ 2 +
          125 * (8 * ju ^ 4 + 16 * ju ^ 3 + 12 * ju ^ 2 + 4 * ju) + 62, ?_⟩
        dsimp only [Q]; rw [hju, hjv]; ring
      · omega
  have h5nQ : ¬ (5 : ℤ) ∣ Q := by
    intro h5Q
    have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
      have hrest : (5 : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        ⟨10 * u1 ^ 2 * v ^ 2 + 25 * u1 ^ 4, by ring⟩
      have h1 := dvd_sub h5Q hrest
      simpa [Q, add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v4)
  have hcop_u1Q : IsCoprime u1 Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlQ : (l : ℤ) ∣ Q := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlv4 : (l : ℤ) ∣ v ^ 4 := by
      have hrest : (l : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 2 ≠ 0)) 50) _)
          (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 4 ≠ 0)) 125)
      have h1 := dvd_sub hlQ hrest
      simpa [Q, add_sub_cancel_right] using h1
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv4
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have hnat_mul : u1.natAbs * Q.natAbs = 2 ^ 4 * 5 ^ 3 * z0.natAbs ^ 5 := by
    have h1 := congrArg Int.natAbs hfactor
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1
  have hcop_nat : u1.natAbs.Coprime Q.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact Int.isCoprime_iff_gcd_eq_one.mp hcop_u1Q
  obtain ⟨c0, dn, hu1_form, hQ_form⟩ := nat_pow5_factor_split hcop_nat
    (fun h2 => (int_odd_iff_not_two_dvd Q).mp hQ_odd (int_dvd_of_natAbs_dvd h2))
    (fun h5 => h5nQ (int_dvd_of_natAbs_dvd h5)) hnat_mul
  set d : ℤ := (dn : ℤ)
  have hQ_eq_d5 : Q = d ^ 5 := by
    have h1 : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (le_of_lt hQ_pos)
    rw [← h1, hQ_form]; push_cast; rfl
  have hd_odd : Odd d := by
    rw [int_odd_iff_not_two_dvd]
    intro h2d
    have h2Q : (2 : ℤ) ∣ Q := by rw [hQ_eq_d5]; exact dvd_pow h2d (by decide : 5 ≠ 0)
    exact (int_odd_iff_not_two_dvd Q).mp hQ_odd h2Q
  have h5nd : ¬ (5 : ℤ) ∣ d := by
    intro h5d
    exact h5nQ (by rw [hQ_eq_d5]; exact dvd_pow h5d (by decide : 5 ≠ 0))
  have hbez : ∃ s t : ℤ, s * (2 * (v ^ 2 + 25 * u1 ^ 2)) + t * (100 * u1 ^ 2) = 100 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (v ^ 2) (u1 ^ 2) := (hu1v_cop.symm.pow_left).pow_right
    exact ⟨50 * s0, t0 - 25 * s0, by linear_combination 100 * hst0⟩
  have hcop100 : IsCoprime d 100 := by
    have h2 := int_isCoprime_prime Nat.prime_two ((int_odd_iff_not_two_dvd d).mp hd_odd)
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nd
    have h := (h2.pow_right (n := 2)).mul_right (h5.pow_right (n := 2))
    simpa using h
  have h5αb : (5 : ℤ) ∣ 20 * u1 ^ 2 := ⟨4 * u1 ^ 2, by ring⟩
  have h5αa : ¬ (5 : ℤ) ∣ v ^ 2 + 15 * u1 ^ 2 := by
    intro h5a'
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub h5a' (⟨3 * u1 ^ 2, by ring⟩ : (5 : ℤ) ∣ 15 * u1 ^ 2)
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hN1_pow5⟩ := golden_pow5_coords
    (a0 := v ^ 2 + 15 * u1 ^ 2) (b0 := 20 * u1 ^ 2) (d := d)
    (by rw [← hQ_eq_d5]; dsimp only [Q]; ring) (by ring) (by ring) hbez hcop100 h5αb h5αa
  set A : ℤ := 2 * βa + βb
  set B : ℤ := βb
  have hQ5_eq : 64 * u1 ^ 2 = B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4) := by
    have h1 : 5 * (64 * u1 ^ 2) = 5 * (B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4)) := by
      linear_combination hQ5
    linarith only [h1]
  have hP5_eq : 32 * (v ^ 2 + 25 * u1 ^ 2) = A * (A ^ 4 + 50 * A ^ 2 * B ^ 2 + 125 * B ^ 4) := by
    linear_combination hP5
  have h2B : (2 : ℤ) ∣ B := by
    by_contra h2nB
    have hB_odd : Odd B := (int_odd_iff_not_two_dvd B).mpr h2nB
    have hA_odd : Odd A := by
      obtain ⟨k, hk⟩ := hB_odd
      exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
    obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA_odd hB_odd
    rw [hq32] at hQ5_eq
    obtain ⟨kB, hkB⟩ := hB_odd
    rw [hkB] at hQ5_eq
    have hL : 64 * u1 ^ 2 = 32 * (2 * u1 ^ 2) := by ring
    have hR : (2 * kB + 1) * (32 * q32 + 16) =
        32 * (2 * kB * q32 + kB + q32) + 16 := by ring
    omega
  have h2A : (2 : ℤ) ∣ A := by
    obtain ⟨k, hk⟩ := h2B
    exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
  obtain ⟨a1, ha1_eq⟩ := h2A
  obtain ⟨b1, hb1_eq⟩ := h2B
  have hmul1 : 2 * u1 ^ 2 = b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hQ5_eq
    have h1 : 32 * (2 * u1 ^ 2) = 32 * (b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) := by
      linear_combination hQ5_eq
    linarith only [h1]
  have hP1 : v ^ 2 + 25 * u1 ^ 2 = a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hP5_eq
    have h1 : 32 * (v ^ 2 + 25 * u1 ^ 2) =
        32 * (a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4)) := by
      linear_combination hP5_eq
    linarith only [h1]
  have hN1 : βn = a1 ^ 2 - 5 * b1 ^ 2 := by
    rw [ha1_eq, hb1_eq] at hNβ
    have h1 : 4 * βn = 4 * (a1 ^ 2 - 5 * b1 ^ 2) := by linear_combination hNβ
    linarith only [h1]
  have hb1_ne : b1 ≠ 0 := by
    intro h0; rw [h0] at hmul1
    have hu12_pos : 0 < u1 ^ 2 := sq_pos_of_ne_zero hu1_ne
    nlinarith only [hmul1, hu12_pos]
  have hcop1 : IsCoprime a1 b1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hla1 : (l : ℤ) ∣ a1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlb1 : (l : ℤ) ∣ b1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlP : (l : ℤ) ∣ v ^ 2 + 25 * u1 ^ 2 := by rw [hP1]; exact dvd_mul_of_dvd_left hla1 _
    have hlQ : (l : ℤ) ∣ 2 * u1 ^ 2 := by rw [hmul1]; exact dvd_mul_of_dvd_left hlb1 _
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlP
      obtain ⟨k, hk⟩ := huv_opp
      obtain ⟨t, ht⟩ := hlP
      rcases int_two_dvd_or_odd u1 with ⟨ju, hju⟩ | ⟨ju, hju⟩
      · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
        · omega
        · rw [hju, hjv] at ht
          have h1 : (2 * jv + 1) ^ 2 + 25 * (2 * ju) ^ 2 =
              2 * (2 * jv ^ 2 + 2 * jv + 50 * ju ^ 2) + 1 := by ring
          omega
      · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
        · rw [hju, hjv] at ht
          have h1 : (2 * jv) ^ 2 + 25 * (2 * ju + 1) ^ 2 =
              2 * (2 * jv ^ 2 + 50 * ju ^ 2 + 50 * ju + 12) + 1 := by ring
          omega
        · omega
    have hlu12 : (l : ℤ) ∣ u1 ^ 2 := by
      have hcl2 : IsCoprime (l : ℤ) 2 := by
        simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
      exact hcl2.dvd_of_dvd_mul_left hlQ
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlu1 : (l : ℤ) ∣ u1 := hl_int.dvd_of_dvd_pow hlu12
    have hlv2 : (l : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub hlP (dvd_mul_of_dvd_right hlu12 25)
      simpa [add_sub_cancel_right] using h1
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv2
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu1 hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5na1 : ¬ (5 : ℤ) ∣ a1 := by
    intro h5a1
    have h5N : (5 : ℤ) ∣ βn := by
      rw [hN1]; exact dvd_sub (dvd_pow h5a1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5d5 : (5 : ℤ) ∣ d ^ 5 := by rw [← hN1_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nd (hp5.dvd_of_dvd_pow h5d5)
  set Q1 : ℤ := a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4
  have hQ1_pos : 0 < Q1 := by
    dsimp only [Q1]
    have hb4 : 0 < b1 ^ 4 := by
      have : 0 < b1 ^ 2 := sq_pos_of_ne_zero hb1_ne
      nlinarith only [this]
    have ha4 : 0 ≤ a1 ^ 4 := by nlinarith only [sq_nonneg (a1 ^ 2)]
    have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
    linarith only [hb4, ha4, hab]
  have hQ1_odd : Odd Q1 := by
    apply quartic_odd_of_sq_diff_odd
    rw [← hN1, int_odd_iff_not_two_dvd]
    intro h2N
    have h2d5 : (2 : ℤ) ∣ d ^ 5 := by rw [← hN1_pow5]; exact dvd_pow h2N (by decide : 5 ≠ 0)
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact (int_odd_iff_not_two_dvd d).mp hd_odd (hp2.dvd_of_dvd_pow h2d5)
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5q
    have h5a14 : (5 : ℤ) ∣ a1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 :=
        ⟨2 * a1 ^ 2 * b1 ^ 2 + b1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [Q1, add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na1 (hp5.dvd_of_dvd_pow h5a14)
  have hnat_mul1 : b1.natAbs * Q1.natAbs = 2 ^ 9 * 5 ^ 6 * (c0 ^ 2) ^ 5 := by
    have h1 := congrArg Int.natAbs hmul1
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    change 2 * u1.natAbs ^ 2 = b1.natAbs * Q1.natAbs at h1
    rw [← h1, hu1_form]
    ring
  have hcop_nat1 : b1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_mul_quartic hcop1)
  obtain ⟨m1, w1n, hb1_form, hQ1_form⟩ := nat_pow5_factor_split hcop_nat1
    (fun h2 => (int_odd_iff_not_two_dvd Q1).mp hQ1_odd (int_dvd_of_natAbs_dvd h2))
    (fun h5 => h5nQ1 (int_dvd_of_natAbs_dvd h5)) hnat_mul1
  have ha1_odd : Odd a1 := by
    have h2b1 : (2 : ℤ) ∣ b1 := by
      have h1 : 2 ∣ b1.natAbs := by
        rw [hb1_form]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by decide)) _) _
      exact int_dvd_of_natAbs_dvd h1
    rw [int_odd_iff_not_two_dvd]
    intro h2a1
    have hgcd1 : Int.gcd a1 b1 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop1
    have h2g : 2 ∣ Int.gcd a1 b1 := Int.dvd_gcd h2a1 h2b1
    rw [hgcd1] at h2g; omega
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  exact no_sol_even b1.natAbs a1 b1 (w1n : ℤ) m1 9 6 rfl hb1_ne hcop1 ha1_odd
    (by decide) (by decide) hb1_form hQ1_eq_w1

private theorem case2b {x y z : ℤ} (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0)
    (hxy : IsCoprime x y) (h5z : (5 : ℤ) ∣ z) (hz_odd : Odd z)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hxy_opp : Odd (x + y) := by
    rw [int_odd_iff_not_two_dvd]
    intro h2xy
    obtain ⟨k, hk⟩ := h2xy
    obtain ⟨kz, rfl⟩ := hz_odd
    have h1 : x ^ 5 + y ^ 5 = (x + y) * (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) := by ring
    have h2 : (2 : ℤ) ∣ x ^ 5 + y ^ 5 := by rw [h1, hk]; exact dvd_mul_of_dvd_left ⟨k, rfl⟩ _
    obtain ⟨m, hm⟩ := h2
    have h3 : (2 * kz + 1) ^ 5 =
        2 * (16 * kz ^ 5 + 40 * kz ^ 4 + 40 * kz ^ 3 + 20 * kz ^ 2 + 5 * kz) + 1 := by ring
    omega
  set u : ℤ := x + y
  set v : ℤ := x - y
  have hu_odd : Odd u := hxy_opp
  have hv_odd : Odd v := by
    obtain ⟨k, hk⟩ := hu_odd
    exact ⟨k - y, by dsimp only [u, v] at hk ⊢; linarith only [hk]⟩
  have hv_ne : v ≠ 0 := by obtain ⟨k, hk⟩ := hv_odd; omega
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlv : (l : ℤ) ∣ v := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlu
      exact (int_odd_iff_not_two_dvd u).mp hu_odd hlu
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hl2x : (l : ℤ) ∣ 2 * x := by
      have : 2 * x = u + v := by dsimp only [u, v]; ring
      rw [this]; exact dvd_add hlu hlv
    have hl2y : (l : ℤ) ∣ 2 * y := by
      have : 2 * y = u - v := by dsimp only [u, v]; ring
      rw [this]; exact dvd_sub hlu hlv
    have hlx : (l : ℤ) ∣ x := hcl2.dvd_of_dvd_mul_left hl2x
    have hly : (l : ℤ) ∣ y := hcl2.dvd_of_dvd_mul_left hl2y
    have hgcd1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hlg : l ∣ Int.gcd x y := Int.dvd_gcd hlx hly
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5u : (5 : ℤ) ∣ u := five_dvd_add_of_five_dvd_sum_pow5 h5z heq
  obtain ⟨u1, hu1_eq⟩ := h5u
  have hu1_odd : Odd u1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2u1
    have h2u : (2 : ℤ) ∣ u := by rw [hu1_eq]; exact dvd_mul_of_dvd_right h2u1 5
    exact (int_odd_iff_not_two_dvd u).mp hu_odd h2u
  have h5nv : ¬ (5 : ℤ) ∣ v := by
    intro h5v
    have hgcd1 : Int.gcd u v = 1 := Int.isCoprime_iff_gcd_eq_one.mp huv_cop
    have h5g : 5 ∣ Int.gcd u v := Int.dvd_gcd ⟨u1, hu1_eq⟩ h5v
    rw [hgcd1] at h5g; omega
  have hu1v_cop : IsCoprime u1 v := by
    rw [hu1_eq] at huv_cop
    exact huv_cop.of_mul_left_right
  obtain ⟨z0, hz0_eq⟩ : (5 : ℤ) ∣ -z := dvd_neg.mpr h5z
  obtain ⟨q32, hq32⟩ := odd_quartic_v_mod32 hu1_odd hv_odd
  set Q : ℤ := 2 * q32 + 1
  have hQ_def : v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 = 16 * Q := by
    dsimp only [Q]; linarith only [hq32]
  have hQ_pos : 0 < Q := by
    have hv4 : 0 < v ^ 4 := by
      have : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
      nlinarith only [this]
    have hu4 : 0 ≤ u1 ^ 4 := by nlinarith only [sq_nonneg (u1 ^ 2)]
    have huv : 0 ≤ u1 ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg u1) (sq_nonneg v)
    linarith only [hQ_def, hv4, hu4, huv]
  have hfactor : u1 * Q = 5 ^ 3 * z0 ^ 5 := by
    have h1 : 16 * (x ^ 5 + y ^ 5) = u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by
      dsimp only [u, v]; ring
    have h2 : u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) =
        25 * u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) := by
      rw [hu1_eq]; ring
    have h3 : 16 * (-z) ^ 5 = 25 * u1 * (16 * Q) := by
      rw [← hQ_def, ← h2, ← h1]
      linear_combination -16 * heq
    rw [hz0_eq] at h3
    have h4 : 400 * (u1 * Q) = 400 * (5 ^ 3 * z0 ^ 5) := by linear_combination -h3
    linarith only [h4]
  have h5nQ : ¬ (5 : ℤ) ∣ Q := by
    intro h5Q
    have h5q : (5 : ℤ) ∣ v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      rw [hQ_def]; exact dvd_mul_of_dvd_right h5Q 16
    have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
      have hrest : (5 : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        ⟨10 * u1 ^ 2 * v ^ 2 + 25 * u1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v4)
  have hcop_u1Q : IsCoprime u1 Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlQ : (l : ℤ) ∣ Q := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl16Q : (l : ℤ) ∣ v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      rw [hQ_def]; exact dvd_mul_of_dvd_right hlQ 16
    have hlv4 : (l : ℤ) ∣ v ^ 4 := by
      have hrest : (l : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 2 ≠ 0)) 50) _)
          (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 4 ≠ 0)) 125)
      have h1 := dvd_sub hl16Q hrest
      simpa [add_sub_cancel_right] using h1
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv4
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have hnat_mul : u1.natAbs * Q.natAbs = 2 ^ 0 * 5 ^ 3 * z0.natAbs ^ 5 := by
    have h1 := congrArg Int.natAbs hfactor
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa [pow_zero, one_mul] using h1
  have hcop_nat : u1.natAbs.Coprime Q.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact Int.isCoprime_iff_gcd_eq_one.mp hcop_u1Q
  have hQ_n2 : ¬ 2 ∣ Q.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q] at hk; omega
  obtain ⟨c0, dn, hu1_form0, hQ_form⟩ := nat_pow5_factor_split hcop_nat hQ_n2
    (fun h5 => h5nQ (int_dvd_of_natAbs_dvd h5)) hnat_mul
  have hu1_form : u1.natAbs = 5 ^ 3 * c0 ^ 5 := by simpa [pow_zero, one_mul] using hu1_form0
  set d : ℤ := (dn : ℤ)
  have hQ_eq_d5 : Q = d ^ 5 := by
    have h1 : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (le_of_lt hQ_pos)
    rw [← h1, hQ_form]; push_cast; rfl
  have h5nd : ¬ (5 : ℤ) ∣ d := by
    intro h5d; exact h5nQ (by rw [hQ_eq_d5]; exact dvd_pow h5d (by decide : 5 ≠ 0))
  have h4div : (4 : ℤ) ∣ v ^ 2 + 15 * u1 ^ 2 := by
    obtain ⟨rv, hrv⟩ := int_sq_mod8_of_odd hv_odd
    obtain ⟨ru, hru⟩ := int_sq_mod8_of_odd hu1_odd
    exact ⟨2 * rv + 30 * ru + 4, by linarith only [hrv, hru]⟩
  obtain ⟨r0, hr0⟩ := h4div
  have hα_norm : r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2 = d ^ 5 := by
    have h16 : 16 * (r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2) =
        v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      calc
        16 * (r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2)
            = (4 * r0) ^ 2 + 4 * (4 * r0) * (5 * u1 ^ 2) - 16 * (5 * u1 ^ 2) ^ 2 := by ring
        _ = (v ^ 2 + 15 * u1 ^ 2) ^ 2 + 4 * (v ^ 2 + 15 * u1 ^ 2) * (5 * u1 ^ 2) -
            16 * (5 * u1 ^ 2) ^ 2 := by rw [← hr0]
        _ = v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by ring
    linarith only [h16, hQ_def, hQ_eq_d5]
  have hbez : ∃ s t : ℤ, s * (2 * r0 + 5 * u1 ^ 2) + t * (25 * u1 ^ 2) = 25 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (v ^ 2) (u1 ^ 2) := (hu1v_cop.symm.pow_left).pow_right
    have hM2 : 2 * (2 * r0 + 5 * u1 ^ 2) = v ^ 2 + 25 * u1 ^ 2 := by linarith only [hr0]
    exact ⟨50 * s0, t0 - 25 * s0, by linear_combination 25 * s0 * hM2 + 25 * hst0⟩
  have hcop25 : IsCoprime d 25 := by
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nd
    simpa using h5.pow_right (n := 2)
  have h5αb : (5 : ℤ) ∣ 5 * u1 ^ 2 := ⟨u1 ^ 2, rfl⟩
  have h5αa : ¬ (5 : ℤ) ∣ r0 := by
    intro h5r0
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      have h1 : v ^ 2 = 4 * r0 - 15 * u1 ^ 2 := by linarith only [hr0]
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right h5r0 4) ⟨3 * u1 ^ 2, by ring⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hNβ_pow5⟩ := golden_pow5_coords
    (a0 := r0) (b0 := 5 * u1 ^ 2) (d := d) hα_norm rfl (by ring) hbez hcop25 h5αb h5αa
  set A1 : ℤ := 2 * βa + βb
  set B1 : ℤ := βb
  have hQ5_eq : 16 * u1 ^ 2 = B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4) := by
    have h1 : 5 * (16 * u1 ^ 2) = 5 * (B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4)) := by
      linear_combination hQ5
    linarith only [h1]
  have hP5_eq : 8 * (v ^ 2 + 25 * u1 ^ 2) = A1 * (A1 ^ 4 + 50 * A1 ^ 2 * B1 ^ 2 + 125 * B1 ^ 4) := by
    linear_combination hP5 + 8 * hr0
  have hB1_odd : Odd B1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2B1
    have h2A1 : (2 : ℤ) ∣ A1 := by
      obtain ⟨k, hk⟩ := h2B1
      exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
    obtain ⟨a1', ha1'⟩ := h2A1
    obtain ⟨b1', hb1'⟩ := h2B1
    rw [ha1', hb1'] at hQ5_eq
    obtain ⟨ku, hku⟩ := hu1_odd
    rw [hku] at hQ5_eq
    have hL : 16 * (2 * ku + 1) ^ 2 = 32 * (2 * ku ^ 2 + 2 * ku) + 16 := by ring
    have hR : (2 * b1') * ((2 * a1') ^ 4 + 10 * (2 * a1') ^ 2 * (2 * b1') ^ 2 + 5 * (2 * b1') ^ 4) =
        32 * (b1' * (a1' ^ 4 + 10 * a1' ^ 2 * b1' ^ 2 + 5 * b1' ^ 4)) := by ring
    omega
  have hA1_odd : Odd A1 := by
    obtain ⟨k, hk⟩ := hB1_odd
    exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
  have hB1_ne : B1 ≠ 0 := by obtain ⟨k, hk⟩ := hB1_odd; omega
  have hcop1 : IsCoprime A1 B1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlA1 : (l : ℤ) ∣ A1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlB1 : (l : ℤ) ∣ B1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlB1
      exact (int_odd_iff_not_two_dvd B1).mp hB1_odd hlB1
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hlP : (l : ℤ) ∣ 8 * (v ^ 2 + 25 * u1 ^ 2) := by
      rw [hP5_eq]; exact dvd_mul_of_dvd_left hlA1 _
    have hlQ : (l : ℤ) ∣ 16 * u1 ^ 2 := by
      rw [hQ5_eq]; exact dvd_mul_of_dvd_left hlB1 _
    have hlu12 : (l : ℤ) ∣ u1 ^ 2 :=
      (hcl2.pow_right (n := 4)).dvd_of_dvd_mul_left (by simpa using hlQ)
    have hlP' : (l : ℤ) ∣ v ^ 2 + 25 * u1 ^ 2 :=
      (hcl2.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hlP)
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlu1 : (l : ℤ) ∣ u1 := hl_int.dvd_of_dvd_pow hlu12
    have hlv2 : (l : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub hlP' (dvd_mul_of_dvd_right hlu12 25)
      simpa [add_sub_cancel_right] using h1
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv2
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu1 hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

  have h5nA1 : ¬ (5 : ℤ) ∣ A1 := by
    intro h5A1
    have h5N4 : (5 : ℤ) ∣ 4 * βn := by
      rw [hNβ]; exact dvd_sub (dvd_pow h5A1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5N : (5 : ℤ) ∣ βn :=
      ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 4)).symm).dvd_of_dvd_mul_left h5N4
    have h5d5 : (5 : ℤ) ∣ d ^ 5 := by rw [← hNβ_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nd (hp5.dvd_of_dvd_pow h5d5)
  obtain ⟨q32', hq32'⟩ := odd_quartic_A_mod32 hA1_odd hB1_odd
  set Q1 : ℤ := 2 * q32' + 1
  have hQ1_def : A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * Q1 := by
    dsimp only [Q1]; linarith only [hq32']
  have hQ1_pos : 0 < Q1 := by
    have hB4 : 0 < B1 ^ 4 := by
      have : 0 < B1 ^ 2 := sq_pos_of_ne_zero hB1_ne
      nlinarith only [this]
    have hA4 : 0 ≤ A1 ^ 4 := by nlinarith only [sq_nonneg (A1 ^ 2)]
    have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
    linarith only [hQ1_def, hB4, hA4, hAB]
  have hmul1 : u1 ^ 2 = B1 * Q1 := by
    rw [hQ1_def] at hQ5_eq
    have h1 : 16 * u1 ^ 2 = 16 * (B1 * Q1) := by linear_combination hQ5_eq
    linarith only [h1]
  have hcop_BQ : IsCoprime B1 Q1 := by
    have h1 := coprime_of_mul_quartic hcop1
    rw [hQ1_def] at h1
    exact h1.of_mul_right_right
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5Q1
    have h5q : (5 : ℤ) ∣ A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 := by
      rw [hQ1_def]; exact dvd_mul_of_dvd_right h5Q1 16
    have h5A14 : (5 : ℤ) ∣ A1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 :=
        ⟨2 * A1 ^ 2 * B1 ^ 2 + B1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA1 (hp5.dvd_of_dvd_pow h5A14)
  have hnat_mul1 : B1.natAbs * Q1.natAbs = 2 ^ 0 * 5 ^ 6 * (c0 ^ 2) ^ 5 := by
    have h1 := congrArg Int.natAbs hmul1
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    rw [← h1, hu1_form]
    ring
  have hcop_nat1 : B1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_BQ
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q1 := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q1] at hk; omega
  obtain ⟨m1, w1n, hB1_form0, hQ1_form⟩ := nat_pow5_factor_split hcop_nat1 hQ1_n2
    (fun h5 => h5nQ1 (int_dvd_of_natAbs_dvd h5)) hnat_mul1
  have hB1_form : B1.natAbs = 5 ^ 6 * m1 ^ 5 := by simpa [pow_zero, one_mul] using hB1_form0
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  exact no_sol_odd B1.natAbs A1 B1 (w1n : ℤ) m1 6 rfl hB1_ne hcop1 hA1_odd hB1_odd
    (by decide) hB1_form (by rw [hQ1_def, hQ1_eq_w1])

-- Section 7: Case I (mod 25) and Main Theorem BealConjecture.flt5

private theorem zmod25_pow5_mem :
    ∀ x : ZMod 25, 5 * x = 0 ∨ x ^ 5 ∈ ([1, 7, 18, 24] : List (ZMod 25)) := by decide

private theorem zmod25_pow5_no_sum :
    ∀ u ∈ ([1, 7, 18, 24] : List (ZMod 25)), ∀ v ∈ ([1, 7, 18, 24] : List (ZMod 25)),
      -(u + v) ∉ ([1, 7, 18, 24] : List (ZMod 25)) := by decide

private theorem zmod25_not_mult5 {a : ℤ} (hna : ¬ (5 : ℤ) ∣ a) :
    (a : ZMod 25) ^ 5 ∈ ([1, 7, 18, 24] : List (ZMod 25)) := by
  rcases zmod25_pow5_mem (a : ZMod 25) with h5 | hmem
  · exfalso
    have hcast : ((5 * a : ℤ) : ZMod 25) = 0 := by push_cast; exact h5
    have h25 : (25 : ℤ) ∣ 5 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * a) 25).mp hcast
    obtain ⟨k, hk⟩ := h25
    exact hna ⟨k, by linarith only [hk]⟩
  · exact hmem

private theorem case1 {x y z : ℤ}
    (hnx : ¬ (5 : ℤ) ∣ x) (hny : ¬ (5 : ℤ) ∣ y) (hnz : ¬ (5 : ℤ) ∣ z)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hx := zmod25_not_mult5 hnx
  have hy := zmod25_not_mult5 hny
  have hz := zmod25_not_mult5 hnz
  have hmod : -((x : ZMod 25) ^ 5 + (y : ZMod 25) ^ 5) = (z : ZMod 25) ^ 5 := by
    have h := congrArg (fun n : ℤ => (n : ZMod 25)) heq
    push_cast at h
    exact eq_of_sub_eq_zero (by linear_combination -h)
  exact zmod25_pow5_no_sum _ hx _ hy (by rw [hmod]; exact hz)

private theorem pairwise_coprime_pow5 {x y z : ℤ} (hxy : IsCoprime x y)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : IsCoprime y z ∧ IsCoprime z x := by
  have haux : ∀ a b c : ℤ, IsCoprime a b → a ^ 5 + b ^ 5 + c ^ 5 = 0 → IsCoprime b c := by
    intro a b c hab hsum
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlb : (l : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlc : (l : ℤ) ∣ c := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hla5 : (l : ℤ) ∣ a ^ 5 := by
      have h1 : a ^ 5 = -(b ^ 5 + c ^ 5) := by linarith only [hsum]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hlb (by decide : 5 ≠ 0))
        (dvd_pow hlc (by decide : 5 ≠ 0)))
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla5
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hab
    have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  exact ⟨haux x y z hxy heq, (haux y x z hxy.symm (by linarith only [heq])).symm⟩

private theorem case2_dispatch {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5z : (5 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  rcases int_two_dvd_or_odd z with ⟨k, rfl⟩ | hz_odd
  · exact case2a hx hy hz hxy hyz hzx h5z ⟨k, rfl⟩ heq
  · exact case2b hx hy hz hxy h5z hz_odd heq

private theorem flt5_int {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  obtain ⟨hyz, hzx⟩ := pairwise_coprime_pow5 hxy heq
  by_cases h5z : (5 : ℤ) ∣ z
  · exact case2_dispatch hx hy hz hxy hyz hzx h5z heq
  by_cases h5x : (5 : ℤ) ∣ x
  · exact case2_dispatch hy hz hx hyz hzx hxy h5x (by linarith only [heq])
  by_cases h5y : (5 : ℤ) ∣ y
  · exact case2_dispatch hz hx hy hzx hxy hyz h5y (by linarith only [heq])
  exact case1 h5x h5y h5z heq

private theorem flt5_theorem : FermatLastTheoremFor 5 := by
  intro a b c ha hb hc heq
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc5 : d ^ 5 ∣ c ^ 5 := by
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd hda 5) (pow_dvd_pow_of_dvd hdb 5)
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp hdc5
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', hc'⟩ := hdc
  have ha'_ne : a' ≠ 0 := by intro h0; exact ha (by rw [ha', h0, mul_zero])
  have hb'_ne : b' ≠ 0 := by intro h0; exact hb (by rw [hb', h0, mul_zero])
  have hc'_ne : c' ≠ 0 := by intro h0; exact hc (by rw [hc', h0, mul_zero])
  have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 := by
    have hd5_pos : 0 < d ^ 5 := pow_pos hd_pos 5
    have hmul : d ^ 5 * (a' ^ 5 + b' ^ 5) = d ^ 5 * c' ^ 5 := by
      calc
        d ^ 5 * (a' ^ 5 + b' ^ 5) = (d * a') ^ 5 + (d * b') ^ 5 := by
          rw [mul_pow, mul_pow, mul_add]
        _ = a ^ 5 + b ^ 5 := by rw [← ha', ← hb']
        _ = c ^ 5 := heq
        _ = (d * c') ^ 5 := by rw [hc']
        _ = d ^ 5 * c' ^ 5 := by rw [mul_pow]
    exact Nat.eq_of_mul_eq_mul_left hd5_pos hmul
  have hcop_nat : a'.Coprime b' := by
    have h1 : d * Nat.gcd a' b' = d := by
      calc
        d * Nat.gcd a' b' = Nat.gcd (d * a') (d * b') := (Nat.gcd_mul_left d a' b').symm
        _ = Nat.gcd a b := by rw [← ha', ← hb']
        _ = d := rfl
    have h2 : Nat.gcd a' b' = 1 := by
      have : d * Nat.gcd a' b' = d * 1 := by simpa using h1
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    exact Nat.coprime_iff_gcd_eq_one.mpr h2
  have hcopZ : IsCoprime (a' : ℤ) (b' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hcop_nat.gcd_eq_one
  have heqZ : (a' : ℤ) ^ 5 + (b' : ℤ) ^ 5 + (-(c' : ℤ)) ^ 5 = 0 := by
    have h1 : (a' : ℤ) ^ 5 + (b' : ℤ) ^ 5 = (c' : ℤ) ^ 5 := by exact_mod_cast heq'
    have h2 : (-(c' : ℤ)) ^ 5 = -(c' : ℤ) ^ 5 := by ring
    linarith only [h1, h2]
  exact flt5_int (by exact_mod_cast ha'_ne) (by exact_mod_cast hb'_ne)
    (by intro h0; exact hc'_ne (by omega)) hcopZ heqZ


private theorem flt5_cofactor_int {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

-- Section 1: Elementary cofactor, coprimality, cyclotomic, and Chebyshev height lemmas

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem dvd_right_of_add_eq {p a b c : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hc : p ∣ c) (heq : a + b = c) : p ∣ b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show p * x ≤ p * y by omega) hp.pos
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
  refine ⟨z, ?_⟩
  rw [hz, mul_add] at hy
  omega

private theorem cofactor_int {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

private theorem cofactor_nat_mod_add {p a b : ℕ} (hodd : Odd p) (hab_pos : 0 < a + b) :
    ((a : ℤ) + (b : ℤ)) ∣
      (((a ^ p + b ^ p) / (a + b) : ℕ) : ℤ) - (p : ℤ) * (a : ℤ) ^ (p - 1) := by
  obtain ⟨φ, hφ, hdiv⟩ := cofactor_int hodd (a : ℤ) (b : ℤ)
  have hmul_nat : (a + b) * ((a ^ p + b ^ p) / (a + b)) = a ^ p + b ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
  have hmul_int : ((a : ℤ) + (b : ℤ)) * (((a ^ p + b ^ p) / (a + b) : ℕ) : ℤ) =
      (a : ℤ) ^ p + (b : ℤ) ^ p := by
    have hc : ((a + b : ℕ) : ℤ) * (((a ^ p + b ^ p) / (a + b) : ℕ) : ℤ) =
        ((a ^ p + b ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
    push_cast at hc
    exact hc
  have hne : ((a : ℤ) + (b : ℤ)) ≠ 0 := by omega
  have hEq : (((a ^ p + b ^ p) / (a + b) : ℕ) : ℤ) = φ :=
    mul_left_cancel₀ hne (hmul_int.trans hφ)
  rw [hEq]
  exact hdiv

private theorem cofactor_odd {p a b : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (ha : 0 < a) (hcop : a.Coprime b) : ((a ^ p + b ^ p) / (a + b)) % 2 = 1 := by
  let Q : ℕ := (a ^ p + b ^ p) / (a + b)
  have hmul : (a + b) * Q = a ^ p + b ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow a b)
  by_cases h2s : (a + b) % 2 = 0
  · have ha_odd : a % 2 = 1 := by
      by_contra ha0
      have ha2 : 2 ∣ a := ⟨a / 2, by omega⟩
      have hb2 : 2 ∣ b := ⟨b / 2, by omega⟩
      have hg2 : 2 ∣ a.gcd b := Nat.dvd_gcd ha2 hb2
      rw [hcop.gcd_eq_one] at hg2
      have h1 : 2 = 1 := Nat.eq_one_of_dvd_one hg2
      omega
    have hdiv := cofactor_nat_mod_add hodd (by omega : 0 < a + b)
    change ((a : ℤ) + (b : ℤ)) ∣ (Q : ℤ) - (p : ℤ) * (a : ℤ) ^ (p - 1) at hdiv
    have h2S : (2 : ℤ) ∣ (a : ℤ) + (b : ℤ) := ⟨((a + b) / 2 : ℕ), by omega⟩
    obtain ⟨m, hm⟩ := dvd_trans h2S hdiv
    have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hap_odd : a ^ (p - 1) % 2 = 1 := by
      rw [Nat.pow_mod, ha_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hpa_odd : (p * a ^ (p - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hp_odd, hap_odd]
    have hcast : ((p * a ^ (p - 1) : ℕ) : ℤ) = (p : ℤ) * (a : ℤ) ^ (p - 1) := by push_cast; rfl
    rw [← hcast] at hm
    omega
  · have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hsum_odd : (a ^ p + b ^ p) % 2 = 1 := by
      rcases ha_mod with ha2 | ha2 <;> rcases hb_mod with hb2 | hb2
      · omega
      · have hap : a ^ p % 2 = 0 := by rw [Nat.pow_mod, ha2, zero_pow (by omega), Nat.zero_mod]
        have hbp : b ^ p % 2 = 1 := by
          rw [Nat.pow_mod, hb2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        rw [Nat.add_mod, hap, hbp]
      · have hap : a ^ p % 2 = 1 := by
          rw [Nat.pow_mod, ha2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hbp : b ^ p % 2 = 0 := by rw [Nat.pow_mod, hb2, zero_pow (by omega), Nat.zero_mod]
        rw [Nat.add_mod, hap, hbp]
      · omega
    by_contra hQ0
    have hQ2 : Q % 2 = 0 := by omega
    have hmul0 : ((a + b) * Q) % 2 = 0 := by rw [Nat.mul_mod, hQ2]; omega
    rw [hmul] at hmul0
    omega

private theorem chebyshev_step (a b k : ℕ) :
    (a + b) * (a ^ k + b ^ k) ≤ 2 * (a ^ (k + 1) + b ^ (k + 1)) := by
  rcases le_total b a with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left h k)
    have hid : 2 * (a ^ (k + 1) + b ^ (k + 1)) =
        (a + b) * (a ^ k + b ^ k) + d * e := by
      rw [pow_succ', pow_succ', he, hd]
      ring
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left h k)
    have hid : 2 * (a ^ (k + 1) + b ^ (k + 1)) =
        (a + b) * (a ^ k + b ^ k) + d * e := by
      rw [pow_succ', pow_succ', he, hd]
      ring
    omega

private theorem chebyshev_pow (a b : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have ih' := ih (by omega)
      have h1 : (a + b) ^ (n + 1) ≤ (a + b) * (2 ^ (n - 1) * (a ^ n + b ^ n)) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left (a + b) ih'
      have h2 : 2 ^ (n - 1) * ((a + b) * (a ^ n + b ^ n)) ≤
          2 ^ (n - 1) * (2 * (a ^ (n + 1) + b ^ (n + 1))) :=
        Nat.mul_le_mul_left (2 ^ (n - 1)) (chebyshev_step a b n)
      have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      calc
        (a + b) ^ (n + 1) ≤ (a + b) * (2 ^ (n - 1) * (a ^ n + b ^ n)) := h1
        _ = 2 ^ (n - 1) * ((a + b) * (a ^ n + b ^ n)) := by ring
        _ ≤ 2 ^ (n - 1) * (2 * (a ^ (n + 1) + b ^ (n + 1))) := h2
        _ = 2 ^ n * (a ^ (n + 1) + b ^ (n + 1)) := by rw [hpow]; ring

private theorem pow_add_pow_lt_add_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, 2 ≤ k → a ^ k + b ^ k < (a + b) ^ k := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro hk
    by_cases hn1 : n = 1
    · subst hn1
      have hexp : (a + b) ^ (1 + 1) = a ^ (1 + 1) + 2 * (a * b) + b ^ (1 + 1) := by ring
      have hab_pos : 0 < a * b := Nat.mul_pos ha hb
      omega
    · have hlt := ih (by omega)
      have h1 : a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) * (a ^ n + b ^ n) := by
        have heq : (a + b) * (a ^ n + b ^ n) =
            a ^ (n + 1) + b ^ (n + 1) + a * b ^ n + b * a ^ n := by
          rw [pow_succ', pow_succ']
          ring
        omega
      have h2 : (a + b) * (a ^ n + b ^ n) < (a + b) * (a + b) ^ n :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      rw [pow_succ' (a + b)]
      exact lt_of_le_of_lt h1 h2

private theorem mod_two_mul_prime_eq_one {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) → b % (2 * p) = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hprimes
    by_cases hb1 : b = 1
    · rw [hb1]
      exact Nat.mod_eq_of_lt (by omega)
    · have hq : b.minFac.Prime := Nat.minFac_prime (by omega)
      have hqb : b.minFac ∣ b := Nat.minFac_dvd b
      obtain ⟨b', hb'⟩ := hqb
      have hb'_pos : 0 < b' := by
        by_contra h0
        have hz : b' = 0 := by omega
        rw [hz, mul_zero] at hb'
        omega
      have hq2 : 2 ≤ b.minFac := hq.two_le
      have hb'_lt : b' < b := by
        have hle : 2 * b' ≤ b.minFac * b' := Nat.mul_le_mul_right b' hq2
        omega
      have hb'_mod : b' % (2 * p) = 1 := by
        apply ih b' hb'_lt hb'_pos
        intro q hqp hqb'
        exact hprimes q hqp (dvd_trans hqb' ⟨b.minFac, by rw [mul_comm]; exact hb'⟩)
      have hq_div : 2 * p ∣ b.minFac - 1 := hprimes b.minFac hq (Nat.minFac_dvd b)
      obtain ⟨m, hm⟩ := hq_div
      have hq_eq : b.minFac = 1 + 2 * p * m := by omega
      have hq_mod : b.minFac % (2 * p) = 1 := by
        rw [hq_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hb', Nat.mul_mod, hq_mod, hb'_mod, one_mul, Nat.mod_eq_of_lt (by omega)]

private theorem ge_two_mul_prime_succ {p b : ℕ} (hb2 : 2 ≤ b)
    (hb_mod : b % (2 * p) = 1) : 2 * p + 1 ≤ b := by
  have hdiv := Nat.div_add_mod b (2 * p)
  by_cases h0 : b / (2 * p) = 0
  · rw [h0, mul_zero, zero_add, hb_mod] at hdiv
    omega
  · have hge : 2 * p * 1 ≤ 2 * p * (b / (2 * p)) :=
      Nat.mul_le_mul_left (2 * p) (Nat.pos_of_ne_zero h0)
    omega

private theorem coprime_of_dvd_add {a b s : ℕ} (hcop : a.Coprime b) (hs : s ∣ a + b) :
    a.Coprime s ∧ b.Coprime s := by
  constructor
  · by_contra hnot
    obtain ⟨q, hq, hqa, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqb : q ∣ b := dvd_right_of_add_eq hq hqa (dvd_trans hqs hs) rfl
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · by_contra hnot
    obtain ⟨q, hq, hqb, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqa : q ∣ a := dvd_right_of_add_eq hq hqb (dvd_trans hqs hs) (by ring)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

-- Section 2: Zero-set_option Sophie Germain / Legendre Case I engine (m ∈ {2, 4, 8, 10, 14, 16})

private theorem barlow_step {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w : ℤ} (huv : IsCoprime u v)
    (h : u ^ p + v ^ p + w ^ p = 0) (hw : ¬ (p : ℤ) ∣ w) :
    ∃ a α : ℤ, u + v = a ^ p ∧ (u + v) ∣ α ^ p - (p : ℤ) * u ^ (p - 1) := by
  obtain ⟨φ, hφ, hdiv⟩ := cofactor_int hodd u v
  have hprod : (u + v) * φ = (-w) ^ p := by
    rw [Odd.neg_pow hodd, ← hφ]
    linear_combination h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnp : ¬ (p : ℤ) ∣ u + v := by
    intro hd
    have h1 : (p : ℤ) ∣ (-w) ^ p := by
      rw [← hprod]
      exact Dvd.dvd.mul_right hd φ
    exact hw ((dvd_neg).mp (hpZ.dvd_of_dvd_pow h1))
  have hcop : IsCoprime (u + v) φ := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, -⟩
      exact hnp (by rw [h1]; exact dvd_zero _)
    · intro l hl hl1 hl2
      have h3 : l ∣ (p : ℤ) * u ^ (p - 1) := by
        have h4 := dvd_sub hl2 (hl1.trans hdiv)
        rwa [sub_sub_cancel] at h4
      rcases hl.dvd_or_dvd h3 with h4 | h4
      · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp h4
        exact hnp (hassoc.dvd_iff_dvd_left.mp hl1)
      · have hu : l ∣ u := hl.dvd_of_dvd_pow h4
        have hv : l ∣ v := by
          have h5 := dvd_sub hl1 hu
          rwa [add_sub_cancel_left] at h5
        exact hl.not_isUnit (huv.isUnit_of_dvd' hu hv)
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
  obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd hprod
  refine ⟨a, α, ha, ?_⟩
  rw [← hα]
  exact hdiv

private theorem not_both_zero_zmod {q : ℕ} [Fact q.Prime] {x z : ℤ} (h : IsCoprime x z)
    (hx : (x : ZMod q) = 0) (hz : (z : ZMod q) = 0) : False := by
  obtain ⟨u, v, huv⟩ := h
  have hc := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at hc
  rw [hx, hz] at hc
  simp at hc

private theorem sg_core {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hx : (x : ZMod q) = 0) : False := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨a, α, ha, hα⟩ := barlow_step hp hodd hyz (by linear_combination h) hpx
  obtain ⟨b, -, hb, -⟩ := barlow_step hp hodd hxz.symm (by linear_combination h) hpy
  obtain ⟨c, -, hc, -⟩ := barlow_step hp hodd hxy h hpz
  have ha' : (y : ZMod q) + (z : ZMod q) = (a : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) ha
  have hb' : (z : ZMod q) + (x : ZMod q) = (b : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hb
  have hc' : (x : ZMod q) + (y : ZMod q) = (c : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hc
  rw [hx, add_zero] at hb'
  rw [hx, zero_add] at hc'
  have hy0 : (y : ZMod q) ≠ 0 := fun h0 => not_both_zero_zmod hxy hx h0
  have hz0 : (z : ZMod q) ≠ 0 := fun h0 => not_both_zero_zmod hxz hx h0
  have hsum : (c : ZMod q) ^ p + (b : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [Odd.neg_pow hodd, ← hc', ← hb', ← ha']
    ring
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro t
    apply hy0
    rw [hc', t, zero_pow hp0]
  have hyz0 : (y : ZMod q) + (z : ZMod q) = 0 := by
    rcases hA _ _ _ hsum with t | t | t
    · exact absurd t hc0
    · exfalso
      apply hz0
      rw [hb', t, zero_pow hp0]
    · rw [ha', neg_eq_zero.mp t, zero_pow hp0]
  obtain ⟨k, hk⟩ := hα
  have hk' : (α : ZMod q) ^ p - (p : ZMod q) * (y : ZMod q) ^ (p - 1)
      = ((y : ZMod q) + (z : ZMod q)) * (k : ZMod q) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hk
  rw [hyz0, zero_mul] at hk'
  have hαp : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := sub_eq_zero.mp hk'
  have hd0 : ((c : ZMod q) ^ (p - 1)) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc0)
  have hy1 : (y : ZMod q) ^ (p - 1) = ((c : ZMod q) ^ (p - 1)) ^ p := by
    rw [hc', ← pow_mul, ← pow_mul, mul_comm]
  apply hB ((α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹)
  rw [mul_pow, inv_pow, hαp, hy1]
  exact mul_inv_cancel_right₀ hd0 _

private theorem sg_criterion {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hcon
  have hpx : ¬ (p : ℤ) ∣ x := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_right hd y) z)
  have hpy : ¬ (p : ℤ) ∣ y := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd x) z)
  have hpz : ¬ (p : ℤ) ∣ z := fun hd => hcon (Dvd.dvd.mul_left hd (x * y))
  have hc := congrArg (Int.cast : ℤ → ZMod q) h
  push_cast at hc
  rcases hA _ _ _ hc with t | t | t
  · exact sg_core hp hodd hA hB h hxy hyz hxz hpx hpy hpz t
  · exact sg_core hp hodd hA hB (by linear_combination h) hyz hxz.symm hxy.symm hpy hpz hpx t
  · exact sg_core hp hodd hA hB (by linear_combination h) hxz.symm hxy hyz.symm hpz hpx hpy t

private theorem coprime_third_pow {a b c k : ℕ} (hk : k ≠ 0)
    (hab : a.Coprime b) (he : a ^ k + b ^ k = c ^ k) : a.Coprime c ∧ b.Coprime c := by
  have hNo {l : ℕ} (hl : l.Prime) (ha : l ∣ a) (hb : l ∣ b) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, ha, hb⟩) hab
  constructor
  · apply Nat.coprime_of_dvd
    intro l hl ha hc
    have hA : l ∣ a ^ k := dvd_pow ha hk
    have hC : l ∣ a ^ k + b ^ k := by rw [he]; exact dvd_pow hc hk
    exact hNo hl ha (hl.dvd_of_dvd_pow ((Nat.dvd_add_right hA).mp hC))
  · apply Nat.coprime_of_dvd
    intro l hl hb hc
    have hB : l ∣ b ^ k := dvd_pow hb hk
    have hC : l ∣ a ^ k + b ^ k := by rw [he]; exact dvd_pow hc hk
    exact hNo hl (hl.dvd_of_dvd_pow ((Nat.dvd_add_left hB).mp hC)) hb

private theorem flt_first_case {p q a b c : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) : a ^ p + b ^ p ≠ c ^ p := by
  intro he
  obtain ⟨hac, hbc⟩ := coprime_third_pow hp.ne_zero hab he
  have hZ : (a : ℤ) ^ p + (b : ℤ) ^ p + (-(c : ℤ)) ^ p = 0 := by
    have he' : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast he
    rw [Odd.neg_pow hodd]
    linear_combination he'
  have h1 : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have h2 : IsCoprime (b : ℤ) (-(c : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hbc).neg_right
  have h3 : IsCoprime (a : ℤ) (-(c : ℤ)) := (Nat.isCoprime_iff_coprime.mpr hac).neg_right
  have hd := sg_criterion hp hodd hA hB hZ h1 h2 h3
  apply hn
  have hd' : (p : ℤ) ∣ ((a * b * c : ℕ) : ℤ) := by
    push_cast
    have h4 : (a : ℤ) * b * -(c : ℤ) = -((a : ℤ) * b * c) := by ring
    rw [h4] at hd
    exact (dvd_neg).mp hd
  exact Int.natCast_dvd_natCast.mp hd'

private theorem prime_of_cast_zero {q l : ℕ} [hq : Fact q.Prime] (hl : l.Prime)
    (h : (l : ZMod q) = 0) : q = l := by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact (Nat.prime_dvd_prime_iff_eq hq.out hl).mp h

private theorem pow_n_zmod {p q n : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hq : q = n * p + 1)
    (t : ZMod q) : t ^ p = 0 ∨ (t ^ p) ^ n = 1 := by
  by_cases ht : t = 0
  · left
    rw [ht]
    exact zero_pow hp0
  · right
    have h1 : t ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have h2 : q - 1 = p * n := by rw [hq, Nat.add_sub_cancel, Nat.mul_comm]
    rw [h2, pow_mul] at h1
    exact h1

private theorem roots_reduce {F : Type*} [Field F] {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    {E1 E2 E3 : F} (h1 : E1 ^ n = 1) (h2 : E2 ^ n = 1) (h3 : E3 ^ n = 1)
    (hs : E1 + E2 + E3 = 0) : ∃ u : F, u ^ n = 1 ∧ (1 + u) ^ n = 1 := by
  have hE1 : E1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at h1
    exact zero_ne_one h1
  have hinv : E1 * E1⁻¹ = 1 := mul_inv_cancel₀ hE1
  refine ⟨E2 * E1⁻¹, ?_, ?_⟩
  · rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
  · have h4 : 1 + E2 * E1⁻¹ = (-E3) * E1⁻¹ := by linear_combination E1⁻¹ * hs - hinv
    rw [h4, mul_pow, inv_pow, h1, hn.neg_pow, h3, inv_one, mul_one]

private theorem aux_A {p q n : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hn : Even n) (hn0 : n ≠ 0)
    (hq : q = n * p + 1) (hcert : ∀ u : ZMod q, u ^ n = 1 → (1 + u) ^ n = 1 → False) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  intro e1 e2 e3 hs
  rcases pow_n_zmod hp0 hq e1 with t1 | t1
  · exact Or.inl ((pow_eq_zero_iff hp0).mp t1)
  rcases pow_n_zmod hp0 hq e2 with t2 | t2
  · exact Or.inr (Or.inl ((pow_eq_zero_iff hp0).mp t2))
  rcases pow_n_zmod hp0 hq e3 with t3 | t3
  · exact Or.inr (Or.inr ((pow_eq_zero_iff hp0).mp t3))
  obtain ⟨u, hu, h1u⟩ := roots_reduce hn hn0 t1 t2 t3 hs
  exact (hcert u hu h1u).elim

private theorem aux_B {p q n : ℕ} [Fact q.Prime] (hp : p.Prime) (hn : 0 < n) (hq : q = n * p + 1)
    (hN : ∀ P : ZMod q, (n : ZMod q) * P + 1 = 0 → P ^ n = 1 → False) :
    ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  intro s hs
  have hpq : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd hp.pos h0
    have h5 : p ≤ n * p := Nat.le_mul_of_pos_left p hn
    omega
  have hq0 : (n : ZMod q) * (p : ZMod q) + 1 = 0 := by
    have h0 : ((n * p + 1 : ℕ) : ZMod q) = 0 := by rw [← hq]; exact ZMod.natCast_self q
    push_cast at h0
    exact h0
  rcases pow_n_zmod hp.ne_zero hq s with t | t
  · rw [t] at hs
    exact hpq hs.symm
  · rw [hs] at t
    exact hN _ hq0 t

private theorem first_case_2 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (2 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (2 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (2 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    refine aux_A (n := 2) hp.ne_zero ⟨1, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h3 : (3 : ZMod (2 * p + 1)) = 0 := by
      linear_combination (-3 - 2 * u) * hu + (-1 + 2 * u) * h1u
    have h4 := prime_of_cast_zero (q := 2 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast h3)
    omega
  have hB : ∀ t : ZMod (2 * p + 1), t ^ p ≠ (p : ZMod (2 * p + 1)) := by
    refine aux_B (n := 2) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h3 : (3 : ZMod (2 * p + 1)) = 0 := by
      linear_combination (2 * P - 1) * h1 - 4 * h2
    have h4 := prime_of_cast_zero (q := 2 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast h3)
    omega
  exact flt_first_case (q := 2 * p + 1) hp hodd hA hB hab hn

private theorem first_case_4 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (4 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (4 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (4 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    refine aux_A (n := 4) hp.ne_zero ⟨2, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h : (3 : ZMod (4 * p + 1)) * 5 = 0 := by
      linear_combination (-15 - 20 * u - 14 * u ^ 2 - 4 * u ^ 3) * hu
        + (-5 + 4 * u - 2 * u ^ 2 + 4 * u ^ 3) * h1u
    simp only [mul_eq_zero] at h
    rcases h with t | t
    · have h4 := prime_of_cast_zero (q := 4 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 4 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
  have hB : ∀ t : ZMod (4 * p + 1), t ^ p ≠ (p : ZMod (4 * p + 1)) := by
    refine aux_B (n := 4) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h : (3 : ZMod (4 * p + 1)) * (5 * 17) = 0 := by
      linear_combination ((4 * P) ^ 3 - (4 * P) ^ 2 + (4 * P) - 1) * h1 - 256 * h2
    simp only [mul_eq_zero] at h
    rcases h with t | t | t
    · have h4 := prime_of_cast_zero (q := 4 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 4 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 4 * p + 1) (l := 17) (by norm_num) (by exact_mod_cast t)
      omega
  exact flt_first_case (q := 4 * p + 1) hp hodd hA hB hab hn

private theorem cert_8 {F : Type*} [Field F] (u : F) (hu : u ^ 8 = 1) (h1u : (1 + u) ^ 8 = 1) :
    (3 : F) * (5 * (17)) = 0 := by
  linear_combination ((-255) + (-680) * u + (-1804) * u ^ 2 + (-3032) * u ^ 3 + (-2990) * u ^ 4 + (-1720) * u ^ 5 + (-540) * u ^ 6 + (-72) * u ^ 7) * hu
    + ((-85) + 72 * u + (-36) * u ^ 2 + (-8) * u ^ 3 + 30 * u ^ 4 + (-8) * u ^ 5 + (-36) * u ^ 6 + 72 * u ^ 7) * h1u

private theorem first_case_8 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (8 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (8 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (8 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    refine aux_A (n := 8) hp.ne_zero ⟨4, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h := cert_8 u hu h1u
    simp only [mul_eq_zero] at h
    rcases h with t | t | t
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 17) (by norm_num) (by exact_mod_cast t)
      omega
  have hB : ∀ t : ZMod (8 * p + 1), t ^ p ≠ (p : ZMod (8 * p + 1)) := by
    refine aux_B (n := 8) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h : (3 : ZMod (8 * p + 1)) * (3 * (5 * (7 * (13 * (17 * (241)))))) = 0 := by
      linear_combination ((8 * P) ^ 7 + (-1) * (8 * P) ^ 6 + (8 * P) ^ 5 + (-1) * (8 * P) ^ 4 + (8 * P) ^ 3 + (-1) * (8 * P) ^ 2 + (8 * P) ^ 1 + (-1) * (8 * P) ^ 0) * h1
        - 16777216 * h2
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 7) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 13) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 17) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 8 * p + 1) (l := 241) (by norm_num) (by exact_mod_cast t)
      obtain ⟨j, hj⟩ := hodd
      omega
  exact flt_first_case (q := 8 * p + 1) hp hodd hA hB hab hn

private theorem cert_10 {F : Type*} [Field F] (u : F) (hu : u ^ 10 = 1) (h1u : (1 + u) ^ 10 = 1) :
    (3 : F) * (11 * (31)) = 0 := by
  linear_combination ((-1023) + (-3410) * u + (-12545) * u ^ 2 + (-29720) * u ^ 3 + (-44210) * u ^ 4 + (-42932) * u ^ 5 + (-27455) * u ^ 6 + (-11210) * u ^ 7 + (-2660) * u ^ 8 + (-280) * u ^ 9) * hu
    + ((-341) + 280 * u + (-140) * u ^ 2 + 10 * u ^ 3 + 55 * u ^ 4 + (-68) * u ^ 5 + 55 * u ^ 6 + 10 * u ^ 7 + (-140) * u ^ 8 + 280 * u ^ 9) * h1u

private theorem first_case_10 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (10 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (10 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (10 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    refine aux_A (n := 10) hp.ne_zero ⟨5, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h := cert_10 u hu h1u
    simp only [mul_eq_zero] at h
    rcases h with t | t | t
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 11) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 31) (by norm_num) (by exact_mod_cast t)
      omega
  have hB : ∀ t : ZMod (10 * p + 1), t ^ p ≠ (p : ZMod (10 * p + 1)) := by
    refine aux_B (n := 10) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h : (3 : ZMod (10 * p + 1)) * (3 * (11 * (41 * (271 * (9091))))) = 0 := by
      linear_combination ((10 * P) ^ 9 + (-1) * (10 * P) ^ 8 + (10 * P) ^ 7 + (-1) * (10 * P) ^ 6 + (10 * P) ^ 5 + (-1) * (10 * P) ^ 4 + (10 * P) ^ 3 + (-1) * (10 * P) ^ 2 + (10 * P) ^ 1 + (-1) * (10 * P) ^ 0) * h1
        - 10000000000 * h2
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 11) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 41) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 271) (by norm_num) (by exact_mod_cast t)
      have h6 : p = 27 := by omega
      rw [h6] at hp
      norm_num at hp
    · have h4 := prime_of_cast_zero (q := 10 * p + 1) (l := 9091) (by norm_num) (by exact_mod_cast t)
      have h6 : p = 909 := by omega
      rw [h6] at hp
      norm_num at hp
  exact flt_first_case (q := 10 * p + 1) hp hodd hA hB hab hn

private theorem cert_14 {F : Type*} [Field F] (u : F) (hu : u ^ 14 = 1) (h1u : (1 + u) ^ 14 = 1) :
    (2 : F) * (2 * (2 * (3 * (29 * (43 * (127)))))) = 0 := by
  linear_combination ((-3800856) + (-17737328) * u + (-100558332) * u ^ 2 + (-372764728) * u ^ 3 + (-933310077) * u ^ 4 + (-1672280029) * u ^ 5 + (-2208042718) * u ^ 6 + (-2174206162) * u ^ 7 + (-1596528808) * u ^ 8 + (-863960342) * u ^ 9 + (-335203750) * u ^ 10 + (-88384625) * u ^ 11 + (-14208075) * u ^ 12 + (-1052450) * u ^ 13) * hu
    + ((-1266952) + 1052450 * u + (-526225) * u ^ 2 + (-21175) * u ^ 3 + 294875 * u ^ 4 + (-197533) * u ^ 5 + (-85330) * u ^ 6 + 233060 * u ^ 7 + (-85330) * u ^ 8 + (-197533) * u ^ 9 + 294875 * u ^ 10 + (-21175) * u ^ 11 + (-526225) * u ^ 12 + 1052450 * u ^ 13) * h1u

private theorem first_case_14 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (14 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (14 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (14 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    refine aux_A (n := 14) hp.ne_zero ⟨7, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h := cert_14 u hu h1u
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 2) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 2) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 2) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 29) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 43) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 127) (by norm_num) (by exact_mod_cast t)
      have h6 : p = 9 := by omega
      rw [h6] at hp
      norm_num at hp
  have hB : ∀ t : ZMod (14 * p + 1), t ^ p ≠ (p : ZMod (14 * p + 1)) := by
    refine aux_B (n := 14) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h : (3 : ZMod (14 * p + 1)) * (5 * (13 * (7027567 * (8108731)))) = 0 := by
      linear_combination ((14 * P) ^ 13 + (-1) * (14 * P) ^ 12 + (14 * P) ^ 11 + (-1) * (14 * P) ^ 10 + (14 * P) ^ 9 + (-1) * (14 * P) ^ 8 + (14 * P) ^ 7 + (-1) * (14 * P) ^ 6 + (14 * P) ^ 5 + (-1) * (14 * P) ^ 4 + (14 * P) ^ 3 + (-1) * (14 * P) ^ 2 + (14 * P) ^ 1 + (-1) * (14 * P) ^ 0) * h1
        - 11112006825558016 * h2
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 13) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 7027567) (by norm_num) (by exact_mod_cast t)
      have h6 : p = 501969 := by omega
      rw [h6] at hp
      norm_num at hp
    · have h4 := prime_of_cast_zero (q := 14 * p + 1) (l := 8108731) (by norm_num) (by exact_mod_cast t)
      have h6 : p = 579195 := by omega
      rw [h6] at hp
      norm_num at hp
  exact flt_first_case (q := 14 * p + 1) hp hodd hA hB hab hn

private theorem cert_16 {F : Type*} [Field F] (u : F) (hu : u ^ 16 = 1) (h1u : (1 + u) ^ 16 = 1) :
    (3 : F) * (5 * (7 * (17 * (257)))) = 0 := by
  linear_combination ((-458745) + (-2446640) * u + (-16330728) * u ^ 2 + (-71498896) * u ^ 3 + (-215189588) * u ^ 4 + (-472974000) * u ^ 5 + (-784335512) * u ^ 6 + (-998581648) * u ^ 7 + (-983997890) * u ^ 8 + (-750779344) * u ^ 9 + (-440213112) * u ^ 10 + (-194932592) * u ^ 11 + (-63145412) * u ^ 12 + (-14134736) * u ^ 13 + (-1955976) * u ^ 14 + (-126192) * u ^ 15) * hu
    + ((-152915) + 126192 * u + (-63096) * u ^ 2 + 1232 * u ^ 3 + 29700 * u ^ 4 + (-26128) * u ^ 5 + 5304 * u ^ 6 + 13392 * u ^ 7 + (-20270) * u ^ 8 + 13392 * u ^ 9 + 5304 * u ^ 10 + (-26128) * u ^ 11 + 29700 * u ^ 12 + 1232 * u ^ 13 + (-63096) * u ^ 14 + 126192 * u ^ 15) * h1u

private theorem first_case_16 {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : (16 * p + 1).Prime) (hab : a.Coprime b) (hn : ¬ p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  have hfact : Fact (16 * p + 1).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hA : ∀ e1 e2 e3 : ZMod (16 * p + 1), e1 ^ p + e2 ^ p + e3 ^ p = 0 →
      e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
    obtain ⟨j, hj⟩ := hodd
    refine aux_A (n := 16) hp.ne_zero ⟨8, by norm_num⟩ (by norm_num) rfl ?_
    intro u hu h1u
    have h := cert_16 u hu h1u
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 7) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 17) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 257) (by norm_num) (by exact_mod_cast t)
      omega
  have hB : ∀ t : ZMod (16 * p + 1), t ^ p ≠ (p : ZMod (16 * p + 1)) := by
    obtain ⟨j, hj⟩ := hodd
    refine aux_B (n := 16) hp (by norm_num) rfl ?_
    intro P h1 h2
    push_cast at h1
    have h : (3 : ZMod (16 * p + 1)) * (5 * (17 * (257 * (641 * (65537 * (6700417)))))) = 0 := by
      linear_combination ((16 * P) ^ 15 + (-1) * (16 * P) ^ 14 + (16 * P) ^ 13 + (-1) * (16 * P) ^ 12 + (16 * P) ^ 11 + (-1) * (16 * P) ^ 10 + (16 * P) ^ 9 + (-1) * (16 * P) ^ 8 + (16 * P) ^ 7 + (-1) * (16 * P) ^ 6 + (16 * P) ^ 5 + (-1) * (16 * P) ^ 4 + (16 * P) ^ 3 + (-1) * (16 * P) ^ 2 + (16 * P) ^ 1 + (-1) * (16 * P) ^ 0) * h1
        - 18446744073709551616 * h2
    simp only [mul_eq_zero] at h
    rcases h with t | t | t | t | t | t | t
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 3) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 5) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 17) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 257) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 641) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 65537) (by norm_num) (by exact_mod_cast t)
      omega
    · have h4 := prime_of_cast_zero (q := 16 * p + 1) (l := 6700417) (by norm_num) (by exact_mod_cast t)
      omega
  exact flt_first_case (q := 16 * p + 1) hp hodd hA hB hab hn

-- Section 3: Complete finite sieve proving every prime 5 ≤ k < 197 (k ≠ 7) has an SG prime

private theorem sieve_0_50 :
    ∀ n : Fin 50,
      n.val ≤ 4 ∨ n.val = 7 ∨
      (n.val ≠ 2 ∧ 2 ∣ n.val) ∨ (n.val ≠ 3 ∧ 3 ∣ n.val) ∨
      (n.val ≠ 5 ∧ 5 ∣ n.val) ∨ (n.val ≠ 7 ∧ 7 ∣ n.val) ∨
      (n.val ≠ 11 ∧ 11 ∣ n.val) ∨ (n.val ≠ 13 ∧ 13 ∣ n.val) ∨
      n.val ∈ ([5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide

private theorem sieve_50_100 :
    ∀ n : Fin 50,
      2 ∣ (n.val + 50) ∨ 3 ∣ (n.val + 50) ∨ 5 ∣ (n.val + 50) ∨
      7 ∣ (n.val + 50) ∨ 11 ∣ (n.val + 50) ∨ 13 ∣ (n.val + 50) ∨
      (n.val + 50) ∈ ([53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide

private theorem sieve_100_150 :
    ∀ n : Fin 50,
      2 ∣ (n.val + 100) ∨ 3 ∣ (n.val + 100) ∨ 5 ∣ (n.val + 100) ∨
      7 ∣ (n.val + 100) ∨ 11 ∣ (n.val + 100) ∨ 13 ∣ (n.val + 100) ∨
      (n.val + 100) ∈ ([101, 103, 107, 109, 113, 127, 131, 137, 139, 149] : List ℕ) := by decide

private theorem sieve_150_197 :
    ∀ n : Fin 47,
      2 ∣ (n.val + 150) ∨ 3 ∣ (n.val + 150) ∨ 5 ∣ (n.val + 150) ∨
      7 ∣ (n.val + 150) ∨ 11 ∣ (n.val + 150) ∨ 13 ∣ (n.val + 150) ∨
      (n.val + 150) ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193] : List ℕ) := by decide

private theorem not_dvd_prime_of_lt {k d : ℕ} (hk : k.Prime) (hd2 : 2 ≤ d) (hneq : k ≠ d)
    (hdvd : d ∣ k) : False := by
  rcases (Nat.dvd_prime hk).mp hdvd with h1 | hEq
  · omega
  · exact hneq hEq.symm

private theorem sg_aux_of_prime_lt_197 {k : ℕ} (hk : k.Prime) (hk5 : 5 ≤ k) (hk7 : k ≠ 7)
    (hk197 : k < 197) :
    (2 * k + 1).Prime ∨ (4 * k + 1).Prime ∨ (8 * k + 1).Prime ∨
    (10 * k + 1).Prime ∨ (14 * k + 1).Prime ∨ (16 * k + 1).Prime := by
  by_cases h50 : k < 50
  · have h := sieve_0_50 ⟨k, h50⟩
    dsimp only at h
    rcases h with hle | heq7 | ⟨hne, hd⟩ | ⟨hne, hd⟩ | ⟨hne, hd⟩ | ⟨hne, hd⟩ |
        ⟨hne, hd⟩ | ⟨hne, hd⟩ | hmem
    · omega
    · exact absurd heq7 hk7
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · exact (not_dvd_prime_of_lt hk (by decide) hne hd).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
  · by_cases h100 : k < 100
    · have hsub : k - 50 < 50 := by omega
      have hadd : (k - 50) + 50 = k := by omega
      have h := sieve_50_100 ⟨k - 50, hsub⟩
      dsimp only at h
      rw [hadd] at h
      rcases h with hd | hd | hd | hd | hd | hd | hmem
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by norm_num)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inr (Or.inr (Or.inl (by norm_num)))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inr (Or.inl (by norm_num))
        · exact Or.inl (by norm_num)
        · exact Or.inl (by norm_num)
        · exact Or.inr (Or.inl (by norm_num))
    · by_cases h150 : k < 150
      · have hsub : k - 100 < 50 := by omega
        have hadd : (k - 100) + 100 = k := by omega
        have h := sieve_100_150 ⟨k - 100, hsub⟩
        dsimp only at h
        rw [hadd] at h
        rcases h with hd | hd | hd | hd | hd | hd | hmem
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · have hsub : k - 150 < 47 := by omega
        have hadd : (k - 150) + 150 = k := by omega
        have h := sieve_150_197 ⟨k - 150, hsub⟩
        dsimp only at h
        rw [hadd] at h
        rcases h with hd | hd | hd | hd | hd | hd | hmem
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · exact (not_dvd_prime_of_lt hk (by decide) (by omega) hd).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
          · exact Or.inl (by norm_num)
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inl (by norm_num))

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b k r s t ha hb hab hk hko hk7 hk3 _hrop hkn hs hrk ht2 hQ
  subst r
  have hk5 : 5 ≤ k := by
    have h2 : 2 ≤ k := hk.two_le
    obtain ⟨m, hm⟩ := hko
    omega
  have hsum : a ^ k + b ^ k = (s * t) ^ k := by
    have hmul : (a + b) * ((a ^ k + b ^ k) / (a + b)) = a ^ k + b ^ k :=
      Nat.mul_div_cancel' (hko.nat_add_dvd_pow_add_pow a b)
    rw [hQ, hs] at hmul
    rw [mul_pow, ← hmul]
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · rw [zero_pow hk.ne_zero] at hs
      omega
    · rw [one_pow] at hs
      omega
  by_cases hk5_eq : k = 5
  · subst hk5_eq
    have hst_ne : s * t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
    exact flt5_theorem a b (s * t) (by omega) (by omega) hst_ne hsum
  have hk11 : 11 ≤ k := by
    by_contra hlt
    have hk9 : k = 9 := by
      obtain ⟨m, hm⟩ := hko
      omega
    subst hk9
    exact absurd hk (by decide)
  have hs_dvd : s ∣ a + b := by rw [hs]; exact dvd_pow_self s hk.ne_zero
  obtain ⟨has, hbs⟩ := coprime_of_dvd_add hab hs_dvd
  have hnot_ks : ¬ k ∣ s := fun hks => hkn (dvd_trans hks hs_dvd)
  have hnot_kt : ¬ k ∣ t := by
    intro hkt
    have hksum : k ∣ a ^ k + b ^ k := by
      rw [hsum]
      exact dvd_trans (dvd_mul_of_dvd_right hkt s) (dvd_pow_self (s * t) hk.ne_zero)
    have : Fact k.Prime := ⟨hk⟩
    have h0 : ((a ^ k + b ^ k : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ k).mpr hksum
    push_cast at h0
    rw [ZMod.pow_card, ZMod.pow_card] at h0
    have hs0 : ((a + b : ℕ) : ZMod k) = 0 := by push_cast; exact h0
    exact hkn ((ZMod.natCast_eq_zero_iff (a + b) k).mp hs0)
  have hst_cop : s.Coprime t := by
    by_contra hnot
    obtain ⟨q, hq, hqs, hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hq_add : q ∣ a + b := dvd_trans hqs hs_dvd
    have hq_Q : q ∣ (a ^ k + b ^ k) / (a + b) := by
      rw [hQ]
      exact dvd_trans hqt (dvd_pow_self t hk.ne_zero)
    have hdiv := cofactor_nat_mod_add hko (by omega : 0 < a + b)
    have hqS_Z : (q : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hq_add
    have hqQ_Z : (q : ℤ) ∣ (((a ^ k + b ^ k) / (a + b) : ℕ) : ℤ) := by exact_mod_cast hq_Q
    have hq_ka_Z : (q : ℤ) ∣ (k : ℤ) * (a : ℤ) ^ (k - 1) := by
      have hsub := dvd_sub hqQ_Z (dvd_trans hqS_Z hdiv)
      rwa [sub_sub_cancel] at hsub
    have hq_ka : q ∣ k * a ^ (k - 1) := by exact_mod_cast hq_ka_Z
    rcases hq.dvd_mul.mp hq_ka with hqk | hqa_pow
    · rcases (Nat.dvd_prime hk).mp hqk with h1' | hEq
      · exact hq.ne_one h1'
      · exact hkn (hEq ▸ hq_add)
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa_pow
      have hqb : q ∣ b := dvd_right_of_add_eq hq hqa hq_add rfl
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have ht_primes : ∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1 := by
    intro q hq hqt
    have hq_Q : q ∣ (a ^ k + b ^ k) / (a + b) := by
      rw [hQ]
      exact dvd_trans hqt (dvd_pow_self t hk.ne_zero)
    have hQ_odd : ((a ^ k + b ^ k) / (a + b)) % 2 = 1 := cofactor_odd hk5 hko ha hab
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hq_Q
      omega
    have hq_not_add : ¬ q ∣ a + b := by
      intro hqa_b
      have hqs : q ∣ s := hq.dvd_of_dvd_pow (hs ▸ hqa_b)
      have hqg : q ∣ s.gcd t := Nat.dvd_gcd hqs hqt
      rw [hst_cop.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hq_sum : q ∣ a ^ k + b ^ k := by
      rw [hsum]
      exact dvd_trans (dvd_mul_of_dvd_right hqt s) (dvd_pow_self (s * t) hk.ne_zero)
    have : Fact q.Prime := ⟨hq⟩
    have hsum0 : (a : ZMod q) ^ k + (b : ZMod q) ^ k = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (a ^ k + b ^ k) q).mpr hq_sum
      push_cast at h
      exact h
    have hb_ne : (b : ZMod q) ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow hk.ne_zero, add_zero] at hsum0
      have ha0 : (a : ZMod q) = 0 := by
        by_contra hn
        exact pow_ne_zero k hn hsum0
      have hqa : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp ha0
      have hqb : q ∣ b := (ZMod.natCast_eq_zero_iff b q).mp hb0
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hne : (a : ZMod q) ≠ -(b : ZMod q) := by
      intro heq
      have hs0 : ((a + b : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination heq
      exact hq_not_add ((ZMod.natCast_eq_zero_iff (a + b) q).mp hs0)
    have hpow_eq : (a : ZMod q) ^ k = (-(b : ZMod q)) ^ k := by
      rw [Odd.neg_pow hko]
      linear_combination hsum0
    have hk_dvd : k ∣ q - 1 :=
      (equal_or_split hk (neg_ne_zero.mpr hb_ne) hpow_eq).resolve_left hne
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq_ne2
      exact ⟨m, by omega⟩
    have h2k_cop : (2 : ℕ).Coprime k := by
      obtain ⟨m, hm⟩ := hko
      have h2n : ¬ 2 ∣ k := by intro h2k; obtain ⟨u, hu⟩ := h2k; omega
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2n
    exact h2k_cop.mul_dvd_of_dvd_of_dvd h2_dvd hk_dvd
  have ht_mod : t % (2 * k) = 1 := mod_two_mul_prime_eq_one hk5 t (by omega) ht_primes
  have ht_ge : 2 * k + 1 ≤ t := ge_two_mul_prime_succ ht2 ht_mod
  have ht_odd : Odd t := by
    have hdiv : 2 * k * (t / (2 * k)) + 1 = t := by
      have h := Nat.div_add_mod t (2 * k)
      rw [ht_mod] at h
      exact h
    exact ⟨k * (t / (2 * k)), by
      calc
        t = 2 * k * (t / (2 * k)) + 1 := hdiv.symm
        _ = 2 * (k * (t / (2 * k))) + 1 := by ring⟩
  have hQ_lt : t ^ k < (s ^ (k - 1)) ^ k := by
    have hlt := pow_add_pow_lt_add_pow ha hb k (by omega)
    have hsp : (a + b) * (s ^ (k - 1)) ^ k = (a + b) ^ k := by
      rw [hs, ← pow_mul, Nat.mul_comm (k - 1) k, pow_mul, ← pow_succ',
        show k - 1 + 1 = k by omega]
    have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hko.nat_add_dvd_pow_add_pow a b)
    have hprod_lt : (a + b) * t ^ k < (a + b) * (s ^ (k - 1)) ^ k := by
      rw [hmul, hsp]
      exact hlt
    exact Nat.lt_of_mul_lt_mul_left hprod_lt
  have ht_lt : t < s ^ (k - 1) := (Nat.pow_lt_pow_iff_left hk.ne_zero).mp hQ_lt
  have hcheb : (s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k := by
    have hle := chebyshev_pow a b k (by omega)
    have hsp : (a + b) * (s ^ (k - 1)) ^ k = (a + b) ^ k := by
      rw [hs, ← pow_mul, Nat.mul_comm (k - 1) k, pow_mul, ← pow_succ',
        show k - 1 + 1 = k by omega]
    have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
      rw [← hQ]
      exact Nat.mul_div_cancel' (hko.nat_add_dvd_pow_add_pow a b)
    have hprod_le : (a + b) * (s ^ (k - 1)) ^ k ≤ (a + b) * (2 ^ (k - 1) * t ^ k) := by
      calc
        (a + b) * (s ^ (k - 1)) ^ k = (a + b) ^ k := hsp
        _ ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) := hle
        _ = 2 ^ (k - 1) * ((a + b) * t ^ k) := by rw [← hmul]
        _ = (a + b) * (2 ^ (k - 1) * t ^ k) := by ring
    exact Nat.le_of_mul_le_mul_left hprod_le (by omega)
  have hpar : (Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b) ∨
      (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b))) := by
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with ha2' | ha2' <;> rcases hb2 with hb2' | hb2'
    · exfalso
      have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
      rw [hab.gcd_eq_one] at h2g
      have h1' : 2 = 1 := Nat.eq_one_of_dvd_one h2g
      omega
    · right
      have hs_odd : Odd s := by
        by_contra hnot
        have hs0 : s % 2 = 0 := by
          by_contra h1'
          exact hnot ⟨s / 2, by omega⟩
        have hsk0 : s ^ k % 2 = 0 := by rw [Nat.pow_mod, hs0, zero_pow hk.ne_zero, Nat.zero_mod]
        omega
      exact ⟨hs_odd, Or.inl ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩⟩⟩
    · right
      have hs_odd : Odd s := by
        by_contra hnot
        have hs0 : s % 2 = 0 := by
          by_contra h1'
          exact hnot ⟨s / 2, by omega⟩
        have hsk0 : s ^ k % 2 = 0 := by rw [Nat.pow_mod, hs0, zero_pow hk.ne_zero, Nat.zero_mod]
        omega
      exact ⟨hs_odd, Or.inr ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩⟩⟩
    · left
      have hs0 : s % 2 = 0 := by
        by_contra h1'
        have hs1 : s % 2 = 1 := by omega
        have hsk1 : s ^ k % 2 = 1 := by
          rw [Nat.pow_mod, hs1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        omega
      obtain ⟨m, hm⟩ : ∃ m : ℕ, s = 2 * m := ⟨s / 2, by omega⟩
      have h2k_dvd : 2 ^ k ∣ a + b := ⟨m ^ k, by rw [hs, hm, mul_pow]⟩
      have h2048_dvd : 2048 ∣ a + b := dvd_trans (pow_dvd_pow 2 hk11) h2k_dvd
      exact ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, ⟨m, by omega⟩, h2k_dvd, h2048_dvd⟩
  by_cases hcase2 : k ∣ a ∨ k ∣ b
  · exact h1 a b k s t ha hb hab hk hk11 hkn hcase2 hs2 ht_ge ht_odd ht_mod
      has hbs hst_cop hnot_ks hnot_kt ht_primes ht_lt hcheb hpar hs hQ
  · have hka : ¬ k ∣ a := fun h => hcase2 (Or.inl h)
    have hkb : ¬ k ∣ b := fun h => hcase2 (Or.inr h)
    have hnot_kst : ¬ k ∣ s * t := fun h => (hk.dvd_mul.mp h).elim hnot_ks hnot_kt
    have hnot_prod : ¬ k ∣ a * b * (s * t) := by
      intro hd
      rcases hk.dvd_mul.mp hd with hab' | hst'
      · exact (hk.dvd_mul.mp hab').elim hka hkb
      · exact hnot_kst hst'
    have hg2 : ¬ (2 * k + 1).Prime := fun hq => first_case_2 hk hk5 hq hab hnot_prod hsum
    have hg4 : ¬ (4 * k + 1).Prime := fun hq => first_case_4 hk hk5 hq hab hnot_prod hsum
    have hg8 : ¬ (8 * k + 1).Prime := fun hq => first_case_8 hk hk5 hq hab hnot_prod hsum
    have hg10 : ¬ (10 * k + 1).Prime := fun hq => first_case_10 hk hk5 hq hab hnot_prod hsum
    have hg14 : ¬ (14 * k + 1).Prime := fun hq => first_case_14 hk hk5 hq hab hnot_prod hsum
    have hg16 : ¬ (16 * k + 1).Prime := fun hq => first_case_16 hk hk5 hq hab hnot_prod hsum
    have hk197 : 197 ≤ k := by
      by_contra hlt
      rcases sg_aux_of_prime_lt_197 hk hk5 hk7 (by omega) with h | h | h | h | h | h
      · exact hg2 h
      · exact hg4 h
      · exact hg8 h
      · exact hg10 h
      · exact hg14 h
      · exact hg16 h
    exact h2 a b k s t ha hb hab hk hk197 hkn hka hkb hg2 hg4 hg8 hg10 hg14 hg16
      hs2 ht_ge ht_odd ht_mod has hbs hst_cop hnot_ks hnot_kt ht_primes ht_lt hcheb hpar hs hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2
