-- Credit: @MBimrose
import OMAReductions.R_OeisA228624_conjecture_2_R1
import Mathlib.Tactic

/-!
# Reduction `OeisA228624.conjecture_2.R1.H2.R1`

A reduction of the cube-Hankel Schur-complement step `R1.H2` to two
trailing-block geometry cases: the trailing block `D` is zero, or `D` has
a single non-zero anti-diagonal.  The classification of `D` is proved here
from the elementary fact that a short interval near `2n` contains at most
one cube when `n > 176`.  The assembly applies the two case hypotheses
directly to the Schur-complement determinant in the target statement.
-/

open Matrix

namespace OMA.R_OeisA228624_conjecture_2_R1_H2_R1

/-- The cube-indicator Hankel matrix of the target step. -/
private def h2M (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2 then 1 else 0

private def leftEmb {n k : ℕ} (hkn : k < n) : Fin k → Fin n := Fin.castLE hkn.le

private def rightEmb {n k : ℕ} (hkn : k < n) : Fin (n - k) → Fin n :=
  fun i => ⟨k + i.val, by omega⟩

private def h2A (R : Type*) [CommRing R] {n k : ℕ} (hkn : k < n) : Matrix (Fin k) (Fin k) R :=
  (h2M R n).submatrix (leftEmb hkn) (leftEmb hkn)

private def h2B (R : Type*) [CommRing R] {n k : ℕ} (hkn : k < n) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (h2M R n).submatrix (leftEmb hkn) (rightEmb hkn)

private def h2C (R : Type*) [CommRing R] {n k : ℕ} (hkn : k < n) :
    Matrix (Fin (n - k)) (Fin k) R :=
  (h2M R n).submatrix (rightEmb hkn) (leftEmb hkn)

private def h2D (R : Type*) [CommRing R] {n k : ℕ} (hkn : k < n) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  (h2M R n).submatrix (rightEmb hkn) (rightEmb hkn)

/-- The `m × m` matrix supported on the anti-diagonal `i + j = d`. -/
private def antiDiagMat (R : Type*) [CommRing R] (m d : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j => if i.val + j.val = d then 1 else 0

/-- Elementary logarithmic estimate: `4 log₂ n ≤ n` for `n ≥ 12`. -/
private lemma four_log_le (n : ℕ) (hn : 12 ≤ n) : 4 * n.log2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_or_ge n 24 with hlt | hge
    · interval_cases n <;> decide
    · have h2 : 2 ≤ n := by omega
      rw [Nat.log2_def, if_pos h2]
      have hhalf : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hhalf12 : 12 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hhalf hhalf12
      have hdm := Nat.div_add_mod n 2
      have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
      omega

/-- If `m³ ≥ n > 176`, the next cube gap exceeds `4 log₂ n`. -/
private lemma cube_gap_large (m n : ℕ) (hm : 3 ≤ m) (hn : 176 < n) (hmn : n ≤ m ^ 3) :
    (m + 1) ^ 3 - m ^ 3 > 4 * n.log2 := by
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hcube_lt : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left hm_lt (by norm_num)
  have hp : m ^ 3 < 2 ^ (3 * m) := by
    calc m ^ 3 < (2 ^ m) ^ 3 := hcube_lt
      _ = 2 ^ (m * 3) := by rw [pow_mul]
      _ = 2 ^ (3 * m) := by congr 1; ring
  have hn_lt : n < 2 ^ (3 * m) := lt_of_le_of_lt hmn hp
  have hlog : n.log2 < 3 * m := (Nat.log2_lt (by omega : n ≠ 0)).mpr hn_lt
  have hgap : (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1 := by
    have hexp : (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
    omega
  rw [hgap]
  have hquad : 12 * m < 3 * m ^ 2 + 3 * m + 1 := by nlinarith [hm]
  omega

/-- A short interval above `n` contains at most one cube. -/
private lemma cube_unique_short (n D L a b : ℕ) (hn : 176 < n)
    (hD : D ≤ 4 * n.log2) (hL : n ≤ L)
    (haL : L ≤ a) (haU : a ≤ L + D) (hbL : L ≤ b) (hbU : b ≤ L + D)
    (ha : ∃ m, m ^ 3 = a) (hb : ∃ p, p ^ 3 = b) : a = b := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨p, rfl⟩ := hb
  have hmn : n ≤ m ^ 3 := le_trans hL haL
  have hpn : n ≤ p ^ 3 := le_trans hL hbL
  have hm3 : 3 ≤ m := by
    by_contra hmnot
    have hm2 : m ≤ 2 := by omega
    have : m ^ 3 ≤ 8 := by interval_cases m <;> norm_num
    omega
  have hp3 : 3 ≤ p := by
    by_contra hpnot
    have hp2 : p ≤ 2 := by omega
    have : p ^ 3 ≤ 8 := by interval_cases p <;> norm_num
    omega
  rcases lt_trichotomy (m ^ 3) (p ^ 3) with hlt | heq | hgt
  · have hmp : m < p := by
      by_contra hle
      have hpm : p ≤ m := by omega
      have hpow : p ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hpm 3
      omega
    have hgap := cube_gap_large m n hm3 hn hmn
    have hnext : (m + 1) ^ 3 ≤ p ^ 3 :=
      Nat.pow_le_pow_left (by omega : m + 1 ≤ p) 3
    have hdiff : (m + 1) ^ 3 - m ^ 3 ≤ p ^ 3 - m ^ 3 :=
      Nat.sub_le_sub_right hnext (m ^ 3)
    have hspan : p ^ 3 - m ^ 3 ≤ D := by omega
    omega
  · exact heq
  · have hpm : p < m := by
      by_contra hle
      have hmp : m ≤ p := by omega
      have hpow : m ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hmp 3
      omega
    have hgap := cube_gap_large p n hp3 hn hpn
    have hnext : (p + 1) ^ 3 ≤ m ^ 3 :=
      Nat.pow_le_pow_left (by omega : p + 1 ≤ m) 3
    have hdiff : (p + 1) ^ 3 - p ^ 3 ≤ m ^ 3 - p ^ 3 :=
      Nat.sub_le_sub_right hnext (p ^ 3)
    have hspan : m ^ 3 - p ^ 3 ≤ D := by omega
    omega

/-- A nonzero entry of the cube-indicator matrix equals one. -/
private lemma entry_ne_zero_eq_one (R : Type*) [CommRing R] [Nontrivial R] (s : ℕ)
    (h : (if ∃ m ≤ s, m ^ 3 = s then (1 : R) else 0) ≠ 0) :
    (if ∃ m ≤ s, m ^ 3 = s then (1 : R) else 0) = 1 := by
  split_ifs at h ⊢ <;> simp_all

/-- The trailing block `D` is either zero or a single anti-diagonal. -/
private lemma h2D_zero_or_antiDiag (n k : ℕ) (hkn : k < n) (hn : 176 < n)
    (hgap : n - k ≤ 2 * n.log2) :
    let R := ZMod (2 ^ (2 * n.log2))
    h2D R hkn = 0 ∨ ∃ d, h2D R hkn = antiDiagMat R (n - k) d := by
  intro R
  have hlog : 1 ≤ n.log2 := by
    rw [Nat.le_log2 (by omega)]
    norm_num
    omega
  have hpow : 1 < 2 ^ (2 * n.log2) :=
    Nat.one_lt_pow (by omega) (by norm_num)
  haveI : Fact (1 < 2 ^ (2 * n.log2)) := ⟨hpow⟩
  have hlogN : 4 * n.log2 ≤ n := four_log_le n (by omega)
  have hkadd : k + (n - k) = n := Nat.add_sub_of_le hkn.le
  have hL : n ≤ 2 * k + 2 := by omega
  by_cases hzero : h2D R hkn = 0
  · exact Or.inl hzero
  · right
    have hex : ∃ t u : Fin (n - k), h2D R hkn t u ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hzero (by ext t u; exact hall t u)
    obtain ⟨t0, u0, hne0⟩ := hex
    let s0 := 2 * k + t0.val + u0.val + 2
    have hentry0 : h2D R hkn t0 u0 =
        (if ∃ m ≤ s0, m ^ 3 = s0 then (1 : R) else 0) := by
      change (if ∃ m ≤ k + t0.val + (k + u0.val) + 2,
        m ^ 3 = k + t0.val + (k + u0.val) + 2 then (1 : R) else 0) = _
      congr 2
      dsimp [s0]
      ring_nf
    have hone0 : h2D R hkn t0 u0 = 1 := by
      rw [hentry0]
      exact entry_ne_zero_eq_one R s0 (by rw [← hentry0]; exact hne0)
    have hcube0 : ∃ m, m ^ 3 = s0 := by
      rw [hentry0] at hone0
      split_ifs at hone0 with hc
      · obtain ⟨m, _, hm⟩ := hc
        exact ⟨m, hm⟩
      · exact absurd hone0 (by simp)
    refine ⟨t0.val + u0.val, ?_⟩
    ext t u
    change h2D R hkn t u = (if t.val + u.val = t0.val + u0.val then (1 : R) else 0)
    by_cases hsum : t.val + u.val = t0.val + u0.val
    · have hsame : 2 * k + t.val + u.val + 2 = s0 := by omega
      have hentry : h2D R hkn t u = h2D R hkn t0 u0 := by
        change (if ∃ m ≤ k + t.val + (k + u.val) + 2,
            m ^ 3 = k + t.val + (k + u.val) + 2 then (1 : R) else 0) =
          (if ∃ m ≤ k + t0.val + (k + u0.val) + 2,
            m ^ 3 = k + t0.val + (k + u0.val) + 2 then (1 : R) else 0)
        rw [show k + t.val + (k + u.val) + 2 = k + t0.val + (k + u0.val) + 2 by omega]
      rw [hentry, hone0]
      simp [hsum]
    · have htzero : h2D R hkn t u = 0 := by
        by_contra hne
        let s := 2 * k + t.val + u.val + 2
        have hentry : h2D R hkn t u =
            (if ∃ m ≤ s, m ^ 3 = s then (1 : R) else 0) := by
          change (if ∃ m ≤ k + t.val + (k + u.val) + 2,
            m ^ 3 = k + t.val + (k + u.val) + 2 then (1 : R) else 0) = _
          congr 2
          dsimp [s]
          ring_nf
        have hone : h2D R hkn t u = 1 := by
          rw [hentry]
          exact entry_ne_zero_eq_one R s (by rw [← hentry]; exact hne)
        have hcubet : ∃ m, m ^ 3 = s := by
          rw [hentry] at hone
          split_ifs at hone with hc
          · obtain ⟨m, _, hm⟩ := hc
            exact ⟨m, hm⟩
          · exact absurd hone (by simp)
        have hsL : 2 * k + 2 ≤ s := by dsimp [s]; omega
        have hsU : s ≤ 2 * k + 2 + 4 * n.log2 := by
          dsimp [s]
          have ht := t.isLt
          have hu := u.isLt
          omega
        have hbL : 2 * k + 2 ≤ s0 := by dsimp [s0]; omega
        have hbU : s0 ≤ 2 * k + 2 + 4 * n.log2 := by
          dsimp [s0]
          have ht := t0.isLt
          have hu := u0.isLt
          omega
        have heq := cube_unique_short n (4 * n.log2) (2 * k + 2) s s0 hn
          (le_refl _) hL hsL hsU hbL hbU hcubet hcube0
        apply hsum
        dsimp [s, s0] at heq
        omega
      rw [htzero]
      simp [hsum]

/-- An anti-diagonal supported beyond the matrix board is zero. -/
private lemma antiDiagMat_eq_zero_of_ge (R : Type*) [CommRing R] (m d : ℕ)
    (h : 2 * m ≤ d) : antiDiagMat R m d = 0 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val + j.val ≠ d := by omega
  simp [antiDiagMat, hne]

/-- Case `D = 0` of the structural Schur gap. -/
private def gapZero (n k : ℕ) (hkn : k < n) : Prop :=
  let R := ZMod (2 ^ (2 * n.log2))
  ∀ (_ : IsUnit (h2A R hkn).det), h2D R hkn = 0 →
    ((h2A R hkn).det • h2D R hkn -
      h2C R hkn * (h2A R hkn).adjugate * h2B R hkn).det ≠ 0

/-- Case `D` is one nonzero anti-diagonal of the structural Schur gap. -/
private def gapSingle (n k : ℕ) (hkn : k < n) : Prop :=
  let R := ZMod (2 ^ (2 * n.log2))
  ∀ (_ : IsUnit (h2A R hkn).det) (d : ℕ), d < 2 * (n - k) →
    h2D R hkn = antiDiagMat R (n - k) d →
      ((h2A R hkn).det • h2D R hkn -
        h2C R hkn * (h2A R hkn).adjugate * h2B R hkn).det ≠ 0

/-- H1: the Schur-complement determinant is nonzero whenever the trailing
block is zero. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (hkn : k < n) (_hn : 176 < n) (_hgap : n - k ≤ 2 * n.log2),
    gapZero n k hkn

/-- H2: the Schur-complement determinant is nonzero whenever the trailing
block is a single nonzero anti-diagonal `i + j = d` with `d < 2(n-k)`. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (hkn : k < n) (_hn : 176 < n) (_hgap : n - k ≤ 2 * n.log2),
    gapSingle n k hkn

/-- The two trailing-block cases imply the target Schur-complement gap. -/
theorem main : H1 → H2 → OMA.R_OeisA228624_conjecture_2_R1.H2 := by
  intro h1 h2 n k hkn hn hgap
  dsimp only
  intro hA
  let R := ZMod (2 ^ (2 * n.log2))
  change ((h2A R hkn).det • h2D R hkn -
      h2C R hkn * (h2A R hkn).adjugate * h2B R hkn).det ≠ 0
  rcases h2D_zero_or_antiDiag n k hkn hn hgap with hD | ⟨d, hd⟩
  · exact h1 n k hkn hn hgap hA hD
  · by_cases hdlt : d < 2 * (n - k)
    · exact h2 n k hkn hn hgap hA d hdlt hd
    · have hD0 : h2D R hkn = 0 := by
        rw [hd]
        exact antiDiagMat_eq_zero_of_ge R (n - k) d (by omega)
      exact h1 n k hkn hn hgap hA hD0

end OMA.R_OeisA228624_conjecture_2_R1_H2_R1
