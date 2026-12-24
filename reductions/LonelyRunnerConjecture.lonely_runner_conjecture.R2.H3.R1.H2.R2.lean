import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
Reduction `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R2` of the prime-denominator
higher-power `(k + 1)^2` super-concentration frontier `R2.H3.R1.H2` (`k ≥ 10`, `Nat.Prime (k + 1)`).

Unconditionally proved in-file for all `k ≥ 10` (without assuming smaller-runner induction):
1. Unconditional `p`-adic layer peeling (`p = k + 1` prime): since `(k - 1)`-coprimality forces
   `|L_0| ≥ 2` while `|L_j| ≥ k / 2 + 1` and `|L_{> j}| ≥ 1`, every layer `r < j` satisfies
   `2 * |L_r| < p`, peeling off `L_0, ..., L_{j-1}` directly in `ℤ / pℤ` and collapsing `H2` to a
   strictly smaller reduced tuple `u : Fin m → ℕ` (`k / 2 + 2 ≤ m ≤ k - 2`) at threshold `1 / (k + 1)`.
2. Full small-divisor sieve on `u` (`∀ d ∈ [2, k + 1], ∃ a, d ∣ u a`) and full-width sub-half prime
   `q`-adic valuation concentration (`|L_r(u, q)| ≥ q`, including `q = 2`) for every prime `2q < k + 1`.
3. Small-`θ` super-concentration exclusion on `U_0 = {a : ¬ (k + 1) ∣ u a}` and co-divisibility
   exclusion on `U_0` across all `q ≥ 2` with `p ∤ q`.
4. Generalized discrete Yi-Gill-Kim-Bu signed-relation inequality on `u` at threshold `1 / (k + 1)`:
   - Sharp odd-relation rank `≥ 2` at `k = 10` (`m ∈ {7, 8}`) and rank `≥ 3` for `12 ≤ k ≤ 50`;
   - Unbounded logarithmic odd-relation rank `(k + 1)^2 < 11 * (m + r * 4^r)` for all `k ≥ 52`
     (forcing `r ≥ 4` at `k = 52` and `r → ∞` as `k → ∞`), proved elementarily over `ℚ` via a
     zonotope vertex lower bound `P_S(1/2) ≥ 2^{-r}` and injective-projection derivative bound
     `-2 * D_S(1/2) ≤ r * 2^r`.

Remaining regimes (all on the peeled reduced tuple `u : Fin m → ℕ` at threshold `1 / (k + 1)`):
- `H1`: `k = 10` (`p = 11`, `m ∈ {7, 8}`) with rank `≥ 2` and full peeled invariants.
- `H2`: `12 ≤ k ≤ 50` (`p` prime, `k / 2 + 2 ≤ m ≤ k - 2`) with rank `≥ 3` and full peeled invariants.
- `H3`: `52 ≤ k` (`p` prime, `k / 2 + 2 ≤ m ≤ k - 2`) with unbounded logarithmic rank
  `(k + 1)^2 < 11 * (m + r * 4^r)` and full peeled invariants.

Credit: @PeytonNowlin
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2


def H1 : Prop :=
  ∀ (m : ℕ), 7 ≤ m → m ≤ 8 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    6 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card →
    (∃ a_hi : Fin m, 11 ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ 11 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < 11 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, 11 ∣ u a → dist ((θ * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      10 - (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ (11 ∣ q) →
      (∀ a : Fin m, 11 ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      5 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ c : Fin 2 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 2 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (k m : ℕ), 12 ≤ k → k ≤ 50 → Nat.Prime (k + 1) → k / 2 + 2 ≤ m → m ≤ k - 2 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    k / 2 + 1 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card →
    (∃ a_hi : Fin m, (k + 1) ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < k + 1 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist ((θ * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k - (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ ((k + 1) ∣ q) →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ c : Fin 3 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

def H3 : Prop :=
  ∀ (k m : ℕ), 52 ≤ k → Nat.Prime (k + 1) → k / 2 + 2 ≤ m → m ≤ k - 2 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    k / 2 + 1 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card →
    (∃ a_hi : Fin m, (k + 1) ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < k + 1 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist ((θ * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k - (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ ((k + 1) ∣ q) →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ r : ℕ, (k + 1) ^ 2 < 11 * (m + r * 4 ^ r) ∧
      ∃ c : Fin r → Fin m → ℤ, (∀ b i, -1 ≤ c b i ∧ c b i ≤ 1) ∧
        (∀ b, ∑ i, c b i * (u i : ℤ) = 0 ∧ Odd (∑ i, c b i)) ∧
        ∀ x : Fin r → ℤ, (∀ i, ∑ b, x b * c b i = 0) → ∀ b, x b = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

section ReductionProofs

noncomputable section

open Finset
open scoped Classical

/- ### Module 1: Sub-Half Prime Concentration & Unconditional p-adic Peeling -/

private lemma dist_add_nat_eq (x : ℝ) (n : ℕ) :
    dist ((x + (n : ℝ) : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  have h : ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change (x + (n : ℝ)) - x ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨(n : ℤ), ?_⟩
    simp
  rw [h]

private lemma dist_unitAddCircle_ge_of_fract {x δ : ℝ}
    (h1 : δ ≤ Int.fract x) (h2 : Int.fract x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min, le_min_iff]
  exact ⟨h1, by linarith⟩

private lemma dist_unitAddCircle_lt_iff_fract {x δ : ℝ} :
    dist (x : UnitAddCircle) 0 < δ ↔ Int.fract x < δ ∨ 1 - δ < Int.fract x := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min, min_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- Helper: if `p` is prime, `p ∤ u`, and `a₁, a₂ : Fin p` satisfy `(a₁ * u) % p = (a₂ * u) % p`,
    then `a₁ = a₂`. -/
private lemma mul_mod_inj_of_prime {p u : ℕ} (hp : Nat.Prime p) (hu : ¬ p ∣ u)
    {a₁ a₂ : Fin p} (hmod : (a₁.val * u) % p = (a₂.val * u) % p) : a₁ = a₂ := by
  rcases le_or_gt a₂.val a₁.val with hle | hlt
  · have hdvd : p ∣ (a₁.val - a₂.val) * u := by
      rw [Nat.sub_mul]
      have h1 : a₂.val * u ≤ a₁.val * u := Nat.mul_le_mul_right u hle
      exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
    rcases hp.dvd_mul.mp hdvd with hda | hdu
    · by_contra hne
      have hpos : 0 < a₁.val - a₂.val := by
        have : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
        omega
      have hle_p := Nat.le_of_dvd hpos hda
      have := a₁.isLt; omega
    · exact absurd hdu hu
  · have hdvd : p ∣ (a₂.val - a₁.val) * u := by
      rw [Nat.sub_mul]
      have h1 : a₁.val * u ≤ a₂.val * u := Nat.mul_le_mul_right u hlt.le
      exact (Nat.modEq_iff_dvd' h1).mp hmod
    rcases hp.dvd_mul.mp hdvd with hda | hdu
    · have hpos : 0 < a₂.val - a₁.val := by omega
      have hle_p := Nat.le_of_dvd hpos hda
      have := a₂.isLt; omega
    · exact absurd hdu hu

/-- For prime `q` and `u` not divisible by `q`, at most `1` residue `a ∈ Fin q` makes
    `dist (x + a * u / q) 0 < 1 / n` when `2 * q < n`. -/
private lemma card_bad_residues_le_one {q n u : ℕ} (hq : Nat.Prime q) (hn : 2 * q < n)
    (hu : ¬ q ∣ u) (x : ℝ) :
    (Finset.univ.filter (fun a : Fin q =>
      dist ((x + ((a.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 <
        1 / (n : ℝ))).card ≤ 1 := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.card_le_one]
  intro a₁ ha₁ a₂ ha₂
  have h1 : dist ((x + ((a₁.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (n : ℝ) :=
    (Finset.mem_filter.mp ha₁).2
  have h2 : dist ((x + ((a₂.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (n : ℝ) :=
    (Finset.mem_filter.mp ha₂).2
  have htri : dist ((((a₁.val : ℝ) - (a₂.val : ℝ)) * (u : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) 0 <
      2 / (n : ℝ) := by
    have hdiff : dist ((x + ((a₁.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle)
        ((x + ((a₂.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) < 2 / (n : ℝ) := by
      have ht := dist_triangle
        ((x + ((a₁.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0
        ((x + ((a₂.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle)
      rw [dist_comm (0 : UnitAddCircle)] at ht
      have hadd : (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
      linarith
    have heq : dist ((x + ((a₁.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle)
        ((x + ((a₂.val : ℝ) / (q : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) =
        dist ((((a₁.val : ℝ) - (a₂.val : ℝ)) * (u : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) 0 := by
      rw [dist_eq_norm, dist_zero_right, ← QuotientAddGroup.mk_sub]
      congr 2; ring
    rw [← heq]; exact hdiff
  by_contra hne
  set d : ℤ := ((a₁.val : ℤ) - (a₂.val : ℤ)) * (u : ℤ)
  have hq_ndvd : ¬ ((q : ℤ) ∣ d) := by
    intro hdvd
    have hmod : (a₁.val * u) % q = (a₂.val * u) % q := by
      have hz : ((a₁.val * u : ℕ) : ℤ) % (q : ℤ) = ((a₂.val * u : ℕ) : ℤ) % (q : ℤ) := by
        have hme : ((a₁.val * u : ℕ) : ℤ) ≡ ((a₂.val * u : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
          Int.modEq_iff_dvd.mpr (by
            have hneg : (q : ℤ) ∣ -d := dvd_neg.mpr hdvd
            simpa [d, sub_mul] using hneg)
        exact hme
      exact_mod_cast hz
    exact hne (mul_mod_inj_of_prime hq hu hmod)
  have hr_ne : d % (q : ℤ) ≠ 0 := fun h0 => hq_ndvd (Int.dvd_of_emod_eq_zero h0)
  have hr_ge : 1 ≤ d % (q : ℤ) := by
    have hnn := Int.emod_nonneg d (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne_zero)
    omega
  have hr_le : d % (q : ℤ) ≤ (q : ℤ) - 1 := by
    have hlt := Int.emod_lt_of_pos d (show (0 : ℤ) < (q : ℤ) by exact_mod_cast hq.pos)
    omega
  have hfract_eq : Int.fract ((d : ℝ) / (q : ℝ)) = ((d % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    have hdiv : (d : ℝ) / (q : ℝ) = ((d / (q : ℤ) : ℤ) : ℝ) + ((d % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
      have hmod := Int.emod_add_mul_ediv d (q : ℤ)
      have hmodR : ((d % (q : ℤ) : ℤ) : ℝ) + (q : ℝ) * ((d / (q : ℤ) : ℤ) : ℝ) = (d : ℝ) := by
        exact_mod_cast hmod
      have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp [hqne]; linarith
    rw [hdiv, Int.fract_intCast_add, Int.fract_eq_self.mpr]
    constructor
    · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ d % (q : ℤ) by omega)) hq_pos.le
    · rw [div_lt_one hq_pos]
      exact_mod_cast (show d % (q : ℤ) < (q : ℤ) by omega)
  have hdist_ge : dist ((d : ℝ) / (q : ℝ) : UnitAddCircle) 0 ≥ 1 / (q : ℝ) := by
    apply dist_unitAddCircle_ge_of_fract
    · rw [hfract_eq, div_le_div_iff_of_pos_right hq_pos]
      exact_mod_cast hr_ge
    · rw [hfract_eq]
      have h1 : ((d % (q : ℤ) : ℤ) : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by
        rw [div_le_div_iff_of_pos_right hq_pos]
        exact_mod_cast hr_le
      have h2 : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
        have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
        field_simp [hqne]
      linarith
  have hd_cast : ((d : ℝ) / (q : ℝ)) = ((a₁.val : ℝ) - (a₂.val : ℝ)) * (u : ℝ) / (q : ℝ) := by
    dsimp [d]; push_cast; ring
  rw [hd_cast] at hdist_ge
  have h2q : 2 / (n : ℝ) < 1 / (q : ℝ) := by
    rw [div_lt_div_iff₀ hn_pos hq_pos]
    have : (2 : ℝ) * (q : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith

/-- For prime `p` (`3 ≤ p`) and `u` not divisible by `p`, at most `2` residues `a ∈ Fin p` make
    `dist (x + a * u / p) 0 < 1 / p`. -/
private lemma card_bad_residues_le_two {p u : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hu : ¬ p ∣ u) (x : ℝ) :
    (Finset.univ.filter (fun a : Fin p =>
      dist ((x + ((a.val : ℝ) / (p : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 <
        1 / (p : ℝ))).card ≤ 2 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set S : Finset (Fin p) := Finset.univ.filter (fun a : Fin p =>
    dist ((x + ((a.val : ℝ) / (p : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (p : ℝ))
  let f : Fin p → Fin p := fun a => ⟨(a.val * u) % p, Nat.mod_lt _ hp.pos⟩
  have hf_inj : Function.Injective f :=
    fun _ _ hEq => mul_mod_inj_of_prime hp hu (congrArg Fin.val hEq)
  have hpair : ∀ r₁ ∈ S.image f, ∀ r₂ ∈ S.image f,
      r₁.val = r₂.val ∨ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val ∨
      (r₁.val = 0 ∧ r₂.val = p - 1) ∨ (r₂.val = 0 ∧ r₁.val = p - 1) := by
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hr₂
    have h1 := (Finset.mem_filter.mp ha₁).2
    have h2 := (Finset.mem_filter.mp ha₂).2
    have hshift : ∀ a : Fin p,
        dist ((x + ((a.val : ℝ) / (p : ℝ)) * (u : ℝ) : ℝ) : UnitAddCircle) 0 =
        dist ((x + (((f a).val : ℝ) / (p : ℝ)) : ℝ) : UnitAddCircle) 0 := by
      intro a
      have hdiv : ((a.val : ℝ) / (p : ℝ)) * (u : ℝ) =
          (((a.val * u) / p : ℕ) : ℝ) + (((a.val * u) % p : ℕ) : ℝ) / (p : ℝ) := by
        have hdm := Nat.div_add_mod (a.val * u) p
        have hdmR : (p : ℝ) * (((a.val * u) / p : ℕ) : ℝ) + (((a.val * u) % p : ℕ) : ℝ) =
            (a.val : ℝ) * (u : ℝ) := by exact_mod_cast hdm
        have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
        field_simp [hpne]; linarith
      rw [hdiv, show x + ((((a.val * u) / p : ℕ) : ℝ) + (((a.val * u) % p : ℕ) : ℝ) / (p : ℝ)) =
          (x + (((f a).val : ℝ) / (p : ℝ))) + (((a.val * u) / p : ℕ) : ℝ) by dsimp [f]; ring]
      exact dist_add_nat_eq _ _
    rw [hshift a₁] at h1; rw [hshift a₂] at h2
    have htri : dist (((((f a₁).val : ℝ) - ((f a₂).val : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 <
        2 / (p : ℝ) := by
      have ht := dist_triangle ((x + ((f a₁).val : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0
        ((x + ((f a₂).val : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle)
      rw [dist_comm (0 : UnitAddCircle)] at ht
      have heq : dist ((x + ((f a₁).val : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle)
          ((x + ((f a₂).val : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) =
          dist (((((f a₁).val : ℝ) - ((f a₂).val : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 := by
        rw [dist_eq_norm, dist_zero_right, ← QuotientAddGroup.mk_sub]; congr 2; ring
      have hadd : (1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
      linarith
    set v₁ : ℕ := (f a₁).val
    set v₂ : ℕ := (f a₂).val
    have hv₁ : v₁ < p := (f a₁).isLt
    have hv₂ : v₂ < p := (f a₂).isLt
    by_contra hbad
    push Not at hbad
    rcases le_or_gt v₂ v₁ with hle | hlt
    · have hge2 : 2 ≤ v₁ - v₂ := by omega
      have hle_pm2 : v₁ - v₂ ≤ p - 2 := by omega
      have hfract : Int.fract ((((v₁ : ℝ) - (v₂ : ℝ)) / (p : ℝ))) = ((v₁ - v₂ : ℕ) : ℝ) / (p : ℝ) := by
        rw [← Nat.cast_sub hle, Int.fract_eq_self.mpr]
        exact ⟨by positivity, (div_lt_one hp_pos).mpr (by exact_mod_cast (show v₁ - v₂ < p by omega))⟩
      have hdge : dist ((((v₁ : ℝ) - (v₂ : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 2 / (p : ℝ) := by
        apply dist_unitAddCircle_ge_of_fract
        · rw [hfract, div_le_div_iff_of_pos_right hp_pos]; exact_mod_cast hge2
        · rw [hfract]
          have h1' : ((v₁ - v₂ : ℕ) : ℝ) / (p : ℝ) ≤ ((p : ℝ) - 2) / (p : ℝ) := by
            rw [div_le_div_iff_of_pos_right hp_pos]; exact_mod_cast (show (v₁ - v₂ : ℤ) ≤ (p : ℤ) - 2 by omega)
          have h2' : ((p : ℝ) - 2) / (p : ℝ) = 1 - 2 / (p : ℝ) := by
            have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
            field_simp [hpne]
          linarith
      linarith
    · have hge2 : 2 ≤ v₂ - v₁ := by omega
      have hle_pm2 : v₂ - v₁ ≤ p - 2 := by omega
      have hneg : dist ((((v₁ : ℝ) - (v₂ : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 =
          dist ((((v₂ : ℝ) - (v₁ : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 := by
        rw [dist_zero_right, dist_zero_right, ← norm_neg, ← QuotientAddGroup.mk_neg]
        congr 2; ring
      rw [hneg] at htri
      have hfract : Int.fract ((((v₂ : ℝ) - (v₁ : ℝ)) / (p : ℝ))) = ((v₂ - v₁ : ℕ) : ℝ) / (p : ℝ) := by
        rw [← Nat.cast_sub hlt.le, Int.fract_eq_self.mpr]
        exact ⟨by positivity, (div_lt_one hp_pos).mpr (by exact_mod_cast (show v₂ - v₁ < p by omega))⟩
      have hdge : dist ((((v₂ : ℝ) - (v₁ : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 2 / (p : ℝ) := by
        apply dist_unitAddCircle_ge_of_fract
        · rw [hfract, div_le_div_iff_of_pos_right hp_pos]; exact_mod_cast hge2
        · rw [hfract]
          have h1' : ((v₂ - v₁ : ℕ) : ℝ) / (p : ℝ) ≤ ((p : ℝ) - 2) / (p : ℝ) := by
            rw [div_le_div_iff_of_pos_right hp_pos]
            have hsum : ((v₂ - v₁ : ℕ) : ℝ) + 2 ≤ (p : ℝ) := by
              exact_mod_cast (show v₂ - v₁ + 2 ≤ p by omega)
            linarith
          have h2' : ((p : ℝ) - 2) / (p : ℝ) = 1 - 2 / (p : ℝ) := by
            have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
            field_simp [hpne]
          linarith
      linarith
  rw [← Finset.card_image_of_injective S hf_inj]
  by_contra hgt
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · have hcard_le : (S.image f).card ≤ 3 := by simpa using Finset.card_le_univ (S.image f)
    have hEq3 : (S.image f).card = 3 := by omega
    have hall : S.image f = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hEq3)
    have hmem : ∀ r : Fin 3, dist ((x + (r.val : ℝ) / 3 : ℝ) : UnitAddCircle) 0 < 1 / 3 := by
      intro r
      have hr : r ∈ S.image f := by rw [hall]; exact Finset.mem_univ r
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hr
      have hbad := (Finset.mem_filter.mp ha).2
      have hshift : dist ((x + ((a.val : ℝ) / 3) * (u : ℝ) : ℝ) : UnitAddCircle) 0 =
          dist ((x + ((r.val : ℝ) / 3) : ℝ) : UnitAddCircle) 0 := by
        have hdm := Nat.div_add_mod (a.val * u) 3
        have hdmR : (3 : ℝ) * (((a.val * u) / 3 : ℕ) : ℝ) + (r.val : ℝ) = (a.val : ℝ) * (u : ℝ) := by
          have : r.val = (a.val * u) % 3 := by rw [← hfa]
          rw [this]; exact_mod_cast hdm
        have hdiv : x + ((a.val : ℝ) / 3) * (u : ℝ) =
            (x + (r.val : ℝ) / 3) + (((a.val * u) / 3 : ℕ) : ℝ) := by linarith
        rw [hdiv]; exact dist_add_nat_eq _ _
      rw [← hshift]; exact hbad
    have h0 := dist_unitAddCircle_lt_iff_fract.mp (hmem 0)
    have h1 := dist_unitAddCircle_lt_iff_fract.mp (hmem 1)
    have h2 := dist_unitAddCircle_lt_iff_fract.mp (hmem 2)
    have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
    have hf1 : Int.fract (x + 1 / 3) =
        if Int.fract x + 1 / 3 < 1 then Int.fract x + 1 / 3 else Int.fract x + 1 / 3 - 1 := by
      have hsub : x + 1 / 3 = (⌊x⌋ : ℝ) + (Int.fract x + 1 / 3) := by rw [Int.fract]; ring
      rw [hsub, Int.fract_intCast_add]
      split_ifs with hlt
      · exact Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
      · have : Int.fract x + 1 / 3 = ((1 : ℤ) : ℝ) + (Int.fract x + 1 / 3 - 1) := by push_cast; ring
        conv_lhs => rw [this, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hf2 : Int.fract (x + 2 / 3) =
        if Int.fract x + 2 / 3 < 1 then Int.fract x + 2 / 3 else Int.fract x + 2 / 3 - 1 := by
      have hsub : x + 2 / 3 = (⌊x⌋ : ℝ) + (Int.fract x + 2 / 3) := by rw [Int.fract]; ring
      rw [hsub, Int.fract_intCast_add]
      split_ifs with hlt
      · exact Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
      · have : Int.fract x + 2 / 3 = ((1 : ℤ) : ℝ) + (Int.fract x + 2 / 3 - 1) := by push_cast; ring
        conv_lhs => rw [this, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
    rw [hf1] at h1; rw [hf2] at h2
    split_ifs at h1 h2 <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (S.image f).card)
    have hne12 : r₁.val ≠ r₂.val := fun h => h12 (Fin.ext h)
    have hne13 : r₁.val ≠ r₃.val := fun h => h13 (Fin.ext h)
    have hne23 : r₂.val ≠ r₃.val := fun h => h23 (Fin.ext h)
    have hp12 := hpair r₁ hr₁ r₂ hr₂
    have hp13 := hpair r₁ hr₁ r₃ hr₃
    have hp23 := hpair r₂ hr₂ r₃ hr₃
    have hlt1 := r₁.isLt; have hlt2 := r₂.isLt; have hlt3 := r₃.isLt
    omega

/-- Elementary existence of maximum `q`-adic valuation across a nonempty finite tuple `u`. -/
private lemma exists_max_pow_dvd {m q : ℕ} (hq : 2 ≤ q) (u : Fin m → ℕ)
    (hu : ∀ i : Fin m, 0 < u i) (hm : 0 < m) :
    ∃ M : ℕ, (∃ i_max : Fin m, q ^ M ∣ u i_max) ∧ (∀ i : Fin m, ¬ (q ^ (M + 1) ∣ u i)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let B : ℕ := Finset.univ.sup u
  have hbound : ∀ (i : Fin m) (e : ℕ), q ^ e ∣ u i → e ≤ B := by
    intro i e hdvd
    have hle1 : q ^ e ≤ u i := Nat.le_of_dvd (hu i) hdvd
    have hle2 : e < q ^ e := Nat.lt_pow_self (by omega : 1 < q)
    have hle3 : u i ≤ B := Finset.le_sup (Finset.mem_univ i)
    omega
  let S : Finset ℕ := (Finset.range (B + 1)).filter (fun e => ∃ i : Fin m, q ^ e ∣ u i)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨⟨0, hm⟩, by simp⟩⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image S id hS_ne
  refine ⟨M, (Finset.mem_filter.mp hM_mem).2, ?_⟩
  intro i hdvd
  have hleB : M + 1 ≤ B := hbound i (M + 1) hdvd
  have hmem : M + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, hdvd⟩⟩
  have := hM_max (M + 1) hmem
  dsimp at this; omega

/-- Full-width sub-half prime `q`-adic concentration (`2 * q < k + 1`, including `q = 2`!):
    any tuple `u : Fin m → ℕ` failing threshold `1 / (k + 1)` must have a sub-maximal `q`-adic
    layer with at least `q` elements. -/
private theorem full_width_subhalf_prime_concentration {k m q : ℕ}
    (hq : Nat.Prime q) (h2q : 2 * q < k + 1)
    (u : Fin m → ℕ) (hu : ∀ i : Fin m, 0 < u i)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ r : ℕ, (∃ i_hi : Fin m, q ^ (r + 1) ∣ u i_hi) ∧
      q ≤ (Finset.univ.filter (fun i : Fin m => q ^ r ∣ u i ∧ ¬ (q ^ (r + 1) ∣ u i))).card := by
  classical
  by_contra hnot
  push Not at hnot
  rcases eq_or_ne m 0 with rfl | hm_ne
  · exact hno ⟨0, le_refl 0, fun i => Fin.elim0 i⟩
  obtain ⟨M, ⟨i_max, hi_max⟩, hM_bound⟩ := exists_max_pow_dvd hq.two_le u hu (Nat.pos_of_ne_zero hm_ne)
  have hM_ex : ∀ r : ℕ, r < M → ∃ i_hi : Fin m, q ^ (r + 1) ∣ u i_hi := fun r hr =>
    ⟨i_max, dvd_trans (pow_dvd_pow q (by omega : r + 1 ≤ M)) hi_max⟩
  have hind : ∀ s : ℕ, s ≤ M →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin m, q ^ (M - s) ∣ u i →
        dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨1 / ((q ^ (M + 1) : ℕ) : ℝ), by positivity, ?_⟩
      intro i hi
      simp only [Nat.sub_zero] at hi
      obtain ⟨c, hc⟩ := hi
      have hq_ndvd : ¬ q ∣ c := by
        intro hqc; obtain ⟨d, rfl⟩ := hqc
        apply hM_bound i; refine ⟨d, ?_⟩; rw [hc, pow_succ]; ring
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have hval : (1 / ((q ^ (M + 1) : ℕ) : ℝ)) * (u i : ℝ) = (c : ℝ) / (q : ℝ) := by
        rw [hc]; push_cast; rw [pow_succ]
        have hqM : (q : ℝ) ^ M ≠ 0 := pow_ne_zero _ hq_pos.ne'
        field_simp [hqM]
      rw [hval]
      have hmod_ne : c % q ≠ 0 := fun h0 => hq_ndvd (Nat.dvd_of_mod_eq_zero h0)
      have hmod_ge : 1 ≤ c % q := by omega
      have hmod_lt : c % q < q := Nat.mod_lt c hq.pos
      have hfract : Int.fract ((c : ℝ) / (q : ℝ)) = ((c % q : ℕ) : ℝ) / (q : ℝ) := by
        have hdm := Nat.div_add_mod c q
        have hdmR : (q : ℝ) * ((c / q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast hdm
        have hdiv : (c : ℝ) / (q : ℝ) = ((c / q : ℕ) : ℝ) + ((c % q : ℕ) : ℝ) / (q : ℝ) := by
          have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
          field_simp [hqne]; linarith
        rw [hdiv, Int.fract_natCast_add, Int.fract_eq_self.mpr]
        exact ⟨by positivity, (div_lt_one hq_pos).mpr (by exact_mod_cast hmod_lt)⟩
      have hd1 : dist ((c : ℝ) / (q : ℝ) : UnitAddCircle) 0 ≥ 1 / (q : ℝ) := by
        apply dist_unitAddCircle_ge_of_fract
        · rw [hfract, div_le_div_iff_of_pos_right hq_pos]; exact_mod_cast hmod_ge
        · rw [hfract]
          have h1 : ((c % q : ℕ) : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by
            rw [div_le_div_iff_of_pos_right hq_pos]
            have hsum : ((c % q : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by
              exact_mod_cast (show c % q + 1 ≤ q by omega)
            linarith
          have h2 : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
            have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
            field_simp [hqne]
          linarith
      have hqk : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (q : ℝ) := by
        rw [one_div_le_one_div (by positivity) hq_pos]
        exact_mod_cast (show q ≤ k + 1 by omega)
      linarith
    | succ s ih =>
      intro hs
      obtain ⟨t₀, ht₀_nn, ht₀⟩ := ih (by omega)
      set r : ℕ := M - (s + 1)
      have hr_lt : r < M := by omega
      have hr_succ : r + 1 = M - s := by omega
      set Lr : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => q ^ r ∣ u i ∧ ¬ (q ^ (r + 1) ∣ u i))
      have hLr_lt : Lr.card < q := hnot r (hM_ex r hr_lt)
      let bad : Fin m → Finset (Fin q) := fun i =>
        Finset.univ.filter (fun a : Fin q =>
          dist (((t₀ + (a.val : ℝ) / ((q ^ (r + 1) : ℕ) : ℝ)) * (u i : ℝ) : ℝ) : UnitAddCircle) 0 <
            1 / ((k + 1 : ℕ) : ℝ))
      have hbad_le : ∀ i ∈ Lr, (bad i).card ≤ 1 := by
        intro i hi
        obtain ⟨hdvd, hndvd⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨c, hc⟩ := hdvd
        have hq_ndvd : ¬ q ∣ c := by
          intro hqc; obtain ⟨d, rfl⟩ := hqc
          apply hndvd; refine ⟨d, ?_⟩; rw [hc, pow_succ]; ring
        have heq_bad : bad i = Finset.univ.filter (fun a : Fin q =>
            dist ((t₀ * (u i : ℝ) + ((a.val : ℝ) / (q : ℝ)) * (c : ℝ) : ℝ) : UnitAddCircle) 0 <
              1 / ((k + 1 : ℕ) : ℝ)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
          have hmul : (t₀ + (a.val : ℝ) / ((q ^ (r + 1) : ℕ) : ℝ)) * (u i : ℝ) =
              t₀ * (u i : ℝ) + ((a.val : ℝ) / (q : ℝ)) * (c : ℝ) := by
            rw [hc]; push_cast; rw [pow_succ]
            have hqr : (q : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
            have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
            field_simp [hqr, hq0]
          rw [hmul]
        rw [heq_bad]
        exact card_bad_residues_le_one hq h2q hq_ndvd (t₀ * (u i : ℝ))
      have hunion_lt : (Lr.biUnion bad).card < q := by
        calc (Lr.biUnion bad).card
            ≤ ∑ i ∈ Lr, (bad i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Lr, 1 := Finset.sum_le_sum hbad_le
          _ = Lr.card := by simp
          _ < q := hLr_lt
      have hex_good : ∃ a : Fin q, a ∉ Lr.biUnion bad := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin q)) ⊆ Lr.biUnion bad from fun a _ => hall a)
        simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨a, ha⟩ := hex_good
      refine ⟨t₀ + (a.val : ℝ) / ((q ^ (r + 1) : ℕ) : ℝ), by positivity, ?_⟩
      intro i hi
      by_cases hi_hi : q ^ (r + 1) ∣ u i
      · rcases hi_hi with ⟨d, hd⟩
        have heq : (t₀ + (a.val : ℝ) / ((q ^ (r + 1) : ℕ) : ℝ)) * (u i : ℝ) =
            t₀ * (u i : ℝ) + ((a.val * d : ℕ) : ℝ) := by
          rw [hd]; push_cast
          have hqne : ((q : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
          field_simp [hqne]
        rw [heq, dist_add_nat_eq]
        exact ht₀ i (by rw [← hr_succ]; exact ⟨d, hd⟩)
      · have hi_Lr : i ∈ Lr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi_hi⟩
        have hnot_bad : a ∉ bad i := fun h => ha (Finset.mem_biUnion.mpr ⟨i, hi_Lr, h⟩)
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
        exact hnot_bad
  obtain ⟨t, ht_nn, ht⟩ := hind M (le_refl M)
  exact hno ⟨t, ht_nn, fun i => ht i (by simp)⟩

/-- Unconditional `p`-adic layer peeling for `R2.H3.R1.H2`. -/
private theorem padic_peel_below_layer {k j : ℕ} (hk : 10 ≤ k) (hp : Nat.Prime (k + 1))
    (w : Fin k → ℕ)
    (hLj : k / 2 + 1 ≤ (Finset.univ.filter (fun i : Fin k => (k + 1) ^ j ∣ w i ∧ ¬ ((k + 1) ^ (j + 1) ∣ w i))).card)
    (hhi : ∃ i_hi : Fin k, (k + 1) ^ (j + 1) ∣ w i_hi)
    (hs : ∃ s : ℝ, s ≥ 0 ∧ ∀ i : Fin k, (k + 1) ^ j ∣ w i →
      dist ((s * ((w i / (k + 1) ^ j : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  classical
  set p : ℕ := k + 1
  have hp3 : 3 ≤ p := by omega
  have hbelow_le : ∀ r : ℕ, r < j →
      2 * (Finset.univ.filter (fun i : Fin k => p ^ r ∣ w i ∧ ¬ (p ^ (r + 1) ∣ w i))).card < p := by
    intro r hr
    set Lr := Finset.univ.filter (fun i : Fin k => p ^ r ∣ w i ∧ ¬ (p ^ (r + 1) ∣ w i))
    set Lj := Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))
    obtain ⟨i_hi, hi_hi⟩ := hhi
    have hdisj1 : Disjoint Lr Lj := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (dvd_trans (pow_dvd_pow p (by omega : r + 1 ≤ j)) (Finset.mem_filter.mp h2).2.1)
    have hi_not_Lr : i_hi ∉ Lr := fun h1 =>
      (Finset.mem_filter.mp h1).2.2 (dvd_trans (pow_dvd_pow p (by omega : r + 1 ≤ j + 1)) hi_hi)
    have hi_not_Lj : i_hi ∉ Lj := fun h2 => (Finset.mem_filter.mp h2).2.2 hi_hi
    have hcard_sum : Lr.card + Lj.card + 1 ≤ k := by
      have h1 : (insert i_hi (Lr ∪ Lj)).card ≤ k := by simpa using Finset.card_le_univ (insert i_hi (Lr ∪ Lj))
      have hnot : i_hi ∉ Lr ∪ Lj := by simp [hi_not_Lr, hi_not_Lj]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj1] at h1
      exact h1
    omega
  have hind : ∀ s : ℕ, s ≤ j →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k, p ^ (j - s) ∣ w i →
        dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
    intro s
    induction s with
    | zero =>
      intro _
      obtain ⟨s₀, hs₀_nn, hs₀⟩ := hs
      refine ⟨s₀ / ((p ^ j : ℕ) : ℝ), by positivity, ?_⟩
      intro i hi
      simp only [Nat.sub_zero] at hi
      have hmul : (s₀ / ((p ^ j : ℕ) : ℝ)) * (w i : ℝ) = s₀ * ((w i / p ^ j : ℕ) : ℝ) := by
        have heq : (w i / p ^ j) * p ^ j = w i := Nat.div_mul_cancel hi
        have heqR : ((w i / p ^ j : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) = (w i : ℝ) := by exact_mod_cast heq
        have hpj : ((p ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero j hp.ne_zero
        rw [← heqR]; field_simp [hpj]
      rw [hmul]; exact hs₀ i hi
    | succ s ih =>
      intro hs_le
      obtain ⟨t₀, ht₀_nn, ht₀⟩ := ih (by omega)
      set r : ℕ := j - (s + 1)
      have hr_lt : r < j := by omega
      have hr_succ : r + 1 = j - s := by omega
      set Lr := Finset.univ.filter (fun i : Fin k => p ^ r ∣ w i ∧ ¬ (p ^ (r + 1) ∣ w i))
      let bad : Fin k → Finset (Fin p) := fun i =>
        Finset.univ.filter (fun a : Fin p =>
          dist (((t₀ + (a.val : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ)) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 <
            1 / (p : ℝ))
      have hbad_le : ∀ i ∈ Lr, (bad i).card ≤ 2 := by
        intro i hi
        obtain ⟨hdvd, hndvd⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨c, hc⟩ := hdvd
        have hp_ndvd : ¬ p ∣ c := by
          intro hpc; obtain ⟨d, rfl⟩ := hpc
          apply hndvd; refine ⟨d, ?_⟩; rw [hc, pow_succ]; ring
        have heq_bad : bad i = Finset.univ.filter (fun a : Fin p =>
            dist ((t₀ * (w i : ℝ) + ((a.val : ℝ) / (p : ℝ)) * (c : ℝ) : ℝ) : UnitAddCircle) 0 <
              1 / (p : ℝ)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
          have hmul : (t₀ + (a.val : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ)) * (w i : ℝ) =
              t₀ * (w i : ℝ) + ((a.val : ℝ) / (p : ℝ)) * (c : ℝ) := by
            rw [hc]; push_cast; rw [pow_succ]
            have hpr : (p : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
            field_simp [hpr, hp0]
          rw [hmul]
        rw [heq_bad]
        exact card_bad_residues_le_two hp hp3 hp_ndvd (t₀ * (w i : ℝ))
      have hunion_lt : (Lr.biUnion bad).card < p := by
        calc (Lr.biUnion bad).card
            ≤ ∑ i ∈ Lr, (bad i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Lr, 2 := Finset.sum_le_sum hbad_le
          _ = 2 * Lr.card := by simp [mul_comm]
          _ < p := hbelow_le r hr_lt
      have hex_good : ∃ a : Fin p, a ∉ Lr.biUnion bad := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin p)) ⊆ Lr.biUnion bad from fun a _ => hall a)
        simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨a, ha⟩ := hex_good
      refine ⟨t₀ + (a.val : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ), by positivity, ?_⟩
      intro i hi
      by_cases hi_hi : p ^ (r + 1) ∣ w i
      · rcases hi_hi with ⟨d, hd⟩
        have heq : (t₀ + (a.val : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ)) * (w i : ℝ) =
            t₀ * (w i : ℝ) + ((a.val * d : ℕ) : ℝ) := by
          rw [hd]; push_cast
          have hpne : ((p : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          field_simp [hpne]
        rw [heq, dist_add_nat_eq]
        exact ht₀ i (by rw [← hr_succ]; exact ⟨d, hd⟩)
      · have hi_Lr : i ∈ Lr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi_hi⟩
        have hnot_bad : a ∉ bad i := fun h => ha (Finset.mem_biUnion.mpr ⟨i, hi_Lr, h⟩)
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
        exact hnot_bad
  obtain ⟨t, ht_nn, ht⟩ := hind j (le_refl j)
  exact ⟨t, ht_nn, fun i => ht i (by simp)⟩


/- ### Module 2: Elementary Zonotope Vertex Bound & Injective-Projection Derivative Bound -/

private lemma exists_basis_index_subset {m : ℕ} (S : Submodule ℚ (Fin m → ℚ)) :
    ∃ I : Finset (Fin m),
      LinearIndependent ℚ (fun i : I => S.mkQ (Pi.single i.1 (1 : ℚ))) ∧
      Submodule.span ℚ (Set.range (fun i : I => S.mkQ (Pi.single i.1 (1 : ℚ)))) = ⊤ := by
  classical
  let g : Fin m → (Fin m → ℚ) ⧸ S := fun i => S.mkQ (Pi.single i (1 : ℚ))
  let P : Finset (Fin m) → Prop := fun I => LinearIndependent ℚ (fun i : I => g i.1)
  have hne : (Finset.univ.filter P).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card hne
  have hI_li : LinearIndependent ℚ (fun i : I => g i.1) := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hI_li, ?_⟩
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := S.mkQ_surjective q
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℚ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  change g j ∈ Submodule.span ℚ (Set.range (fun i : I => g i.1))
  by_cases hj : j ∈ I
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  · by_contra hnot
    have hli_ins : LinearIndependent ℚ (fun i : (insert j I : Finset (Fin m)) => g i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      set j0 : (insert j I : Finset (Fin m)) := ⟨j, Finset.mem_insert_self j I⟩
      have hsplit : ∑ i : (insert j I : Finset (Fin m)), c i • g i.1 =
          c j0 • g j + ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • g i.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        congr 1
        refine Finset.sum_bij (fun (i : (insert j I : Finset (Fin m))) hi =>
            ⟨i.1, by
              have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
              rcases Finset.mem_insert.mp i.2 with hEq | hmem
              · exact absurd (Subtype.ext hEq) hne
              · exact hmem⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (congrArg (fun x : I => x.1) h))
          (fun i _ => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hj (by
              have : i.1 = j := congrArg Subtype.val h
              exact this ▸ i.2), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit] at hc
      have hcj0 : c j0 = 0 := by
        by_contra hcne
        have hmem_span : g j ∈ Submodule.span ℚ (Set.range (fun i : I => g i.1)) := by
          have h1 : g j = (-(c j0)⁻¹) • ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • g i.1 := by
            have h2 : c j0 • g j = -(∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • g i.1) :=
              eq_neg_of_add_eq_zero_left hc
            calc g j = (c j0)⁻¹ • (c j0 • g j) := by rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
              _ = (c j0)⁻¹ • (-(∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • g i.1)) := by rw [h2]
              _ = (-(c j0)⁻¹) • ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • g i.1 := by
                  rw [neg_smul, smul_neg]
          rw [h1]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span ⟨i, rfl⟩
        exact hnot hmem_span
      rw [hcj0, zero_smul, zero_add] at hc
      have hrest := (Fintype.linearIndependent_iff.mp hI_li)
        (fun i : I => c ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hc
      intro i
      rcases Finset.mem_insert.mp i.2 with hEq | hmem
      · have hi0 : i = j0 := Subtype.ext hEq
        rw [hi0]; exact hcj0
      · exact hrest ⟨i.1, hmem⟩
    have hins_mem : insert j I ∈ Finset.univ.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_ins⟩
    have hcard_le := hI_max (insert j I) hins_mem
    have hcard_lt : I.card < (insert j I).card := by
      rw [Finset.card_insert_of_notMem hj]; omega
    omega

private lemma exists_sign_separating_functional {m : ℕ} (S : Submodule ℚ (Fin m → ℚ))
    (hno_e : ∀ i : Fin m, Pi.single i (1 : ℚ) ∉ S)
    (I : Finset (Fin m))
    (hli : LinearIndependent ℚ (fun i : I => S.mkQ (Pi.single i.1 (1 : ℚ))))
    (hspan : Submodule.span ℚ (Set.range (fun i : I => S.mkQ (Pi.single i.1 (1 : ℚ)))) = ⊤)
    (σ : I → Bool) :
    ∃ ℓ : ((Fin m → ℚ) ⧸ S) →ₗ[ℚ] ℚ,
      (∀ j : Fin m, ℓ (S.mkQ (Pi.single j (1 : ℚ))) ≠ 0) ∧
      (∀ i : I, (0 < ℓ (S.mkQ (Pi.single i.1 (1 : ℚ)))) ↔ σ i = true) := by
  classical
  let g : Fin m → (Fin m → ℚ) ⧸ S := fun j => S.mkQ (Pi.single j (1 : ℚ))
  let b : Module.Basis I ℚ ((Fin m → ℚ) ⧸ S) := Module.Basis.mk hli (le_of_eq hspan.symm)
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let c : Fin m → Fin I.card → ℚ := fun j t => b.repr (g j) (e t)
  let term : Fin m → Fin I.card → ℚ := fun j t =>
    if c j t = 0 then 0 else (∑ s : Fin I.card, |c j s|) / |c j t|
  have hterm_nn : ∀ j t, (0 : ℚ) ≤ term j t := by
    intro j t; dsimp [term]
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (Finset.sum_nonneg fun s _ => abs_nonneg _) (abs_nonneg _)
  let B : ℚ := 1 + ∑ j : Fin m, ∑ t : Fin I.card, term j t
  have hB_ge : (1 : ℚ) ≤ B := by
    have hnn : (0 : ℚ) ≤ ∑ j : Fin m, ∑ t : Fin I.card, term j t :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => hterm_nn j t
    linarith
  have hB_pos : (0 : ℚ) < B := by linarith
  let y : I → ℚ := fun i => (if σ i then (1 : ℚ) else -1) * B ^ (e.symm i).val
  let ℓ : ((Fin m → ℚ) ⧸ S) →ₗ[ℚ] ℚ := b.constr ℚ y
  have hb_apply : ∀ i : I, b i = g i.1 := fun i => Module.Basis.mk_apply hli (le_of_eq hspan.symm) i
  have hℓ_basis : ∀ i : I, ℓ (g i.1) = y i := by
    intro i; rw [← hb_apply i]; exact b.constr_basis ℚ y i
  have hℓ_eval : ∀ j : Fin m, ℓ (g j) = ∑ t : Fin I.card, c j t * y (e t) := by
    intro j
    have hrepr : g j = ∑ i : I, b.repr (g j) i • b i := (b.sum_repr (g j)).symm
    conv_lhs => rw [hrepr]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have h1 : ∑ i : I, b.repr (g j) i * ℓ (b i) = ∑ i : I, b.repr (g j) i * y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [b.constr_basis]
    rw [h1]
    exact (Equiv.sum_comp e (fun i : I => b.repr (g j) i * y i)).symm
  refine ⟨ℓ, ?_, ?_⟩
  · intro j
    have hgj_ne : g j ≠ 0 := by
      intro h0
      exact hno_e j ((Submodule.Quotient.mk_eq_zero S).mp h0)
    have hsupp_ne : (Finset.univ.filter (fun t : Fin I.card => c j t ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i : I, b.repr (g j) i = 0 := by
        intro i
        have hmem : e.symm i ∉ Finset.univ.filter (fun t : Fin I.card => c j t ≠ 0) := by
          rw [hempty]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, c, Equiv.apply_symm_apply] at hmem
        exact hmem
      have hr0 : b.repr (g j) = 0 := by ext i; exact hall0 i
      exact hgj_ne (b.repr.injective (by simpa using hr0))
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter (fun t : Fin I.card => c j t ≠ 0))
        (fun t : Fin I.card => t.val) hsupp_ne
    have hct₀_ne : c j t₀ ≠ 0 := (Finset.mem_filter.mp ht₀_mem).2
    have hsum_split : ℓ (g j) = c j t₀ * y (e t₀) +
        ∑ t ∈ Finset.univ.erase t₀, c j t * y (e t) := by
      rw [hℓ_eval j, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    have hmain_abs : |c j t₀ * y (e t₀)| = |c j t₀| * B ^ t₀.val := by
      rw [abs_mul]; dsimp [y]; rw [Equiv.symm_apply_apply, abs_mul]
      have hsign : |(if σ (e t₀) then (1 : ℚ) else -1)| = 1 := by
        cases σ (e t₀) <;> norm_num
      rw [hsign, one_mul, abs_of_pos (pow_pos hB_pos _)]
    have hrest_le : |∑ t ∈ Finset.univ.erase t₀, c j t * y (e t)| < |c j t₀| * B ^ t₀.val := by
      calc |∑ t ∈ Finset.univ.erase t₀, c j t * y (e t)|
          ≤ ∑ t ∈ Finset.univ.erase t₀, |c j t * y (e t)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, |c j t| * B ^ (t₀.val - 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            by_cases hct : c j t = 0
            · simp [hct]
            · have ht_mem : t ∈ Finset.univ.filter (fun t : Fin I.card => c j t ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩
              have ht_le : t.val ≤ t₀.val := ht₀_max t ht_mem
              have ht_ne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
              have ht_lt : t.val < t₀.val := lt_of_le_of_ne ht_le (fun h => ht_ne (Fin.ext h))
              have ht_le_pred : t.val ≤ t₀.val - 1 := by omega
              rw [abs_mul]; dsimp [y]; rw [Equiv.symm_apply_apply, abs_mul]
              have hsign : |(if σ (e t) then (1 : ℚ) else -1)| = 1 := by
                cases σ (e t) <;> norm_num
              rw [hsign, one_mul, abs_of_pos (pow_pos hB_pos _)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB_ge ht_le_pred) (abs_nonneg _)
        _ = (∑ t ∈ Finset.univ.erase t₀, |c j t|) * B ^ (t₀.val - 1) := by
            rw [Finset.sum_mul]
        _ < |c j t₀| * B ^ t₀.val := by
            by_cases ht₀_zero : t₀.val = 0
            · have hall_zero : ∀ t ∈ Finset.univ.erase t₀, c j t = 0 := by
                intro t ht
                by_contra hct
                have ht_le := ht₀_max t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩)
                have ht_ne := (Finset.mem_erase.mp ht).1
                have : t.val = 0 := by omega
                exact ht_ne (Fin.ext (by omega))
              have h0 : ∑ t ∈ Finset.univ.erase t₀, |c j t| = 0 :=
                Finset.sum_eq_zero fun t ht => by simp [hall_zero t ht]
              rw [h0, zero_mul]
              exact mul_pos (abs_pos.mpr hct₀_ne) (pow_pos hB_pos _)
            · have hpow_eq : B ^ t₀.val = B ^ (t₀.val - 1) * B := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              rw [hpow_eq, ← mul_assoc, mul_comm (|c j t₀|) _, mul_assoc, mul_comm (B ^ (t₀.val - 1)) _]
              have hsum_lt : ∑ t ∈ Finset.univ.erase t₀, |c j t| < |c j t₀| * B := by
                have hterm_le : (∑ s : Fin I.card, |c j s|) / |c j t₀| ≤ B - 1 := by
                  have h1 : term j t₀ ≤ ∑ t : Fin I.card, term j t :=
                    Finset.single_le_sum (f := term j) (fun t _ => hterm_nn j t) (Finset.mem_univ t₀)
                  have h2 : ∑ t : Fin I.card, term j t ≤ ∑ j' : Fin m, ∑ t : Fin I.card, term j' t :=
                    Finset.single_le_sum (f := fun j' => ∑ t : Fin I.card, term j' t)
                      (fun j' _ => Finset.sum_nonneg fun t _ => hterm_nn j' t) (Finset.mem_univ j)
                  have ht0_eq : term j t₀ = (∑ s : Fin I.card, |c j s|) / |c j t₀| := by
                    dsimp [term]; rw [if_neg hct₀_ne]
                  dsimp [B]; linarith
                have hpos : (0 : ℚ) < |c j t₀| := abs_pos.mpr hct₀_ne
                have hmul : ∑ s : Fin I.card, |c j s| ≤ (B - 1) * |c j t₀| :=
                  (div_le_iff₀ hpos).mp hterm_le
                have herase_le : ∑ t ∈ Finset.univ.erase t₀, |c j t| ≤ ∑ s : Fin I.card, |c j s| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
                nlinarith
              exact mul_lt_mul_of_pos_right hsum_lt (pow_pos hB_pos _)
    intro hzero
    rw [hzero] at hsum_split
    have heq : -(c j t₀ * y (e t₀)) = ∑ t ∈ Finset.univ.erase t₀, c j t * y (e t) := by linarith
    have habs : |c j t₀ * y (e t₀)| = |∑ t ∈ Finset.univ.erase t₀, c j t * y (e t)| := by
      rw [← abs_neg, heq]
    linarith
  · intro i
    rw [hℓ_basis i]
    dsimp [y]
    have hpow : (0 : ℚ) < B ^ (e.symm i).val := pow_pos hB_pos _
    cases hσ : σ i
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_lt]
      linarith
    · simp only [↓reduceIte, one_mul, iff_true]
      exact hpow

open scoped Classical in
private theorem zonotope_vertex_lower_bound {m : ℕ} (S : Submodule ℚ (Fin m → ℚ))
    (hno_e : ∀ i : Fin m, Pi.single i (1 : ℚ) ∉ S) :
    (1 / 2 : ℝ) ^ Module.finrank ℚ S ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S),
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
  let g : Fin m → (Fin m → ℚ) ⧸ S := fun i => S.mkQ (Pi.single i (1 : ℚ))
  obtain ⟨I, hli, hspan⟩ := exists_basis_index_subset S
  let b : Module.Basis I ℚ ((Fin m → ℚ) ⧸ S) := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hcard_I : I.card + Module.finrank ℚ S = m := by
    have hrk := Submodule.finrank_quotient_add_finrank S
    have hfm : Module.finrank ℚ (Fin m → ℚ) = m := Module.finrank_fin_fun ℚ
    have hqb : Module.finrank ℚ ((Fin m → ℚ) ⧸ S) = I.card := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
    omega
  have hex_func : ∀ τ : I → Bool, ∃ ℓ : ((Fin m → ℚ) ⧸ S) →ₗ[ℚ] ℚ,
      (∀ j : Fin m, ℓ (g j) ≠ 0) ∧ (∀ i : I, (0 < ℓ (g i.1)) ↔ τ i = true) :=
    fun τ => exists_sign_separating_functional S hno_e I hli hspan τ
  choose ℓ hℓ_ne hℓ_sign using hex_func
  let A_ext : (I → Bool) → Finset (Fin m) := fun τ =>
    Finset.univ.filter (fun j : Fin m => 0 < ℓ τ (g j))
  let h_ext : (I → Bool) → (Fin m → ℚ) ⧸ S := fun τ => ∑ j ∈ A_ext τ, g j
  have huniq : ∀ (τ : I → Bool) (A : Finset (Fin m)),
      (∑ j ∈ A, g j) = h_ext τ → A = A_ext τ := by
    intro τ A hEq
    by_contra hne
    have hval_lt : ℓ τ (∑ j ∈ A, g j) < ℓ τ (∑ j ∈ A_ext τ, g j) := by
      rw [map_sum, map_sum]
      have hsub : ∑ j ∈ A_ext τ, ℓ τ (g j) - ∑ j ∈ A, ℓ τ (g j) =
          ∑ j : Fin m, ((if j ∈ A_ext τ then ℓ τ (g j) else 0) -
            (if j ∈ A then ℓ τ (g j) else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.univ_inter]
      have hterm_nn : ∀ j : Fin m,
          0 ≤ (if j ∈ A_ext τ then ℓ τ (g j) else 0) - (if j ∈ A then ℓ τ (g j) else 0) := by
        intro j
        by_cases h1 : j ∈ A_ext τ <;> by_cases h2 : j ∈ A
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, sub_zero]
          exact le_of_lt (Finset.mem_filter.mp h1).2
        · simp only [h1, h2, ↓reduceIte, zero_sub, neg_nonneg]
          have hle : ¬ (0 < ℓ τ (g j)) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          linarith
        · simp [h1, h2]
      have hex_pos : ∃ j : Fin m,
          0 < (if j ∈ A_ext τ then ℓ τ (g j) else 0) - (if j ∈ A then ℓ τ (g j) else 0) := by
        have hdiff : ∃ j : Fin m, (j ∈ A_ext τ ∧ j ∉ A) ∨ (j ∉ A_ext τ ∧ j ∈ A) := by
          by_contra hall
          push Not at hall
          apply hne; ext j
          exact ⟨fun hj => by_contra fun hn => (hall j).2 hn hj,
                 fun hj => (hall j).1 hj⟩
        obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdiff
        · refine ⟨j, ?_⟩
          simp only [h1, h2, ↓reduceIte, sub_zero]
          exact (Finset.mem_filter.mp h1).2
        · refine ⟨j, ?_⟩
          simp only [h1, h2, ↓reduceIte, zero_sub, neg_pos]
          have hle : ¬ (0 < ℓ τ (g j)) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact lt_of_le_of_ne (le_of_not_gt hle) (hℓ_ne τ j)
      obtain ⟨j₀, hj₀⟩ := hex_pos
      have hpos : 0 < ∑ j : Fin m, ((if j ∈ A_ext τ then ℓ τ (g j) else 0) -
          (if j ∈ A then ℓ τ (g j) else 0)) :=
        Finset.sum_pos' (fun j _ => hterm_nn j) ⟨j₀, Finset.mem_univ _, hj₀⟩
      linarith
    have hval_eq : ℓ τ (∑ j ∈ A, g j) = ℓ τ (∑ j ∈ A_ext τ, g j) := congrArg (ℓ τ) hEq
    linarith
  have hinj : Function.Injective h_ext := by
    intro τ₁ τ₂ hEq
    have hA : A_ext τ₂ = A_ext τ₁ := huniq τ₁ (A_ext τ₂) hEq.symm
    funext i
    have h1 : i.1 ∈ A_ext τ₁ ↔ τ₁ i = true := by simp [A_ext, hℓ_sign τ₁ i]
    have h2 : i.1 ∈ A_ext τ₂ ↔ τ₂ i = true := by simp [A_ext, hℓ_sign τ₂ i]
    rw [hA] at h2
    cases hτ1 : τ₁ i <;> cases hτ2 : τ₂ i <;> simp_all
  let H : Finset ((Fin m → ℚ) ⧸ S) :=
    (Finset.univ : Finset (Finset (Fin m))).image (fun A => ∑ j ∈ A, g j)
  let c : ((Fin m → ℚ) ⧸ S) → ℤ := fun h =>
    ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => ∑ j ∈ A, g j = h),
      (-1 : ℤ) ^ A.card
  have hsum_ge : (2 : ℝ) ^ I.card ≤ ∑ h ∈ H, ((c h : ℤ) : ℝ) ^ 2 := by
    have hsub : (Finset.univ : Finset (I → Bool)).image h_ext ⊆ H := by
      intro h hh
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image.mpr ⟨A_ext τ, Finset.mem_univ _, rfl⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => sq_nonneg ((c h : ℤ) : ℝ))
    have himg : ∑ h ∈ (Finset.univ : Finset (I → Bool)).image h_ext, ((c h : ℤ) : ℝ) ^ 2 =
        (2 : ℝ) ^ I.card := by
      rw [Finset.sum_image (fun τ₁ _ τ₂ _ h => hinj h)]
      have hterm : ∀ τ : I → Bool, ((c (h_ext τ) : ℤ) : ℝ) ^ 2 = 1 := by
        intro τ
        have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter
            (fun A => ∑ j ∈ A, g j = h_ext τ) = {A_ext τ} := by
          ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨huniq τ A, fun h => h ▸ rfl⟩
        have hc : c (h_ext τ) = (-1 : ℤ) ^ (A_ext τ).card := by
          dsimp [c]; rw [hfilt, Finset.sum_singleton]
        rw [hc]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hident : ∑ h ∈ H, ((c h : ℤ) : ℝ) ^ 2 =
      (2 : ℝ) ^ m * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S),
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have h1 : ∑ h ∈ H, ((c h : ℤ) : ℝ) ^ 2 =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => ∑ j ∈ p.1, g j = ∑ j ∈ p.2, g j),
          (-1 : ℝ) ^ (p.1.card + p.2.card) := by
      have hsq : ∀ h ∈ H, ((c h : ℤ) : ℝ) ^ 2 =
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => ∑ j ∈ A, g j = h),
          ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => ∑ j ∈ B, g j = h),
            (-1 : ℝ) ^ (A.card + B.card) := by
        intro h _
        rw [sq]
        have hc_cast : ((c h : ℤ) : ℝ) =
            ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => ∑ j ∈ A, g j = h),
              (-1 : ℝ) ^ A.card := by
          dsimp [c]; push_cast; rfl
        rw [hc_cast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [pow_add]
      rw [Finset.sum_congr rfl hsq]
      simp_rw [← Finset.sum_product']
      rw [← Finset.sum_biUnion]
      · congr 1
        ext ⟨A, B⟩
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, H, Finset.mem_image]
        constructor
        · rintro ⟨h, _, hA, hB⟩; rw [hA, hB]
        · intro hEq; exact ⟨∑ j ∈ A, g j, ⟨A, rfl⟩, rfl, hEq.symm⟩
      · intro h₁ _ h₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, B⟩ hp1 hp2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hne (hp1.1.symm.trans hp2.1)
    rw [h1]
    let toSig : Finset (Fin m) × Finset (Fin m) → (Fin m → Fin 3) := fun p j =>
      if j ∈ p.1 then (if j ∈ p.2 then 1 else 2) else (if j ∈ p.2 then 0 else 1)
    have hmem_S : ∀ p : Finset (Fin m) × Finset (Fin m),
        (∑ j ∈ p.1, g j = ∑ j ∈ p.2, g j) ↔
        (fun i : Fin m => (((toSig p i).val : ℤ) - 1 : ℚ)) ∈ S := by
      intro p
      have hvec : (fun i : Fin m => (((toSig p i).val : ℤ) - 1 : ℚ)) =
          (∑ j ∈ p.1, Pi.single j (1 : ℚ)) - (∑ j ∈ p.2, Pi.single j (1 : ℚ)) := by
        ext i
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply, toSig]
        by_cases h1 : i ∈ p.1 <;> by_cases h2 : i ∈ p.2 <;> (simp [h1, h2]; try norm_num)
      rw [hvec, ← Submodule.Quotient.mk_eq_zero S]
      change (∑ j ∈ p.1, S.mkQ (Pi.single j (1 : ℚ)) = ∑ j ∈ p.2, S.mkQ (Pi.single j (1 : ℚ))) ↔
        S.mkQ ((∑ j ∈ p.1, Pi.single j (1 : ℚ)) - (∑ j ∈ p.2, Pi.single j (1 : ℚ))) = 0
      rw [map_sub, map_sum, map_sum, sub_eq_zero]
    have hpar : ∀ p : Finset (Fin m) × Finset (Fin m),
        (-1 : ℝ) ^ (p.1.card + p.2.card) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => toSig p j ≠ 1)).card := by
      intro p
      have hcard_eq : p.1.card + p.2.card =
          (Finset.univ.filter (fun j : Fin m => toSig p j ≠ 1)).card + 2 * (p.1 ∩ p.2).card := by
        have hsymm : Finset.univ.filter (fun j : Fin m => toSig p j ≠ 1) =
            (p.1 \ p.2) ∪ (p.2 \ p.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_sdiff, toSig]
          by_cases h1 : j ∈ p.1 <;> by_cases h2 : j ∈ p.2 <;> simp [h1, h2]
        have hdisj : Disjoint (p.1 \ p.2) (p.2 \ p.1) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        rw [hsymm, Finset.card_union_of_disjoint hdisj]
        have h1 := Finset.card_sdiff_add_card_inter p.1 p.2
        have h2 := Finset.card_sdiff_add_card_inter p.2 p.1
        rw [Finset.inter_comm] at h2
        omega
      rw [hcard_eq, pow_add, pow_mul]; norm_num
    rw [Finset.sum_congr rfl (fun p _ => hpar p)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := toSig)
      (t := Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S))
      (fun p hp => by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, (hmem_S p).mp hp.2⟩)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσS : (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S := (Finset.mem_filter.mp hσ).2
    have hfib : ((Finset.univ.filter (fun p : Finset (Fin m) × Finset (Fin m) =>
          ∑ j ∈ p.1, g j = ∑ j ∈ p.2, g j)).filter (fun p => toSig p = σ)).card =
        2 ^ (m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by
      let Z : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => σ j = 1)
      let P2 : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => σ j = 2)
      let P0 : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => σ j = 0)
      have hZ_card : Z.card = m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun j => σ j = 1)
        simp only [Finset.card_univ, Fintype.card_fin] at hadd
        dsimp [Z]; omega
      rw [← hZ_card, ← Finset.card_powerset Z]
      refine Finset.card_bij (fun p _ => p.1 ∩ Z) ?_ ?_ ?_
      · intro p _
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hs1 : toSig p₁ = σ := (Finset.mem_filter.mp hp₁).2
        have hs2 : toSig p₂ = σ := (Finset.mem_filter.mp hp₂).2
        have hto1 : ∀ j, (j ∈ p₁.1 ↔ (σ j = 2 ∨ (σ j = 1 ∧ j ∈ p₁.1 ∩ Z))) := by
          intro j
          have h := congrFun hs1 j; dsimp [toSig] at h
          by_cases ha : j ∈ p₁.1 <;> by_cases hb : j ∈ p₁.2
          · simp [ha, hb] at h; simp [ha, ← h, Z]
          · simp [ha, hb] at h; simp [ha, ← h]
          · simp [ha, hb] at h; simp [ha, ← h]
          · simp [ha, hb] at h; simp [ha, ← h]
        have hto2 : ∀ j, (j ∈ p₂.1 ↔ (σ j = 2 ∨ (σ j = 1 ∧ j ∈ p₂.1 ∩ Z))) := by
          intro j
          have h := congrFun hs2 j; dsimp [toSig] at h
          by_cases ha : j ∈ p₂.1 <;> by_cases hb : j ∈ p₂.2
          · simp [ha, hb] at h; simp [ha, ← h, Z]
          · simp [ha, hb] at h; simp [ha, ← h]
          · simp [ha, hb] at h; simp [ha, ← h]
          · simp [ha, hb] at h; simp [ha, ← h]
        have htb1 : ∀ j, (j ∈ p₁.2 ↔ (σ j = 0 ∨ (σ j = 1 ∧ j ∈ p₁.1 ∩ Z))) := by
          intro j
          have h := congrFun hs1 j; dsimp [toSig] at h
          by_cases ha : j ∈ p₁.1 <;> by_cases hb : j ∈ p₁.2
          · simp [ha, hb] at h; simp [ha, hb, ← h, Z]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
        have htb2 : ∀ j, (j ∈ p₂.2 ↔ (σ j = 0 ∨ (σ j = 1 ∧ j ∈ p₂.1 ∩ Z))) := by
          intro j
          have h := congrFun hs2 j; dsimp [toSig] at h
          by_cases ha : j ∈ p₂.1 <;> by_cases hb : j ∈ p₂.2
          · simp [ha, hb] at h; simp [ha, hb, ← h, Z]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
          · simp [ha, hb] at h; simp [ha, hb, ← h]
        apply Prod.ext
        · ext j; rw [hto1 j, hto2 j, hEq]
        · ext j; rw [htb1 j, htb2 j, hEq]
      · intro C hC
        have hCZ : C ⊆ Z := Finset.mem_powerset.mp hC
        refine ⟨(P2 ∪ C, P0 ∪ C), ?_, ?_⟩
        · have hsig : toSig (P2 ∪ C, P0 ∪ C) = σ := by
            funext j; dsimp [toSig]
            by_cases hjC : j ∈ C
            · have hσ1 : σ j = 1 := (Finset.mem_filter.mp (hCZ hjC)).2
              simp [hjC, hσ1]
            · have hj2 : j ∈ P2 ↔ σ j = 2 := by simp [P2]
              have hj0 : j ∈ P0 ↔ σ j = 0 := by simp [P0]
              have hlt3 := (σ j).isLt
              rcases (show (σ j).val = 0 ∨ (σ j).val = 1 ∨ (σ j).val = 2 by omega) with h0 | h1 | h2
              · have hs : σ j = 0 := Fin.ext h0; simp [hjC, hj2, hj0, hs]
              · have hs : σ j = 1 := Fin.ext h1; simp [hjC, hj2, hj0, hs]
              · have hs : σ j = 2 := Fin.ext h2; simp [hjC, hj2, hj0, hs]
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, (hmem_S _).mpr (by rw [hsig]; exact hσS)⟩, hsig⟩
        · ext j; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h2 | hC', hjZ⟩
            · exfalso
              have h1 : σ j = 2 := (Finset.mem_filter.mp h2).2
              have h2' : σ j = 1 := (Finset.mem_filter.mp hjZ).2
              rw [h1] at h2'; exact absurd h2' (by decide)
            · exact hC'
          · intro hjC; exact ⟨Or.inr hjC, hCZ hjC⟩
    have hconst : ∑ p ∈ (Finset.univ.filter (fun p : Finset (Fin m) × Finset (Fin m) =>
          ∑ j ∈ p.1, g j = ∑ j ∈ p.2, g j)).filter (fun p => toSig p = σ),
          (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => toSig p j ≠ 1)).card =
        ((2 : ℕ) ^ (m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) : ℝ) *
          (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      have hrew : ∀ p ∈ (Finset.univ.filter (fun p : Finset (Fin m) × Finset (Fin m) =>
            ∑ j ∈ p.1, g j = ∑ j ∈ p.2, g j)).filter (fun p => toSig p = σ),
            (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => toSig p j ≠ 1)).card =
            (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
        intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, hfib, nsmul_eq_mul, Nat.cast_pow]
    rw [hconst]
    set l : ℕ := (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card
    have hl_le : l ≤ m := by
      simpa [l] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => σ j ≠ 1)
    push_cast
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - l) * (2 : ℝ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl_le]
    rw [hpow, show (-1 / 2 : ℝ) = (-1 : ℝ) / 2 by ring, div_pow]
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    field_simp [h2l]
  rw [hident] at hsum_ge
  have hpow_m : (2 : ℝ) ^ m = (2 : ℝ) ^ I.card * (2 : ℝ) ^ Module.finrank ℚ S := by
    rw [← pow_add, hcard_I]
  rw [hpow_m] at hsum_ge
  have h2I_pos : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℚ S := by positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ S *
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S),
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    nlinarith
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' h2r_pos]
  exact h1

/-- Elementary bound `l / 2^l ≤ t / 2^t` for all `t ≥ 1` and `l ≥ max 3 t`. -/
private lemma div_pow_two_le_of_ge {t l : ℕ} (ht : 1 ≤ t) (hl3 : 3 ≤ l) (htl : t ≤ l) :
    (l : ℝ) / (2 : ℝ) ^ l ≤ (t : ℝ) / (2 : ℝ) ^ t := by
  have hmono : ∀ a b : ℕ, 2 ≤ a → a ≤ b → (b : ℝ) / (2 : ℝ) ^ b ≤ (a : ℝ) / (2 : ℝ) ^ a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_refl _
    | succ k hka ih =>
      refine le_trans ?_ ih
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      push_cast; nlinarith
  rcases eq_or_lt_of_le ht with rfl | ht2
  · calc (l : ℝ) / (2 : ℝ) ^ l ≤ (3 : ℝ) / (2 : ℝ) ^ 3 := hmono 3 l (by omega) hl3
      _ ≤ ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 1 := by norm_num
  · exact hmono t l ht2 htl

/-- Exact finite identity: `2 * ∑_{y : J → Fin 3} |supp y| / 2^|supp y| = |J| * 2^|J|`. -/
private lemma sum_ternary_supp_div_pow_two {α : Type*} [Fintype α] [DecidableEq α] :
    2 * ∑ y : α → Fin 3,
      ((Finset.univ.filter (fun j : α => y j ≠ 1)).card : ℝ) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : α => y j ≠ 1)).card =
    (Fintype.card α : ℝ) * (2 : ℝ) ^ Fintype.card α := by
  -- Swap sum over y and j ∈ univ
  have hswap : ∑ y : α → Fin 3,
        ((Finset.univ.filter (fun j : α => y j ≠ 1)).card : ℝ) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : α => y j ≠ 1)).card =
      ∑ j : α, ∑ y : α → Fin 3,
        (if y j ≠ 1 then (1 : ℝ) / (2 : ℝ) ^ (Finset.univ.filter (fun i : α => y i ≠ 1)).card else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hswap]
  -- Evaluate each j-term = 2^(card α - 1) (multiply by 2 inside to avoid subtraction)
  rw [Finset.mul_sum]
  have hper_j : ∀ j : α,
      2 * ∑ y : α → Fin 3,
        (if y j ≠ 1 then (1 : ℝ) / (2 : ℝ) ^ (Finset.univ.filter (fun i : α => y i ≠ 1)).card else 0) =
      (2 : ℝ) ^ Fintype.card α := by
    intro j
    -- Product formula: ∑ y, ∏ i, f i (y i) = ∏ i, ∑ v : Fin 3, f i v
    let f : α → Fin 3 → ℝ := fun i v =>
      if i = j then (if v ≠ 1 then (1 : ℝ) else 0) else (if v ≠ 1 then (1 / 2 : ℝ) else 1)
    have hprod_eq : ∀ y : α → Fin 3,
        2 * (if y j ≠ 1 then (1 : ℝ) / (2 : ℝ) ^ (Finset.univ.filter (fun i : α => y i ≠ 1)).card else 0) =
        ∏ i : α, f i (y i) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (y i)) (Finset.mem_univ j)]
      have hfj : f j (y j) = if y j ≠ 1 then (1 : ℝ) else 0 := by simp [f]
      rw [hfj]
      by_cases hyj : y j ≠ 1
      · rw [if_pos hyj, if_pos hyj, one_mul]
        have herase : ∏ i ∈ Finset.univ.erase j, f i (y i) =
            (1 / 2 : ℝ) ^ ((Finset.univ.erase j).filter (fun i => y i ≠ 1)).card := by
          have h1 : ∀ i ∈ Finset.univ.erase j, f i (y i) = if y i ≠ 1 then (1 / 2 : ℝ) else 1 := by
            intro i hi; simp [f, (Finset.mem_erase.mp hi).1]
          rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rw [herase]
        have hcard : (Finset.univ.filter (fun i : α => y i ≠ 1)).card =
            ((Finset.univ.erase j).filter (fun i => y i ≠ 1)).card + 1 := by
          have hsub : Finset.univ.filter (fun i : α => y i ≠ 1) =
              insert j ((Finset.univ.erase j).filter (fun i => y i ≠ 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase]
            by_cases hij : i = j
            · subst hij; simp [hyj]
            · simp [hij]
          rw [hsub, Finset.card_insert_of_notMem (by simp)]
        rw [hcard, pow_succ, one_div_pow]
        have hpos : (2 : ℝ) ^ ((Finset.univ.erase j).filter (fun i => y i ≠ 1)).card ≠ 0 := by positivity
        field_simp [hpos]
      · simp [hyj]
    rw [Finset.mul_sum]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    have hsum_i : ∀ i : α, ∑ v : Fin 3, f i v = 2 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [f, Fin.sum_univ_three]; norm_num
      · simp [f, hij, Fin.sum_univ_three]; norm_num
    simp_rw [hsum_i, Finset.prod_const, Finset.card_univ]
  simp_rw [hper_j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Injective-projection derivative bound: for any `S ⊆ u⊥` (`u` strictly increasing positive,
    so every nonzero signed vector in `S` has support ≥ 3):
    `2 * ∑_{σ ∈ S_odd} |supp σ| / 2^|supp σ| ≤ r * 2^r` where `r = finrank S`. -/
private theorem injective_proj_deriv_upper_bound {m : ℕ} (S : Submodule ℚ (Fin m → ℚ))
    (hsupp3 : ∀ σ : Fin m → Fin 3, (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S →
      σ ≠ (fun _ => 1) → 3 ≤ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) :
    2 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S ∧
          Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
      (Module.finrank ℚ S : ℝ) * (2 : ℝ) ^ Module.finrank ℚ S := by
  classical
  let g : Fin m → (Fin m → ℚ) ⧸ S := fun i => S.mkQ (Pi.single i (1 : ℚ))
  obtain ⟨I, hli, hspan⟩ := exists_basis_index_subset S
  let b : Module.Basis I ℚ ((Fin m → ℚ) ⧸ S) := Module.Basis.mk hli (le_of_eq hspan.symm)
  set J : Finset (Fin m) := Finset.univ \ I
  have hcard_I : I.card + Module.finrank ℚ S = m := by
    have hrk := Submodule.finrank_quotient_add_finrank S
    have hfm : Module.finrank ℚ (Fin m → ℚ) = m := Module.finrank_fin_fun ℚ
    have hqb : Module.finrank ℚ ((Fin m → ℚ) ⧸ S) = I.card := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
    omega
  have hcard_J : J.card = Module.finrank ℚ S := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change J.card + I.card = m at h1
    omega
  -- Projection π : S → (J → ℚ) is injective!
  have hproj_inj : ∀ x ∈ S, (∀ j : J, x j.1 = 0) → x = 0 := by
    intro x hx hJ0
    have hsum : x = ∑ i : I, x i.1 • Pi.single i.1 (1 : ℚ) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hne; simp [show j ≠ i.1 from fun h => hne (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hjJ : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hJ0 ⟨j, hjJ⟩]; symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : j ≠ i.1 := fun h => hj (h ▸ i.2)
        simp [hne]
    have hmk : ∑ i : I, x i.1 • g i.1 = 0 := by
      have h0 : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
      conv_lhs at h0 => rw [hsum]
      rw [map_sum] at h0
      simpa [g] using h0
    have hI0 := (Fintype.linearIndependent_iff.mp hli) (fun i : I => x i.1) hmk
    ext j
    by_cases hj : j ∈ I
    · exact hI0 ⟨j, hj⟩
    · exact hJ0 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  -- Restricting σ ↦ (fun j : J => σ j.1) is injective on S_odd!
  set T : Finset (Fin m → Fin 3) := Finset.univ.filter (fun σ : Fin m → Fin 3 =>
    (fun i : Fin m => (((σ i).val : ℤ) - 1 : ℚ)) ∈ S ∧
    Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
  let proj : (Fin m → Fin 3) → (J → Fin 3) := fun σ j => σ j.1
  have hproj_inj_T : Set.InjOn proj T := by
    intro σ₁ h₁ σ₂ h₂ hEq
    have hS₁ := (Finset.mem_filter.mp h₁).2.1
    have hS₂ := (Finset.mem_filter.mp h₂).2.1
    set x : Fin m → ℚ := (fun i => (((σ₁ i).val : ℤ) - 1 : ℚ)) - (fun i => (((σ₂ i).val : ℤ) - 1 : ℚ))
    have hxS : x ∈ S := S.sub_mem hS₁ hS₂
    have hxJ : ∀ j : J, x j.1 = 0 := by
      intro j
      have hjEq : σ₁ j.1 = σ₂ j.1 := congrFun hEq j
      dsimp [x]; rw [hjEq]; ring
    have hx0 := hproj_inj x hxS hxJ
    funext i
    have hi := congrFun hx0 i
    dsimp [x] at hi
    have hval : ((σ₁ i).val : ℤ) = ((σ₂ i).val : ℤ) := by
      have : (((σ₁ i).val : ℤ) - 1 : ℚ) = (((σ₂ i).val : ℤ) - 1 : ℚ) := sub_eq_zero.mp hi
      exact_mod_cast (by linarith : (((σ₁ i).val : ℤ) : ℚ) = (((σ₂ i).val : ℤ) : ℚ))
    exact Fin.ext (by omega)
  -- Compare each term to its projection y = proj σ!
  have hterm_le : ∀ σ ∈ T,
      ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
      ((Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card : ℝ) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card := by
    intro σ hσ
    have hσS := (Finset.mem_filter.mp hσ).2.1
    have hσOdd := (Finset.mem_filter.mp hσ).2.2
    have hσ_ne : σ ≠ (fun _ => 1) := by
      intro hEq; rw [hEq] at hσOdd; simp at hσOdd
    have hl3 : 3 ≤ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := hsupp3 σ hσS hσ_ne
    have ht_pos : 1 ≤ (Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card := by
      by_contra h0
      have hemp : Finset.univ.filter (fun j : J => proj σ j ≠ 1) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hallJ : ∀ j : J, (((σ j.1).val : ℤ) - 1 : ℚ) = 0 := by
        intro j
        have hnot : j ∉ Finset.univ.filter (fun j : J => proj σ j ≠ 1) := by rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, proj] at hnot
        simp [hnot]
      have hx0 := hproj_inj _ hσS hallJ
      apply hσ_ne; funext i
      have hi := congrFun hx0 i
      simp only [Pi.zero_apply] at hi
      have : (σ i).val = 1 := by
        have hZ : ((σ i).val : ℤ) = 1 := by
          exact_mod_cast (by linarith : (((σ i).val : ℤ) : ℚ) = 1)
        omega
      exact Fin.ext this
    have ht_le_l : (Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card ≤
        (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      have hcard_img := Finset.card_image_of_injective
        (Finset.univ.filter (fun j : J => proj σ j ≠ 1)) Subtype.val_injective
      rw [← hcard_img]
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    exact div_pow_two_le_of_ge ht_pos hl3 ht_le_l
  have hsum_le : ∑ σ ∈ T,
        ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
      ∑ y : J → Fin 3,
        ((Finset.univ.filter (fun j : J => y j ≠ 1)).card : ℝ) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : J => y j ≠ 1)).card := by
    calc ∑ σ ∈ T, ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card
        ≤ ∑ σ ∈ T, ((Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card : ℝ) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : J => proj σ j ≠ 1)).card :=
          Finset.sum_le_sum hterm_le
      _ = ∑ y ∈ T.image proj, ((Finset.univ.filter (fun j : J => y j ≠ 1)).card : ℝ) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : J => y j ≠ 1)).card :=
          (Finset.sum_image (f := fun y : J → Fin 3 =>
              ((Finset.univ.filter (fun j : J => y j ≠ 1)).card : ℝ) /
                (2 : ℝ) ^ (Finset.univ.filter (fun j : J => y j ≠ 1)).card)
            (fun a ha b hb h => hproj_inj_T ha hb h)).symm
      _ ≤ ∑ y : J → Fin 3, ((Finset.univ.filter (fun j : J => y j ≠ 1)).card : ℝ) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : J => y j ≠ 1)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hid := sum_ternary_supp_div_pow_two (α := J)
  rw [Fintype.card_coe, hcard_J] at hid
  linarith

/- ### Module 2b: Elementary Trigonometric & Discrete Fourier Helpers -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hnn y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma one_sub_sq_div_two_le_cos_nonneg (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t) (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (0 - ((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hp2
      have h3 := h1.sub h2
      exact h3.congr_deriv (by simp; ring))
    (fun t ht => sub_nonneg.mpr (Real.sin_le ht)) x hx
  linarith


private lemma cos_pi_div_pos {k : ℕ} (hk : 10 ≤ k) :
    0 < Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < Real.pi / ((k + 1 : ℕ) : ℝ) := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk11 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
  have hx_le : Real.pi / ((k + 1 : ℕ) : ℝ) < 0.3 := by
    rw [div_lt_iff₀ hk_pos]; linarith
  have hcos := one_sub_sq_div_two_le_cos_nonneg (Real.pi / ((k + 1 : ℕ) : ℝ)) hx_pos.le
  nlinarith

private lemma tan_sq_bound_k10 {k : ℕ} (hk : 10 ≤ k) :
    (k : ℝ) * (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk11 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
  have hx_le : x < 3.1416 / 11 := by
    dsimp [x]; rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 11)]; nlinarith
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
  have hcos_pos : 0 < Real.cos x := by nlinarith
  have hcos_ge' : 0.95 < Real.cos x := by nlinarith
  have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
  have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk_ratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 10 / 121 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by norm_num : (0 : ℝ) < 121)]
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hk_eq]; nlinarith
  rw [div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hcos_pos)]
  have hkx : (k : ℝ) * x ^ 2 < 10 / 121 * 3.1416 ^ 2 := by
    have hx2 : (k : ℝ) * x ^ 2 = Real.pi ^ 2 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [x]; ring
    rw [hx2]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
    have hnn : (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hmul : (k : ℝ) * Real.sin x ^ 2 ≤ (k : ℝ) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith

private lemma dist_lt_implies_sin_cos_ineq {k : ℕ} (hk : 10 ≤ k) (x : ℝ)
    (hdist : dist (x : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ)) :
    Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.sin (Real.pi * x) ^ 2 ≤
      Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.cos (Real.pi * x) ^ 2 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq] at hdist
  set m : ℤ := round x
  set u : ℝ := x - (m : ℝ)
  have hx_eq : Real.pi * x = Real.pi * u + (m : ℤ) * Real.pi := by dsimp [u]; ring
  have hsin_sq : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * |u|) ^ 2 := by
    rw [hx_eq, Real.sin_add_int_mul_pi]
    have hpow1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow]
    rw [mul_pow, hpow1, one_mul]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, mul_neg, Real.sin_neg, neg_sq]
  have hcos_sq : Real.cos (Real.pi * x) ^ 2 = Real.cos (Real.pi * |u|) ^ 2 := by
    rw [hx_eq, Real.cos_add_int_mul_pi]
    have hpow1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow]
    rw [mul_pow, hpow1, one_mul]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, mul_neg, Real.cos_neg]
  rw [hsin_sq, hcos_sq]
  set θ : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    have h2 : (2 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 < k + 1 by omega)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2
  have hu_le : Real.pi * |u| ≤ θ := by
    dsimp [θ, u]
    have : Real.pi * |x - (m : ℝ)| ≤ Real.pi * (1 / ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist.le Real.pi_pos.le
    simpa [div_eq_mul_inv] using this
  have hu_nn : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hsin_le : Real.sin (Real.pi * |u|) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hθ_lt) hu_le
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by linarith [Real.pi_pos])
  have hcos_ge : Real.cos θ ≤ Real.cos (Real.pi * |u|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_nn (by linarith [Real.pi_pos]) hu_le
  have hcos_pos : 0 < Real.cos θ := cos_pi_div_pos hk
  have hsin_sq_le : Real.sin (Real.pi * |u|) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
  have hcos_sq_ge : Real.cos θ ^ 2 ≤ Real.cos (Real.pi * |u|) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]

private lemma four_sin_sq_eq_complex_sum (x : ℝ) :
    ((4 * Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) =
      ∑ c : Fin 3, (if c = 1 then (2 : ℂ) else -1) *
        Complex.exp (2 * Real.pi * Complex.I * (((c.val : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ)) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h21, ↓reduceIte, zero_sub, sub_self, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, show (2 : ℤ) - 1 = 1 by omega]
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (-1) * (x : ℂ) = (-((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * x)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [harg, this]; linarith
  have hcos_c : Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cos (2 * Real.pi * x)).symm
  rw [hcos_c, hcos2]
  push_cast
  ring

private lemma sum_exp_two_pi_I_div (M : ℕ) (hM : 0 < M) (N : ℤ) (hN : |N| < (M : ℤ)) :
    ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
      if N = 0 then (M : ℂ) else 0 := by
  split_ifs with hN0
  · subst hN0; simp
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / (M : ℂ))
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ r : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) = ζ ^ r.val := by
      intro r
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (N : ℂ) / (M : ℂ)) =
          (N : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : (N : ℂ) / (M : ℂ) = (m : ℂ) := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (M : ℂ) =
            ((N : ℂ) / (M : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        rw [hrew] at hm
        exact mul_right_cancel₀ h2piI hm
      have hNM : (N : ℂ) = (m : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp hdiv
      have hNMz : N = m * (M : ℤ) := by exact_mod_cast hNM
      have hm_ne : m ≠ 0 := by intro hm0; subst hm0; simp at hNMz; exact hN0 hNMz
      have hm_abs : 1 ≤ |m| := Int.one_le_abs hm_ne
      have habs : (M : ℤ) ≤ |N| := by
        rw [hNMz, abs_mul, abs_of_pos (by exact_mod_cast hM : (0 : ℤ) < (M : ℤ))]
        nlinarith
      omega
    have hgeom : (∑ r ∈ Finset.range M, ζ ^ r) * (ζ - 1) = ζ ^ M - 1 := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma discrete_avg_prod_four_sin_sq {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k))
    (M : ℕ) (hM : ∑ j : Fin k, w j < M) :
    (∑ r : Fin M, ∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) =
      (M : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ S → σ j = 1) ∧ ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
        ∏ j ∈ S, (if σ j = 1 then (2 : ℝ) else -1) := by
  have hM_pos : 0 < M := by omega
  apply Complex.ofReal_injective
  let g : Fin k → Fin 3 → Fin M → ℂ := fun j c r =>
    if j ∈ S then
      (if c = 1 then (2 : ℂ) else -1) *
        Complex.exp (2 * Real.pi * Complex.I * (((c.val : ℤ) - 1 : ℤ) : ℂ) *
          ((((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) : ℝ) : ℂ))
    else
      if c = 1 then (1 : ℂ) else 0
  have hpt : ∀ r : Fin M,
      ((∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2) : ℝ) : ℂ) =
      ∑ σ : Fin k → Fin 3,
        (if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) := by
    intro r
    have hprod_eq : ((∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2) : ℝ) : ℂ) =
        ∏ j : Fin k, ∑ c : Fin 3, g j c r := by
      rw [Complex.ofReal_prod, ← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        dsimp [g]
        simp only [hj, ↓reduceIte]
        have h := four_sin_sq_eq_complex_sum (((r.val : ℝ) / (M : ℝ)) * (w j : ℝ))
        have harg : Real.pi * (((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) =
            Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) := by ring
        rw [harg] at h
        exact h
      · intro j _ hjS
        dsimp [g]
        simp only [hjS, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hprod_eq, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · have hsub : ∏ j : Fin k, g j (σ j) r = ∏ j ∈ S, g j (σ j) r := by
        symm
        refine Finset.prod_subset (Finset.subset_univ S) fun j _ hjS => ?_
        dsimp [g]; simp [hjS, hσ j hjS]
      rw [hsub]
      have hgS : ∀ j ∈ S, g j (σ j) r =
          (if σ j = 1 then (2 : ℂ) else -1) *
            Complex.exp (2 * Real.pi * Complex.I * ((((σ j).val : ℤ) - 1 : ℤ) : ℂ) *
              ((((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) : ℝ) : ℂ)) :=
        fun j hj => by dsimp [g]; simp [hj]
      rw [Finset.prod_congr rfl hgS, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      congr 1
      have hsum_compl : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) =
          ∑ j ∈ S, (((σ j).val : ℤ) - 1) * (w j : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        simp [hσ j hjS]
      rw [hsum_compl, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    · push Not at hσ
      obtain ⟨j₀, hj₀S, hj₀ne⟩ := hσ
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      dsimp [g]; simp [hj₀S, hj₀ne]
  rw [Complex.ofReal_sum]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin k → Fin 3,
      (∑ r : Fin M, if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) =
      if (∀ j, j ∉ S → σ j = 1) ∧ ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0 then
        (M : ℂ) * ∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)
      else 0 := by
    intro σ
    by_cases hσ : ∀ j, j ∉ S → σ j = 1
    · have hlhs : (∑ r : Fin M, if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) =
        (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
          ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
            (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => if_pos hσ
      rw [hlhs]
      have hbound : |∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)| < (M : ℤ) := by
        calc
          |∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)|
            ≤ ∑ j : Fin k, |(((σ j).val : ℤ) - 1) * (w j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin k, (w j : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (w j))]
              have h1 : |(((σ j).val : ℤ) - 1)| ≤ 1 := by
                rw [abs_le]; have := (σ j).isLt; constructor <;> omega
              nlinarith [Int.natCast_nonneg (w j)]
          _ < (M : ℤ) := by exact_mod_cast hM
      rw [sum_exp_two_pi_I_div M hM_pos _ hbound]
      by_cases hrel : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0
      · rw [if_pos hrel, if_pos ⟨hσ, hrel⟩]; ring
      · rw [if_neg hrel, if_neg (fun h => hrel h.2)]; ring
    · rw [if_neg (fun h => hσ h.1)]
      exact Finset.sum_eq_zero fun r _ => if_neg hσ
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma prod_weight_eq_pow {k : ℕ} (S : Finset (Fin k)) (σ : Fin k → Fin 3)
    (hσ : ∀ j, j ∉ S → σ j = 1) :
    (∏ j ∈ S, (if σ j = 1 then (2 : ℝ) else -1)) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card *
        (2 : ℝ) ^ (S.card - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by
  set supp : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => σ j ≠ 1)
  have hsub : supp ⊆ S := by
    intro j hj
    by_contra hjS
    exact (Finset.mem_filter.mp hj).2 (hσ j hjS)
  have hsplit := (Finset.prod_sdiff hsub (f := fun j => if σ j = 1 then (2 : ℝ) else -1)).symm
  rw [hsplit]
  have h1 : ∏ j ∈ supp, (if σ j = 1 then (2 : ℝ) else -1) = (-1 : ℝ) ^ supp.card := by
    have heq1 : ∀ j ∈ supp, (if σ j = 1 then (2 : ℝ) else -1) = -1 := fun j hj => by
      simp [(Finset.mem_filter.mp hj).2]
    rw [Finset.prod_congr rfl heq1, Finset.prod_const]
  have h2 : ∏ j ∈ S \ supp, (if σ j = 1 then (2 : ℝ) else -1) = (2 : ℝ) ^ (S.card - supp.card) := by
    have heq : ∀ j ∈ S \ supp, (if σ j = 1 then (2 : ℝ) else -1) = 2 := by
      intro j hj
      have hnot : j ∉ supp := (Finset.mem_sdiff.mp hj).2
      have h1' : σ j = 1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h1']
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [h1, h2, mul_comm]


/- ### Module 3: Peeled Reduced-Tuple Invariants (`u : Fin m → ℕ`) -/

private lemma lrc_small_divisor_sieve_u {k m d : ℕ} (hd2 : 2 ≤ d) (hdk : d ≤ k + 1)
    (u : Fin m → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ a : Fin m, d ∣ u a := by
  by_contra hnot; push Not at hnot
  apply hno
  refine ⟨1 / (d : ℝ), by positivity, fun a => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmod_ne : u a % d ≠ 0 := fun h0 => hnot a (Nat.dvd_of_mod_eq_zero h0)
  have hmod_ge : 1 ≤ u a % d := by omega
  have hmod_lt : u a % d < d := Nat.mod_lt _ (by omega)
  have hfract : Int.fract (1 / (d : ℝ) * (u a : ℝ)) = ((u a % d : ℕ) : ℝ) / (d : ℝ) := by
    have hdm := Nat.div_add_mod (u a) d
    have hdmR : (d : ℝ) * ((u a / d : ℕ) : ℝ) + ((u a % d : ℕ) : ℝ) = (u a : ℝ) := by exact_mod_cast hdm
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hdiv : 1 / (d : ℝ) * (u a : ℝ) = ((u a / d : ℕ) : ℝ) + ((u a % d : ℕ) : ℝ) / (d : ℝ) := by
      field_simp [hdne]; linarith
    rw [hdiv, Int.fract_natCast_add, Int.fract_eq_self.mpr]
    exact ⟨by positivity, (div_lt_one hd_pos).mpr (by exact_mod_cast hmod_lt)⟩
  have hd1 : dist ((1 / (d : ℝ) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (d : ℝ) := by
    apply dist_unitAddCircle_ge_of_fract
    · rw [hfract, div_le_div_iff_of_pos_right hd_pos]; exact_mod_cast hmod_ge
    · rw [hfract]
      have h1 : ((u a % d : ℕ) : ℝ) / (d : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
        rw [div_le_div_iff_of_pos_right hd_pos]
        have hsum : ((u a % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show u a % d + 1 ≤ d by omega)
        linarith
      have h2 : ((d : ℝ) - 1) / (d : ℝ) = 1 - 1 / (d : ℝ) := by
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp [hdne]
      linarith
  have hdk_r : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (d : ℝ) := by
    rw [one_div_le_one_div (by positivity) hd_pos]
    exact_mod_cast hdk
  linarith

private theorem small_theta_superconcentration_u {k m : ℕ} (hk : 10 ≤ k) (hp : Nat.Prime (k + 1))
    (u : Fin m → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ))
    (θ : ℝ) (hθ_nn : 0 ≤ θ)
    (hθ_hi : ∀ a : Fin m, (k + 1) ∣ u a →
      dist ((θ * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    k - (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card ≤
      (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card := by
  classical
  set p : ℕ := k + 1
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set U0 := Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a))
  set U0_big := U0.filter (fun a : Fin m => (1 : ℝ) ≤ θ * (u a : ℝ))
  set U0_small := U0.filter (fun a : Fin m => ¬ ((1 : ℝ) ≤ θ * (u a : ℝ)))
  have hbig_eq : U0_big = Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ)) := by
    ext a; simp [U0_big, U0]
  rw [← hbig_eq]
  by_contra hlt
  let bad : Fin m → Finset (Fin p) := fun a =>
    Finset.univ.filter (fun b : Fin p =>
      dist ((((b.val : ℝ) + θ) / (p : ℝ) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (p : ℝ))
  have hsmall_le : ∀ a ∈ U0_small, ((bad a).erase ⟨0, hp.pos⟩).card ≤ 1 := by
    intro a ha
    have ha0 : a ∈ U0 := (Finset.mem_filter.mp ha).1
    have hθu_lt : θ * (u a : ℝ) < 1 := lt_of_not_ge (Finset.mem_filter.mp ha).2
    have hθu_nn : 0 ≤ θ * (u a : ℝ) := by positivity
    have hp_ndvd : ¬ p ∣ u a := (Finset.mem_filter.mp ha0).2
    rw [Finset.card_le_one]
    intro b₁ hb₁ b₂ hb₂
    have hb₁_ne : b₁ ≠ ⟨0, hp.pos⟩ := (Finset.mem_erase.mp hb₁).1
    have hb₂_ne : b₂ ≠ ⟨0, hp.pos⟩ := (Finset.mem_erase.mp hb₂).1
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₁).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂).2).2
    have hmust_pm1 : ∀ b : Fin p, b ≠ ⟨0, hp.pos⟩ →
        dist ((((b.val : ℝ) + θ) / (p : ℝ) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (p : ℝ) →
        (b.val * u a) % p = p - 1 := by
      intro b hb_ne hdist
      have hmod_ne : (b.val * u a) % p ≠ 0 := by
        intro h0
        rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hpb | hpu
        · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb_ne (Fin.ext h))
          have := Nat.le_of_dvd hb_pos hpb; omega
        · exact hp_ndvd hpu
      set r : ℕ := (b.val * u a) % p
      have hr_ge1 : 1 ≤ r := by omega
      have hdiv : ((b.val : ℝ) + θ) / (p : ℝ) * (u a : ℝ) =
          (((b.val * u a) / p : ℕ) : ℝ) + ((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) := by
        have hdm := Nat.div_add_mod (b.val * u a) p
        have hdmR : (p : ℝ) * (((b.val * u a) / p : ℕ) : ℝ) + (r : ℝ) = (b.val : ℝ) * (u a : ℝ) := by
          exact_mod_cast hdm
        have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
        field_simp [hpne]; linarith
      rw [hdiv, show (((b.val * u a) / p : ℕ) : ℝ) + ((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) =
          ((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) + (((b.val * u a) / p : ℕ) : ℝ) by ring,
          dist_add_nat_eq] at hdist
      by_contra hne_pm1
      have hr_lt : r < p := Nat.mod_lt _ hp.pos
      have hr_le : r ≤ p - 2 := by omega
      have hrR : (r : ℝ) ≤ (p : ℝ) - 2 := by
        have : (r : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (show r + 2 ≤ p by omega)
        linarith
      have hfract : Int.fract (((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ)) =
          ((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) := by
        apply Int.fract_eq_self.mpr
        exact ⟨by positivity, (div_lt_one hp_pos).mpr (by linarith)⟩
      have hdge : dist ((((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
        apply dist_unitAddCircle_ge_of_fract
        · rw [hfract, div_le_div_iff_of_pos_right hp_pos]
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          linarith
        · rw [hfract]
          have h1' : ((r : ℝ) + θ * (u a : ℝ)) / (p : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
            rw [div_le_div_iff_of_pos_right hp_pos]; linarith
          have h2' : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
            have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
            field_simp [hpne]
          linarith
      linarith
    exact mul_mod_inj_of_prime hp hp_ndvd ((hmust_pm1 b₁ hb₁_ne h1).trans (hmust_pm1 b₂ hb₂_ne h2).symm)
  have hbig_le : ∀ a ∈ U0_big, (bad a).card ≤ 2 := by
    intro a ha
    have hp_ndvd : ¬ p ∣ u a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have heq_bad : bad a = Finset.univ.filter (fun b : Fin p =>
        dist ((θ / (p : ℝ) * (u a : ℝ) + ((b.val : ℝ) / (p : ℝ)) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 <
          1 / (p : ℝ)) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
      have hring : ((b.val : ℝ) + θ) / (p : ℝ) * (u a : ℝ) =
          θ / (p : ℝ) * (u a : ℝ) + ((b.val : ℝ) / (p : ℝ)) * (u a : ℝ) := by ring
      rw [hring]
    rw [heq_bad]
    exact card_bad_residues_le_two hp hp3 hp_ndvd (θ / (p : ℝ) * (u a : ℝ))
  set U : Finset (Fin p) :=
    insert ⟨0, hp.pos⟩ ((U0_small.biUnion (fun a => (bad a).erase ⟨0, hp.pos⟩)) ∪ (U0_big.biUnion bad))
  have hpart : U0_big.card + U0_small.card = U0.card :=
    Finset.card_filter_add_card_filter_not (s := U0) (fun a : Fin m => (1 : ℝ) ≤ θ * (u a : ℝ))
  have hU_lt : U.card < p := by
    calc U.card
        ≤ ((U0_small.biUnion (fun a => (bad a).erase ⟨0, hp.pos⟩)) ∪ (U0_big.biUnion bad)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (U0_small.biUnion (fun a => (bad a).erase ⟨0, hp.pos⟩)).card + (U0_big.biUnion bad).card + 1 := by
          have := Finset.card_union_le (U0_small.biUnion (fun a => (bad a).erase ⟨0, hp.pos⟩)) (U0_big.biUnion bad)
          omega
      _ ≤ (∑ a ∈ U0_small, ((bad a).erase ⟨0, hp.pos⟩).card) + (∑ a ∈ U0_big, (bad a).card) + 1 := by
          have h1 := Finset.card_biUnion_le (s := U0_small) (t := fun a => (bad a).erase ⟨0, hp.pos⟩)
          have h2 := Finset.card_biUnion_le (s := U0_big) (t := bad)
          omega
      _ ≤ (∑ _a ∈ U0_small, 1) + (∑ _a ∈ U0_big, 2) + 1 := by
          have h1 := Finset.sum_le_sum hsmall_le
          have h2 := Finset.sum_le_sum hbig_le
          omega
      _ = U0_small.card + 2 * U0_big.card + 1 := by simp [mul_comm]
      _ < p := by omega
  have hex_good : ∃ b : Fin p, b ∉ U := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin p)) ⊆ U from fun b _ => hall b)
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨b, hb⟩ := hex_good
  have hb_ne0 : b ≠ ⟨0, hp.pos⟩ := fun h0 => hb (by rw [h0]; exact Finset.mem_insert_self _ _)
  apply hno
  refine ⟨((b.val : ℝ) + θ) / (p : ℝ), by positivity, fun a => ?_⟩
  by_cases ha_hi : p ∣ u a
  · have heq : ((b.val : ℝ) + θ) / (p : ℝ) * (u a : ℝ) =
        θ * ((u a / p : ℕ) : ℝ) + ((b.val * (u a / p) : ℕ) : ℝ) := by
      have hdm : p * (u a / p) = u a := Nat.mul_div_cancel' ha_hi
      have hdmR : (p : ℝ) * ((u a / p : ℕ) : ℝ) = (u a : ℝ) := by exact_mod_cast hdm
      have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
      push_cast; field_simp [hpne]; rw [← hdmR]; ring
    rw [heq, dist_add_nat_eq]
    exact hθ_hi a ha_hi
  · have ha0 : a ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_hi⟩
    have hnot_bad : b ∉ bad a := by
      intro hmem
      apply hb
      refine Finset.mem_insert_of_mem ?_
      by_cases hbig : (1 : ℝ) ≤ θ * (u a : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha0, hbig⟩, hmem⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha0, hbig⟩,
          Finset.mem_erase.mpr ⟨hb_ne0, hmem⟩⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
    exact hnot_bad

private theorem codivisibility_exclusion_u {k m q c : ℕ} (hk : 10 ≤ k) (hp : Nat.Prime (k + 1))
    (hq2 : 2 ≤ q) (hpq : ¬ (k + 1) ∣ q)
    (u : Fin m → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ))
    (hc_hi : ∀ a : Fin m, (k + 1) ∣ u a →
      dist (((c : ℝ) / (q : ℝ) * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ ¬ (q ∣ c * u a))).card := by
  classical
  set p : ℕ := k + 1
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set U0 := Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a))
  set U0_ndvd := U0.filter (fun a : Fin m => ¬ (q ∣ c * u a))
  have hndvd_eq : U0_ndvd = Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a) ∧ ¬ (q ∣ c * u a)) := by
    ext a; simp [U0_ndvd, U0]
  rw [← hndvd_eq]
  by_contra hlt
  have hex_b0 : ∃ b₀ : Fin p, (b₀.val * q + c) % p = 0 := by
    let f : Fin p → Fin p := fun b => ⟨(b.val * q) % p, Nat.mod_lt _ hp.pos⟩
    have hf_inj : Function.Injective f := fun _ _ h => mul_mod_inj_of_prime hp hpq (congrArg Fin.val h)
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    set target : Fin p := ⟨(p - c % p) % p, Nat.mod_lt _ hp.pos⟩
    obtain ⟨b₀, hb₀⟩ := hf_surj target
    refine ⟨b₀, ?_⟩
    have h1 : (b₀.val * q) % p = (p - c % p) % p := congrArg Fin.val hb₀
    have hlt_c : c % p < p := Nat.mod_lt c hp.pos
    rw [Nat.add_mod, h1, Nat.mod_add_mod]
    rcases eq_or_ne (c % p) 0 with hc0 | hcne
    · simp [hc0]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  obtain ⟨b₀, hb₀⟩ := hex_b0
  let bad : Fin m → Finset (Fin p) := fun a =>
    Finset.univ.filter (fun b : Fin p =>
      dist ((((b.val : ℝ) + (c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (p : ℝ))
  have hdvd_bad_sub : ∀ a ∈ U0, q ∣ (c * u a) → bad a ⊆ {b₀} := by
    intro a ha hqcu b hb
    rw [Finset.mem_singleton]
    have hdist := (Finset.mem_filter.mp hb).2
    have hp_ndvd : ¬ p ∣ u a := (Finset.mem_filter.mp ha).2
    obtain ⟨N, hN⟩ := hqcu
    have hval : ((b.val : ℝ) + (c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) =
        ((b.val * u a + N : ℕ) : ℝ) / (p : ℝ) := by
      have hNR : (q : ℝ) * (N : ℝ) = (c : ℝ) * (u a : ℝ) := by exact_mod_cast hN.symm
      have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
      push_cast; field_simp [hpne, hqne]; linarith
    rw [hval] at hdist
    have hpM : p ∣ b.val * u a + N := by
      by_contra hnd
      have hmod_ne : (b.val * u a + N) % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
      have hmod_ge : 1 ≤ (b.val * u a + N) % p := by omega
      have hmod_lt : (b.val * u a + N) % p < p := Nat.mod_lt _ hp.pos
      have hfract : Int.fract (((b.val * u a + N : ℕ) : ℝ) / (p : ℝ)) =
          (((b.val * u a + N) % p : ℕ) : ℝ) / (p : ℝ) := by
        have hdm := Nat.div_add_mod (b.val * u a + N) p
        have hdmR : (p : ℝ) * (((b.val * u a + N) / p : ℕ) : ℝ) + (((b.val * u a + N) % p : ℕ) : ℝ) =
            ((b.val * u a + N : ℕ) : ℝ) := by exact_mod_cast hdm
        have hdiv : ((b.val * u a + N : ℕ) : ℝ) / (p : ℝ) =
            (((b.val * u a + N) / p : ℕ) : ℝ) + (((b.val * u a + N) % p : ℕ) : ℝ) / (p : ℝ) := by
          have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
          field_simp [hpne]; linarith
        rw [hdiv, Int.fract_natCast_add, Int.fract_eq_self.mpr]
        exact ⟨by positivity, (div_lt_one hp_pos).mpr (by exact_mod_cast hmod_lt)⟩
      have hdge : dist ((((b.val * u a + N : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
        apply dist_unitAddCircle_ge_of_fract
        · rw [hfract, div_le_div_iff_of_pos_right hp_pos]; exact_mod_cast hmod_ge
        · rw [hfract]
          have h1' : (((b.val * u a + N) % p : ℕ) : ℝ) / (p : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
            rw [div_le_div_iff_of_pos_right hp_pos]
            have hsum : (((b.val * u a + N) % p : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
              exact_mod_cast (show (b.val * u a + N) % p + 1 ≤ p by omega)
            linarith
          have h2' : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
            have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
            field_simp [hpne]
          linarith
      linarith
    have hpbq : p ∣ b.val * q + c := by
      have h1 : p ∣ q * (b.val * u a + N) := dvd_mul_of_dvd_right hpM q
      have h2 : q * (b.val * u a + N) = (b.val * q + c) * u a := by
        calc q * (b.val * u a + N) = b.val * q * u a + q * N := by ring
          _ = b.val * q * u a + c * u a := by rw [← hN]
          _ = (b.val * q + c) * u a := by ring
      rw [h2] at h1
      rcases hp.dvd_mul.mp h1 with h | h
      · exact h
      · exact absurd h hp_ndvd
    have hmod_eq : (b.val * q) % p = (b₀.val * q) % p := by
      have h1 : (b.val * q + c) % p = 0 := Nat.mod_eq_zero_of_dvd hpbq
      rw [Nat.add_mod] at h1 hb₀
      have hl1 : (b.val * q) % p < p := Nat.mod_lt _ hp.pos
      have hl2 : (b₀.val * q) % p < p := Nat.mod_lt _ hp.pos
      have hlc : c % p < p := Nat.mod_lt _ hp.pos
      obtain ⟨m1, hm1⟩ := Nat.dvd_of_mod_eq_zero h1
      obtain ⟨m2, hm2⟩ := Nat.dvd_of_mod_eq_zero hb₀
      have hm1_le : m1 ≤ 1 := by nlinarith
      have hm2_le : m2 ≤ 1 := by nlinarith
      have hm1_eq : m1 = 0 ∨ m1 = 1 := by omega
      have hm2_eq : m2 = 0 ∨ m2 = 1 := by omega
      rcases hm1_eq with rfl | rfl <;> rcases hm2_eq with rfl | rfl <;> simp at hm1 hm2 <;> omega
    exact mul_mod_inj_of_prime hp hpq hmod_eq
  have hndvd_le : ∀ a ∈ U0_ndvd, (bad a).card ≤ 2 := by
    intro a ha
    have hp_ndvd : ¬ p ∣ u a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have heq_bad : bad a = Finset.univ.filter (fun b : Fin p =>
        dist ((((c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) + ((b.val : ℝ) / (p : ℝ)) * (u a : ℝ) : ℝ) : UnitAddCircle) 0 <
          1 / (p : ℝ)) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
      have hring : ((b.val : ℝ) + (c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) =
          ((c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) + ((b.val : ℝ) / (p : ℝ)) * (u a : ℝ) := by ring
      rw [hring]
    rw [heq_bad]
    exact card_bad_residues_le_two hp hp3 hp_ndvd (((c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ))
  set U : Finset (Fin p) := insert b₀ (U0_ndvd.biUnion bad)
  have hU_lt : U.card < p := by
    calc U.card
        ≤ (U0_ndvd.biUnion bad).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ a ∈ U0_ndvd, (bad a).card) + 1 := by
          have := Finset.card_biUnion_le (s := U0_ndvd) (t := bad); omega
      _ ≤ (∑ _a ∈ U0_ndvd, 2) + 1 := by
          have := Finset.sum_le_sum hndvd_le; omega
      _ = 2 * U0_ndvd.card + 1 := by simp [mul_comm]
      _ < p := by omega
  have hex_good : ∃ b : Fin p, b ∉ U := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin p)) ⊆ U from fun b _ => hall b)
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨b, hb⟩ := hex_good
  have hb_ne : b ≠ b₀ := fun h0 => hb (by rw [h0]; exact Finset.mem_insert_self _ _)
  apply hno
  refine ⟨((b.val : ℝ) + (c : ℝ) / (q : ℝ)) / (p : ℝ), by positivity, fun a => ?_⟩
  by_cases ha_hi : p ∣ u a
  · have heq : ((b.val : ℝ) + (c : ℝ) / (q : ℝ)) / (p : ℝ) * (u a : ℝ) =
        (c : ℝ) / (q : ℝ) * ((u a / p : ℕ) : ℝ) + ((b.val * (u a / p) : ℕ) : ℝ) := by
      have hdm : p * (u a / p) = u a := Nat.mul_div_cancel' ha_hi
      have hdmR : (p : ℝ) * ((u a / p : ℕ) : ℝ) = (u a : ℝ) := by exact_mod_cast hdm
      have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
      push_cast; field_simp [hpne, hqne]; rw [← hdmR]; ring
    rw [heq, dist_add_nat_eq]
    exact hc_hi a ha_hi
  · have ha0 : a ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_hi⟩
    have hnot_bad : b ∉ bad a := by
      intro hmem
      by_cases hqcu : q ∣ c * u a
      · exact hb_ne (Finset.mem_singleton.mp (hdvd_bad_sub a ha0 hqcu hmem))
      · exact hb (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha0, hqcu⟩, hmem⟩))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
    exact hnot_bad

/- ### Module 4: Trigonometric Bounds & Generalized Discrete Yi-Gill-Kim-Bu Inequality -/

private lemma tan_sq_bound_k12_plus4 {k : ℕ} (hk : 12 ≤ k) :
    ((k : ℝ) + 4) * (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk13 : (13 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 13 ≤ k + 1 by omega)
  have hx_le : x < 3.1416 / 13 := by
    dsimp [x]; rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 13)]; nlinarith
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
  have hcos_pos : 0 < Real.cos x := by nlinarith
  have hcos_lb : 0.9707 < Real.cos x := by nlinarith
  have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
  have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hratio : ((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 16 / 169 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by norm_num : (0 : ℝ) < 169), hk_eq]
    nlinarith
  rw [div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hcos_pos)]
  have hkx : ((k : ℝ) + 4) * x ^ 2 < 16 / 169 * 3.1416 ^ 2 := by
    have hx2 : ((k : ℝ) + 4) * x ^ 2 = Real.pi ^ 2 * (((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [x]; ring
    rw [hx2]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
    have hnn : (0 : ℝ) ≤ ((k : ℝ) + 4) / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hmul : ((k : ℝ) + 4) * Real.sin x ^ 2 ≤ ((k : ℝ) + 4) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith

private lemma tan_sq_bound_sq_lt_11 {k : ℕ} (hk : 10 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ 2 *
      (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2 < 11 := by
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk11 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
  have hx_le : x < 3.1416 / 11 := by
    dsimp [x]; rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 11)]; nlinarith
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
  have hcos_pos : 0 < Real.cos x := by nlinarith
  have hcos_lb : 0.959 < Real.cos x := by nlinarith
  have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
  have hkx2 : ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 = Real.pi ^ 2 := by
    dsimp [x]; field_simp [hk_pos.ne']
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hcos_pos)]
  have hmul : ((k + 1 : ℕ) : ℝ) ^ 2 * Real.sin x ^ 2 ≤ Real.pi ^ 2 := by
    calc ((k + 1 : ℕ) : ℝ) ^ 2 * Real.sin x ^ 2
        ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Real.pi ^ 2 := hkx2
  nlinarith [Real.pi_pos]

private theorem yigillkimbu_full_sum_le_zero_u {k m : ℕ} (hk : 10 ≤ k) (hm1 : 1 ≤ m) (_hm : m ≤ k)
    (u : Fin m → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
    let A : ℝ := 1 - (m : ℝ) * W
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤ 0 := by
  intro W A
  have hcos_pos : 0 < Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) := cos_pi_div_pos hk
  have hW_nn : 0 ≤ W := sq_nonneg _
  set M : ℕ := 1 + ∑ j : Fin m, u j
  have hM : ∑ j : Fin m, u j < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hpt : ∀ r : Fin M,
      (1 + (m : ℝ) * W) * (∏ j : Fin m, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (u j : ℝ)) ^ 2)) ≤
      W * ∑ i : Fin m, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (u j : ℝ)) ^ 2)) := by
    intro r
    set t : ℝ := (r.val : ℝ) / (M : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have hex : ∃ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ) := by
      by_contra hall; push Not at hall; exact hno ⟨t, ht_nn, hall⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hsc := dist_lt_implies_sin_cos_ineq hk (t * (u i₀ : ℝ)) hi₀
    have harg0 : Real.pi * (t * (u i₀ : ℝ)) = Real.pi * t * (u i₀ : ℝ) := by ring
    rw [harg0] at hsc
    have hW_ineq : Real.sin (Real.pi * t * (u i₀ : ℝ)) ^ 2 ≤
        W * Real.cos (Real.pi * t * (u i₀ : ℝ)) ^ 2 := by
      dsimp [W]; rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hcos_pos)]; linarith
    have hterm : (4 * Real.sin (Real.pi * t * (u i₀ : ℝ)) ^ 2) *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) ≤
        W * (4 * Real.cos (Real.pi * t * (u i₀ : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2))) := by
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2) :=
        Finset.prod_nonneg fun j _ => by positivity
      nlinarith
    have hprod_i₀ : ∏ j : Fin m, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2) =
        (4 * Real.sin (Real.pi * t * (u i₀ : ℝ)) ^ 2) *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hsum_ge : 4 * Real.cos (Real.pi * t * (u i₀ : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) ≤
        ∑ i : Fin m, 4 * Real.cos (Real.pi * t * (u i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) :=
      Finset.single_le_sum (f := fun i : Fin m => 4 * Real.cos (Real.pi * t * (u i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)))
        (fun i _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)) (Finset.mem_univ i₀)
    have hsum_eq : ∑ i : Fin m, 4 * Real.cos (Real.pi * t * (u i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) =
        (∑ i : Fin m, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2))) -
        (m : ℝ) * (∏ j : Fin m, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) := by
      have hterm_eq : ∀ i : Fin m,
          4 * Real.cos (Real.pi * t * (u i : ℝ)) ^ 2 *
            (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) =
          4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) -
          (∏ j : Fin m, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2)) := by
        intro i
        have hcs : Real.cos (Real.pi * t * (u i : ℝ)) ^ 2 = 1 - Real.sin (Real.pi * t * (u i : ℝ)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (Real.pi * t * (u i : ℝ))]
        rw [hcs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle1 : ∏ j : Fin m, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2) ≤
        W * ((∑ i : Fin m, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2))) -
          (m : ℝ) * (∏ j : Fin m, (4 * Real.sin (Real.pi * t * (u j : ℝ)) ^ 2))) := by
      rw [← hsum_eq, hprod_i₀]
      exact hterm.trans (mul_le_mul_of_nonneg_left hsum_ge hW_nn)
    linarith
  have hsum_le : ∑ r : Fin M, (1 + (m : ℝ) * W) *
        (∏ j : Fin m, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (u j : ℝ)) ^ 2)) ≤
      ∑ r : Fin M, W * ∑ i : Fin m, 4 *
        (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (u j : ℝ)) ^ 2)) :=
    Finset.sum_le_sum fun r _ => hpt r
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum_le
  simp_rw [← Finset.mul_sum, discrete_avg_prod_four_sin_sq u _ M hM] at hsum_le
  have hsum_le' : (1 + (m : ℝ) * W) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∀ j, j ∉ (Finset.univ : Finset (Fin m)) → σ j = 1) ∧
            ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
          ∏ j : Fin m, (if σ j = 1 then (2 : ℝ) else -1) ≤
      W * ∑ i : Fin m, 4 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
          ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1) := by
    have hM_out : (M : ℝ) * ((1 + (m : ℝ) * W) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            (∀ j, j ∉ (Finset.univ : Finset (Fin m)) → σ j = 1) ∧
              ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
            ∏ j : Fin m, (if σ j = 1 then (2 : ℝ) else -1)) ≤
        (M : ℝ) * (W * ∑ i : Fin m, 4 *
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) := by
      have hrhs_pull : 4 * ∑ i : Fin m, ((M : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
          (M : ℝ) * ∑ i : Fin m, 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs_pull] at hsum_le
      linarith
    exact le_of_mul_le_mul_left hM_out hM_pos
  set R : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 => ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0)
  have hlhs_eq : (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        (∀ j, j ∉ (Finset.univ : Finset (Fin m)) → σ j = 1) ∧
          ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
        ∏ j : Fin m, (if σ j = 1 then (2 : ℝ) else -1)) =
      (2 : ℝ) ^ m * ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have hfilt : Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        (∀ j, j ∉ (Finset.univ : Finset (Fin m)) → σ j = 1) ∧
          ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) = R := by ext σ; simp [R]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [prod_weight_eq_pow Finset.univ σ (fun j hj => (hj (Finset.mem_univ j)).elim)]
    have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
    set l : ℕ := (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card
    have hl_le : l ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => σ j ≠ 1)
    rw [hcard, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0))]
    calc (-1 : ℝ) ^ l * (2 : ℝ) ^ (m - l) * (2 : ℝ) ^ l
        = (-1 : ℝ) ^ l * ((2 : ℝ) ^ (m - l) * (2 : ℝ) ^ l) := by ring
      _ = (-1 : ℝ) ^ l * (2 : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel hl_le]
      _ = (2 : ℝ) ^ m * (-1 : ℝ) ^ l := by ring
  have hrhs_eq : (∑ i : Fin m, 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
          ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
        ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
      (2 : ℝ) ^ m * ∑ σ ∈ R, (2 * ((m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℕ) : ℝ)) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have hinner : ∀ i : Fin m,
        4 * (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0),
          ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
        ∑ σ ∈ R, if σ i = 1 then
          (2 : ℝ) ^ m * (2 * (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
        else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) =
          R.filter (fun σ => σ i = 1) := by
        ext σ
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1 i (fun h => (h rfl).elim)⟩
        · rintro ⟨h2, h1⟩; refine ⟨fun j hj => ?_, h2⟩
          have : j = i := by by_contra hne; exact hj hne trivial
          subst this; exact h1
      rw [hfilt]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσi : σ i = 1 := (Finset.mem_filter.mp hσ).2
      rw [prod_weight_eq_pow (Finset.univ.erase i) σ (fun j hj => by
        have : j = i := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst this; exact hσi)]
      set l : ℕ := (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card
      have hcard_er : (Finset.univ.erase i).card = m - 1 := by simp
      have hsub_er : Finset.univ.filter (fun j : Fin m => σ j ≠ 1) ⊆ Finset.univ.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rintro rfl; exact (Finset.mem_filter.mp hj).2 hσi
      have hl_le : l ≤ m - 1 := by
        have := Finset.card_le_card hsub_er; rwa [hcard_er] at this
      rw [hcard_er, div_pow, mul_div_assoc', mul_div_assoc',
        eq_div_iff (pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0))]
      have h2eq : (4 : ℝ) * (2 : ℝ) ^ (m - 1 - l) * (2 : ℝ) ^ l = (2 : ℝ) ^ m * 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, mul_assoc, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
      calc 4 * ((-1 : ℝ) ^ l * (2 : ℝ) ^ (m - 1 - l)) * (2 : ℝ) ^ l
          = (-1 : ℝ) ^ l * (4 * (2 : ℝ) ^ (m - 1 - l) * (2 : ℝ) ^ l) := by ring
        _ = (-1 : ℝ) ^ l * ((2 : ℝ) ^ m * 2) := by rw [h2eq]
        _ = (2 : ℝ) ^ m * (2 * (-1 : ℝ) ^ l) := by ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter (fun i : Fin m => σ i = 1)).card =
        m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)))
      have hsdiff : (Finset.univ : Finset (Fin m)) \ Finset.univ.filter (fun j : Fin m => σ j ≠ 1) =
          Finset.univ.filter (fun i : Fin m => σ i = 1) := by ext j; simp
      rw [hsdiff, Finset.card_univ, Fintype.card_fin] at h; omega
    rw [hcard_eq]; ring
  rw [hlhs_eq, hrhs_eq] at hsum_le'
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcancel : (1 + (m : ℝ) * W) * ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
      W * ∑ σ ∈ R, (2 * ((m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℕ) : ℝ)) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have h1 : (2 : ℝ) ^ m * ((1 + (m : ℝ) * W) *
          ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) ≤
        (2 : ℝ) ^ m * (W * ∑ σ ∈ R, (2 * ((m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℕ) : ℝ)) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by linarith
    exact le_of_mul_le_mul_left h1 h2m_pos
  rw [Finset.mul_sum, Finset.mul_sum] at hcancel
  have hsub : ∑ σ ∈ R, ((1 + (m : ℝ) * W) * (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card -
      W * ((2 * ((m - (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℕ) : ℝ)) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  refine le_trans (le_of_eq ?_) hsub
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hl_le : (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤ m := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => σ j ≠ 1)
  rw [Nat.cast_sub hl_le]; dsimp [A]; ring

private theorem yigillkimbu_odd_sum_bound_u {k m : ℕ} (hk : 10 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k)
    (u : Fin m → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
    let A : ℝ := 1 - (m : ℝ) * W
    A ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
  intro W A
  have hcomb := yigillkimbu_full_sum_le_zero_u hk hm1 hm u hno
  dsimp only at hcomb
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hm_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
  have hA_pos : 0 < A := by
    dsimp [A, W]
    have hkW := tan_sq_bound_k10 hk
    nlinarith
  set R : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 => ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0)
  have hsplit := (Finset.sum_filter_add_sum_filter_not R
    (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
    (fun σ => (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
      (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card))
  rw [← hsplit] at hcomb
  set σ₀ : Fin m → Fin 3 := fun _ => 1
  have hσ₀_mem : σ₀ ∈ R.filter (fun σ => ¬ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σ₀]⟩, by simp [σ₀]⟩
  have heven_ge : A ≤ ∑ σ ∈ R.filter (fun σ => ¬ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have hsingle := Finset.single_le_sum (f := fun σ =>
        (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
      (fun σ hσ => ?_) hσ₀_mem
    · have h0 : (Finset.univ.filter (fun j : Fin m => σ₀ j ≠ 1)).card = 0 := by simp [σ₀]
      simpa [h0] using hsingle
    · have hev : Even (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card :=
        Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hσ).2
      have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card :=
        hev.pow_nonneg _
      have hcoeff_nn : 0 ≤ A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W := by nlinarith
      exact mul_nonneg hcoeff_nn hpow_nn
  have hodd_eq : ∑ σ ∈ R.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by
    rw [← Finset.sum_neg_distrib]
    have hfilt : R.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) =
        Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by ext σ; simp [R]
    rw [hfilt]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hodd : Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := (Finset.mem_filter.mp hσ).2.2
    rw [neg_div, hodd.neg_pow, one_div, inv_pow, mul_neg, div_eq_mul_inv]
  linarith


/- ### Module 4b: Signed-Relation Rank-2 Obstruction Helpers -/

private lemma fin3_val_sub_one_ne_zero {x : Fin 3} (hx : x ≠ 1) : ((x.val : ℤ) - 1) ≠ 0 := by
  fin_cases x <;> simp at hx ⊢

private lemma fin3_eq_one_of_val_sub_one_eq_zero {x : Fin 3} (hx : ((x.val : ℤ) - 1) = 0) : x = 1 := by
  fin_cases x <;> simp at hx ⊢

private lemma fin3_mid_supp {xa xb xc : Fin 3}
    (hm : (((xb.val : ℤ) - 1) + ((xc.val : ℤ) - 1) = 2 * ((xa.val : ℤ) - 1))) :
    (xa ≠ 1 → xb ≠ 1) ∧ (xb ≠ 1 ↔ xc ≠ 1) ∧ (xb ≠ xa → xa = 1 ∧ xb ≠ 1) := by
  revert hm; fin_cases xa <;> fin_cases xb <;> fin_cases xc <;> decide

private lemma fin3_eq_neg3_of_sum_zero {xu xσ : Fin 3}
    (h : (((xu.val : ℤ) - 1) + ((xσ.val : ℤ) - 1) = 0)) :
    xσ = (if xu = 0 then 2 else if xu = 2 then 0 else 1) := by
  fin_cases xu <;> fin_cases xσ <;> simp at h ⊢

private lemma fin3_eq_of_ne_one_decide {x1 x2 : Fin 3} (h1 : x1 ≠ 1) (h2 : x2 ≠ 1)
    (hd : decide (x1 = 2) = decide (x2 = 2)) : x1 = x2 := by
  fin_cases x1 <;> fin_cases x2 <;> simp at h1 h2 hd ⊢

private lemma fin3_eq_of_ne_neg3 {x1 x2 : Fin 3} (h1 : x1 ≠ 1) (h2 : x2 ≠ 1)
    (hne : x2 ≠ (if x1 = 0 then 2 else if x1 = 2 then 0 else 1)) : x1 = x2 := by
  fin_cases x1 <;> fin_cases x2 <;> simp at h1 h2 hne ⊢

private lemma fin3_pair_half_props {x1 x2 : Fin 3} (hiff : (x1 ≠ 1) ↔ (x2 ≠ 1)) :
    let vp : ℤ := (((x1.val : ℤ) - 1) + ((x2.val : ℤ) - 1)) / 2
    let vm : ℤ := (((x1.val : ℤ) - 1) - ((x2.val : ℤ) - 1)) / 2
    2 * vp = ((x1.val : ℤ) - 1) + ((x2.val : ℤ) - 1) ∧
    2 * vm = ((x1.val : ℤ) - 1) - ((x2.val : ℤ) - 1) ∧
    -1 ≤ vp ∧ vp ≤ 1 ∧ -1 ≤ vm ∧ vm ≤ 1 ∧
    (vp ≠ 0 ↔ x1 ≠ 1 ∧ x1 = x2) ∧
    (vm ≠ 0 ↔ x1 ≠ 1 ∧ x1 ≠ x2) := by
  fin_cases x1 <;> fin_cases x2 <;> simp at hiff ⊢

private lemma odd_sum_iff_odd_supp {k : ℕ} (σ : Fin k → Fin 3) :
    Odd (∑ j : Fin k, (((σ j).val : ℤ) - 1)) ↔
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  have hdiff : (∑ j : Fin k, (((σ j).val : ℤ) - 1)) +
      ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) =
      2 * ∑ j : Fin k, (if σ j = 2 then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize h : σ j = x
    fin_cases x <;> decide
  constructor
  · intro ⟨m, hm⟩
    have hev : Even ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) → False := by
      rintro ⟨r, hr⟩
      omega
    rcases Nat.even_or_odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card with ⟨r, hr⟩ | hodd
    · exfalso; apply hev; refine ⟨(r : ℤ), ?_⟩; exact_mod_cast hr
    · exact hodd
  · intro ⟨m, hm⟩
    refine ⟨(∑ j : Fin k, (if σ j = 2 then (1 : ℤ) else 0)) - (m : ℤ) - 1, ?_⟩
    have hm' : ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) = 2 * (m : ℤ) + 1 := by
      exact_mod_cast hm
    omega

private lemma odd_supp_ge_three {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (σ : Fin k → Fin 3) (hrel : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0)
    (hodd : Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) :
    3 ≤ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  by_contra hlt
  have hcard1 : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card = 1 := by
    obtain ⟨m, hm⟩ := hodd; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hsum : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = (((σ i₀).val : ℤ) - 1) * (w i₀ : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)))]
    · rw [hi₀, Finset.sum_singleton]
    · intro j _ hj
      have h1 : σ j = 1 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h1]
  rw [hsum] at hrel
  have hi₀_ne : σ i₀ ≠ 1 := by
    have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hval_ne : (((σ i₀).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero hi₀_ne
  have hw_ne : (w i₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := hw i₀; omega)
  exact mul_ne_zero hval_ne hw_ne hrel

private lemma even_nz_supp_ge_four {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (v : Fin k → ℤ) (hv_bnd : ∀ j, -1 ≤ v j ∧ v j ≤ 1)
    (hrel : ∑ j : Fin k, v j * (w j : ℤ) = 0)
    (heven : Even (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card)
    (hnz : 0 < (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card) :
    4 ≤ (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card := by
  by_contra hlt
  have hcard2 : (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card = 2 := by
    obtain ⟨m, hm⟩ := heven; omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard2
  have hsum : ∑ j : Fin k, v j * (w j : ℤ) = v a * (w a : ℤ) + v b * (w b : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => v j ≠ 0)))]
    · rw [hset, Finset.sum_pair hab]
    · intro j _ hj
      have h0 : v j = 0 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h0]
  rw [hsum] at hrel
  have ha : v a ≠ 0 := (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun j : Fin k => v j ≠ 0) by rw [hset]; simp)).2
  have hb : v b ≠ 0 := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun j : Fin k => v j ≠ 0) by rw [hset]; simp)).2
  have hwa : 0 < w a := hw a
  have hwb : 0 < w b := hw b
  have hne : w a ≠ w b := fun heq => hab (hmono.injective heq)
  have hva := hv_bnd a
  have hvb := hv_bnd b
  have hcases_a : v a = -1 ∨ v a = 1 := by omega
  have hcases_b : v b = -1 ∨ v b = 1 := by omega
  rcases hcases_a with ha' | ha' <;> rcases hcases_b with hb' | hb' <;>
    rw [ha', hb'] at hrel <;> omega

private lemma weight_le_of_ge {A W : ℝ} (hA : 0 < A) (hW : 0 ≤ W) {l₀ l : ℕ}
    (hl₀ : 2 ≤ l₀) (hle : l₀ ≤ l) :
    (A + 2 * (l : ℝ) * W) / (2 : ℝ) ^ l ≤ (A + 2 * (l₀ : ℝ) * W) / (2 : ℝ) ^ l₀ := by
  induction l, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [pow_succ, mul_comm ((2 : ℝ) ^ m) 2, ← div_div, div_le_div_iff_of_pos_right h2m,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    nlinarith

private lemma rank2_sum_contra {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    {A W : ℝ} (hA_pos : 0 < A) (hW_nn : 0 ≤ W) (h6W : 6 * W < A)
    (hbound : A ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
        Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
    (u v : Fin k → Fin 3)
    (hspan : ∀ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
        Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      ∃ α β : ℚ, ∀ i : Fin k,
        ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) =
          α * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v i).val : ℤ) - 1 : ℤ) : ℚ))
    (p q : Fin k)
    (hdet_q : ((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
      ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ) ≠ 0) : False := by
  set S_odd : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 =>
      (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
  have hf3_lt : 4 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
  -- Uniqueness on span_Q(u, v) from (p, q) coordinates
  have huniq : ∀ α β : ℚ,
      α * ((((u p).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v p).val : ℤ) - 1 : ℤ) : ℚ) = 0 →
      α * ((((u q).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) = 0 →
      α = 0 ∧ β = 0 := by
    intro α β hp0 hq0
    have hα : α * (((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ)) = 0 := by
      linear_combination ((((v q).val : ℤ) - 1 : ℤ) : ℚ) * hp0 - ((((v p).val : ℤ) - 1 : ℤ) : ℚ) * hq0
    have hβ : β * (((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ)) = 0 := by
      linear_combination ((((u p).val : ℤ) - 1 : ℤ) : ℚ) * hq0 - ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * hp0
    exact ⟨(mul_eq_zero.mp hα).resolve_right hdet_q, (mul_eq_zero.mp hβ).resolve_right hdet_q⟩
  -- Projection σ ↦ (σ p, σ q) is injective on S_odd and avoids (1, 1)
  let proj : (Fin k → Fin 3) → Fin 3 × Fin 3 := fun σ => (σ p, σ q)
  have hproj_inj : Set.InjOn proj (S_odd : Set (Fin k → Fin 3)) := by
    intro σ₁ h1 σ₂ h2 heq
    obtain ⟨α₁, β₁, hsp1⟩ := hspan σ₁ h1
    obtain ⟨α₂, β₂, hsp2⟩ := hspan σ₂ h2
    have hp_eq : σ₁ p = σ₂ p := congr_arg Prod.fst heq
    have hq_eq : σ₁ q = σ₂ q := congr_arg Prod.snd heq
    have ⟨hα, hβ⟩ := huniq (α₁ - α₂) (β₁ - β₂)
      (by have h1p := hsp1 p; have h2p := hsp2 p; rw [hp_eq] at h1p; linarith)
      (by have h1q := hsp1 q; have h2q := hsp2 q; rw [hq_eq] at h1q; linarith)
    ext i
    have h1i := hsp1 i; have h2i := hsp2 i
    have hval_eq : ((((σ₁ i).val : ℤ) - 1 : ℤ) : ℚ) = ((((σ₂ i).val : ℤ) - 1 : ℤ) : ℚ) := by
      rw [sub_eq_zero.mp hα, sub_eq_zero.mp hβ] at h1i; linarith
    have hval_z : (((σ₁ i).val : ℤ) - 1) = (((σ₂ i).val : ℤ) - 1) := by exact_mod_cast hval_eq
    omega
  have hproj_ne11 : ∀ σ ∈ S_odd, proj σ ≠ (1, 1) := by
    intro σ hσ h11
    obtain ⟨α, β, hsp⟩ := hspan σ hσ
    have hp1 : σ p = 1 := congr_arg Prod.fst h11
    have hq1 : σ q = 1 := congr_arg Prod.snd h11
    have ⟨hα, hβ⟩ := huniq α β
      (by have hp := hsp p; rw [hp1] at hp; simp only [Fin.val_one, Nat.cast_one, sub_self, Int.cast_zero] at hp; linarith)
      (by have hq := hsp q; rw [hq1] at hq; simp only [Fin.val_one, Nat.cast_one, sub_self, Int.cast_zero] at hq; linarith)
    have hall1 : ∀ i, σ i = 1 := fun i => by
      have hi := hsp i; rw [hα, hβ] at hi; simp only [zero_mul, add_zero] at hi
      have hz : (((σ i).val : ℤ) - 1) = 0 := by exact_mod_cast hi
      exact fin3_eq_one_of_val_sub_one_eq_zero hz
    have h0 : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card = 0 := by simp [hall1]
    have hodd := (Finset.mem_filter.mp hσ).2.2
    rw [h0] at hodd; exact Nat.not_odd_zero hodd
  -- Helper: negation of a Fin 3 vector preserves S_odd and negates proj
  let neg3 : (Fin k → Fin 3) → (Fin k → Fin 3) := fun σ i =>
    if σ i = 0 then 2 else if σ i = 2 then 0 else 1
  have hneg3_val : ∀ (σ : Fin k → Fin 3) (i : Fin k),
      (((neg3 σ i).val : ℤ) - 1) = -(((σ i).val : ℤ) - 1) := by
    intro σ i; dsimp [neg3]; generalize h : σ i = x; fin_cases x <;> decide
  have hneg3_mem : ∀ σ ∈ S_odd, neg3 σ ∈ S_odd := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsum : ∑ j : Fin k, (((neg3 σ j).val : ℤ) - 1) * (w j : ℤ) =
          -(∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hneg3_val]; ring
      rw [hsum, hσ.2.1, neg_zero]
    · have hsupp : Finset.univ.filter (fun j : Fin k => neg3 σ j ≠ 1) =
          Finset.univ.filter (fun j : Fin k => σ j ≠ 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg3]
        generalize h : σ j = x; fin_cases x <;> decide
      rw [hsupp]; exact hσ.2.2
  -- Parity exclusion: cannot have both axes (2,1) and (1,2) plus a diagonal (2,2) or (2,0)
  have hno_both_axes_diag : ∀ a ∈ S_odd, ∀ b ∈ S_odd, ∀ c ∈ S_odd,
      proj a = (2, 1) → proj b = (1, 2) → ¬ (proj c = (2, 2) ∨ proj c = (2, 0)) := by
    intro a ha b hb c hc hpa hpb hpc
    obtain ⟨αa, βa, hspa⟩ := hspan a ha
    obtain ⟨αb, βb, hspb⟩ := hspan b hb
    obtain ⟨αc, βc, hspc⟩ := hspan c hc
    have hap : a p = 2 := congr_arg Prod.fst hpa
    have haq : a q = 1 := congr_arg Prod.snd hpa
    have hbp : b p = 1 := congr_arg Prod.fst hpb
    have hbq : b q = 2 := congr_arg Prod.snd hpb
    rcases hpc with hpc | hpc
    · have hcp : c p = 2 := congr_arg Prod.fst hpc
      have hcq : c q = 2 := congr_arg Prod.snd hpc
      have ⟨hα, hβ⟩ := huniq (αa + αb - αc) (βa + βb - βc)
        (by have := hspa p; have := hspb p; have := hspc p; rw [hap, hbp, hcp] at *; norm_num at *; linarith)
        (by have := hspa q; have := hspb q; have := hspc q; rw [haq, hbq, hcq] at *; norm_num at *; linarith)
      have hce : ∀ i : Fin k, (((c i).val : ℤ) - 1) = (((a i).val : ℤ) - 1) + (((b i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            ((((a i).val : ℤ) - 1 : ℤ) : ℚ) + ((((b i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hc' - ha' - hb' - hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) -
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsum_c : ∑ i : Fin k, (((c i).val : ℤ) - 1) =
          (∑ i : Fin k, (((a i).val : ℤ) - 1)) + (∑ i : Fin k, (((b i).val : ℤ) - 1)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hce i
      have hoa := (odd_sum_iff_odd_supp a).mpr (Finset.mem_filter.mp ha).2.2
      have hob := (odd_sum_iff_odd_supp b).mpr (Finset.mem_filter.mp hb).2.2
      have hoc := (odd_sum_iff_odd_supp c).mpr (Finset.mem_filter.mp hc).2.2
      rw [hsum_c] at hoc
      obtain ⟨ma, hma⟩ := hoa; obtain ⟨mb, hmb⟩ := hob; obtain ⟨mc, hmc⟩ := hoc; omega
    · have hcp : c p = 2 := congr_arg Prod.fst hpc
      have hcq : c q = 0 := congr_arg Prod.snd hpc
      have ⟨hα, hβ⟩ := huniq (αa - αb - αc) (βa - βb - βc)
        (by have := hspa p; have := hspb p; have := hspc p; rw [hap, hbp, hcp] at *; norm_num at *; linarith)
        (by have := hspa q; have := hspb q; have := hspc q; rw [haq, hbq, hcq] at *; norm_num at *; linarith)
      have hce : ∀ i : Fin k, (((c i).val : ℤ) - 1) = (((a i).val : ℤ) - 1) - (((b i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            ((((a i).val : ℤ) - 1 : ℤ) : ℚ) - ((((b i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hc' - ha' + hb' - hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) -
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsum_c : ∑ i : Fin k, (((c i).val : ℤ) - 1) =
          (∑ i : Fin k, (((a i).val : ℤ) - 1)) - (∑ i : Fin k, (((b i).val : ℤ) - 1)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hce i
      have hoa := (odd_sum_iff_odd_supp a).mpr (Finset.mem_filter.mp ha).2.2
      have hob := (odd_sum_iff_odd_supp b).mpr (Finset.mem_filter.mp hb).2.2
      have hoc := (odd_sum_iff_odd_supp c).mpr (Finset.mem_filter.mp hc).2.2
      rw [hsum_c] at hoc
      obtain ⟨ma, hma⟩ := hoa; obtain ⟨mb, hmb⟩ := hob; obtain ⟨mc, hmc⟩ := hoc; omega
  -- Image of S_odd under proj
  set img : Finset (Fin 3 × Fin 3) := S_odd.image proj
  have hcard_eq : img.card = S_odd.card := Finset.card_image_of_injOn hproj_inj
  have hsym_img : ∀ x y : Fin 3, (x, y) ∈ img →
      ((if x = 0 then 2 else if x = 2 then 0 else 1), (if y = 0 then 2 else if y = 2 then 0 else 1)) ∈ img := by
    intro x y hmem
    obtain ⟨σ, hσ, hproj⟩ := Finset.mem_image.mp hmem
    refine Finset.mem_image.mpr ⟨neg3 σ, hneg3_mem σ hσ, ?_⟩
    have hx : σ p = x := congr_arg Prod.fst hproj
    have hy : σ q = y := congr_arg Prod.snd hproj
    ext <;> dsimp [proj, neg3] <;> simp [hx, hy]
  -- Case split on S_odd.card ≤ 4 vs S_odd.card ≥ 5
  by_cases hcard4 : S_odd.card ≤ 4
  · have hsum_ub : ∑ σ ∈ S_odd,
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
      calc
        _ ≤ ∑ _ ∈ S_odd, ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
          Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by omega)
            (odd_supp_ge_three w hw σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
        _ = (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard4r : (S_odd.card : ℝ) ≤ 4 := by exact_mod_cast hcard4
    have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
    nlinarith
  · -- S_odd.card > 4, so at least 3 antipodal pairs are hit!
    -- Since both axes + a diagonal is impossible, the hit pairs MUST be one axis + both diagonals (6 elements).
    have h11_not : ((1 : Fin 3), (1 : Fin 3)) ∉ img := fun h => by
      obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp h
      exact hproj_ne11 σ hσ hpeq
    -- Check if (2, 1) and (1, 2) are both in img -> then neither (2,2) nor (2,0) nor (0,0) nor (0,2) is in img -> card ≤ 4!
    have hnot_both_axes : ¬ (((2 : Fin 3), (1 : Fin 3)) ∈ img ∧ ((1 : Fin 3), (2 : Fin 3)) ∈ img) := by
      rintro ⟨h21, h12⟩
      obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h21
      obtain ⟨b, hb, hpb⟩ := Finset.mem_image.mp h12
      have hsub : img ⊆ {(2, 1), (0, 1), (1, 2), (1, 0)} := by
        intro xy hxy
        rcases xy with ⟨x, y⟩
        fin_cases x <;> fin_cases y
        · exfalso; have h22 := hsym_img 0 0 hxy; simp at h22
          obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp h22
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inl hpc)
        · simp
        · exfalso; have h20 := hsym_img 0 2 hxy; simp at h20
          obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp h20
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inr hpc)
        · simp
        · exact (h11_not hxy).elim
        · simp
        · exfalso; obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp hxy
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inr hpc)
        · simp
        · exfalso; obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp hxy
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inl hpc)
      have hle4 : img.card ≤ 4 := le_trans (Finset.card_le_card hsub) (by decide)
      omega
    -- Helper: if 3 elements a, b, c ∈ S_odd satisfy b + c = 2*a on (p, q) and b ≠ a, then |supp b| ≥ 5 and |supp c| ≥ 5
    have hsupp5_of_mid : ∀ a ∈ S_odd, ∀ b ∈ S_odd, ∀ c ∈ S_odd,
        (((b p).val : ℤ) - 1) + (((c p).val : ℤ) - 1) = 2 * (((a p).val : ℤ) - 1) →
        (((b q).val : ℤ) - 1) + (((c q).val : ℤ) - 1) = 2 * (((a q).val : ℤ) - 1) →
        proj b ≠ proj a →
        5 ≤ (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card ∧
        5 ≤ (Finset.univ.filter (fun j : Fin k => c j ≠ 1)).card := by
      intro a ha b hb c hc hmp hmq hba
      obtain ⟨αa, βa, hspa⟩ := hspan a ha
      obtain ⟨αb, βb, hspb⟩ := hspan b hb
      obtain ⟨αc, βc, hspc⟩ := hspan c hc
      have ⟨hα, hβ⟩ := huniq (αb + αc - 2 * αa) (βb + βc - 2 * βa)
        (by
          have hap := hspa p; have hbp := hspb p; have hcp := hspc p
          have hmp' : ((((b p).val : ℤ) - 1 : ℤ) : ℚ) + ((((c p).val : ℤ) - 1 : ℤ) : ℚ) =
              2 * ((((a p).val : ℤ) - 1 : ℤ) : ℚ) := by exact_mod_cast hmp
          linear_combination -hbp - hcp + 2 * hap + hmp')
        (by
          have haq := hspa q; have hbq := hspb q; have hcq := hspc q
          have hmq' : ((((b q).val : ℤ) - 1 : ℤ) : ℚ) + ((((c q).val : ℤ) - 1 : ℤ) : ℚ) =
              2 * ((((a q).val : ℤ) - 1 : ℤ) : ℚ) := by exact_mod_cast hmq
          linear_combination -hbq - hcq + 2 * haq + hmq')
      have hmid : ∀ i : Fin k, (((b i).val : ℤ) - 1) + (((c i).val : ℤ) - 1) = 2 * (((a i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((b i).val : ℤ) - 1 : ℤ) : ℚ) + ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            2 * ((((a i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hb' + hc' - 2 * ha' + hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) +
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsub_ab : Finset.univ.filter (fun j : Fin k => a j ≠ 1) ⊆
          Finset.univ.filter (fun j : Fin k => b j ≠ 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ j, (fin3_mid_supp (hmid j)).1 hj.2⟩
      have hbc_eq : Finset.univ.filter (fun j : Fin k => b j ≠ 1) =
          Finset.univ.filter (fun j : Fin k => c j ≠ 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fin3_mid_supp (hmid j)).2.1
      have hne_ab : ∃ j : Fin k, a j = 1 ∧ b j ≠ 1 := by
        have hne : b ≠ a := fun h => hba (by rw [h])
        obtain ⟨j, hj⟩ : ∃ j : Fin k, b j ≠ a j := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        exact ⟨j, (fin3_mid_supp (hmid j)).2.2 hj⟩
      obtain ⟨j₀, hj₀a, hj₀b⟩ := hne_ab
      have hss : Finset.univ.filter (fun j : Fin k => a j ≠ 1) ⊂
          Finset.univ.filter (fun j : Fin k => b j ≠ 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, fun heq => by
          have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin k => b j ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀b⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact hmem.2 hj₀a⟩
      have hlt_ab : (Finset.univ.filter (fun j : Fin k => a j ≠ 1)).card <
          (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card := Finset.card_lt_card hss
      have ha3 := odd_supp_ge_three w hw a (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
      have hbo := (Finset.mem_filter.mp hb).2.2
      have hb5 : 5 ≤ (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card := by
        obtain ⟨m, hm⟩ := hbo; omega
      rw [← hbc_eq]; exact ⟨hb5, hb5⟩
    -- Since card > 4 and not both axes, all 4 diagonal points (2,2), (0,0), (2,0), (0,2) must be in img, plus one axis pair!
    have hdiag_mem : ((2 : Fin 3), (2 : Fin 3)) ∈ img ∧ ((2 : Fin 3), (0 : Fin 3)) ∈ img ∧
        ((0 : Fin 3), (2 : Fin 3)) ∈ img ∧ ((0 : Fin 3), (0 : Fin 3)) ∈ img := by
      have hcard_gt4 : 4 < img.card := by omega
      -- If any of the 4 diagonals is missing, its antipodal is also missing, so at most 1 diagonal pair + 1 axis pair -> card ≤ 4!
      have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈ img := by
        by_contra hnot
        have h00 : ((0 : Fin 3), (0 : Fin 3)) ∉ img := fun h => hnot (by simpa using hsym_img 0 0 h)
        by_cases h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ img
        · have h12 : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
          have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12 (by simpa using hsym_img 1 0 h)
          have hsub : img ⊆ {(2, 1), (0, 1), (2, 0), (0, 2)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · exact (h00 hxy).elim
            · decide
            · decide
            · exact (h10 hxy).elim
            · exact (h11_not hxy).elim
            · exact (h12 hxy).elim
            · decide
            · decide
            · exact (hnot hxy).elim
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 1), (0, 1), (2, 0), (0, 2)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
        · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21 (by simpa using hsym_img 0 1 h)
          have hsub : img ⊆ {(1, 2), (1, 0), (2, 0), (0, 2)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · exact (h00 hxy).elim
            · exact (h01 hxy).elim
            · decide
            · decide
            · exact (h11_not hxy).elim
            · decide
            · decide
            · exact (h21 hxy).elim
            · exact (hnot hxy).elim
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(1, 2), (1, 0), (2, 0), (0, 2)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
      have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ img := by
        by_contra hnot
        have h02 : ((0 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot (by simpa using hsym_img 0 2 h)
        by_cases h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ img
        · have h12 : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
          have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12 (by simpa using hsym_img 1 0 h)
          have hsub : img ⊆ {(2, 1), (0, 1), (2, 2), (0, 0)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · decide
            · decide
            · exact (h02 hxy).elim
            · exact (h10 hxy).elim
            · exact (h11_not hxy).elim
            · exact (h12 hxy).elim
            · exact (hnot hxy).elim
            · decide
            · decide
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 1), (0, 1), (2, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
        · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21 (by simpa using hsym_img 0 1 h)
          have hsub : img ⊆ {(1, 2), (1, 0), (2, 2), (0, 0)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · decide
            · exact (h01 hxy).elim
            · exact (h02 hxy).elim
            · decide
            · exact (h11_not hxy).elim
            · decide
            · exact (hnot hxy).elim
            · exact (h21 hxy).elim
            · decide
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(1, 2), (1, 0), (2, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
      exact ⟨h22, h20, by simpa using hsym_img 2 0 h20, by simpa using hsym_img 2 2 h22⟩
    obtain ⟨h22, h20, h02, h00⟩ := hdiag_mem
    obtain ⟨s22, hs22, hp22⟩ := Finset.mem_image.mp h22
    obtain ⟨s20, hs20, hp20⟩ := Finset.mem_image.mp h20
    obtain ⟨s02, hs02, hp02⟩ := Finset.mem_image.mp h02
    obtain ⟨s00, hs00, hp00⟩ := Finset.mem_image.mp h00
    -- One of the two axes (2,1) or (1,2) must be in img (otherwise img ⊆ 4 diagonals -> card ≤ 4)
    have haxis : ((2 : Fin 3), (1 : Fin 3)) ∈ img ∨ ((1 : Fin 3), (2 : Fin 3)) ∈ img := by
      by_contra hneither
      push Not at hneither
      have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => hneither.1 (by simpa using hsym_img 0 1 h)
      have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => hneither.2 (by simpa using hsym_img 1 0 h)
      have hsub : img ⊆ {(2, 2), (2, 0), (0, 2), (0, 0)} := by
        intro ⟨x, y⟩ hxy
        fin_cases x <;> fin_cases y
        · decide
        · exact (h01 hxy).elim
        · decide
        · exact (h10 hxy).elim
        · exact (h11_not hxy).elim
        · exact (hneither.2 hxy).elim
        · decide
        · exact (hneither.1 hxy).elim
        · decide
      have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 2), (2, 0), (0, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
      omega
    -- In either case, every element of S_odd with diagonal projection has supp.card ≥ 5, and S_odd.card = 6!
    have hdiag5 : ∀ σ ∈ S_odd, proj σ ∈ ({(2, 2), (2, 0), (0, 2), (0, 0)} : Finset (Fin 3 × Fin 3)) →
        5 ≤ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
      have h22p : s22 p = 2 := congr_arg Prod.fst hp22
      have h22q : s22 q = 2 := congr_arg Prod.snd hp22
      have h20p : s20 p = 2 := congr_arg Prod.fst hp20
      have h20q : s20 q = 0 := congr_arg Prod.snd hp20
      have h02p : s02 p = 0 := congr_arg Prod.fst hp02
      have h02q : s02 q = 2 := congr_arg Prod.snd hp02
      have h00p : s00 p = 0 := congr_arg Prod.fst hp00
      have h00q : s00 q = 0 := congr_arg Prod.snd hp00
      rcases haxis with h21 | h12
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h21
        have hap : a p = 2 := congr_arg Prod.fst hpa
        have haq : a q = 1 := congr_arg Prod.snd hpa
        have hpair1 := hsupp5_of_mid a ha s22 hs22 s20 hs20
          (by rw [hap, h22p, h20p]; decide)
          (by rw [haq, h22q, h20q]; decide)
          (by rw [hp22, hpa]; decide)
        have hpair2 := hsupp5_of_mid (neg3 a) (hneg3_mem a ha) s00 hs00 s02 hs02
          (by dsimp [neg3]; rw [hap, h00p, h02p]; decide)
          (by dsimp [neg3]; rw [haq, h00q, h02q]; decide)
          (by dsimp [proj, neg3]; rw [h00p, h00q, hap, haq]; decide)
        intro σ hσ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · rw [hproj_inj hσ hs22 (h.trans hp22.symm)]; exact hpair1.1
        · rw [hproj_inj hσ hs20 (h.trans hp20.symm)]; exact hpair1.2
        · rw [hproj_inj hσ hs02 (h.trans hp02.symm)]; exact hpair2.2
        · rw [hproj_inj hσ hs00 (h.trans hp00.symm)]; exact hpair2.1
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h12
        have hap : a p = 1 := congr_arg Prod.fst hpa
        have haq : a q = 2 := congr_arg Prod.snd hpa
        have hpair1 := hsupp5_of_mid a ha s22 hs22 s02 hs02
          (by rw [hap, h22p, h02p]; decide)
          (by rw [haq, h22q, h02q]; decide)
          (by rw [hp22, hpa]; decide)
        have hpair2 := hsupp5_of_mid (neg3 a) (hneg3_mem a ha) s00 hs00 s20 hs20
          (by dsimp [neg3]; rw [hap, h00p, h20p]; decide)
          (by dsimp [neg3]; rw [haq, h00q, h20q]; decide)
          (by dsimp [proj, neg3]; rw [h00p, h00q, hap, haq]; decide)
        intro σ hσ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · rw [hproj_inj hσ hs22 (h.trans hp22.symm)]; exact hpair1.1
        · rw [hproj_inj hσ hs20 (h.trans hp20.symm)]; exact hpair2.2
        · rw [hproj_inj hσ hs02 (h.trans hp02.symm)]; exact hpair1.2
        · rw [hproj_inj hσ hs00 (h.trans hp00.symm)]; exact hpair2.1
    -- Split S_odd into diagonals (card = 4, each ≤ f(5)) and non-diagonals (card ≤ 2, each ≤ f(3))
    set D : Finset (Fin 3 × Fin 3) := {(2, 2), (2, 0), (0, 2), (0, 0)}
    have hsplit := (Finset.sum_filter_add_sum_filter_not S_odd (fun σ => proj σ ∈ D)
      (fun σ => (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)).symm
    rw [hsplit] at hbound
    have hD_card : (S_odd.filter (fun σ => proj σ ∈ D)).card ≤ 4 := by
      have hinj : Set.InjOn proj ((S_odd.filter (fun σ => proj σ ∈ D)) : Set (Fin k → Fin 3)) :=
        fun a ha b hb => hproj_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      rw [← Finset.card_image_of_injOn hinj]
      refine le_trans (Finset.card_le_card ?_) (by decide : D.card ≤ 4)
      intro x hx; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hσ).2
    have hND_card : (S_odd.filter (fun σ => proj σ ∉ D)).card ≤ 2 := by
      have hinj : Set.InjOn proj ((S_odd.filter (fun σ => proj σ ∉ D)) : Set (Fin k → Fin 3)) :=
        fun a ha b hb => hproj_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      rw [← Finset.card_image_of_injOn hinj]
      rcases haxis with h21 | h12
      · have h12' : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
        have h10' : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12' (by simpa using hsym_img 1 0 h)
        refine le_trans (Finset.card_le_card ?_) (by decide : ({(2, 1), (0, 1)} : Finset (Fin 3 × Fin 3)).card ≤ 2)
        intro ⟨x, y⟩ hxy
        obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp hxy
        have hσS := (Finset.mem_filter.mp hσ).1
        have hnotD : (x, y) ∉ D := by rw [← hpeq]; exact (Finset.mem_filter.mp hσ).2
        have himg : (x, y) ∈ img := Finset.mem_image.mpr ⟨σ, hσS, hpeq⟩
        fin_cases x <;> fin_cases y
        · exact (hnotD (by decide)).elim
        · decide
        · exact (hnotD (by decide)).elim
        · exact (h10' himg).elim
        · exact (h11_not himg).elim
        · exact (h12' himg).elim
        · exact (hnotD (by decide)).elim
        · decide
        · exact (hnotD (by decide)).elim
      · have h21' : ((2 : Fin 3), (1 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h, h12⟩
        have h01' : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21' (by simpa using hsym_img 0 1 h)
        refine le_trans (Finset.card_le_card ?_) (by decide : ({(1, 2), (1, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 2)
        intro ⟨x, y⟩ hxy
        obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp hxy
        have hσS := (Finset.mem_filter.mp hσ).1
        have hnotD : (x, y) ∉ D := by rw [← hpeq]; exact (Finset.mem_filter.mp hσ).2
        have himg : (x, y) ∈ img := Finset.mem_image.mpr ⟨σ, hσS, hpeq⟩
        fin_cases x <;> fin_cases y
        · exact (hnotD (by decide)).elim
        · exact (h01' himg).elim
        · exact (hnotD (by decide)).elim
        · decide
        · exact (h11_not himg).elim
        · decide
        · exact (hnotD (by decide)).elim
        · exact (h21' himg).elim
        · exact (hnotD (by decide)).elim
    have hsumD : ∑ σ ∈ S_odd.filter (fun σ => proj σ ∈ D),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        4 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
      have h1 : _ ≤ ∑ _ ∈ S_odd.filter (fun σ => proj σ ∈ D), ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) :=
        Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by decide)
          (hdiag5 σ (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hσ).2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hD_r : ((S_odd.filter (fun σ => proj σ ∈ D)).card : ℝ) ≤ 4 := by exact_mod_cast hD_card
      have hf5_nn : 0 ≤ (A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5 := div_nonneg (by linarith) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hD_r hf5_nn)
    have hsumND : ∑ σ ∈ S_odd.filter (fun σ => proj σ ∉ D),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        2 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
      have h1 : _ ≤ ∑ _ ∈ S_odd.filter (fun σ => proj σ ∉ D), ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
        Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by decide)
          (odd_supp_ge_three w hw σ (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hND_r : ((S_odd.filter (fun σ => proj σ ∉ D)).card : ℝ) ≤ 2 := by exact_mod_cast hND_card
      have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hND_r hf3_nn)
    have htotal_lt : 4 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) +
        2 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
    linarith

/- ### Module 5: Sharp Small-k Rank and Unbounded Logarithmic Odd-Relation Rank -/

private lemma exists_two_indep_odd_relations_u {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (u : Fin m → ℕ) (hu : ∀ i, 0 < u i)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) :
    ∃ c : Fin 2 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 2 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0 := by
  have hbound := yigillkimbu_odd_sum_bound_u (k := 10) (by omega) hm1 (by omega) u hno
  dsimp only at hbound
  set W : ℝ := (Real.sin (Real.pi / ((11 : ℕ) : ℝ)) / Real.cos (Real.pi / ((11 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (m : ℝ) * W
  have hW_nn : 0 ≤ W := sq_nonneg _
  have h10W : (10 : ℝ) * W < 1 := tan_sq_bound_k10 (k := 10) le_rfl
  have hm8_r : (m : ℝ) ≤ 8 := by exact_mod_cast hm8
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have h2W : 2 * W < A := by dsimp [A]; nlinarith
  set S_odd : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 =>
      (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
  change A ≤ ∑ σ ∈ S_odd,
    (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
      (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card at hbound
  by_contra hno2
  have hdep2 : ∀ σ₀ ∈ S_odd, ∀ σ₁ ∈ S_odd,
      ∃ a b : ℤ, (∀ i : Fin m, a * (((σ₀ i).val : ℤ) - 1) + b * (((σ₁ i).val : ℤ) - 1) = 0) ∧
        (a ≠ 0 ∨ b ≠ 0) := by
    intro σ₀ h0 σ₁ h1
    by_contra hall; push Not at hall
    apply hno2
    let c : Fin 2 → Fin m → ℤ := fun r i =>
      match r with
      | ⟨0, _⟩ => ((σ₀ i).val : ℤ) - 1
      | ⟨1, _⟩ => ((σ₁ i).val : ℤ) - 1
    refine ⟨c, fun r i => ?_, fun r => ?_, fun a ha r => ?_⟩
    · fin_cases r
      · dsimp [c]; have := (σ₀ i).isLt; omega
      · dsimp [c]; have := (σ₁ i).isLt; omega
    · fin_cases r
      · exact ⟨(Finset.mem_filter.mp h0).2.1, (odd_sum_iff_odd_supp σ₀).mpr (Finset.mem_filter.mp h0).2.2⟩
      · exact ⟨(Finset.mem_filter.mp h1).2.1, (odd_sum_iff_odd_supp σ₁).mpr (Finset.mem_filter.mp h1).2.2⟩
    · have ha' : ∀ i : Fin m, a 0 * (((σ₀ i).val : ℤ) - 1) + a 1 * (((σ₁ i).val : ℤ) - 1) = 0 := fun i => by
        have := ha i; rw [Fin.sum_univ_two] at this; exact this
      have := hall (a 0) (a 1) ha'
      fin_cases r <;> tauto
  by_cases hemp : S_odd = ∅
  · rw [hemp, Finset.sum_empty] at hbound; linarith
  · obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    let neg3 : (Fin m → Fin 3) → (Fin m → Fin 3) := fun σ i =>
      if σ i = 0 then 2 else if σ i = 2 then 0 else 1
    have hsub : S_odd ⊆ {σ₀, neg3 σ₀} := by
      intro σ hσ
      obtain ⟨a, b, hlin, hor⟩ := hdep2 σ₀ hσ₀ σ hσ
      have hu3 := odd_supp_ge_three u hu σ₀ (Finset.mem_filter.mp hσ₀).2.1 (Finset.mem_filter.mp hσ₀).2.2
      have hσ3 := odd_supp_ge_three u hu σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
      obtain ⟨i_u, hi_u⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin m => σ₀ j ≠ 1)).card by omega)
      obtain ⟨i_σ, hi_σ⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card by omega)
      have hu_nz : (((σ₀ i_u).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_u).2
      have hσ_nz : (((σ i_σ).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_σ).2
      have ha_ne : a ≠ 0 := by
        intro h0; subst h0; have := hlin i_σ; simp at this
        rcases this with hb0 | hσ0
        · exact hor.elim (fun h => h rfl) (fun h => h hb0)
        · exact hσ_nz hσ0
      have hb_ne : b ≠ 0 := by
        intro h0; subst h0; have := hlin i_u; simp at this
        rcases this with ha0 | hu0
        · exact ha_ne ha0
        · exact hu_nz hu0
      have habs_eq : |a| = |b| := by
        have h1 := hlin i_u; have h2 := hlin i_σ
        have hu_abs : |(((σ₀ i_u).val : ℤ) - 1)| = 1 := by
          have h' := (Finset.mem_filter.mp hi_u).2; generalize h : σ₀ i_u = x at h'; revert h'; fin_cases x <;> decide
        have hσ_abs : |(((σ i_σ).val : ℤ) - 1)| = 1 := by
          have h' := (Finset.mem_filter.mp hi_σ).2; generalize h : σ i_σ = x at h'; revert h'; fin_cases x <;> decide
        have h1' : |a| ≤ |b| := by
          have heq : a * (((σ₀ i_u).val : ℤ) - 1) = -(b * (((σ i_u).val : ℤ) - 1)) := by linarith
          have habs : |a| * |(((σ₀ i_u).val : ℤ) - 1)| = |b| * |(((σ i_u).val : ℤ) - 1)| := by
            rw [← abs_mul, ← abs_mul, heq, abs_neg]
          have hle1 : |(((σ i_u).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (σ i_u).isLt; omega
          rw [hu_abs, mul_one] at habs; nlinarith [abs_nonneg b]
        have h2' : |b| ≤ |a| := by
          have heq : b * (((σ i_σ).val : ℤ) - 1) = -(a * (((σ₀ i_σ).val : ℤ) - 1)) := by linarith
          have habs : |b| * |(((σ i_σ).val : ℤ) - 1)| = |a| * |(((σ₀ i_σ).val : ℤ) - 1)| := by
            rw [← abs_mul, ← abs_mul, heq, abs_neg]
          have hle1 : |(((σ₀ i_σ).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (σ₀ i_σ).isLt; omega
          rw [hσ_abs, mul_one] at habs; nlinarith [abs_nonneg a]
        omega
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases abs_eq_abs.mp habs_eq with hab | hab
      · right; funext i; have h := hlin i; rw [hab] at h
        have hsum : (((σ₀ i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1) = 0 := by
          have : b * ((((σ₀ i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hb_ne
        dsimp [neg3]; exact fin3_eq_neg3_of_sum_zero hsum
      · left; ext i; have h := hlin i; rw [hab] at h
        have hdiff : (((σ i).val : ℤ) - 1) = (((σ₀ i).val : ℤ) - 1) := by
          have : b * ((((σ i).val : ℤ) - 1) - (((σ₀ i).val : ℤ) - 1)) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left hb_ne]
        omega
    have hcard2 : S_odd.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hsum_ub : ∑ σ ∈ S_odd,
        (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
        (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
      calc _ ≤ ∑ _ ∈ S_odd, ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
            Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by omega)
              (odd_supp_ge_three u hu σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
        _ = (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard2r : (S_odd.card : ℝ) ≤ 2 := by exact_mod_cast hcard2
    have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
    have h2f3 : 2 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
    nlinarith

private lemma exists_three_indep_odd_relations_u {k m : ℕ} (hk : 12 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k - 2)
    (u : Fin m → ℕ) (hu : ∀ i, 0 < u i)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ c : Fin 3 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0 := by
  have hbound := yigillkimbu_odd_sum_bound_u (by omega : 10 ≤ k) hm1 (by omega) u hno
  dsimp only at hbound
  set W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (m : ℝ) * W
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hm_le_r : (m : ℝ) ≤ (k : ℝ) - 2 := by
    have : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show m + 2 ≤ k by omega)
    linarith
  have hA_pos : 0 < A := by
    dsimp [A, W]; have := tan_sq_bound_k10 (by omega : 10 ≤ k); nlinarith
  have h6W : 6 * W < A := by
    dsimp [A, W]; have := tan_sq_bound_k12_plus4 hk; nlinarith
  set S_odd : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 =>
      (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
  change A ≤ ∑ σ ∈ S_odd,
    (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
      (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card at hbound
  have hval_bnd : ∀ (σ : Fin m → Fin 3) (i : Fin m), -1 ≤ (((σ i).val : ℤ) - 1) ∧ (((σ i).val : ℤ) - 1) ≤ 1 := by
    intro σ i; have := (σ i).isLt; omega
  have hf3_lt : 4 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
  by_contra hno3
  have hdep3 : ∀ σ₀ ∈ S_odd, ∀ σ₁ ∈ S_odd, ∀ σ₂ ∈ S_odd,
      ∃ a₀ a₁ a₂ : ℤ, (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
        ∀ i : Fin m, a₀ * (((σ₀ i).val : ℤ) - 1) + a₁ * (((σ₁ i).val : ℤ) - 1) +
          a₂ * (((σ₂ i).val : ℤ) - 1) = 0 := by
    intro σ₀ h0 σ₁ h1 σ₂ h2
    by_contra hall; push Not at hall
    apply hno3
    let c : Fin 3 → Fin m → ℤ := fun r i =>
      match r with
      | ⟨0, _⟩ => ((σ₀ i).val : ℤ) - 1
      | ⟨1, _⟩ => ((σ₁ i).val : ℤ) - 1
      | ⟨2, _⟩ => ((σ₂ i).val : ℤ) - 1
    refine ⟨c, fun r i => by fin_cases r <;> exact hval_bnd _ i, fun r => ?_, fun a ha r => ?_⟩
    · fin_cases r
      · exact ⟨(Finset.mem_filter.mp h0).2.1, (odd_sum_iff_odd_supp σ₀).mpr (Finset.mem_filter.mp h0).2.2⟩
      · exact ⟨(Finset.mem_filter.mp h1).2.1, (odd_sum_iff_odd_supp σ₁).mpr (Finset.mem_filter.mp h1).2.2⟩
      · exact ⟨(Finset.mem_filter.mp h2).2.1, (odd_sum_iff_odd_supp σ₂).mpr (Finset.mem_filter.mp h2).2.2⟩
    · have ha' : ∀ i : Fin m, a 0 * (((σ₀ i).val : ℤ) - 1) + a 1 * (((σ₁ i).val : ℤ) - 1) +
          a 2 * (((σ₂ i).val : ℤ) - 1) = 0 := fun i => by
        have := ha i; rw [Fin.sum_univ_three] at this; exact this
      by_contra hne
      have hor : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by fin_cases r <;> tauto
      obtain ⟨i, hi⟩ := hall (a 0) (a 1) (a 2) hor
      exact hi (ha' i)
  by_cases htwo : ∃ u₀ ∈ S_odd, ∃ v₀ ∈ S_odd,
      ∀ a b : ℤ, (∀ i : Fin m, a * (((u₀ i).val : ℤ) - 1) + b * (((v₀ i).val : ℤ) - 1) = 0) → a = 0 ∧ b = 0
  · obtain ⟨u₀, hu₀, v₀, hv₀, huv_ind⟩ := htwo
    have hspan : ∀ σ ∈ S_odd, ∃ α β : ℚ, ∀ i : Fin m,
        ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) =
          α * ((((u₀ i).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v₀ i).val : ℤ) - 1 : ℤ) : ℚ) := by
      intro σ hσ
      obtain ⟨a₀, a₁, a₂, hne, hlin⟩ := hdep3 u₀ hu₀ v₀ hv₀ σ hσ
      have ha₂ : a₂ ≠ 0 := by
        intro h0; subst h0
        have := huv_ind a₀ a₁ (fun i => by simpa using hlin i)
        omega
      refine ⟨(-(a₀ : ℚ)) / (a₂ : ℚ), (-(a₁ : ℚ)) / (a₂ : ℚ), fun i => ?_⟩
      have ha₂q : (a₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₂
      have hq : (a₀ : ℚ) * ((((u₀ i).val : ℤ) - 1 : ℤ) : ℚ) +
          (a₁ : ℚ) * ((((v₀ i).val : ℤ) - 1 : ℤ) : ℚ) +
          (a₂ : ℚ) * ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) = 0 := by exact_mod_cast hlin i
      field_simp [ha₂q]; linarith
    have hpiv : ∃ p q : Fin m,
        ((((u₀ p).val : ℤ) - 1) * (((v₀ q).val : ℤ) - 1) -
          (((u₀ q).val : ℤ) - 1) * (((v₀ p).val : ℤ) - 1)) ≠ 0 := by
      by_contra hall; push Not at hall
      have hu3 := odd_supp_ge_three u hu u₀ (Finset.mem_filter.mp hu₀).2.1 (Finset.mem_filter.mp hu₀).2.2
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin m => u₀ j ≠ 1)).card by omega)
      have hup_ne : (((u₀ p).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hp).2
      have hzero := huv_ind (-(((v₀ p).val : ℤ) - 1)) (((u₀ p).val : ℤ) - 1) (fun q => by
        have := hall p q; linarith)
      exact hup_ne hzero.2
    obtain ⟨p, q, hdet⟩ := hpiv
    have hdet_q : ((((u₀ p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v₀ q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u₀ q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v₀ p).val : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hdet
    exact rank2_sum_contra u hu hA_pos hW_nn h6W hbound u₀ v₀ hspan p q hdet_q
  · push Not at htwo
    by_cases hemp : S_odd = ∅
    · rw [hemp, Finset.sum_empty] at hbound; linarith
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let neg3 : (Fin m → Fin 3) → (Fin m → Fin 3) := fun σ i =>
        if σ i = 0 then 2 else if σ i = 2 then 0 else 1
      have hsub : S_odd ⊆ {u₀, neg3 u₀} := by
        intro σ hσ
        obtain ⟨a, b, hlin, hor⟩ := htwo u₀ hu₀ σ hσ
        have hu3 := odd_supp_ge_three u hu u₀ (Finset.mem_filter.mp hu₀).2.1 (Finset.mem_filter.mp hu₀).2.2
        have hσ3 := odd_supp_ge_three u hu σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        obtain ⟨i_u, hi_u⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin m => u₀ j ≠ 1)).card by omega)
        obtain ⟨i_σ, hi_σ⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card by omega)
        have hu_nz : (((u₀ i_u).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_u).2
        have hσ_nz : (((σ i_σ).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_σ).2
        have ha_ne : a ≠ 0 := by
          intro h0; subst h0; have := hlin i_σ; simp at this
          rcases this with hb0 | hσ0
          · exact hor rfl hb0
          · exact hσ_nz hσ0
        have hb_ne : b ≠ 0 := by
          intro h0; subst h0; have := hlin i_u; simp at this
          rcases this with ha0 | hu0
          · exact ha_ne ha0
          · exact hu_nz hu0
        have habs_eq : |a| = |b| := by
          have h1 := hlin i_u; have h2 := hlin i_σ
          have hu_abs : |(((u₀ i_u).val : ℤ) - 1)| = 1 := by
            have h' := (Finset.mem_filter.mp hi_u).2; generalize h : u₀ i_u = x at h'; revert h'; fin_cases x <;> decide
          have hσ_abs : |(((σ i_σ).val : ℤ) - 1)| = 1 := by
            have h' := (Finset.mem_filter.mp hi_σ).2; generalize h : σ i_σ = x at h'; revert h'; fin_cases x <;> decide
          have h1' : |a| ≤ |b| := by
            have heq : a * (((u₀ i_u).val : ℤ) - 1) = -(b * (((σ i_u).val : ℤ) - 1)) := by linarith
            have habs : |a| * |(((u₀ i_u).val : ℤ) - 1)| = |b| * |(((σ i_u).val : ℤ) - 1)| := by
              rw [← abs_mul, ← abs_mul, heq, abs_neg]
            have hle1 : |(((σ i_u).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (σ i_u).isLt; omega
            rw [hu_abs, mul_one] at habs; nlinarith [abs_nonneg b]
          have h2' : |b| ≤ |a| := by
            have heq : b * (((σ i_σ).val : ℤ) - 1) = -(a * (((u₀ i_σ).val : ℤ) - 1)) := by linarith
            have habs : |b| * |(((σ i_σ).val : ℤ) - 1)| = |a| * |(((u₀ i_σ).val : ℤ) - 1)| := by
              rw [← abs_mul, ← abs_mul, heq, abs_neg]
            have hle1 : |(((u₀ i_σ).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (u₀ i_σ).isLt; omega
            rw [hσ_abs, mul_one] at habs; nlinarith [abs_nonneg a]
          omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases abs_eq_abs.mp habs_eq with hab | hab
        · right; funext i; have h := hlin i; rw [hab] at h
          have hsum : (((u₀ i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1) = 0 := by
            have : b * ((((u₀ i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1)) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hb_ne
          dsimp [neg3]; exact fin3_eq_neg3_of_sum_zero hsum
        · left; ext i; have h := hlin i; rw [hab] at h
          have hdiff : (((σ i).val : ℤ) - 1) = (((u₀ i).val : ℤ) - 1) := by
            have : b * ((((σ i).val : ℤ) - 1) - (((u₀ i).val : ℤ) - 1)) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_left hb_ne]
          omega
      have hcard2 : S_odd.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hsum_ub : ∑ σ ∈ S_odd,
          (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
          (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
        calc _ ≤ ∑ _ ∈ S_odd, ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
              Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by omega)
                (odd_supp_ge_three u hu σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
          _ = (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard2r : (S_odd.card : ℝ) ≤ 2 := by exact_mod_cast hcard2
      have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
      nlinarith

/-- Extract a maximal linearly independent subset `B ⊆ G` spanning the same `ℚ`-subspace. -/
private lemma exists_basis_of_span_finset {α : Type*} [DecidableEq α] {V : Type*}
    [AddCommGroup V] [Module ℚ V] (G : Finset α) (f : α → V) :
    ∃ B : Finset α, B ⊆ G ∧ LinearIndependent ℚ (fun x : B => f x.1) ∧
      Submodule.span ℚ (Set.range (fun x : B => f x.1)) = Submodule.span ℚ (f '' (G : Set α)) := by
  classical
  let P : Finset α → Prop := fun B => LinearIndependent ℚ (fun x : B => f x.1)
  have hne : (G.powerset.filter P).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset G), ?_⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image (G.powerset.filter P) Finset.card hne
  have hB_sub : B ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
  have hB_li : LinearIndependent ℚ (fun x : B => f x.1) := (Finset.mem_filter.mp hB_mem).2
  refine ⟨B, hB_sub, hB_li, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x.1, hB_sub x.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    by_cases hgB : g ∈ B
    · exact Submodule.subset_span ⟨⟨g, hgB⟩, rfl⟩
    · by_contra hnot
      have hli_ins : LinearIndependent ℚ (fun x : (insert g B : Finset α) => f x.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        set g0 : (insert g B : Finset α) := ⟨g, Finset.mem_insert_self g B⟩
        have hsplit : ∑ x : (insert g B : Finset α), c x • f x.1 =
            c g0 • f g + ∑ x : B, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g0)]
          congr 1
          refine Finset.sum_bij (fun (x : (insert g B : Finset α)) hx =>
              ⟨x.1, by
                have hne' : x ≠ g0 := (Finset.mem_erase.mp hx).1
                rcases Finset.mem_insert.mp x.2 with hEq | hmem
                · exact absurd (Subtype.ext hEq) hne'
                · exact hmem⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Subtype.ext (congrArg (fun x : B => x.1) h))
            (fun x _ => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩,
              Finset.mem_erase.mpr ⟨fun h => hgB (by
                have : x.1 = g := congrArg Subtype.val h
                exact this ▸ x.2), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsplit] at hc
        have hcg0 : c g0 = 0 := by
          by_contra hcne
          have hmem_span : f g ∈ Submodule.span ℚ (Set.range (fun x : B => f x.1)) := by
            have h1 : f g = (-(c g0)⁻¹) • ∑ x : B, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
              have h2 : c g0 • f g = -(∑ x : B, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1) :=
                eq_neg_of_add_eq_zero_left hc
              calc f g = (c g0)⁻¹ • (c g0 • f g) := by rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
                _ = (c g0)⁻¹ • (-(∑ x : B, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1)) := by rw [h2]
                _ = (-(c g0)⁻¹) • ∑ x : B, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
                    rw [neg_smul, smul_neg]
            rw [h1]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_)
            exact Submodule.subset_span ⟨x, rfl⟩
          exact hnot hmem_span
        rw [hcg0, zero_smul, zero_add] at hc
        have hrest := (Fintype.linearIndependent_iff.mp hB_li)
          (fun x : B => c ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hc
        intro x
        by_cases hx : x = g0
        · rw [hx]; exact hcg0
        · have hxB : x.1 ∈ B := by
            rcases Finset.mem_insert.mp x.2 with hEq | hmem
            · exact absurd (Subtype.ext hEq) hx
            · exact hmem
          exact hrest ⟨x.1, hxB⟩
      have hins_mem : insert g B ∈ G.powerset.filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hg, hB_sub⟩), hli_ins⟩
      have hcard_le := hB_max (insert g B) hins_mem
      rw [Finset.card_insert_of_notMem hgB] at hcard_le
      omega

private theorem unbounded_log_rank_odd_relations_u {k m : ℕ} (hk : 10 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k)
    (u : Fin m → ℕ) (hu : ∀ i, 0 < u i) (hmono : StrictMono u)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ r : ℕ, (k + 1) ^ 2 < 11 * (m + r * 4 ^ r) ∧
      ∃ c : Fin r → Fin m → ℤ,
        (∀ b i, -1 ≤ c b i ∧ c b i ≤ 1) ∧
        (∀ b, ∑ i, c b i * (u i : ℤ) = 0 ∧ Odd (∑ i, c b i)) ∧
        ∀ x : Fin r → ℤ, (∀ i, ∑ b, x b * c b i = 0) → ∀ b, x b = 0 := by
  classical
  let toQ : (Fin m → Fin 3) → (Fin m → ℚ) := fun σ i => (((σ i).val : ℤ) - 1 : ℚ)
  set G : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 =>
      (∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
  set S : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (toQ '' (G : Set (Fin m → Fin 3)))
  set r : ℕ := Module.finrank ℚ S
  -- Every v ∈ S is orthogonal to u over ℚ
  have hS_orth : ∀ v ∈ S, ∑ i : Fin m, v i * (u i : ℚ) = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
      (fun a x _ hx => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]) hv
    rintro _ ⟨σ, hσ, rfl⟩
    have hrel := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2.1
    dsimp only [toQ]
    exact_mod_cast hrel
  have hno_e : ∀ i : Fin m, Pi.single i (1 : ℚ) ∉ S := by
    intro i hi
    have h0 := hS_orth _ hi
    have heval : ∑ j : Fin m, (Pi.single i (1 : ℚ) : Fin m → ℚ) j * (u j : ℚ) = (u i : ℚ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [heval] at h0
    have hpos : (0 : ℚ) < (u i : ℚ) := by exact_mod_cast hu i
    linarith
  have hsupp3 : ∀ σ : Fin m → Fin 3, toQ σ ∈ S → σ ≠ (fun _ => 1) →
      3 ≤ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    intro σ hσ hne
    have hrel_q : ∑ j : Fin m, toQ σ j * (u j : ℚ) = 0 := hS_orth _ hσ
    dsimp only [toQ] at hrel_q
    have hrel_z : ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0 := by exact_mod_cast hrel_q
    by_contra hlt
    have hpos_card : 0 < (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      refine Finset.card_pos.mpr ?_
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne; funext j; by_contra hj
      have : j ∈ Finset.univ.filter (fun j : Fin m => σ j ≠ 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hemp] at this; exact Finset.notMem_empty j this
    rcases (show (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card = 1 ∨
        (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card = 2 by omega) with hc1 | hc2
    · have h3 := odd_supp_ge_three u hu σ hrel_z (by rw [hc1]; exact odd_one)
      omega
    · have h4 := even_nz_supp_ge_four u hu hmono (fun j => ((σ j).val : ℤ) - 1)
        (fun j => by have := (σ j).isLt; omega) hrel_z
        (by
          have hfilt_eq : Finset.univ.filter (fun j : Fin m => (((σ j).val : ℤ) - 1) ≠ 0) =
              Finset.univ.filter (fun j : Fin m => σ j ≠ 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h h1; apply h; simp [h1]
            · exact fin3_val_sub_one_ne_zero
          rw [hfilt_eq, hc2]; exact even_two)
        (by
          have hfilt_eq : Finset.univ.filter (fun j : Fin m => (((σ j).val : ℤ) - 1) ≠ 0) =
              Finset.univ.filter (fun j : Fin m => σ j ≠ 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h h1; apply h; simp [h1]
            · exact fin3_val_sub_one_ne_zero
          rw [hfilt_eq, hc2]; omega)
      have hfilt_eq : Finset.univ.filter (fun j : Fin m => (((σ j).val : ℤ) - 1) ≠ 0) =
          Finset.univ.filter (fun j : Fin m => σ j ≠ 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h h1; apply h; simp [h1]
        · exact fin3_val_sub_one_ne_zero
      rw [hfilt_eq, hc2] at h4; omega
  -- Apply generalized Yi-Gill-Kim-Bu full sum + zonotope vertex bound + injective projection derivative bound!
  have hfull := yigillkimbu_full_sum_le_zero_u hk hm1 hm u hno
  dsimp only at hfull
  set W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (m : ℝ) * W
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hm_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
  have hA_pos : 0 < A := by dsimp [A, W]; have := tan_sq_bound_k10 hk; nlinarith
  set R : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun σ : Fin m → Fin 3 => ∑ j : Fin m, (((σ j).val : ℤ) - 1) * (u j : ℤ) = 0)
  set RS : Finset (Fin m → Fin 3) := Finset.univ.filter (fun σ : Fin m → Fin 3 => toQ σ ∈ S)
  have hRS_sub : RS ⊆ R := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hq := hS_orth _ hσ.2
    dsimp only [toQ] at hq
    exact_mod_cast hq
  have hrest_nn : 0 ≤ ∑ σ ∈ R \ RS,
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    refine Finset.sum_nonneg fun σ hσ => ?_
    have hσR : σ ∈ R := (Finset.mem_sdiff.mp hσ).1
    have hσnS : σ ∉ RS := (Finset.mem_sdiff.mp hσ).2
    have hev : Even (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      apply hσnS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span ⟨σ, ?_, rfl⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσR).2, hodd⟩)
    exact mul_nonneg (by nlinarith) (hev.pow_nonneg _)
  have hsum_RS : ∑ σ ∈ RS,
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤ 0 := by
    have hsplit := Finset.sum_sdiff hRS_sub (f := fun σ : Fin m → Fin 3 =>
      (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
    linarith
  have hsplit_AD : ∑ σ ∈ RS,
        (A + 2 * ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) * W) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card =
      A * (∑ σ ∈ RS, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) +
      2 * W * (∑ σ ∈ RS, ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hsplit_AD] at hsum_RS
  have hPS : (1 / 2 : ℝ) ^ r ≤ ∑ σ ∈ RS, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card :=
    zonotope_vertex_lower_bound S hno_e
  have hDS_lb : -(∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
        toQ σ ∈ S ∧ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
      ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) ≤
      ∑ σ ∈ RS, ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
    have hsp := (Finset.sum_filter_add_sum_filter_not RS
      (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)
      (fun σ => ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card)).symm
    rw [hsp]
    have hev_nn : 0 ≤ ∑ σ ∈ RS.filter (fun σ => ¬ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card := by
      refine Finset.sum_nonneg fun σ hσ => ?_
      have hev := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hσ).2
      exact mul_nonneg (by positivity) (hev.pow_nonneg _)
    have hodd_eq : ∑ σ ∈ RS.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card =
        -(∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            toQ σ ∈ S ∧ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
          ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by
      rw [← Finset.sum_neg_distrib]
      have hfeq : RS.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) =
          Finset.univ.filter (fun σ : Fin m → Fin 3 =>
            toQ σ ∈ S ∧ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card) := by ext σ; simp [RS]
      rw [hfeq]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hodd := (Finset.mem_filter.mp hσ).2.2
      rw [neg_div, hodd.neg_pow, one_div, inv_pow, mul_neg, div_eq_mul_inv]
    linarith
  have hDS_ub := injective_proj_deriv_upper_bound S hsupp3
  have hcomb_real : A * (1 / 2 : ℝ) ^ r ≤ W * ((r : ℝ) * (2 : ℝ) ^ r) := by
    have h1 : A * (1 / 2 : ℝ) ^ r ≤
        A * ∑ σ ∈ RS, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card :=
      mul_le_mul_of_nonneg_left hPS hA_pos.le
    have h2 : 2 * W * ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin 3 =>
          toQ σ ∈ S ∧ Odd (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card),
        ((Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card : ℝ) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m => σ j ≠ 1)).card ≤
        W * ((r : ℝ) * (2 : ℝ) ^ r) := by
      calc 2 * W * _ = W * (2 * _) := by ring
        _ ≤ W * ((r : ℝ) * (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hDS_ub hW_nn
    nlinarith
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hmul_2r : A ≤ W * ((r : ℝ) * (4 : ℝ) ^ r) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb_real h2r_pos.le
    have hL : A * (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = A := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have hR : W * ((r : ℝ) * (2 : ℝ) ^ r) * (2 : ℝ) ^ r = W * ((r : ℝ) * (4 : ℝ) ^ r) := by
      rw [mul_assoc, mul_assoc, ← mul_pow]; norm_num
    linarith
  have h1_le : (1 : ℝ) ≤ W * ((m : ℝ) + (r : ℝ) * (4 : ℝ) ^ r) := by dsimp [A] at hmul_2r; linarith
  have hW_lt : ((k + 1 : ℕ) : ℝ) ^ 2 * W < 11 := tan_sq_bound_sq_lt_11 hk
  have hnat_r : ((k + 1 : ℕ) : ℝ) ^ 2 < 11 * ((m : ℝ) + (r : ℝ) * (4 : ℝ) ^ r) := by
    have hpos_mr : (0 : ℝ) < (m : ℝ) + (r : ℝ) * (4 : ℝ) ^ r := by positivity
    have h1 := mul_le_mul_of_nonneg_left h1_le (sq_nonneg ((k + 1 : ℕ) : ℝ))
    have h2 : ((k + 1 : ℕ) : ℝ) ^ 2 * (W * ((m : ℝ) + (r : ℝ) * (4 : ℝ) ^ r)) =
        (((k + 1 : ℕ) : ℝ) ^ 2 * W) * ((m : ℝ) + (r : ℝ) * (4 : ℝ) ^ r) := by ring
    nlinarith
  have hnat_ineq : (k + 1) ^ 2 < 11 * (m + r * 4 ^ r) := by exact_mod_cast hnat_r
  -- Extract explicit basis `B ⊆ G` of size `r`!
  obtain ⟨B, hB_sub, hB_li, hB_span⟩ := exists_basis_of_span_finset G toQ
  let bS : Module.Basis B ℚ S := Module.Basis.mk
    (v := fun x : B => ⟨toQ x.1, Submodule.subset_span ⟨x.1, Finset.mem_coe.mpr (hB_sub x.2), rfl⟩⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha' : ∑ x : B, a x • toQ x.1 = 0 := by
        have := congrArg Subtype.val ha
        simpa using this
      exact Fintype.linearIndependent_iff.mp hB_li a ha')
    (by
      intro ⟨v, hv⟩ _
      have hv' : v ∈ Submodule.span ℚ (Set.range (fun x : B => toQ x.1)) := by rw [hB_span]; exact hv
      have hsub : ∀ w (_hw : w ∈ Submodule.span ℚ (Set.range (fun x : B => toQ x.1))),
          ∀ (hwS : w ∈ S), (⟨w, hwS⟩ : S) ∈ Submodule.span ℚ (Set.range (fun x : B =>
            (⟨toQ x.1, Submodule.subset_span ⟨x.1, Finset.mem_coe.mpr (hB_sub x.2), rfl⟩⟩ : S))) := by
        intro w hw
        refine Submodule.span_induction ?_ (fun _ => Submodule.zero_mem _)
          (fun x y hx hy ihx ihy hxy => by
            have hxS : x ∈ S := by dsimp [S]; rw [← hB_span]; exact hx
            have hyS : y ∈ S := by dsimp [S]; rw [← hB_span]; exact hy
            exact Submodule.add_mem _ (ihx hxS) (ihy hyS))
          (fun a x hx ihx hax => by
            have hxS : x ∈ S := by dsimp [S]; rw [← hB_span]; exact hx
            exact Submodule.smul_mem _ a (ihx hxS)) hw
        rintro _ ⟨x, rfl⟩ _
        exact Submodule.subset_span ⟨x, rfl⟩
      exact hsub v hv' hv)
  have hcard_B : B.card = r := by
    have := Module.finrank_eq_card_basis bS
    rw [Fintype.card_coe] at this
    exact this.symm
  let eB : Fin r ≃ B := (B.equivFin.trans (Equiv.cast (congrArg Fin hcard_B))).symm
  refine ⟨r, hnat_ineq, fun b i => (((eB b).1 i).val : ℤ) - 1, fun b i => ?_, fun b => ?_, fun x hx b => ?_⟩
  · dsimp only; have := ((eB b).1 i).isLt; omega
  · have hmemG : (eB b).1 ∈ G := hB_sub (eB b).2
    have hG := (Finset.mem_filter.mp hmemG).2
    exact ⟨hG.1, (odd_sum_iff_odd_supp (eB b).1).mpr hG.2⟩
  · have hsum_q : ∑ y : B, (x (eB.symm y) : ℚ) • toQ y.1 = 0 := by
      ext i
      rw [Finset.sum_apply]
      have hbi : ∑ y : B, ((x (eB.symm y) : ℚ) • toQ y.1) i =
          ∑ b : Fin r, (x b : ℚ) * ((((eB b).1 i).val : ℤ) - 1 : ℚ) := by
        refine Finset.sum_bij (fun y _ => eB.symm y) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eB.symm.injective h)
          (fun b _ => ⟨eB b, Finset.mem_univ _, eB.symm_apply_apply b⟩)
          (fun y _ => by simp [toQ, eB.apply_symm_apply])
      rw [hbi]
      have hxi : ((∑ b : Fin r, x b * ((((eB b).1 i).val : ℤ) - 1) : ℤ) : ℚ) = 0 := by
        exact_mod_cast hx i
      simpa using hxi
    have h0 := Fintype.linearIndependent_iff.mp hB_li (fun y : B => (x (eB.symm y) : ℚ)) hsum_q (eB b)
    rw [eB.symm_apply_apply] at h0
    exact_mod_cast h0


end

end ReductionProofs

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1.H2 := by
  classical
  intro h1 h2 h3 k hk10 hp w hw_pos hw_mono hw_gcd hw_sub _h_sdiv _hM_ge hLj_ex _h_c1 _h_c2 _hlac _hsum_le
  by_contra hno_w
  set p : ℕ := k + 1
  have hk_even : 2 * (k / 2) = k := by
    have hnot2 : ¬ (2 ∣ p) := fun hd2 => by
      rcases hp.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
    omega
  obtain ⟨j, hj1, ⟨i_hi, hi_hi⟩, hLj_ge⟩ := hLj_ex
  set Lj : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))
  set Lge : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i)
  set L0 : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ (p ∣ w i))
  -- 1. Bound |Lge| from below: k / 2 + 2 ≤ Lge.card
  have hi_hi_Lge : i_hi ∈ Lge :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ j)) hi_hi⟩
  have hi_hi_not_Lj : i_hi ∉ Lj := fun hm => (Finset.mem_filter.mp hm).2.2 hi_hi
  have hLj_sub_Lge : insert i_hi Lj ⊆ Lge := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hi_hi_Lge
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.1⟩
  have hLge_ge : k / 2 + 2 ≤ Lge.card := by
    have h1 := Finset.card_le_card hLj_sub_Lge
    rw [Finset.card_insert_of_notMem hi_hi_not_Lj] at h1
    omega
  -- 2. Bound |L0| ≥ 2 from (k - 1)-coprimality, hence Lge.card ≤ k - 2
  have hL0_ge2 : 2 ≤ L0.card := by
    by_contra hlt2
    rcases (show L0.card = 0 ∨ L0.card = 1 by omega) with hc0 | hc1
    · have hemp : L0 = ∅ := Finset.card_eq_zero.mp hc0
      have hdvd_all : ∀ i ∈ (Finset.univ : Finset (Fin k)), p ∣ w i := by
        intro i _
        by_contra hnd
        have : i ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      have hp1 : p ∣ 1 := by rw [← hw_gcd]; exact Finset.dvd_gcd hdvd_all
      have := Nat.le_of_dvd zero_lt_one hp1; omega
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
      have hdvd_er : ∀ i ∈ (Finset.univ.erase i₀ : Finset (Fin k)), p ∣ w i := by
        intro i hi
        by_contra hnd
        have hmem : i ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hi).1 hmem
      have hp1 : p ∣ 1 := by rw [← hw_sub i₀]; exact Finset.dvd_gcd hdvd_er
      have := Nat.le_of_dvd zero_lt_one hp1; omega
  have hdisj_L0_Lge : Disjoint L0 Lge := by
    rw [Finset.disjoint_left]
    intro i hi0 hige
    have hnd := (Finset.mem_filter.mp hi0).2
    have hd := (Finset.mem_filter.mp hige).2
    exact hnd (dvd_trans (dvd_pow_self p (by omega)) hd)
  have hLge_le : Lge.card ≤ k - 2 := by
    have hcard_un : (L0 ∪ Lge).card = L0.card + Lge.card := Finset.card_union_of_disjoint hdisj_L0_Lge
    have hle_k : (L0 ∪ Lge).card ≤ k := by simpa using Finset.card_le_univ (L0 ∪ Lge)
    omega
  -- 3. Construct the strictly increasing peeled reduced tuple u : Fin m → ℕ
  set m : ℕ := Lge.card
  let e : Fin m ≃o Lge := Lge.orderIsoOfFin rfl
  let u : Fin m → ℕ := fun a => w (e a).1 / p ^ j
  have hdiv_eq : ∀ a : Fin m, p ^ j * u a = w (e a).1 := fun a =>
    Nat.mul_div_cancel' (Finset.mem_filter.mp (e a).2).2
  have hu_pos : ∀ a : Fin m, 0 < u a := fun a => by
    have h1 := hdiv_eq a
    have h2 := hw_pos (e a).1
    rcases Nat.eq_zero_or_pos (u a) with h0 | hp'
    · rw [h0, mul_zero] at h1; omega
    · exact hp'
  have hu_mono : StrictMono u := fun a b hab => by
    have hlt_idx : (e a).1 < (e b).1 := e.strictMono hab
    have hlt_w : w (e a).1 < w (e b).1 := hw_mono hlt_idx
    rw [← hdiv_eq a, ← hdiv_eq b] at hlt_w
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    exact Nat.lt_of_mul_lt_mul_left hlt_w
  -- 4. Peeling bridge: u has no lonely time at threshold 1 / p!
  have hno_u : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
    rintro ⟨s, hs_nn, hs⟩
    apply hno_w
    refine padic_peel_below_layer hk10 hp w hLj_ge ⟨i_hi, hi_hi⟩ ⟨s, hs_nn, fun i hi => ?_⟩
    have hi_Lge : i ∈ Lge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    set a : Fin m := e.symm ⟨i, hi_Lge⟩
    have hea : (e a).1 = i := by simp [a]
    have hua : w i / p ^ j = u a := by dsimp [u]; rw [hea]
    rw [hua]
    exact hs a
  -- 5. Verify all peeled invariants on u!
  have hp_dvd_u_iff : ∀ a : Fin m, p ∣ u a ↔ p ^ (j + 1) ∣ w (e a).1 := fun a => by
    rw [← hdiv_eq a, pow_succ]
    constructor
    · rintro ⟨d, hd⟩; exact ⟨d, by rw [hd]; ring⟩
    · rintro ⟨d, hd⟩
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have hmul : p ^ j * u a = p ^ j * (p * d) := by rw [hd]; ring
      exact ⟨d, Nat.eq_of_mul_eq_mul_left hpj_pos hmul⟩
  have hU0_ge : k / 2 + 1 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a))).card := by
    have hbij : (Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a))).card = Lj.card := by
      refine Finset.card_bij (fun a _ => (e a).1) ?_ ?_ ?_
      · intro a ha
        have hnd := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (e a).2).2, ?_⟩
        rwa [← hp_dvd_u_iff a]
      · intro a _ b _ hab
        exact e.injective (Subtype.ext hab)
      · intro i hi
        have hi_Lge : i ∈ Lge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
        refine ⟨e.symm ⟨i, hi_Lge⟩, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp_dvd_u_iff]; simpa using (Finset.mem_filter.mp hi).2.2
    rw [hbij]; exact hLj_ge
  have ha_hi : ∃ a_hi : Fin m, p ∣ u a_hi := by
    refine ⟨e.symm ⟨i_hi, hi_hi_Lge⟩, ?_⟩
    rw [hp_dvd_u_iff]; simpa using hi_hi
  have hu_sdiv : ∀ d : ℕ, 2 ≤ d → d ≤ p → ∃ a : Fin m, d ∣ u a :=
    fun d hd2 hdp => lrc_small_divisor_sieve_u hd2 hdp u hno_u
  have hu_subhalf : ∀ q : ℕ, Nat.Prime q → 2 * q < p →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card :=
    fun q hq h2q => full_width_subhalf_prime_concentration hq h2q u hu_pos hno_u
  have hu_theta : ∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, p ∣ u a → dist ((θ * ((u a / p : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)) →
      k - (Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card :=
    fun θ hθ hθ_hi => small_theta_superconcentration_u hk10 hp u hno_u θ hθ hθ_hi
  have hu_codiv : ∀ q c : ℕ, 2 ≤ q → ¬ (p ∣ q) →
      (∀ a : Fin m, p ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / p : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)) →
      k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (p ∣ u a) ∧ ¬ (q ∣ c * u a))).card :=
    fun q c hq2 hpq hc_hi => codivisibility_exclusion_u hk10 hp hq2 hpq u hno_u hc_hi
  -- 6. Dispatch across k = 10 (H1), 12 ≤ k ≤ 50 (H2), and 52 ≤ k (H3)!
  by_cases hk10_eq : k = 10
  · subst hk10_eq
    have hrank2 := exists_two_indep_odd_relations_u (by omega) hLge_le u hu_pos hno_u
    exact hno_u (h1 m hLge_ge hLge_le u hu_pos hu_mono hU0_ge ha_hi hu_sdiv hu_subhalf hu_theta hu_codiv hrank2)
  · have hk12 : 12 ≤ k := by omega
    by_cases hk50 : k ≤ 50
    · have hrank3 := exists_three_indep_odd_relations_u hk12 (by omega) hLge_le u hu_pos hno_u
      exact hno_u (h2 k m hk12 hk50 hp hLge_ge hLge_le u hu_pos hu_mono hU0_ge ha_hi hu_sdiv hu_subhalf hu_theta hu_codiv hrank3)
    · have hk52 : 52 ≤ k := by omega
      have hlog := unbounded_log_rank_odd_relations_u hk10 (by omega) (by omega) u hu_pos hu_mono hno_u
      exact hno_u (h3 k m hk52 hp hLge_ge hLge_le u hu_pos hu_mono hU0_ge ha_hi hu_sdiv hu_subhalf hu_theta hu_codiv hlog)


end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2
