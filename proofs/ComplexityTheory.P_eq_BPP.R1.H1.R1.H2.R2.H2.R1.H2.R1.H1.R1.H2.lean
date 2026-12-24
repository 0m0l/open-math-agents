import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Sudan–Trevisan–Vadhan (2001) Local List-Decoding of the Reed–Muller Low-Degree Extension

Proves `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2`:
for every `c ≥ 1`, `r = 120 * c`, `m ≥ 12 * r * max (r + 10) 30`, and prime `p ∈ (2^(m/r-1), 2^(m/r))`,
worst-case NAND-circuit hardness (`s ^ c < 2 ^ (r * u)`) of `f : (Fin (r * u) → Bool) → Bool`
implies `< 1 / (s + 1)` multi-output agreement hardness of its Reed–Muller low-degree extension
over `ZMod p` against circuits of size `s ^ (12000 * c) < 2 ^ m`.

* **Algebraic Core (`OMA.STV01Algebra`)**: Gauss–Jordan bivariate interpolation kernel, weighted-degree
  Sudan vanishing, bivariate factor theorem, and quadratic Hensel lifting over `ZMod p`.
* **Circuit Compiler (`OMA.STV01Circuits`)**: Composable `NandProg` compiler for finite-field
  arithmetic, Gauss–Jordan interpolation, Hensel lifting, canonical quadratic-parabola single-trial
  decoder, and DP majority voting with explicit polynomial size budget.
* **Probabilistic Analysis (`OMA.STV01Prob`)**: Exact quadratic-parabola pairwise independence,
  canonical-parabola bijection, single-trial failure bound `≤ 1/16`, `T = 2*n + 1` majority
  amplification + union bound, and pure-`Nat` exponential dominance.
-/

/-
# STV01 Part 2: Oblivious Gauss–Jordan, Sudan Bivariate Vanishing, and Shifted Hensel Lifting over `ZMod p`

Pure algebraic core of Sudan–Trevisan–Vadhan (2001) without polynomial factoring:
1. **Oblivious Gauss–Jordan (`gjKernel`)**: Given any `p × (p + 1)` matrix over `ZMod p` (`p` prime),
   computes a guaranteed nonzero kernel vector via fixed-topography column elimination (ready for
   direct NAND circuit compilation).
2. **Sudan Bivariate Vanishing (`sudan_bivariate_vanish`)**: Any bivariate polynomial `Q(T, Y)` with
   `T`-degree `≤ D` and `Y`-degree `≤ ℓ` vanishing on `{(t, w t) | t : ZMod p}` satisfies
   `Q(T, g(T)) = 0` for every degree-`≤ d` polynomial `g` agreeing with `w` on `> D + ℓ * d` points.
3. **Weighted-Degree Factorization & Shifted Hensel Lifting (`henselDecode`)**: Given `Q ≠ 0` with
   `deg_Y Q ≤ ℓ < p` and `Q(T, g(T)) = 0`, decomposes `Q(T, Y) = (Y - g(T)) ^ m₀ * S(T, Y)` with
   `deg_T (S(T, g(T))) ≤ D + ℓ * d`, and proves that for every `λ : ZMod p` with `S(λ, g(λ)) ≠ 0`,
   the explicit fixed-topography shifted Hensel lifter `henselDecode` recovers `g.eval 0` exactly.
-/

namespace OMA.STV01Algebra

open Polynomial

/- ### 1. Oblivious Gauss–Jordan Kernel Finder on a `p × (p + 1)` Matrix over a Field `𝔽` -/

section GaussJordan

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- State of oblivious Gauss–Jordan elimination on an `m × n` matrix. -/
structure GJState (m n : ℕ) (𝔽 : Type*) where
  mat : Fin m → Fin n → 𝔽
  used : Fin m → Bool
  isPivotCol : Fin n → Bool
  pivRow : Fin n → Fin m

/-- Find the first unused row with nonzero entry in column `c`, if any. -/
def findPivotRow {m n : ℕ} (st : GJState m n 𝔽) (c : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun i => !st.used i && decide (st.mat i c ≠ 0))

/-- Perform one column elimination step of oblivious Gauss–Jordan on column `c`. -/
def gjStep {m n : ℕ} (st : GJState m n 𝔽) (c : Fin n) : GJState m n 𝔽 :=
  match findPivotRow st c with
  | none => st
  | some i₀ =>
    let invPiv := (st.mat i₀ c)⁻¹
    let rowPiv : Fin n → 𝔽 := fun j => invPiv * st.mat i₀ j
    let mat' : Fin m → Fin n → 𝔽 := fun i j =>
      if i = i₀ then rowPiv j else st.mat i j - st.mat i c * rowPiv j
    { mat := mat'
      used := fun i => if i = i₀ then true else st.used i
      isPivotCol := fun j => if j = c then true else st.isPivotCol j
      pivRow := fun j => if j = c then i₀ else st.pivRow j }

def gjInit {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → 𝔽) : GJState m n 𝔽 :=
  { mat := A
    used := fun _ => false
    isPivotCol := fun _ => false
    pivRow := fun _ => ⟨0, hm⟩ }

/-- Run `gjStep` across columns `0, 1, ..., r - 1`. -/
def gjRun {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → 𝔽) : (r : ℕ) → r ≤ n → GJState m n 𝔽
  | 0, _ => gjInit hm A
  | r + 1, hr => gjStep (gjRun hm A r (Nat.le_of_succ_le hr)) ⟨r, hr⟩

/-- Extract a nonzero kernel vector from the final state of a `p × (p + 1)` matrix. -/
def gjKernel {p : ℕ} (hp : 0 < p) (A : Fin p → Fin (p + 1) → 𝔽) : Fin (p + 1) → 𝔽 :=
  let st := gjRun hp A (p + 1) le_rfl
  let cStar : Fin (p + 1) :=
    ((List.finRange (p + 1)).find? (fun c => !st.isPivotCol c)).getD ⟨0, by omega⟩
  fun j =>
    if j = cStar then 1
    else if st.isPivotCol j then -(st.mat (st.pivRow j) cStar)
    else 0

private theorem findPivotRow_some {m n : ℕ} (st : GJState m n 𝔽) (c : Fin n) (i₀ : Fin m)
    (h : findPivotRow st c = some i₀) :
    st.used i₀ = false ∧ st.mat i₀ c ≠ 0 := by
  dsimp only [findPivotRow] at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
  exact hp

private theorem findPivotRow_none {m n : ℕ} (st : GJState m n 𝔽) (c : Fin n)
    (h : findPivotRow st c = none) :
    ∀ i : Fin m, st.used i = false → st.mat i c = 0 := by
  dsimp only [findPivotRow] at h
  intro i hi
  have hall := List.find?_eq_none.mp h i (List.mem_finRange i)
  simp only [hi, Bool.not_false, Bool.true_and, decide_eq_true_eq, not_not] at hall
  exact hall

/-- Invariant preserved by `gjRun` after processing columns `< r`:
1. Row space preservation: `∀ x, (∀ i, ∑ j, st.mat i j * x j = 0) ↔ (∀ i, ∑ j, A i j * x j = 0)`.
2. Every pivot column has index `< r`, distinct pivot rows that are marked `used`.
3. Every `used` row is `pivRow c` for some pivot column `c < r`.
4. For every pivot column `c < r`: `st.mat (st.pivRow c) c = 1`, and for all `i ≠ st.pivRow c`, `st.mat i c = 0`.
5. For every unused row `i` and every column `c < r`: `st.mat i c = 0`. -/
private structure GJInv {m n : ℕ} (A : Fin m → Fin n → 𝔽) (r : ℕ) (st : GJState m n 𝔽) : Prop where
  ker_iff : ∀ x : Fin n → 𝔽,
    (∀ i : Fin m, ∑ j : Fin n, st.mat i j * x j = 0) ↔
    (∀ i : Fin m, ∑ j : Fin n, A i j * x j = 0)
  piv_lt : ∀ c : Fin n, st.isPivotCol c = true → c.val < r
  piv_used : ∀ c : Fin n, st.isPivotCol c = true → st.used (st.pivRow c) = true
  piv_inj : ∀ c₁ c₂ : Fin n, st.isPivotCol c₁ = true → st.isPivotCol c₂ = true →
    st.pivRow c₁ = st.pivRow c₂ → c₁ = c₂
  used_has_piv : ∀ i : Fin m, st.used i = true → ∃ c : Fin n, st.isPivotCol c = true ∧ st.pivRow c = i
  piv_one : ∀ c : Fin n, st.isPivotCol c = true → st.mat (st.pivRow c) c = 1
  piv_zero : ∀ c : Fin n, st.isPivotCol c = true → ∀ i : Fin m, i ≠ st.pivRow c → st.mat i c = 0
  unused_zero : ∀ i : Fin m, st.used i = false → ∀ c : Fin n, c.val < r → st.mat i c = 0

private theorem gjStep_preserves_inv {m n : ℕ} (A : Fin m → Fin n → 𝔽) (r : ℕ) (hr : r < n)
    (st : GJState m n 𝔽) (hinv : GJInv A r st) :
    GJInv A (r + 1) (gjStep st ⟨r, hr⟩) := by
  set c₀ : Fin n := ⟨r, hr⟩
  dsimp only [gjStep]
  cases hfind : findPivotRow st c₀ with
  | none =>
    have hnone := findPivotRow_none st c₀ hfind
    refine ⟨hinv.ker_iff, fun c hc => Nat.lt_succ_of_lt (hinv.piv_lt c hc),
      hinv.piv_used, hinv.piv_inj, hinv.used_has_piv, hinv.piv_one, hinv.piv_zero, ?_⟩
    intro i hi c hc
    by_cases hcr : c.val < r
    · exact hinv.unused_zero i hi c hcr
    · have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
      rw [hceq]
      exact hnone i hi
  | some i₀ =>
    obtain ⟨hi₀_unused, hi₀_nz⟩ := findPivotRow_some st c₀ i₀ hfind
    have hc₀_not_piv : st.isPivotCol c₀ = false := by
      cases hp : st.isPivotCol c₀
      · rfl
      · have := hinv.piv_lt c₀ hp; simp [c₀] at this
    have hi₀_ne_piv : ∀ c : Fin n, st.isPivotCol c = true → st.pivRow c ≠ i₀ := by
      intro c hc heq
      have hu := hinv.piv_used c hc
      rw [heq, hi₀_unused] at hu
      cases hu
    let invPiv := (st.mat i₀ c₀)⁻¹
    let rowPiv : Fin n → 𝔽 := fun j => invPiv * st.mat i₀ j
    have hrowPiv_c₀ : (st.mat i₀ c₀)⁻¹ * st.mat i₀ c₀ = 1 := inv_mul_cancel₀ hi₀_nz
    have hrowPiv_old : ∀ c : Fin n, c.val < r → (st.mat i₀ c₀)⁻¹ * st.mat i₀ c = 0 := by
      intro c hc
      rw [hinv.unused_zero i₀ hi₀_unused c hc, mul_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ker_iff
      intro x
      rw [← hinv.ker_iff x]
      constructor
      · intro hnew i
        have hrow0 : ∑ j : Fin n, st.mat i₀ j * x j = 0 := by
          have h0 := hnew i₀
          simp only [↓reduceIte] at h0
          have hfac : ∑ j : Fin n, rowPiv j * x j = invPiv * ∑ j : Fin n, st.mat i₀ j * x j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; dsimp only [rowPiv]; ring
          rw [hfac] at h0
          exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hi₀_nz)
        by_cases hi : i = i₀
        · rw [hi]; exact hrow0
        · have hi' := hnew i
          simp only [hi, ↓reduceIte] at hi'
          have hexp : ∑ j : Fin n, (st.mat i j - st.mat i c₀ * rowPiv j) * x j =
              (∑ j : Fin n, st.mat i j * x j) -
                st.mat i c₀ * invPiv * (∑ j : Fin n, st.mat i₀ j * x j) := by
            have h1 : ∀ j : Fin n, (st.mat i j - st.mat i c₀ * rowPiv j) * x j =
                st.mat i j * x j - st.mat i c₀ * invPiv * (st.mat i₀ j * x j) := by
              intro j; dsimp only [rowPiv]; ring
            simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp, hrow0, mul_zero, sub_zero] at hi'
          exact hi'
      · intro hold i
        by_cases hi : i = i₀
        · rw [hi]
          simp only [↓reduceIte]
          have hfac : ∑ j : Fin n, rowPiv j * x j = invPiv * ∑ j : Fin n, st.mat i₀ j * x j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; dsimp only [rowPiv]; ring
          rw [hfac, hold i₀, mul_zero]
        · simp only [hi, ↓reduceIte]
          have hexp : ∑ j : Fin n, (st.mat i j - st.mat i c₀ * rowPiv j) * x j =
              (∑ j : Fin n, st.mat i j * x j) -
                st.mat i c₀ * invPiv * (∑ j : Fin n, st.mat i₀ j * x j) := by
            have h1 : ∀ j : Fin n, (st.mat i j - st.mat i c₀ * rowPiv j) * x j =
                st.mat i j * x j - st.mat i c₀ * invPiv * (st.mat i₀ j * x j) := by
              intro j; dsimp only [rowPiv]; ring
            simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp, hold i, hold i₀, mul_zero, sub_zero]
    · -- piv_lt
      intro c hc
      by_cases hceq : c = c₀
      · rw [hceq]; dsimp only [c₀]; omega
      · simp only [hceq, ↓reduceIte] at hc
        exact Nat.lt_succ_of_lt (hinv.piv_lt c hc)
    · -- piv_used
      intro c hc
      by_cases hceq : c = c₀
      · rw [hceq]; simp
      · simp only [hceq, ↓reduceIte] at hc ⊢
        by_cases hi : st.pivRow c = i₀
        · simp [hi]
        · simp [hi, hinv.piv_used c hc]
    · -- piv_inj
      intro c₁ c₂ hc₁ hc₂ hrow
      by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
      · exact h1.trans h2.symm
      · rw [h1] at hrow
        simp only [↓reduceIte, h2] at hc₂ hrow
        exact (hi₀_ne_piv c₂ hc₂ hrow.symm).elim
      · rw [h2] at hrow
        simp only [↓reduceIte, h1] at hc₁ hrow
        exact (hi₀_ne_piv c₁ hc₁ hrow).elim
      · simp only [h1, h2, ↓reduceIte] at hc₁ hc₂ hrow
        exact hinv.piv_inj c₁ c₂ hc₁ hc₂ hrow
    · -- used_has_piv
      intro i hi
      by_cases hieq : i = i₀
      · rw [hieq]
        exact ⟨c₀, by simp, by simp⟩
      · simp only [hieq, ↓reduceIte] at hi
        obtain ⟨c, hc, hrc⟩ := hinv.used_has_piv i hi
        have hne : c ≠ c₀ := fun heq => by rw [heq, hc₀_not_piv] at hc; cases hc
        exact ⟨c, by simp [hne, hc], by simp [hne, hrc]⟩
    · -- piv_one
      intro c hc
      by_cases hceq : c = c₀
      · rw [hceq]; simp [hrowPiv_c₀]
      · simp only [hceq, ↓reduceIte] at hc ⊢
        have hne : st.pivRow c ≠ i₀ := hi₀_ne_piv c hc
        simp only [hne, ↓reduceIte]
        rw [hinv.piv_one c hc, hrowPiv_old c (hinv.piv_lt c hc), mul_zero, sub_zero]
    · -- piv_zero
      intro c hc i hi
      by_cases hceq : c = c₀
      · rw [hceq] at hi ⊢
        simp only [↓reduceIte] at hi ⊢
        simp only [hi, ↓reduceIte]
        rw [hrowPiv_c₀, mul_one, sub_self]
      · simp only [hceq, ↓reduceIte] at hc hi ⊢
        by_cases hi0 : i = i₀
        · rw [hi0]
          simp only [↓reduceIte]
          exact hrowPiv_old c (hinv.piv_lt c hc)
        · simp only [hi0, ↓reduceIte]
          rw [hinv.piv_zero c hc i hi, hrowPiv_old c (hinv.piv_lt c hc), mul_zero, sub_zero]
    · -- unused_zero
      intro i hi c hc
      have hne : i ≠ i₀ := by
        intro heq; rw [heq] at hi; simp at hi
      simp only [hne, ↓reduceIte] at hi ⊢
      by_cases hcr : c.val < r
      · rw [hinv.unused_zero i hi c hcr, hrowPiv_old c hcr, mul_zero, sub_zero]
      · have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
        rw [hceq, hrowPiv_c₀, mul_one, sub_self]

private theorem gjRun_inv {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → 𝔽) (r : ℕ) (hr : r ≤ n) :
    GJInv A r (gjRun hm A r hr) := by
  induction r with
  | zero =>
    refine ⟨fun _ => Iff.rfl, fun _ h => by simp [gjRun, gjInit] at h,
      fun _ h => by simp [gjRun, gjInit] at h,
      fun _ _ h => by simp [gjRun, gjInit] at h,
      fun _ h => by simp [gjRun, gjInit] at h,
      fun _ h => by simp [gjRun, gjInit] at h,
      fun _ h => by simp [gjRun, gjInit] at h,
      fun _ _ _ hc => by omega⟩
  | succ r ih =>
    exact gjStep_preserves_inv A r hr _ (ih (Nat.le_of_succ_le hr))

theorem gjKernel_ne_zero {p : ℕ} (hp : 0 < p) (A : Fin p → Fin (p + 1) → 𝔽) :
    gjKernel hp A ≠ 0 := by
  intro hzero
  let st := gjRun hp A (p + 1) le_rfl
  let cStar : Fin (p + 1) :=
    ((List.finRange (p + 1)).find? (fun c => !st.isPivotCol c)).getD ⟨0, by omega⟩
  have h1 : gjKernel hp A cStar = 1 := by
    dsimp only [gjKernel]
    simp only [st, cStar, ↓reduceIte]
  rw [hzero] at h1
  exact zero_ne_one h1

theorem gjKernel_spec {p : ℕ} (hp : 0 < p) (A : Fin p → Fin (p + 1) → 𝔽) :
    ∀ i : Fin p, ∑ j : Fin (p + 1), A i j * gjKernel hp A j = 0 := by
  set st := gjRun hp A (p + 1) le_rfl
  have hinv := gjRun_inv hp A (p + 1) le_rfl
  -- Show there exists a non-pivot column (pigeonhole: at most p pivot columns in Fin (p + 1))
  have hex_free : ∃ c : Fin (p + 1), st.isPivotCol c = false := by
    by_contra hall
    push Not at hall
    have hall_t : ∀ c : Fin (p + 1), st.isPivotCol c = true := fun c => by
      cases h : st.isPivotCol c
      · exact (hall c h).elim
      · rfl
    have hinj : Function.Injective st.pivRow := fun c₁ c₂ heq =>
      hinv.piv_inj c₁ c₂ (hall_t c₁) (hall_t c₂) heq
    have hcard := Fintype.card_le_of_injective st.pivRow hinj
    simp only [Fintype.card_fin] at hcard
    omega
  set cStar : Fin (p + 1) :=
    ((List.finRange (p + 1)).find? (fun c => !st.isPivotCol c)).getD ⟨0, by omega⟩
  have hcStar_free : st.isPivotCol cStar = false := by
    dsimp only [cStar]
    cases hfind : (List.finRange (p + 1)).find? (fun c => !st.isPivotCol c) with
    | none =>
      obtain ⟨c, hc⟩ := hex_free
      have := List.find?_eq_none.mp hfind c (List.mem_finRange c)
      simp [hc] at this
    | some c =>
      have := List.find?_some hfind
      simp only [Option.getD_some, Bool.not_eq_true'] at this ⊢
      exact this
  rw [← hinv.ker_iff (gjKernel hp A)]
  intro i
  cases hu : st.used i with
  | false =>
    have hrow0 : ∀ j : Fin (p + 1), st.mat i j = 0 := fun j => hinv.unused_zero i hu j j.isLt
    change ∑ j : Fin (p + 1), st.mat i j * gjKernel hp A j = 0
    simp [hrow0]
  | true =>
    obtain ⟨cᵢ, hcᵢ_piv, hcᵢ_row⟩ := hinv.used_has_piv i hu
    have hcᵢ_ne_star : cᵢ ≠ cStar := fun heq => by rw [heq, hcStar_free] at hcᵢ_piv; cases hcᵢ_piv
    have hterm : ∀ j : Fin (p + 1),
        st.mat i j * gjKernel hp A j =
          if j = cStar then st.mat i cStar
          else if j = cᵢ then -(st.mat i cStar)
          else 0 := by
      intro j
      dsimp only [gjKernel]
      change st.mat i j * (if j = cStar then 1 else if st.isPivotCol j then -(st.mat (st.pivRow j) cStar) else 0) = _
      by_cases hjs : j = cStar
      · rw [hjs]; simp
      · simp only [hjs, ↓reduceIte]
        by_cases hji : j = cᵢ
        · rw [hji]
          have h1 := hinv.piv_one cᵢ hcᵢ_piv
          rw [hcᵢ_row] at h1
          rw [if_pos hcᵢ_piv, hcᵢ_row, h1, one_mul]
          simp
        · simp only [hji, ↓reduceIte]
          by_cases hjp : st.isPivotCol j = true
          · simp only [hjp, ↓reduceIte]
            have hne_row : i ≠ st.pivRow j := fun heq =>
              hji (hinv.piv_inj j cᵢ hjp hcᵢ_piv (heq.symm.trans hcᵢ_row.symm))
            rw [hinv.piv_zero j hjp i hne_row, zero_mul]
          · simp [hjp]
    change ∑ j : Fin (p + 1), st.mat i j * gjKernel hp A j = 0
    simp only [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cStar)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase cStar,
        (if x = cStar then st.mat i cStar else if x = cᵢ then -st.mat i cStar else 0) =
        -st.mat i cStar := by
      rw [Finset.sum_eq_single cᵢ]
      · simp [hcᵢ_ne_star]
      · intro x hx hne
        rw [if_neg (Finset.ne_of_mem_erase hx), if_neg hne]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨hcᵢ_ne_star, Finset.mem_univ cᵢ⟩)).elim
    rw [hrest, add_neg_cancel]

end GaussJordan

/- ### 2. Bivariate Polynomial Representation, Weighted Degree, and Sudan Vanishing -/

section SudanAndHensel

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- Convert a bivariate coefficient table `q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽` into `𝔽[T][Y]`. -/
noncomputable def toBivPoly {D ℓ : ℕ} (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) : Polynomial (Polynomial 𝔽) :=
  ∑ j : Fin (ℓ + 1), Polynomial.monomial j.val (∑ i : Fin (D + 1), Polynomial.monomial i.val (q i j))

/-- Evaluate `Q ∈ 𝔽[T][Y]` at `(t, y) ∈ 𝔽 × 𝔽`. -/
noncomputable def evalBiv (Q : Polynomial (Polynomial 𝔽)) (t y : 𝔽) : 𝔽 :=
  (Q.map (Polynomial.evalRingHom t)).eval y

private theorem evalBiv_eq_eval_comp {𝔽 : Type*} [Field 𝔽] (Q : Polynomial (Polynomial 𝔽))
    (g : Polynomial 𝔽) (t : 𝔽) :
    (Q.eval g).eval t = evalBiv Q t (g.eval t) := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, evalBiv, Polynomial.map_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, evalBiv, Polynomial.map_monomial,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow]

theorem toBivPoly_evalBiv {𝔽 : Type*} [Field 𝔽] {D ℓ : ℕ}
    (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (t y : 𝔽) :
    evalBiv (toBivPoly q) t y = ∑ j : Fin (ℓ + 1), (∑ i : Fin (D + 1), q i j * t ^ i.val) * y ^ j.val := by
  dsimp only [evalBiv, toBivPoly]
  simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.coe_evalRingHom]

theorem toBivPoly_ne_zero_of_coeff_ne_zero {𝔽 : Type*} [Field 𝔽] {D ℓ : ℕ}
    (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽)
    (i₀ : Fin (D + 1)) (j₀ : Fin (ℓ + 1)) (h : q i₀ j₀ ≠ 0) :
    toBivPoly q ≠ 0 := by
  intro h0
  have hc := congrArg (fun P => (P.coeff j₀.val).coeff i₀.val) h0
  dsimp only [toBivPoly] at hc
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc
  have hinner : ∀ j : Fin (ℓ + 1),
      (if j.val = j₀.val then ∑ i : Fin (D + 1), Polynomial.monomial i.val (q i j) else 0).coeff i₀.val =
        if j = j₀ then q i₀ j₀ else 0 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [Fin.val_ne_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    · simp [Fin.val_ne_of_ne hj, hj]
  simp only [hinner] at hc
  rw [Finset.sum_ite_eq'] at hc
  simp [h] at hc

/-- Weighted `(1, d)`-degree bound for `Q ∈ 𝔽[T][Y]`: every `j`-th coefficient has `T`-degree `≤ W - d * j`
(and vanishes whenever `d * j > W`). -/
def HasWeightedDeg (d W : ℕ) (Q : Polynomial (Polynomial 𝔽)) : Prop :=
  ∀ j : ℕ, (Q.coeff j ≠ 0 → (Q.coeff j).natDegree + d * j ≤ W)

theorem toBivPoly_hasWeightedDeg {𝔽 : Type*} [Field 𝔽] {D ℓ d : ℕ}
    (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) :
    HasWeightedDeg d (D + d * ℓ) (toBivPoly q) := by
  intro j hnz
  dsimp only [toBivPoly] at hnz ⊢
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hnz ⊢
  by_cases hj : j ≤ ℓ
  · let j₀ : Fin (ℓ + 1) := ⟨j, by omega⟩
    have hsum : ∑ x : Fin (ℓ + 1),
        (if x.val = j then ∑ i : Fin (D + 1), Polynomial.monomial i.val (q i x) else 0) =
        ∑ i : Fin (D + 1), Polynomial.monomial i.val (q i j₀) := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro x _ hne; simp [show x.val ≠ j from fun heq => hne (Fin.ext heq)]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    rw [hsum]
    have hdeg : (∑ i : Fin (D + 1), Polynomial.monomial i.val (q i j₀)).natDegree ≤ D := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
    have hmul : d * j ≤ d * ℓ := Nat.mul_le_mul_left d hj
    omega
  · have hzero : ∑ x : Fin (ℓ + 1),
        (if x.val = j then ∑ i : Fin (D + 1), Polynomial.monomial i.val (q i x) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (by omega)]
    exact (hnz hzero).elim

theorem natDegree_eval_le_of_hasWeightedDeg {d W : ℕ} {Q : Polynomial (Polynomial 𝔽)}
    {g : Polynomial 𝔽} (hQ : HasWeightedDeg d W Q) (hg : g.natDegree ≤ d) :
    (Q.eval g).natDegree ≤ W := by
  rw [Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases hc : Q.coeff j = 0
  · simp [hc]
  · have h1 := hQ j hc
    have h2 : (Q.coeff j * g ^ j).natDegree ≤ (Q.coeff j).natDegree + (g ^ j).natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : (g ^ j).natDegree ≤ j * g.natDegree := Polynomial.natDegree_pow_le
    have h4 : j * g.natDegree ≤ d * j := by rw [Nat.mul_comm d j]; exact Nat.mul_le_mul_left j hg
    omega

/-- **Sudan's Bivariate Vanishing Theorem**: if `Q` has `(1, d)`-weighted degree `≤ W` and vanishes
on `> W` points `(t, g.eval t)` (`t ∈ S`), then `Q.eval g = 0` identically in `𝔽[T]`. -/
theorem sudan_bivariate_vanish {d W : ℕ} {Q : Polynomial (Polynomial 𝔽)} {g : Polynomial 𝔽}
    (hQ : HasWeightedDeg d W Q) (hg : g.natDegree ≤ d)
    (S : Finset 𝔽) (hS : W < S.card)
    (hvan : ∀ t ∈ S, evalBiv Q t (g.eval t) = 0) :
    Q.eval g = 0 := by
  by_contra hnz
  have hdeg : (Q.eval g).natDegree ≤ W := natDegree_eval_le_of_hasWeightedDeg hQ hg
  have hsub : S ⊆ (Q.eval g).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz, Polynomial.IsRoot.def,
      evalBiv_eq_eval_comp]
    exact hvan t ht
  have hcard : S.card ≤ (Q.eval g).natDegree := by
    calc S.card ≤ (Q.eval g).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q.eval g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Q.eval g).natDegree := Polynomial.card_roots' _
  omega

/-- Dividing a polynomial of `(1, d)`-weighted degree `≤ W` by `Y - C g` (with `g.natDegree ≤ d`)
preserves `(1, d)`-weighted degree `≤ W - d`. -/
theorem hasWeightedDeg_of_mul_sub_C {d W : ℕ} {S : Polynomial (Polynomial 𝔽)} {g : Polynomial 𝔽}
    (hg : g.natDegree ≤ d)
    (hprod : HasWeightedDeg d W ((Polynomial.X - Polynomial.C g) * S)) :
    HasWeightedDeg d W S := by
  -- Downward induction from `N = S.natDegree + 1`: `S.coeff j ≠ 0 → (S.coeff j).natDegree + d * j ≤ W`
  have haux : ∀ k, ∀ j, S.natDegree + 1 - k ≤ j →
      S.coeff j ≠ 0 → (S.coeff j).natDegree + d * j ≤ W := by
    intro k
    induction k with
    | zero =>
      intro j hj hnz
      have : S.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact (hnz this).elim
    | succ k ih =>
      intro j hj hnz
      by_cases hgt : S.natDegree + 1 - k ≤ j
      · exact ih j hgt hnz
      · -- Look at coefficient `j + 1` of `(X - C g) * S`: it equals `S.coeff j - g * S.coeff (j + 1)`
        have hcoeff : ((Polynomial.X - Polynomial.C g) * S).coeff (j + 1) =
            S.coeff j - g * S.coeff (j + 1) := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        have hSj : S.coeff j = ((Polynomial.X - Polynomial.C g) * S).coeff (j + 1) + g * S.coeff (j + 1) := by
          rw [hcoeff]; ring
        have hdeg1 : (((Polynomial.X - Polynomial.C g) * S).coeff (j + 1)).natDegree + d * j ≤ W := by
          by_cases h0 : ((Polynomial.X - Polynomial.C g) * S).coeff (j + 1) = 0
          · rw [h0, Polynomial.natDegree_zero]
            by_cases hnext : S.coeff (j + 1) = 0
            · rw [h0, hnext, mul_zero, add_zero] at hSj; exact (hnz hSj).elim
            · have := ih (j + 1) (by omega) hnext; rw [Nat.mul_succ] at this; omega
          · have := hprod (j + 1) h0; rw [Nat.mul_succ] at this; omega
        have hdeg2 : (g * S.coeff (j + 1)).natDegree + d * j ≤ W := by
          by_cases hnext : S.coeff (j + 1) = 0
          · rw [hnext, mul_zero, Polynomial.natDegree_zero]
            have h0' : ((Polynomial.X - Polynomial.C g) * S).coeff (j + 1) ≠ 0 := by
              intro hz; rw [hz, hnext, mul_zero, add_zero] at hSj; exact hnz hSj
            have := hprod (j + 1) h0'; rw [Nat.mul_succ] at this; omega
          · have hih := ih (j + 1) (by omega) hnext
            have hmul := Polynomial.natDegree_mul_le (p := g) (q := S.coeff (j + 1))
            rw [Nat.mul_succ] at hih
            omega
        rw [hSj]
        have hadd := Polynomial.natDegree_add_le
          (((Polynomial.X - Polynomial.C g) * S).coeff (j + 1)) (g * S.coeff (j + 1))
        omega
  intro j hnz
  exact haux (S.natDegree + 1) j (by omega) hnz

/-- Factor out the exact multiplicity `m₀ ≥ 1` of `(Y - C g)` from any nonzero `Q ∈ 𝔽[T][Y]` with `Q(g) = 0`. -/
theorem exists_factor_sub_C {d W : ℕ} {Q : Polynomial (Polynomial 𝔽)} {g : Polynomial 𝔽}
    (hQnz : Q ≠ 0) (hQroot : Q.eval g = 0) (hQW : HasWeightedDeg d W Q) (hg : g.natDegree ≤ d) :
    ∃ (m₀ : ℕ) (S : Polynomial (Polynomial 𝔽)),
      1 ≤ m₀ ∧ m₀ ≤ Q.natDegree ∧
      Q = (Polynomial.X - Polynomial.C g) ^ m₀ * S ∧
      S.eval g ≠ 0 ∧ HasWeightedDeg d W S := by
  -- Strong induction on `Q.natDegree`
  have haux : ∀ N (P : Polynomial (Polynomial 𝔽)), P.natDegree ≤ N →
      P ≠ 0 → P.eval g = 0 → HasWeightedDeg d W P →
      ∃ (m₀ : ℕ) (S : Polynomial (Polynomial 𝔽)),
        1 ≤ m₀ ∧ m₀ ≤ P.natDegree ∧
        P = (Polynomial.X - Polynomial.C g) ^ m₀ * S ∧
        S.eval g ≠ 0 ∧ HasWeightedDeg d W S := by
    intro N
    induction N with
    | zero =>
      intro P hdeg hnz hroot _
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [hconst, Polynomial.eval_C] at hroot
      rw [hconst, hroot, map_zero] at hnz
      exact (hnz rfl).elim
    | succ N ih =>
      intro P hdeg hnz hroot hPW
      have hdvd : (Polynomial.X - Polynomial.C g) ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hdvd with ⟨P₁, hP₁⟩
      have hP₁nz : P₁ ≠ 0 := fun h0 => hnz (by rw [hP₁, h0, mul_zero])
      have hmon : (Polynomial.X - Polynomial.C g : Polynomial (Polynomial 𝔽)).Monic :=
        Polynomial.monic_X_sub_C g
      have hdeg_lin : (Polynomial.X - Polynomial.C g : Polynomial (Polynomial 𝔽)).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C g
      have hdeg_eq : P.natDegree = 1 + P₁.natDegree := by
        rw [hP₁, hmon.natDegree_mul' hP₁nz, hdeg_lin]
      have hP₁W : HasWeightedDeg d W P₁ :=
        hasWeightedDeg_of_mul_sub_C hg (hP₁ ▸ hPW)
      by_cases hroot1 : P₁.eval g = 0
      · obtain ⟨m₁, S, hm1, hm1_le, hfac1, hSnz, hSW⟩ :=
          ih P₁ (by omega) hP₁nz hroot1 hP₁W
        refine ⟨m₁ + 1, S, by omega, by omega, ?_, hSnz, hSW⟩
        rw [hP₁, hfac1, pow_succ', mul_assoc]
      · refine ⟨1, P₁, le_rfl, by omega, by simpa using hP₁, hroot1, hP₁W⟩
  exact haux Q.natDegree Q le_rfl hQnz hQroot hQW

/-- Repeated formal derivative of `(X - C g) ^ m * S`. -/
private theorem iterate_derivative_pow_sub_C_mul {𝔽 : Type*} [Field 𝔽] (g : Polynomial 𝔽) (m : ℕ)
    (S : Polynomial (Polynomial 𝔽)) (k : ℕ) (hk : k ≤ m) :
    ∃ T : Polynomial (Polynomial 𝔽),
      (Polynomial.derivative^[k]) ((Polynomial.X - Polynomial.C g) ^ m * S) =
        (Polynomial.X - Polynomial.C g) ^ (m - k) * T ∧
      T.eval g = ((Nat.descFactorial m k : ℕ) : Polynomial 𝔽) * S.eval g := by
  induction k with
  | zero =>
    exact ⟨S, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, hTev⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', hT]
    have hmk : 1 ≤ m - k := by omega
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    let T' : Polynomial (Polynomial 𝔽) :=
      Polynomial.C ((m - k : ℕ) : Polynomial 𝔽) * T + (Polynomial.X - Polynomial.C g) * Polynomial.derivative T
    refine ⟨T', ?_, ?_⟩
    · rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hpow : (Polynomial.X - Polynomial.C g) ^ (m - k) =
          (Polynomial.X - Polynomial.C g) ^ (m - (k + 1)) * (Polynomial.X - Polynomial.C g) := by
        rw [hsub, pow_succ]
      have hpow2 : (Polynomial.X - Polynomial.C g) ^ (m - k - 1) =
          (Polynomial.X - Polynomial.C g) ^ (m - (k + 1)) := by
        congr 1
      rw [hpow2, hpow]
      dsimp only [T']
      rw [Polynomial.C_eq_natCast]
      ring
    · dsimp only [T']
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, zero_mul, add_zero, hTev]
      rw [Nat.descFactorial_succ]
      push_cast
      ring

/- ### 3. Explicit Fixed-Topography Shifted Hensel Lifting (`henselDecode`) -/

/-- Shift a univariate polynomial `f(T)` to `f(U + λ)` truncated to degree `≤ D` as coefficients `Fin (D + 1) → 𝔽`. -/
def shiftUnivar (D : ℕ) (a : Fin (D + 1) → 𝔽) (lam : 𝔽) : Fin (D + 1) → 𝔽 :=
  fun k => ∑ i : Fin (D + 1), if k.val ≤ i.val then a i * (Nat.choose i.val k.val : 𝔽) * lam ^ (i.val - k.val) else 0

/-- Shift a bivariate polynomial `Q(T, Y)` to `Q(U + lam, V + y0)`. -/
def shiftBiv (D ℓ : ℕ) (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (lam y0 : 𝔽) :
    Fin (D + 1) → Fin (ℓ + 1) → 𝔽 :=
  fun i j =>
    let qT : Fin (D + 1) → Fin (ℓ + 1) → 𝔽 := fun i' j' => shiftUnivar D (fun u => q u j') lam i'
    shiftUnivar ℓ (fun v => qT i v) y0 j

/-- Truncated polynomial multiplication modulo `U ^ (d + 1)`. -/
def truncMul (d : ℕ) (a b : Fin (d + 1) → 𝔽) : Fin (d + 1) → 𝔽 :=
  fun k => ∑ i : Fin (d + 1), if hi : i.val ≤ k.val then a i * b ⟨k.val - i.val, by omega⟩ else 0

/-- Truncated Horner evaluation of `R(U, h(U)) mod U ^ (d + 1)`. -/
def truncEvalBiv (D ℓ d : ℕ) (r : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (h : Fin (d + 1) → 𝔽) :
    Fin (d + 1) → 𝔽 :=
  (List.finRange (ℓ + 1)).reverse.foldl (fun acc j =>
    let prod := truncMul d acc h
    fun k => prod k + (if hk : k.val ≤ D then r ⟨k.val, by omega⟩ j else 0)) (fun _ => 0)

/-- Compute the `k`-th formal `V`-derivative of a bivariate coefficient table `q`. -/
def derivVBiv (D ℓ : ℕ) (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (k : ℕ) :
    Fin (D + 1) → Fin (ℓ + 1) → 𝔽 :=
  fun i j =>
    if hj : j.val + k ≤ ℓ then
      (Nat.descFactorial (j.val + k) k : 𝔽) * q i ⟨j.val + k, by omega⟩
    else 0

/-- Single shifted Hensel lifting step computing the `k`-th coefficient of `g̃(U)`. -/
def henselStep (D ℓ d : ℕ) (rt : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (invR01 : 𝔽)
    (h : Fin (d + 1) → 𝔽) (k : ℕ) : Fin (d + 1) → 𝔽 :=
  if hk : k ≤ d then
    let ek := truncEvalBiv D ℓ d rt h ⟨k, by omega⟩
    let ck := -(ek * invR01)
    fun s => if s.val = k then ck else h s
  else h

/-- Fixed-topography shifted Hensel lifter:
given bivariate coefficients `q`, advice point `(lam, y0)`, and target degree `d`,
returns the recovered value `g(0) = g̃(-lam) + y0`. -/
def henselDecode (D ℓ d : ℕ) (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (lam y0 : 𝔽) : 𝔽 :=
  let qt := shiftBiv D ℓ q lam y0
  let m0 : ℕ :=
    match (List.finRange (ℓ + 1)).find? (fun j => decide (qt ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
    | some j => j.val
    | none => 1
  let rt := derivVBiv D ℓ qt (m0 - 1)
  let r01 : 𝔽 := if h1 : 1 ≤ ℓ then rt ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ else 0
  let hFin : Fin (d + 1) → 𝔽 := (List.range d).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0)
  (∑ k : Fin (d + 1), hFin k * (-lam) ^ k.val) + y0

/- ### 4. Correctness Proofs for `shiftUnivar`, `shiftBiv`, `derivVBiv`, `truncEvalBiv`, and `henselDecode` -/

private theorem coeff_X_add_C_pow {R : Type*} [CommSemiring R] (c : R) (i k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ i).coeff k =
      if k ≤ i then (i.choose k : R) * c ^ (i - k) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (i + 1),
      (Polynomial.X ^ m * Polynomial.C c ^ (i - m) * (i.choose m : Polynomial R)).coeff k =
        if m = k then (i.choose m : R) * c ^ (i - m) else 0 := by
    intro m _
    have heq : Polynomial.X ^ m * Polynomial.C c ^ (i - m) * (i.choose m : Polynomial R) =
        Polynomial.C ((i.choose m : R) * c ^ (i - m)) * Polynomial.X ^ m := by
      rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hki : k ≤ i
  · rw [if_pos hki, Finset.sum_eq_single k (fun m _ hne => if_neg hne)
      (fun hnot => (hnot (Finset.mem_range.mpr (by omega))).elim), if_pos rfl]
  · rw [if_neg hki]
    apply Finset.sum_eq_zero; intro m hm
    have hmlt : m < i + 1 := Finset.mem_range.mp hm
    exact if_neg (by omega)

omit [DecidableEq 𝔽] in
private theorem toPoly_shiftUnivar (D : ℕ) (a : Fin (D + 1) → 𝔽) (lam : 𝔽) :
    (∑ k : Fin (D + 1), Polynomial.monomial k.val (shiftUnivar D a lam k)) =
      (∑ i : Fin (D + 1), Polynomial.monomial i.val (a i)).comp (Polynomial.X + Polynomial.C lam) := by
  rw [Polynomial.sum_comp]
  apply Polynomial.ext; intro n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.monomial_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  by_cases hn : n ≤ D
  · rw [Finset.sum_eq_single ⟨n, by omega⟩ (fun k _ hne => if_neg (fun h => hne (Fin.ext h)))
      (fun hnot => (hnot (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, shiftUnivar]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> ring
  · rw [Finset.sum_eq_zero (fun k _ => if_neg (by omega))]
    symm; apply Finset.sum_eq_zero; intro i _
    rw [if_neg (by omega), mul_zero]

omit [DecidableEq 𝔽] in
private theorem toBivPoly_shiftBiv (D ℓ : ℕ) (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (lam y0 : 𝔽) :
    toBivPoly (shiftBiv D ℓ q lam y0) =
      ((toBivPoly q).map (Polynomial.compRingHom (Polynomial.X + Polynomial.C lam))).comp
        (Polynomial.X + Polynomial.C (Polynomial.C y0)) := by
  let qT : Fin (D + 1) → Fin (ℓ + 1) → 𝔽 := fun i j => shiftUnivar D (fun u => q u j) lam i
  have h1 : (toBivPoly q).map (Polynomial.compRingHom (Polynomial.X + Polynomial.C lam)) =
      toBivPoly qT := by
    dsimp only [toBivPoly, qT]
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Polynomial.map_monomial]
    congr 1
    exact (toPoly_shiftUnivar D (fun u => q u j) lam).symm
  rw [h1]
  dsimp only [toBivPoly, shiftBiv]
  rw [Polynomial.sum_comp]
  apply Polynomial.ext; intro jn
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.monomial_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  by_cases hjn : jn ≤ ℓ
  · rw [Finset.sum_eq_single ⟨jn, by omega⟩ (fun j _ hne => if_neg (fun h => hne (Fin.ext h)))
      (fun hnot => (hnot (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, shiftUnivar]
    apply Polynomial.ext; intro in_
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hin : in_ ≤ D
    · rw [Finset.sum_eq_single ⟨in_, by omega⟩ (fun i _ hne => if_neg (fun h => hne (Fin.ext h)))
        (fun hnot => (hnot (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]
      apply Finset.sum_congr rfl; intro v _
      by_cases hjv : jn ≤ v.val
      · rw [if_pos hjv, if_pos hjv]
        have hC : ((v.val.choose jn : Polynomial 𝔽) * Polynomial.C y0 ^ (v.val - jn)) =
            Polynomial.C ((v.val.choose jn : 𝔽) * y0 ^ (v.val - jn)) := by
          rw [← map_pow, ← Polynomial.C_eq_natCast, ← map_mul]
        rw [hC, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single ⟨in_, by omega⟩ (fun i _ hne => if_neg (fun h => hne (Fin.ext h)))
          (fun hnot => (hnot (Finset.mem_univ _)).elim)]
        rw [if_pos rfl]
        dsimp only [qT, shiftUnivar]; ring
      · rw [if_neg hjv, if_neg hjv, mul_zero, Polynomial.coeff_zero]
    · rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega))]
      symm; apply Finset.sum_eq_zero; intro v _
      by_cases hjv : jn ≤ v.val
      · rw [if_pos hjv]
        have hC : ((v.val.choose jn : Polynomial 𝔽) * Polynomial.C y0 ^ (v.val - jn)) =
            Polynomial.C ((v.val.choose jn : 𝔽) * y0 ^ (v.val - jn)) := by
          rw [← map_pow, ← Polynomial.C_eq_natCast, ← map_mul]
        rw [hC, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega)), zero_mul]
      · rw [if_neg hjv, mul_zero, Polynomial.coeff_zero]
  · rw [Finset.sum_eq_zero (fun j _ => if_neg (by omega))]
    symm; apply Finset.sum_eq_zero; intro v _
    rw [if_neg (by omega), mul_zero]

omit [DecidableEq 𝔽] in
private theorem toBivPoly_derivVBiv (D ℓ : ℕ) (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽) (k : ℕ) :
    toBivPoly (derivVBiv D ℓ q k) = (Polynomial.derivative^[k]) (toBivPoly q) := by
  induction k with
  | zero =>
    apply Finset.sum_congr rfl; intro j _
    congr 1; apply Finset.sum_congr rfl; intro i _
    dsimp only [derivVBiv]
    have hj : j.val + 0 ≤ ℓ := by omega
    rw [dif_pos hj]; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    dsimp only [toBivPoly]
    rw [map_sum]
    apply Polynomial.ext; intro jn
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.derivative_monomial]
    by_cases hjn : jn ≤ ℓ
    · let jF : Fin (ℓ + 1) := ⟨jn, by omega⟩
      rw [Finset.sum_eq_single jF]
      · simp only [jF, ↓reduceIte]
        by_cases hsucc : jn + 1 ≤ ℓ
        · let jS : Fin (ℓ + 1) := ⟨jn + 1, by omega⟩
          rw [Finset.sum_eq_single jS]
          · simp only [jS, Nat.add_sub_cancel, ↓reduceIte]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            dsimp only [derivVBiv]
            rw [← Polynomial.C_eq_natCast, Polynomial.monomial_mul_C]
            by_cases hjk : jn + (k + 1) ≤ ℓ
            · have hjk' : jn + 1 + k ≤ ℓ := by omega
              rw [dif_pos hjk, dif_pos hjk']
              congr 1
              have hidx : (⟨jn + (k + 1), by omega⟩ : Fin (ℓ + 1)) = ⟨jn + 1 + k, by omega⟩ := by
                ext; dsimp only; omega
              rw [hidx]
              have hfac : Nat.descFactorial (jn + (k + 1)) (k + 1) =
                  (jn + 1) * Nat.descFactorial (jn + 1 + k) k := by
                have h1 : jn + (k + 1) = jn + 1 + k := by omega
                rw [h1, Nat.descFactorial_succ, show jn + 1 + k - k = jn + 1 by omega, Nat.mul_comm]
              rw [hfac]; push_cast; ring
            · have hjk' : ¬ jn + 1 + k ≤ ℓ := by omega
              rw [dif_neg hjk, dif_neg hjk', zero_mul]
          · intro j _ hne
            cases hjv : j.val with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              rw [if_neg (fun heq => hne (Fin.ext (by dsimp only [jS]; omega)))]
          · intro hnot; exact (hnot (Finset.mem_univ jS)).elim
        · have hne_all : ∀ j : Fin (ℓ + 1),
              (if j.val - 1 = jn then
                (∑ i : Fin (D + 1), Polynomial.monomial i.val (derivVBiv D ℓ q k i j)) * (j.val : Polynomial 𝔽)
              else 0) = 0 := by
            intro j
            cases hjv : j.val with
            | zero => simp
            | succ m =>
              rw [Nat.add_sub_cancel, if_neg (by omega)]
          simp only [hne_all, Finset.sum_const_zero]
          apply Finset.sum_eq_zero; intro i _
          dsimp only [derivVBiv]
          rw [dif_neg (by omega), map_zero]
      · intro j _ hne; exact if_neg (fun heq => hne (Fin.ext heq))
      · intro hnot; exact (hnot (Finset.mem_univ jF)).elim
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (by omega))]
      symm
      apply Finset.sum_eq_zero; intro j _
      cases hjv : j.val with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, if_neg (by omega)]

private theorem truncMul_spec (d : ℕ) (a b : Fin (d + 1) → 𝔽) (k : Fin (d + 1)) :
    truncMul d a b k =
      ((∑ i : Fin (d + 1), Polynomial.monomial i.val (a i)) *
       (∑ j : Fin (d + 1), Polynomial.monomial j.val (b j))).coeff k.val := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v =>
      (∑ i : Fin (d + 1), Polynomial.monomial i.val (a i)).coeff u *
      (∑ j : Fin (d + 1), Polynomial.monomial j.val (b j)).coeff v)]
  have h1 : ∀ m ∈ Finset.range (k.val + 1),
      (∑ i : Fin (d + 1), Polynomial.monomial i.val (a i)).coeff m *
      (∑ j : Fin (d + 1), Polynomial.monomial j.val (b j)).coeff (k.val - m) =
      if hm : m ≤ k.val then a ⟨m, by omega⟩ * b ⟨k.val - m, by omega⟩ else 0 := by
    intro m hm
    have hmlt : m < k.val + 1 := Finset.mem_range.mp hm
    have hmle : m ≤ k.val := by omega
    rw [dif_pos hmle]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, by omega⟩ (fun i _ hne => if_neg (fun h => hne (Fin.ext h)))
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single ⟨k.val - m, by omega⟩ (fun j _ hne => if_neg (fun h => hne (Fin.ext h)))
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [Finset.sum_congr rfl h1]
  dsimp only [truncMul]
  have hcast : (∑ i : Fin (d + 1), if hi : i.val ≤ k.val then a i * b ⟨k.val - i.val, by omega⟩ else 0) =
      ∑ m ∈ Finset.range (d + 1), if hm : m ≤ k.val then a ⟨m, by omega⟩ * b ⟨k.val - m, by omega⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if hm : m ≤ k.val then a ⟨m, by omega⟩ * b ⟨k.val - m, by omega⟩ else 0)]
  rw [hcast]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : k.val + 1 ≤ d + 1)) ?_
  intro m _ hnot
  have hge : ¬ m ≤ k.val := fun hle => hnot (Finset.mem_range.mpr (by omega))
  simp [hge]

private theorem truncEvalBiv_spec (D ℓ d : ℕ) (r : Fin (D + 1) → Fin (ℓ + 1) → 𝔽)
    (h : Fin (d + 1) → 𝔽) (k : Fin (d + 1)) :
    let hPoly : Polynomial 𝔽 := ∑ i : Fin (d + 1), Polynomial.monomial i.val (h i)
    truncEvalBiv D ℓ d r h k = ((toBivPoly r).eval hPoly).coeff k.val := by
  intro hPoly
  let rPoly : Fin (ℓ + 1) → Polynomial 𝔽 := fun j => ∑ i : Fin (D + 1), Polynomial.monomial i.val (r i j)
  have hstep : ∀ (acc : Fin (d + 1) → 𝔽) (P : Polynomial 𝔽) (j : Fin (ℓ + 1)),
      (∀ s : Fin (d + 1), acc s = P.coeff s.val) →
      ∀ s : Fin (d + 1),
        (truncMul d acc h s + if hs : s.val ≤ D then r ⟨s.val, by omega⟩ j else 0) =
          (P * hPoly + rPoly j).coeff s.val := by
    intro acc P j hacc s
    rw [Polynomial.coeff_add, truncMul_spec]
    have hacc_eq : ∀ m ≤ s.val, (∑ i : Fin (d + 1), Polynomial.monomial i.val (acc i)).coeff m = P.coeff m := by
      intro m hm
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨m, by omega⟩ (fun i _ hne => if_neg (fun h => hne (Fin.ext h)))
        (fun hnot => (hnot (Finset.mem_univ _)).elim)]
      simp [hacc]
    have hmul_eq : ((∑ i : Fin (d + 1), Polynomial.monomial i.val (acc i)) * hPoly).coeff s.val =
        (P * hPoly).coeff s.val := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v =>
          (∑ i : Fin (d + 1), Polynomial.monomial i.val (acc i)).coeff u * hPoly.coeff v),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => P.coeff u * hPoly.coeff v)]
      apply Finset.sum_congr rfl
      intro a ha
      have hal : a ≤ s.val := by have := Finset.mem_range.mp ha; omega
      rw [hacc_eq a hal]
    have hr_eq : (if hs : s.val ≤ D then r ⟨s.val, by omega⟩ j else 0) = (rPoly j).coeff s.val := by
      dsimp only [rPoly]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hs : s.val ≤ D
      · rw [dif_pos hs, Finset.sum_eq_single ⟨s.val, by omega⟩
          (fun i _ hne => if_neg (fun h => hne (Fin.ext h))) (fun hnot => (hnot (Finset.mem_univ _)).elim)]
        simp
      · rw [dif_neg hs]
        symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
    rw [hmul_eq, hr_eq]
  have hfold : ∀ (l : List (Fin (ℓ + 1))) (acc : Fin (d + 1) → 𝔽) (P : Polynomial 𝔽),
      (∀ s : Fin (d + 1), acc s = P.coeff s.val) →
      ∀ s : Fin (d + 1),
        (l.foldl (fun a j => fun u => truncMul d a h u + if hu : u.val ≤ D then r ⟨u.val, by omega⟩ j else 0) acc) s =
        (l.foldl (fun Q j => Q * hPoly + rPoly j) P).coeff s.val := by
    intro l
    induction l with
    | nil => intro acc P hacc s; exact hacc s
    | cons j js ih =>
      intro acc P hacc s
      simp only [List.foldl_cons]
      exact ih _ (P * hPoly + rPoly j) (hstep acc P j hacc) s
  have hhorner : ∀ (m : ℕ) (hm : m ≤ ℓ + 1),
      ((List.finRange m).reverse.foldl (fun Q j => Q * hPoly + rPoly ⟨j.val, by omega⟩) (0 : Polynomial 𝔽)) =
      ∑ j : Fin m, rPoly ⟨j.val, by omega⟩ * hPoly ^ j.val := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hrev : (List.finRange (m + 1)).reverse =
          ⟨m, Nat.lt_succ_self m⟩ :: (List.finRange m).reverse.map Fin.castSucc := by
        rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_reverse]
        rfl
      rw [hrev, List.foldl_cons, zero_mul, zero_add, List.foldl_map]
      have hshift : ∀ (l : List (Fin m)) (P : Polynomial 𝔽),
          l.foldl (fun Q j => Q * hPoly + rPoly ⟨j.val, by omega⟩) P =
            P * hPoly ^ l.length + l.foldl (fun Q j => Q * hPoly + rPoly ⟨j.val, by omega⟩) 0 := by
        intro l
        induction l with
        | nil => intro P; simp
        | cons a as iha =>
          intro P
          simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
          rw [iha (P * hPoly + rPoly ⟨a.val, by omega⟩), iha (rPoly ⟨a.val, by omega⟩), pow_succ']
          ring
      change List.foldl (fun Q j => Q * hPoly + rPoly ⟨j.val, by omega⟩) (rPoly ⟨m, by omega⟩)
          (List.finRange m).reverse = _
      rw [hshift, List.length_reverse, List.length_finRange, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_comm]
  dsimp only [truncEvalBiv]
  rw [hfold (List.finRange (ℓ + 1)).reverse (fun _ => 0) 0 (fun _ => by simp) k]
  have hhor := hhorner (ℓ + 1) le_rfl
  simp only [Fin.eta] at hhor
  rw [hhor]
  congr 1
  dsimp only [toBivPoly, rPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- **Main Shifted Hensel Lifting Theorem**:
if `Q = toBivPoly q ≠ 0` has `Y`-degree `≤ ℓ < char(𝔽)` (i.e. `∀ m, 1 ≤ m → m ≤ ℓ → (m.factorial : 𝔽) ≠ 0`),
`g.natDegree ≤ d`, `Q(T, g(T)) = 0`, and in `Q = (Y - g) ^ m₀ * S` we have `S(lam, g(lam)) ≠ 0`,
then `henselDecode D ℓ d q lam (g.eval lam) = g.eval 0`. -/
theorem henselDecode_correct {D ℓ d : ℕ} (q : Fin (D + 1) → Fin (ℓ + 1) → 𝔽)
    (g : Polynomial 𝔽) (lam : 𝔽)
    (hQnz : toBivPoly q ≠ 0) (hQroot : (toBivPoly q).eval g = 0)
    (hg : g.natDegree ≤ d)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ((m.factorial : ℕ) : 𝔽) ≠ 0)
    (m₀ : ℕ) (S : Polynomial (Polynomial 𝔽))
    (hm₀1 : 1 ≤ m₀) (hm₀_le : m₀ ≤ ℓ)
    (hfac : toBivPoly q = (Polynomial.X - Polynomial.C g) ^ m₀ * S)
    (hSnz : evalBiv S lam (g.eval lam) ≠ 0) :
    henselDecode D ℓ d q lam (g.eval lam) = g.eval 0 := by
  let y0 : 𝔽 := g.eval lam
  let qt := shiftBiv D ℓ q lam y0
  let φ : Polynomial 𝔽 →+* Polynomial 𝔽 := Polynomial.compRingHom (Polynomial.X + Polynomial.C lam)
  let gTilde : Polynomial 𝔽 := g.comp (Polynomial.X + Polynomial.C lam) - Polynomial.C y0
  have hgTilde_deg : gTilde.natDegree ≤ d := by
    have h1 : (g.comp (Polynomial.X + Polynomial.C lam)).natDegree ≤ d := by
      calc (g.comp (Polynomial.X + Polynomial.C lam)).natDegree
          ≤ g.natDegree * (Polynomial.X + Polynomial.C lam).natDegree := Polynomial.natDegree_comp_le
        _ ≤ g.natDegree * 1 := Nat.mul_le_mul_left _ (by
            have := Polynomial.natDegree_X_add_C lam; omega)
        _ = g.natDegree := mul_one _
        _ ≤ d := hg
    have h2 : (Polynomial.C y0 : Polynomial 𝔽).natDegree ≤ d := by simp
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  have hgTilde_0 : gTilde.eval 0 = 0 := by
    dsimp only [gTilde, y0]
    simp [Polynomial.eval_comp]
  -- Shift the factorization `toBivPoly q = (Y - C g)^m₀ * S` to `(U, V)` coordinates
  let STilde : Polynomial (Polynomial 𝔽) :=
    (S.map φ).comp (Polynomial.X + Polynomial.C (Polynomial.C y0))
  have hQtilde_fac : toBivPoly qt = (Polynomial.X - Polynomial.C gTilde) ^ m₀ * STilde := by
    dsimp only [qt, STilde]
    rw [toBivPoly_shiftBiv, hfac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    congr 2
    have hsub : Polynomial.X + Polynomial.C (Polynomial.C y0) - Polynomial.C (φ g) =
        Polynomial.X - Polynomial.C gTilde := by
      dsimp only [gTilde, φ]
      simp only [Polynomial.coe_compRingHom, map_sub]
      ring
    rw [hsub]
  -- Evaluating at `U = 0`: `evalRingHom 0` sends `gTilde ↦ 0` and `STilde ↦ S(lam, V + y0)`
  have hSTilde_00 : evalBiv STilde 0 0 = evalBiv S lam y0 := by
    dsimp only [STilde, evalBiv]
    have hmap : ∀ P : Polynomial (Polynomial 𝔽),
        ((P.map φ).comp (Polynomial.X + Polynomial.C (Polynomial.C y0))).map (Polynomial.evalRingHom 0) =
        (P.map (Polynomial.evalRingHom lam)).comp (Polynomial.X + Polynomial.C y0) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih1 ih2 => simp [Polynomial.add_comp, ih1, ih2]
      | monomial n a =>
        simp only [Polynomial.map_monomial, Polynomial.monomial_comp, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X]
        congr 1
        · simp [φ, Polynomial.eval_comp]
        · simp [Polynomial.eval_C]
    rw [hmap S, Polynomial.eval_comp]
    simp
  have hqt_0 : ∀ j : Fin (ℓ + 1), qt ⟨0, Nat.zero_lt_succ D⟩ j =
      ((toBivPoly qt).coeff j.val).eval 0 := by
    intro j
    dsimp only [toBivPoly]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j (fun x _ hne => by simp [Fin.val_ne_of_ne hne])
      (fun hnot => (hnot (Finset.mem_univ j)).elim)]
    simp only [↓reduceIte, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ D⟩]
    · simp
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [zero_pow hi0]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hqt_0_poly : ((toBivPoly qt).map (Polynomial.evalRingHom 0)) =
      Polynomial.X ^ m₀ * (STilde.map (Polynomial.evalRingHom 0)) := by
    rw [hQtilde_fac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp [hgTilde_0]
  -- Hence `qt ⟨0, _⟩ j = 0` for `j < m₀` and `≠ 0` for `j = m₀`!
  have hqt_0_lt : ∀ j : Fin (ℓ + 1), j.val < m₀ → qt ⟨0, Nat.zero_lt_succ D⟩ j = 0 := by
    intro j hj
    rw [hqt_0 j]
    have hcoeff : ((toBivPoly qt).coeff j.val).eval 0 =
        ((toBivPoly qt).map (Polynomial.evalRingHom 0)).coeff j.val := by
      rw [Polynomial.coeff_map]; rfl
    rw [hcoeff, hqt_0_poly, Polynomial.coeff_X_pow_mul']
    exact if_neg (by omega)
  have hqt_0_eq : qt ⟨0, Nat.zero_lt_succ D⟩ ⟨m₀, by omega⟩ ≠ 0 := by
    rw [hqt_0 ⟨m₀, by omega⟩]
    have hcoeff : ((toBivPoly qt).coeff m₀).eval 0 =
        ((toBivPoly qt).map (Polynomial.evalRingHom 0)).coeff m₀ := by
      rw [Polynomial.coeff_map]; rfl
    rw [hcoeff, hqt_0_poly, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    change evalBiv STilde 0 0 ≠ 0
    rw [hSTilde_00]
    exact hSnz
  have hfind_m0 : (List.finRange (ℓ + 1)).find? (fun j => decide (qt ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) =
      some ⟨m₀, by omega⟩ := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨decide_eq_true hqt_0_eq, (List.finRange (ℓ + 1)).take m₀, (List.finRange (ℓ + 1)).drop (m₀ + 1), ?_, ?_⟩
    · have hlen : m₀ < (List.finRange (ℓ + 1)).length := by simp; omega
      have hdrop : (List.finRange (ℓ + 1)).drop m₀ =
          (List.finRange (ℓ + 1))[m₀]'hlen :: (List.finRange (ℓ + 1)).drop (m₀ + 1) :=
        List.drop_eq_getElem_cons hlen
      have hget : (List.finRange (ℓ + 1))[m₀]'hlen = ⟨m₀, by omega⟩ := by simp
      rw [← hget, ← hdrop, List.take_append_drop]
    · intro j hj
      have hlt : j.val < m₀ := by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hj
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange]
        change idx < m₀
        omega
      rw [hqt_0_lt j hlt]
      simp
  -- Now look at `rt = derivVBiv D ℓ qt (m₀ - 1)`
  let rt := derivVBiv D ℓ qt (m₀ - 1)
  obtain ⟨T, hRT, hTev⟩ := iterate_derivative_pow_sub_C_mul gTilde m₀ STilde (m₀ - 1) (by omega)
  have hRT_eq : toBivPoly rt = (Polynomial.X - Polynomial.C gTilde) * T := by
    dsimp only [rt]
    rw [toBivPoly_derivVBiv, hQtilde_fac, hRT]
    have : m₀ - (m₀ - 1) = 1 := by omega
    rw [this, pow_one]
  have hT00_eq : evalBiv T 0 0 = ((m₀.factorial : ℕ) : 𝔽) * evalBiv S lam y0 := by
    have h1 := congrArg (Polynomial.eval 0) hTev
    have hdesc : Nat.descFactorial m₀ (m₀ - 1) = m₀.factorial := by
      set k := m₀ - 1
      have hm_eq : m₀ = k + 1 := by omega
      rw [hm_eq, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right,
        Nat.mul_comm, Nat.factorial_succ]
    rw [hdesc, Polynomial.eval_mul, Polynomial.eval_natCast, evalBiv_eq_eval_comp,
      evalBiv_eq_eval_comp, hgTilde_0] at h1
    rw [h1, hSTilde_00]
  have hT00_nz : evalBiv T 0 0 ≠ 0 := by
    rw [hT00_eq]
    exact mul_ne_zero (hchar m₀ hm₀1 hm₀_le) hSnz
  have h1ℓ : 1 ≤ ℓ := by omega
  have hr01_eq : rt ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ = evalBiv T 0 0 := by
    have hrt_0 : rt ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ =
        ((toBivPoly rt).map (Polynomial.evalRingHom 0)).coeff 1 := by
      rw [Polynomial.coeff_map]
      dsimp only [toBivPoly]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coe_evalRingHom]
      rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun x _ hne => if_neg (fun h => hne (Fin.ext h)))
        (fun hnot => (hnot (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ D⟩]
      · simp
      · intro i _ hne
        have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [zero_pow hi0]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hrt_0, hRT_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.coe_evalRingHom, hgTilde_0, map_zero, sub_zero, Polynomial.coeff_X_mul,
      Polynomial.coeff_zero_eq_eval_zero]
    rfl
  -- Induction on Hensel steps `s = 0..d`: after `s` steps, `h` agrees with `gTilde` on all coeffs `≤ s` and is `0` above `s`
  let r01 : 𝔽 := if h1 : 1 ≤ ℓ then rt ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ else 0
  have hr01_val : r01 = evalBiv T 0 0 := by dsimp only [r01]; rw [dif_pos h1ℓ, hr01_eq]
  have hhensel : ∀ r (hr : r ≤ d),
      let h_r := (List.range r).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0)
      ∀ j : Fin (d + 1), h_r j = if j.val ≤ r then gTilde.coeff j.val else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      dsimp only
      intro j
      simp only [List.range_zero, List.foldl_nil]
      by_cases hj : j.val ≤ 0
      · have hj0 : j.val = 0 := by omega
        rw [if_pos hj, hj0, Polynomial.coeff_zero_eq_eval_zero, hgTilde_0]
      · rw [if_neg hj]
    | succ r ih =>
      intro hr
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set h_r := (List.range r).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0)
      have hhr := ih (Nat.le_of_succ_le hr)
      -- Compute `ek = truncEvalBiv D ℓ d rt h_r ⟨r + 1, _⟩`
      let hPoly : Polynomial 𝔽 := ∑ i : Fin (d + 1), Polynomial.monomial i.val (h_r i)
      have hPoly_coeff : ∀ i : ℕ, hPoly.coeff i = if i ≤ r then gTilde.coeff i else 0 := by
        intro i
        dsimp only [hPoly]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hid : i ≤ d
        · rw [Finset.sum_eq_single ⟨i, by omega⟩ (fun x _ hne => if_neg (fun h => hne (Fin.ext h)))
            (fun hnot => (hnot (Finset.mem_univ _)).elim)]
          simp [hhr]
        · rw [if_neg (by omega)]
          apply Finset.sum_eq_zero; intro x _; rw [if_neg (by omega)]
      have hPoly_0 : hPoly.eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, hPoly_coeff 0, if_pos (Nat.zero_le r),
          Polynomial.coeff_zero_eq_eval_zero, hgTilde_0]
      have hek : truncEvalBiv D ℓ d rt h_r ⟨r + 1, by omega⟩ =
          -(gTilde.coeff (r + 1)) * evalBiv T 0 0 := by
        rw [truncEvalBiv_spec, hRT_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
            (hPoly - gTilde).coeff a * (T.eval hPoly).coeff b)]
        rw [Finset.sum_eq_single (r + 1)]
        · have hsub_coeff : (hPoly - gTilde).coeff (r + 1) = -(gTilde.coeff (r + 1)) := by
            rw [Polynomial.coeff_sub, hPoly_coeff (r + 1), if_neg (by omega), zero_sub]
          have hT0 : (T.eval hPoly).coeff 0 = evalBiv T 0 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, evalBiv_eq_eval_comp, hPoly_0]
          rw [Nat.sub_self, hsub_coeff, hT0]
        · intro a ha hne
          have hlt := Finset.mem_range.mp ha
          dsimp only at hlt
          have halt : a ≤ r := by omega
          rw [Polynomial.coeff_sub, hPoly_coeff a, if_pos halt, sub_self, zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by dsimp only; omega))).elim
      have hck : -(truncEvalBiv D ℓ d rt h_r ⟨r + 1, by omega⟩ * r01⁻¹) =
          gTilde.coeff (r + 1) := by
        rw [hek, hr01_val, neg_mul, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hT00_nz, mul_one]
      intro j
      change henselStep D ℓ d rt r01⁻¹ h_r (r + 1) j = _
      dsimp only [henselStep]
      rw [dif_pos hr]
      by_cases hj : j.val = r + 1
      · rw [if_pos hj, if_pos (by omega), hj, hck]
      · rw [if_neg hj, hhr j]
        by_cases hjle : j.val ≤ r
        · rw [if_pos hjle, if_pos (by omega)]
        · rw [if_neg hjle, if_neg (by omega)]
  have hfin := hhensel d le_rfl
  dsimp only [henselDecode]
  rw [show shiftBiv D ℓ q lam y0 = qt from rfl, hfind_m0]
  dsimp only
  have hsum_eq : ∑ k : Fin (d + 1),
      ((List.range d).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0) k) * (-lam) ^ k.val =
      gTilde.eval (-lam) := by
    have hcoeff_eq : ∀ k : Fin (d + 1),
        (List.range d).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0) k = gTilde.coeff k.val := fun k => by
      have := hfin k
      rw [if_pos (by omega)] at this
      exact this
    simp only [hcoeff_eq]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hgTilde_deg),
      Fin.sum_univ_eq_sum_range (fun i => gTilde.coeff i * (-lam) ^ i)]
  change (∑ k : Fin (d + 1),
      ((List.range d).foldl (fun h idx => henselStep D ℓ d rt r01⁻¹ h (idx + 1)) (fun _ => 0) k) * (-lam) ^ k.val) + y0 = g.eval 0
  rw [hsum_eq]
  dsimp only [gTilde, y0]
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, neg_add_cancel, sub_add_cancel]

end SudanAndHensel

end OMA.STV01Algebra

/-
# STV01 Part 3: Composable `NandProg` Circuit Compiler for the STV01 Local List-Decoder

Builds a composable NAND circuit monad (`NandProg n` + `evalWire` + `Extends`), proves exact
equivalence with standard NAND circuit semantics (`evalWire_eq_of_valid`), and compiles the
entire STV01 canonical-line Hensel-lifting local list-decoder (including `p` oracle calls to a
multi-output circuit, oblivious Gauss–Jordan `gjKernel`, shifted Hensel lifting `henselDecode`,
and `T`-fold DP majority amplification) with an explicit polynomial-in-`p` gate bound.
-/

namespace OMA.STV01Circuits

open OMA.STV01Algebra

/- ### 1. Pure Composable `NandProg n` Abstraction and Standard NAND Semantics -/

structure NandProg (n : ℕ) where
  size : ℕ
  gates : ℕ → ℕ × ℕ
  wf : ∀ w, n < w → w ≤ n + size → (gates w).1 < w ∧ (gates w).2 < w

/-- Canonical wire evaluation of a `NandProg n` on input `x : Fin n → Bool`. -/
def evalWire {n : ℕ} (P : NandProg n) (x : Fin n → Bool) (w : ℕ) : Bool :=
  if hw : n < w ∧ w ≤ n + P.size then
    have h1 : (P.gates w).1 < w := (P.wf w hw.1 hw.2).1
    have h2 : (P.gates w).2 < w := (P.wf w hw.1 hw.2).2
    !(evalWire P x (P.gates w).1 && evalWire P x (P.gates w).2)
  else if hw0 : w = 0 then true
  else if hwn : w ≤ n then x ⟨w - 1, by omega⟩
  else false
termination_by w

theorem evalWire_zero {n : ℕ} (P : NandProg n) (x : Fin n → Bool) :
    evalWire P x 0 = true := by
  rw [evalWire]
  have h : ¬ (n < 0 ∧ 0 ≤ n + P.size) := by omega
  simp only [h, ↓reduceDIte]

theorem evalWire_input {n : ℕ} (P : NandProg n) (x : Fin n → Bool) (i : Fin n) :
    evalWire P x (i.val + 1) = x i := by
  rw [evalWire]
  have h1 : ¬ (n < i.val + 1 ∧ i.val + 1 ≤ n + P.size) := by omega
  have h2 : i.val + 1 ≠ 0 := by omega
  have h3 : i.val + 1 ≤ n := by omega
  simp only [h1, ↓reduceDIte, h2, h3]
  have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := by apply Fin.ext; dsimp only; omega
  rw [hidx]

theorem evalWire_gate {n : ℕ} (P : NandProg n) (x : Fin n → Bool) (w : ℕ)
    (hw1 : n < w) (hw2 : w ≤ n + P.size) :
    evalWire P x w = !(evalWire P x (P.gates w).1 && evalWire P x (P.gates w).2) := by
  conv_lhs => rw [evalWire]
  simp only [hw1, hw2, and_self, ↓reduceDIte]

/-- Any wire assignment `v : ℕ → Bool` obeying standard NAND circuit semantics agrees with
`evalWire P x` on every wire `w ≤ n + P.size`. -/
theorem evalWire_eq_of_valid {n : ℕ} (P : NandProg n) (x : Fin n → Bool) (v : ℕ → Bool)
    (hv0 : v 0 = true) (hvx : ∀ i : Fin n, v (i.val + 1) = x i)
    (hvg : ∀ w, n < w → w ≤ n + P.size → v w = !(v (P.gates w).1 && v (P.gates w).2)) :
    ∀ w, w ≤ n + P.size → v w = evalWire P x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases h0 : w = 0
    · subst h0; rw [hv0, evalWire_zero]
    · by_cases hle : w ≤ n
      · have hi : w - 1 < n := by omega
        have heq : (⟨w - 1, hi⟩ : Fin n).val + 1 = w := by dsimp only; omega
        rw [← heq, hvx ⟨w - 1, hi⟩, evalWire_input]
      · have hgt : n < w := by omega
        obtain ⟨h1, h2⟩ := P.wf w hgt hw
        rw [hvg w hgt hw, evalWire_gate P x w hgt hw,
          ih _ h1 (by omega), ih _ h2 (by omega)]

/-- `P'.Extends P` means `P.size ≤ P'.size` and `evalWire` is preserved on all wires `≤ n + P.size`. -/
def NandProg.Extends {n : ℕ} (P' P : NandProg n) : Prop :=
  P.size ≤ P'.size ∧ ∀ x w, w ≤ n + P.size → evalWire P' x w = evalWire P x w

theorem NandProg.Extends.refl {n : ℕ} (P : NandProg n) : P.Extends P :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

theorem NandProg.Extends.trans {n : ℕ} {P₂ P₁ P₀ : NandProg n}
    (h21 : P₂.Extends P₁) (h10 : P₁.Extends P₀) : P₂.Extends P₀ :=
  ⟨le_trans h10.1 h21.1, fun x w hw =>
    (h21.2 x w (by have := h10.1; omega)).trans (h10.2 x w hw)⟩

/-- Append `extra` well-formed gates above `n + P.size`. -/
def NandProg.append {n : ℕ} (P : NandProg n) (extra : ℕ) (gExtra : ℕ → ℕ × ℕ)
    (hwf : ∀ w, n + P.size < w → w ≤ n + P.size + extra → (gExtra w).1 < w ∧ (gExtra w).2 < w) :
    NandProg n where
  size := P.size + extra
  gates := fun w => if w ≤ n + P.size then P.gates w else gExtra w
  wf := by
    intro w hw1 hw2
    by_cases h : w ≤ n + P.size
    · simp only [h, ↓reduceIte]; exact P.wf w hw1 h
    · simp only [h, ↓reduceIte]; exact hwf w (by omega) (by omega)

theorem NandProg.extends_append {n : ℕ} (P : NandProg n) (extra : ℕ) (gExtra : ℕ → ℕ × ℕ)
    (hwf : ∀ w, n + P.size < w → w ≤ n + P.size + extra → (gExtra w).1 < w ∧ (gExtra w).2 < w) :
    (P.append extra gExtra hwf).Extends P := by
  refine ⟨by dsimp only [append]; omega, fun x w => ?_⟩
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases h0 : w = 0
    · subst h0; rw [evalWire_zero, evalWire_zero]
    · by_cases hle : w ≤ n
      · have hi : w - 1 < n := by omega
        have heq : (⟨w - 1, hi⟩ : Fin n).val + 1 = w := by dsimp only; omega
        rw [← heq, evalWire_input, evalWire_input]
      · have hgt : n < w := by omega
        obtain ⟨h1, h2⟩ := P.wf w hgt hw
        rw [evalWire_gate _ x w hgt (by dsimp only [append]; omega),
          evalWire_gate P x w hgt hw]
        have hg : (P.append extra gExtra hwf).gates w = P.gates w := by
          dsimp only [append]; rw [if_pos hw]
        rw [hg, ih _ h1 (by omega), ih _ h2 (by omega)]

/-- Append a single NAND gate `(a, b)` to `P`. -/
def NandProg.addNand {n : ℕ} (P : NandProg n) (a b : ℕ)
    (ha : a ≤ n + P.size) (hb : b ≤ n + P.size) : NandProg n :=
  P.append 1 (fun _ => (a, b)) (fun _ hw _ => ⟨by omega, by omega⟩)

theorem NandProg.extends_addNand {n : ℕ} (P : NandProg n) (a b : ℕ)
    (ha : a ≤ n + P.size) (hb : b ≤ n + P.size) :
    (P.addNand a b ha hb).Extends P :=
  P.extends_append 1 _ _

theorem NandProg.evalWire_addNand_new {n : ℕ} (P : NandProg n) (a b : ℕ)
    (ha : a ≤ n + P.size) (hb : b ≤ n + P.size) (x : Fin n → Bool) :
    evalWire (P.addNand a b ha hb) x (n + P.size + 1) = !(evalWire P x a && evalWire P x b) := by
  have hext := P.extends_addNand a b ha hb
  rw [evalWire_gate _ x _ (by omega) (by dsimp only [addNand, append]; omega)]
  have hg : (P.addNand a b ha hb).gates (n + P.size + 1) = (a, b) := by
    dsimp only [addNand, append]; rw [if_neg (by omega)]
  rw [hg, hext.2 x a ha, hext.2 x b hb]

/-- Initial program with wire `n + 1` holding `false = NAND(0, 0)`. -/
def NandProg.init (n : ℕ) : NandProg n where
  size := 1
  gates := fun _ => (0, 0)
  wf := fun w hw _ => ⟨by omega, by omega⟩

theorem NandProg.evalWire_init_false (n : ℕ) (x : Fin n → Bool) :
    evalWire (NandProg.init n) x (n + 1) = false := by
  rw [evalWire_gate _ x (n + 1) (by omega) (by dsimp only [init]; omega)]
  dsimp only [init]
  rw [evalWire_zero]; rfl

/- ### 2. Universal Binary-MUX Primitives and `ZMod p` Wire Bundles -/

private lemma nand_mux_eval (sel w0 w1 : Bool) :
    (!(!(sel && w1) && !(!(sel && sel) && w0))) = if sel then w1 else w0 := by
  cases sel <;> cases w0 <;> cases w1 <;> decide

private lemma nand_or_and_eval (a b c : Bool) :
    (!(!(a && a) && !(b && c))) = (a || (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Add a 4-gate MUX `if sel then w1 else w0` to `P`. -/
def NandProg.addMuxGate {n : ℕ} (P : NandProg n) (sel w0 w1 : ℕ)
    (hsel : sel ≤ n + P.size) (hw0 : w0 ≤ n + P.size) (hw1 : w1 ≤ n + P.size) :
    NandProg n :=
  let b := n + P.size
  P.append 4 (fun w =>
    if w = b + 1 then (sel, sel)
    else if w = b + 2 then (sel, w1)
    else if w = b + 3 then (b + 1, w0)
    else (b + 2, b + 3)) (fun w hw _ => by dsimp only [b]; split_ifs <;> omega)

theorem NandProg.extends_addMuxGate {n : ℕ} (P : NandProg n) (sel w0 w1 : ℕ)
    (hsel : sel ≤ n + P.size) (hw0 : w0 ≤ n + P.size) (hw1 : w1 ≤ n + P.size) :
    (P.addMuxGate sel w0 w1 hsel hw0 hw1).Extends P := by
  unfold addMuxGate
  exact P.extends_append 4 _ _

theorem NandProg.evalWire_addMuxGate_new {n : ℕ} (P : NandProg n) (sel w0 w1 : ℕ)
    (hsel : sel ≤ n + P.size) (hw0 : w0 ≤ n + P.size) (hw1 : w1 ≤ n + P.size) (x : Fin n → Bool) :
    evalWire (P.addMuxGate sel w0 w1 hsel hw0 hw1) x (n + P.size + 4) =
      if evalWire P x sel then evalWire P x w1 else evalWire P x w0 := by
  set P' := P.addMuxGate sel w0 w1 hsel hw0 hw1
  set b := n + P.size
  have hold : ∀ u ≤ b, evalWire P' x u = evalWire P x u := (P.extends_addMuxGate sel w0 w1 hsel hw0 hw1).2 x
  have h1 : evalWire P' x (b + 1) = !(evalWire P x sel && evalWire P x sel) := by
    rw [evalWire_gate P' x (b + 1) (by omega) (by dsimp only [P', addMuxGate, append, b]; omega)]
    have hg : P'.gates (b + 1) = (sel, sel) := by
      dsimp only [P', addMuxGate, append, b]; rw [if_neg (by omega), if_pos rfl]
    rw [hg, hold sel hsel]
  have h2 : evalWire P' x (b + 2) = !(evalWire P x sel && evalWire P x w1) := by
    rw [evalWire_gate P' x (b + 2) (by omega) (by dsimp only [P', addMuxGate, append, b]; omega)]
    have hg : P'.gates (b + 2) = (sel, w1) := by
      dsimp only [P', addMuxGate, append, b]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [hg, hold sel hsel, hold w1 hw1]
  have h3 : evalWire P' x (b + 3) = !(evalWire P' x (b + 1) && evalWire P x w0) := by
    rw [evalWire_gate P' x (b + 3) (by omega) (by dsimp only [P', addMuxGate, append, b]; omega)]
    have hg : P'.gates (b + 3) = (b + 1, w0) := by
      dsimp only [P', addMuxGate, append, b]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [hg, hold w0 hw0]
  have h4 : evalWire P' x (b + 4) = !(evalWire P' x (b + 2) && evalWire P' x (b + 3)) := by
    rw [evalWire_gate P' x (b + 4) (by omega) (by dsimp only [P', addMuxGate, append, b]; omega)]
    have hg : P'.gates (b + 4) = (b + 2, b + 3) := by
      dsimp only [P', addMuxGate, append, b]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hg]
  rw [h4, h2, h3, h1, nand_mux_eval]

/-- Synthesize ANY Boolean function `f : (Fin k → Bool) → Bool` on `k` existing wires
using at most `6 * 2 ^ k - 4` new NAND gates. -/
theorem exists_addLookup {n : ℕ} (k : ℕ) (P : NandProg n) (inW : Fin k → ℕ)
    (hin : ∀ i, inW i ≤ n + P.size) (f : (Fin k → Bool) → Bool) :
    ∃ (P' : NandProg n) (outW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + (6 * 2 ^ k - 4) ∧ outW ≤ n + P'.size ∧
      ∀ x, evalWire P' x outW = f (fun i => evalWire P x (inW i)) := by
  induction k generalizing P with
  | zero =>
    cases hf : f Fin.elim0 with
    | true =>
      refine ⟨P, 0, NandProg.Extends.refl P, by omega, by omega, fun x => ?_⟩
      rw [evalWire_zero]
      have heq : (fun i : Fin 0 => evalWire P x (inW i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [heq, hf]
    | false =>
      let P1 := P.addNand 0 0 (by omega) (by omega)
      refine ⟨P1, n + P.size + 1, P.extends_addNand 0 0 (by omega) (by omega),
        by dsimp only [P1, NandProg.addNand, NandProg.append]; omega,
        by dsimp only [P1, NandProg.addNand, NandProg.append]; omega, fun x => ?_⟩
      rw [P.evalWire_addNand_new 0 0 (by omega) (by omega) x, evalWire_zero]
      have heq : (fun i : Fin 0 => evalWire P x (inW i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [heq, hf]; rfl
  | succ k ih =>
    let inW' : Fin k → ℕ := fun i => inW i.castSucc
    let sel := inW (Fin.last k)
    obtain ⟨P0, w0, h0ext, h0sz, hw0, hev0⟩ :=
      ih P inW' (fun i => hin i.castSucc) (fun y => f (Fin.snoc y false))
    obtain ⟨P1, w1, h1ext, h1sz, hw1, hev1⟩ :=
      ih P0 inW' (fun i => le_trans (hin i.castSucc) (by have := h0ext.1; omega))
        (fun y => f (Fin.snoc y true))
    have hsel_le : sel ≤ n + P1.size :=
      le_trans (hin (Fin.last k)) (by have := h0ext.1; have := h1ext.1; omega)
    have hw0_le : w0 ≤ n + P1.size := le_trans hw0 (by have := h1ext.1; omega)
    let P2 := P1.addMuxGate sel w0 w1 hsel_le hw0_le hw1
    have h2ext : P2.Extends P1 := P1.extends_addMuxGate sel w0 w1 hsel_le hw0_le hw1
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    refine ⟨P2, n + P1.size + 4, h2ext.trans (h1ext.trans h0ext), ?_,
      by dsimp only [P2, NandProg.addMuxGate, NandProg.append]; omega, fun x => ?_⟩
    · dsimp only [P2, NandProg.addMuxGate, NandProg.append]
      rw [pow_succ]; omega
    · rw [P1.evalWire_addMuxGate_new sel w0 w1 hsel_le hw0_le hw1 x]
      have hsel_eq : evalWire P1 x sel = evalWire P x sel :=
        (h1ext.trans h0ext).2 x sel (hin (Fin.last k))
      have hw0_eq : evalWire P1 x w0 = f (Fin.snoc (α := fun _ => Bool) (fun j => evalWire P x (inW j.castSucc)) false) := by
        rw [h1ext.2 x w0 hw0, hev0 x]
      have hw1_eq : evalWire P1 x w1 = f (Fin.snoc (α := fun _ => Bool) (fun j => evalWire P x (inW j.castSucc)) true) := by
        rw [hev1 x]
        congr 1; funext i
        refine Fin.lastCases (by simp) (fun j => ?_) i
        simp only [Fin.snoc_castSucc]
        exact h0ext.2 x (inW j.castSucc) (hin j.castSucc)
      rw [hsel_eq, hw0_eq, hw1_eq]
      have hsnoc : ∀ b : Bool,
          (fun i : Fin (k + 1) => evalWire P x (inW i)) =
            Fin.snoc (fun j : Fin k => evalWire P x (inW j.castSucc)) (evalWire P x sel) := by
        intro _; funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [sel]
        · simp
      cases hs : evalWire P x sel
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsnoc false, hs]
      · simp only [↓reduceIte]
        rw [hsnoc true, hs]

/- ### 3. `ZMod p` Encoding on `t` Wires and Modular Field Primitives -/

/-- Binary representation of `a : ZMod p` on `t` bits (`LSB`-first). -/
def bitsOfZMod {p : ℕ} (t : ℕ) (a : ZMod p) : Fin t → Bool :=
  fun j => a.val.testBit j.val

/-- Decode `t` bits (`LSB`-first) as a `ℕ`. -/
def bitsToNat {t : ℕ} : (Fin t → Bool) → ℕ :=
  match t with
  | 0 => fun _ => 0
  | _ + 1 => fun f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ)

private theorem bitsToNat_testBit_id : ∀ {t : ℕ} (m : ℕ), m < 2 ^ t →
    bitsToNat (fun j : Fin t => m.testBit j.val) = m
  | 0, m, hm => by simp only [pow_zero] at hm; simp [bitsToNat]; omega
  | t + 1, m, hm => by
    simp only [bitsToNat, Fin.val_zero, Fin.val_succ]
    have hdiv : m / 2 < 2 ^ t := by rw [pow_succ'] at hm; omega
    have hrec := bitsToNat_testBit_id (m / 2) hdiv
    have hfun : (fun i : Fin t => m.testBit (i.val + 1)) = (fun i : Fin t => (m / 2).testBit i.val) := by
      funext i; rw [Nat.testBit_succ]
    simp only [hfun, hrec, Nat.testBit_zero]
    by_cases hmod : m % 2 = 1
    · simp [hmod]; omega
    · have h0 : m % 2 = 0 := by omega
      simp [h0]; omega

/-- Decode `t` bits into `ZMod p`. -/
def zmodOfBits (p t : ℕ) [NeZero p] (b : Fin t → Bool) : ZMod p :=
  (bitsToNat b : ZMod p)

theorem zmodOfBits_bitsOfZMod {p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (a : ZMod p) :
    zmodOfBits p t (bitsOfZMod t a) = a := by
  unfold zmodOfBits bitsOfZMod
  have hlt : a.val < 2 ^ t := lt_of_lt_of_le (ZMod.val_lt a) hp
  rw [bitsToNat_testBit_id a.val hlt, ZMod.natCast_zmod_val]

/-- Wire bundle `w : Fin t → ℕ` in `P` computes `f : (Fin n → Bool) → ZMod p`. -/
def ComputesZMod {n p t : ℕ} (P : NandProg n) (w : Fin t → ℕ) (f : (Fin n → Bool) → ZMod p) : Prop :=
  (∀ j, w j ≤ n + P.size) ∧ ∀ x j, evalWire P x (w j) = bitsOfZMod t (f x) j

/-- Single wire `w : ℕ` in `P` computes `f : (Fin n → Bool) → Bool`. -/
def ComputesBool {n : ℕ} (P : NandProg n) (w : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  w ≤ n + P.size ∧ ∀ x, evalWire P x w = f x

theorem ComputesZMod.mono {n p t : ℕ} {P' P : NandProg n} {w : Fin t → ℕ}
    {f : (Fin n → Bool) → ZMod p} (hExt : P'.Extends P) (h : ComputesZMod P w f) :
    ComputesZMod P' w f :=
  ⟨fun j => le_trans (h.1 j) (by have := hExt.1; omega),
   fun x j => (hExt.2 x (w j) (h.1 j)).trans (h.2 x j)⟩

theorem ComputesBool.mono {n : ℕ} {P' P : NandProg n} {w : ℕ} {f : (Fin n → Bool) → Bool}
    (hExt : P'.Extends P) (h : ComputesBool P w f) :
    ComputesBool P' w f :=
  ⟨le_trans h.1 (by have := hExt.1; omega), fun x => (hExt.2 x w h.1).trans (h.2 x)⟩

/-- Constant wire bundle for `a : ZMod p` using `0` (`true`) and `wF` (`false`) — ZERO gates! -/
def constZModWires {p : ℕ} (t wF : ℕ) (a : ZMod p) : Fin t → ℕ :=
  fun j => if bitsOfZMod t a j then 0 else wF

theorem computesZMod_const {n p t : ℕ} (P : NandProg n) (wF : ℕ)
    (hwF : ComputesBool P wF (fun _ => false)) (a : ZMod p) :
    ComputesZMod P (constZModWires t wF a) (fun _ => a) := by
  refine ⟨fun j => by dsimp only [constZModWires]; split_ifs <;> have := hwF.1 <;> omega, fun x j => ?_⟩
  dsimp only [constZModWires]
  cases hb : bitsOfZMod t a j
  · simp [hwF.2 x]
  · simp [evalWire_zero]

/-- Apply any `t`-bit unary lookup `op : (Fin k → Bool) → (Fin t → Bool)` using `≤ 6 * t * 2 ^ k` gates. -/
theorem exists_addVecLookup {n k t : ℕ} (P : NandProg n) (inW : Fin k → ℕ)
    (hin : ∀ i, inW i ≤ n + P.size) (op : (Fin k → Bool) → (Fin t → Bool)) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 6 * t * 2 ^ k ∧
      (∀ j, outW j ≤ n + P'.size) ∧
      ∀ x j, evalWire P' x (outW j) = op (fun i => evalWire P x (inW i)) j := by
  have haux : ∀ r (hr : r ≤ t),
      ∃ (P' : NandProg n) (outW : Fin t → ℕ),
        P'.Extends P ∧ P'.size ≤ P.size + 6 * r * 2 ^ k ∧
        (∀ j : Fin t, j.val < r → outW j ≤ n + P'.size) ∧
        ∀ x (j : Fin t), j.val < r →
          evalWire P' x (outW j) = op (fun i => evalWire P x (inW i)) j := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨P, fun _ => 0, NandProg.Extends.refl P, by omega, fun _ hj => by omega, fun _ _ hj => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, out0, h0ext, h0sz, hout0, hev0⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨P1, w1, h1ext, h1sz, hw1, hev1⟩ :=
        exists_addLookup k P0 inW (fun i => le_trans (hin i) (by have := h0ext.1; omega))
          (fun y => op y ⟨r, hr⟩)
      let out1 : Fin t → ℕ := fun j => if j.val = r then w1 else out0 j
      refine ⟨P1, out1, h1ext.trans h0ext, ?_, ?_, ?_⟩
      · have hmul : 6 * (r + 1) * 2 ^ k = 6 * r * 2 ^ k + 6 * 2 ^ k := by ring
        omega
      · intro j hj
        dsimp only [out1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq]; exact hw1
        · rw [if_neg hjeq]; exact le_trans (hout0 j (by omega)) (by have := h1ext.1; omega)
      · intro x j hj
        dsimp only [out1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq, hev1 x]
          have hje : j = ⟨r, hr⟩ := Fin.ext hjeq
          rw [hje]
          congr 1; funext i; exact h0ext.2 x (inW i) (hin i)
        · rw [if_neg hjeq, h1ext.2 x (out0 j) (hout0 j (by omega)), hev0 x j (by omega)]
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ := haux t le_rfl
  exact ⟨P', outW, hExt, hsz, fun j => hout j j.isLt, fun x j => hev x j j.isLt⟩

/-- Primitive gate cost bound `B2 t = 6 * t * 2 ^ (2 * t) + 24`, bounding EVERY single field/bool op. -/
def B2 (t : ℕ) : ℕ := 6 * t * 2 ^ (2 * t) + 24

theorem exists_addFieldUn {n p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (P : NandProg n)
    {w : Fin t → ℕ} {f : (Fin n → Bool) → ZMod p} (hw : ComputesZMod P w f)
    (op : ZMod p → ZMod p) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + B2 t ∧ ComputesZMod P' outW (fun x => op (f x)) := by
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ :=
    exists_addVecLookup P w hw.1 (fun b => bitsOfZMod t (op (zmodOfBits p t b)))
  have hpow : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle : 6 * t * 2 ^ t ≤ B2 t := by
    dsimp only [B2]
    have := Nat.mul_le_mul_left (6 * t) hpow
    omega
  refine ⟨P', outW, hExt, by omega, hout, fun x j => ?_⟩
  rw [hev x j]
  have hb : (fun i : Fin t => evalWire P x (w i)) = bitsOfZMod t (f x) := funext (hw.2 x)
  rw [hb, zmodOfBits_bitsOfZMod hp]

theorem exists_addFieldBin {n p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (P : NandProg n)
    {w1 w2 : Fin t → ℕ} {f1 f2 : (Fin n → Bool) → ZMod p}
    (hw1 : ComputesZMod P w1 f1) (hw2 : ComputesZMod P w2 f2)
    (op : ZMod p → ZMod p → ZMod p) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + B2 t ∧ ComputesZMod P' outW (fun x => op (f1 x) (f2 x)) := by
  let inW : Fin (2 * t) → ℕ := fun i =>
    if hi : i.val < t then w1 ⟨i.val, hi⟩ else w2 ⟨i.val - t, by omega⟩
  have hin : ∀ i : Fin (2 * t), inW i ≤ n + P.size := by
    intro i; dsimp only [inW]; split_ifs
    · exact hw1.1 _
    · exact hw2.1 _
  let bitOp : (Fin (2 * t) → Bool) → (Fin t → Bool) := fun b =>
    let a1 := zmodOfBits p t (fun j => b ⟨j.val, by omega⟩)
    let a2 := zmodOfBits p t (fun j => b ⟨t + j.val, by omega⟩)
    bitsOfZMod t (op a1 a2)
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ := exists_addVecLookup P inW hin bitOp
  refine ⟨P', outW, hExt, by dsimp only [B2]; omega, hout, fun x j => ?_⟩
  rw [hev x j]
  dsimp only [bitOp]
  have h1 : (fun i : Fin t => evalWire P x (inW ⟨i.val, by omega⟩)) = bitsOfZMod t (f1 x) := by
    funext i; dsimp only [inW]; rw [dif_pos i.isLt]; exact hw1.2 x i
  have h2 : (fun i : Fin t => evalWire P x (inW ⟨t + i.val, by omega⟩)) = bitsOfZMod t (f2 x) := by
    funext i; dsimp only [inW]; rw [dif_neg (by omega)]
    have hidx : (⟨t + i.val - t, by omega⟩ : Fin t) = i := by ext; dsimp only; omega
    rw [hidx]; exact hw2.2 x i
  rw [h1, h2, zmodOfBits_bitsOfZMod hp, zmodOfBits_bitsOfZMod hp]

theorem exists_addFieldTest {n p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (P : NandProg n)
    {w : Fin t → ℕ} {f : (Fin n → Bool) → ZMod p} (hw : ComputesZMod P w f)
    (op : ZMod p → Bool) :
    ∃ (P' : NandProg n) (outW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + B2 t ∧ ComputesBool P' outW (fun x => op (f x)) := by
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ :=
    exists_addLookup t P w hw.1 (fun b => op (zmodOfBits p t b))
  have hle : 6 * 2 ^ t - 4 ≤ B2 t := by
    dsimp only [B2]
    cases t with
    | zero => simp
    | succ t' =>
      have h1 : 2 ^ (t' + 1) ≤ 2 ^ (2 * (t' + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 6 * 2 ^ (t' + 1) ≤ 6 * (t' + 1) * 2 ^ (2 * (t' + 1)) := by
        calc 6 * 2 ^ (t' + 1) = 6 * 1 * 2 ^ (t' + 1) := by ring
          _ ≤ 6 * (t' + 1) * 2 ^ (2 * (t' + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) h1
      omega
  refine ⟨P', outW, hExt, by omega, hout, fun x => ?_⟩
  rw [hev x]
  have hb : (fun i : Fin t => evalWire P x (w i)) = bitsOfZMod t (f x) := funext (hw.2 x)
  rw [hb, zmodOfBits_bitsOfZMod hp]

theorem exists_addBoolBin {n : ℕ} (t : ℕ) (P : NandProg n)
    {w1 w2 : ℕ} {f1 f2 : (Fin n → Bool) → Bool}
    (hw1 : ComputesBool P w1 f1) (hw2 : ComputesBool P w2 f2)
    (op : Bool → Bool → Bool) :
    ∃ (P' : NandProg n) (outW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + B2 t ∧ ComputesBool P' outW (fun x => op (f1 x) (f2 x)) := by
  let inW : Fin 2 → ℕ := ![w1, w2]
  have hin : ∀ i : Fin 2, inW i ≤ n + P.size := fun i => by fin_cases i <;> simp [inW, hw1.1, hw2.1]
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ :=
    exists_addLookup 2 P inW hin (fun b => op (b 0) (b 1))
  refine ⟨P', outW, hExt, by dsimp only [B2]; omega, hout, fun x => ?_⟩
  rw [hev x]; simp [inW, hw1.2 x, hw2.2 x]

theorem exists_addFieldMux {n p t : ℕ} (P : NandProg n)
    {wSel : ℕ} {fSel : (Fin n → Bool) → Bool} (hSel : ComputesBool P wSel fSel)
    {w0 w1 : Fin t → ℕ} {f0 f1 : (Fin n → Bool) → ZMod p}
    (hw0 : ComputesZMod P w0 f0) (hw1 : ComputesZMod P w1 f1) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + B2 t ∧
      ComputesZMod P' outW (fun x => if fSel x then f1 x else f0 x) := by
  have haux : ∀ r (hr : r ≤ t),
      ∃ (P' : NandProg n) (outW : Fin t → ℕ),
        P'.Extends P ∧ P'.size ≤ P.size + 4 * r ∧
        (∀ j : Fin t, j.val < r → outW j ≤ n + P'.size) ∧
        ∀ x (j : Fin t), j.val < r →
          evalWire P' x (outW j) = bitsOfZMod t (if fSel x then f1 x else f0 x) j := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P, fun _ => 0, NandProg.Extends.refl P, by omega, fun _ h => by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, out0, h0ext, h0sz, hout0, hev0⟩ := ih (Nat.le_of_succ_le hr)
      let j₀ : Fin t := ⟨r, hr⟩
      have hsel' : wSel ≤ n + P0.size := le_trans hSel.1 (by have := h0ext.1; omega)
      have hw0' : w0 j₀ ≤ n + P0.size := le_trans (hw0.1 j₀) (by have := h0ext.1; omega)
      have hw1' : w1 j₀ ≤ n + P0.size := le_trans (hw1.1 j₀) (by have := h0ext.1; omega)
      let P1 := P0.addMuxGate wSel (w0 j₀) (w1 j₀) hsel' hw0' hw1'
      have h1ext : P1.Extends P0 := P0.extends_addMuxGate wSel (w0 j₀) (w1 j₀) hsel' hw0' hw1'
      let out1 : Fin t → ℕ := fun j => if j.val = r then n + P0.size + 4 else out0 j
      refine ⟨P1, out1, h1ext.trans h0ext,
        by dsimp only [P1, NandProg.addMuxGate, NandProg.append]; omega, ?_, ?_⟩
      · intro j hj
        dsimp only [out1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq]; dsimp only [P1, NandProg.addMuxGate, NandProg.append]; omega
        · rw [if_neg hjeq]; exact le_trans (hout0 j (by omega)) (by have := h1ext.1; omega)
      · intro x j hj
        dsimp only [out1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq, P0.evalWire_addMuxGate_new wSel (w0 j₀) (w1 j₀) hsel' hw0' hw1' x,
            h0ext.2 x wSel hSel.1, h0ext.2 x (w0 j₀) (hw0.1 j₀), h0ext.2 x (w1 j₀) (hw1.1 j₀),
            hSel.2 x, hw0.2 x j₀, hw1.2 x j₀]
          have hje : j = j₀ := Fin.ext hjeq
          rw [hje]
          cases fSel x <;> rfl
        · rw [if_neg hjeq, h1ext.2 x (out0 j) (hout0 j (by omega)), hev0 x j (by omega)]
  obtain ⟨P', outW, hExt, hsz, hout, hev⟩ := haux t le_rfl
  have h4t : 4 * t ≤ B2 t := by
    dsimp only [B2]
    have hpow : 1 ≤ 2 ^ (2 * t) := Nat.one_le_pow _ 2 (by omega)
    have : 4 * t ≤ 6 * t * 1 := by omega
    exact le_trans this (le_trans (Nat.mul_le_mul_left (6 * t) hpow) (by omega))
  exact ⟨P', outW, hExt, by omega, fun j => hout j j.isLt, fun x j => hev x j j.isLt⟩

/-- Sum `N` field wire bundles (`Fin N → Fin t → ℕ`) using `≤ N * B2 t` gates. -/
theorem exists_addFieldSum {n p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (P : NandProg n)
    (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (N : ℕ) (ws : Fin N → Fin t → ℕ) (fs : Fin N → (Fin n → Bool) → ZMod p)
    (hws : ∀ i, ComputesZMod P (ws i) (fs i)) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + N * B2 t ∧
      ComputesZMod P' outW (fun x => ∑ i : Fin N, fs i x) := by
  have haux : ∀ r (hr : r ≤ N),
      ∃ (P' : NandProg n) (accW : Fin t → ℕ),
        P'.Extends P ∧ P'.size ≤ P.size + r * B2 t ∧
        ComputesZMod P' accW (fun x => ∑ i : Fin N, if i.val < r then fs i x else 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P, constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P, by omega, ?_⟩
      simpa using computesZMod_const P wF hwF (0 : ZMod p)
    | succ r ih =>
      intro hr
      obtain ⟨P0, acc0, h0ext, h0sz, hacc0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin N := ⟨r, hr⟩
      obtain ⟨P1, acc1, h1ext, h1sz, hacc1⟩ :=
        exists_addFieldBin hp P0 hacc0 ((hws i₀).mono h0ext) (· + ·)
      refine ⟨P1, acc1, h1ext.trans h0ext, by rw [Nat.succ_mul]; omega, hacc1.1, fun x j => ?_⟩
      rw [hacc1.2 x j]
      congr 1
      dsimp only
      have hsum : (∑ i : Fin N, if i.val < r then fs i x else 0) + fs i₀ x =
          ∑ i : Fin N, if i.val < r + 1 then fs i x else 0 := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi0_lt : i₀.val < r + 1 := by dsimp only [i₀]; omega
        rw [if_pos hi0_lt, add_comm]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi0_nlt : ¬ i₀.val < r := by dsimp only [i₀]; omega
        rw [if_neg hi0_nlt, zero_add]
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i.val ≠ r := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        by_cases hlt : i.val < r
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      rw [hsum]
  obtain ⟨P', outW, hExt, hsz, hout⟩ := haux N le_rfl
  refine ⟨P', outW, hExt, hsz, hout.1, fun x j => ?_⟩
  rw [hout.2 x j]
  congr 1
  simp

/-- Select from `N` field wire bundles using a one-hot / first-true selector `pick : Fin N → ℕ`:
computes the last-scanned `i` with `pick i = true` (which for a unique `i₀` equals `vals i₀`,
and `0` if all `pick i = false`), using `≤ N * B2 t` gates! -/
theorem exists_addOneHotSelect {n p t : ℕ} (P : NandProg n)
    (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (N : ℕ) (pickW : Fin N → ℕ) (pickF : Fin N → (Fin n → Bool) → Bool)
    (hpick : ∀ i, ComputesBool P (pickW i) (pickF i))
    (valW : Fin N → Fin t → ℕ) (valF : Fin N → (Fin n → Bool) → ZMod p)
    (hval : ∀ i, ComputesZMod P (valW i) (valF i))
    (hunique : ∀ x (i₁ i₂ : Fin N), pickF i₁ x = true → pickF i₂ x = true → i₁ = i₂) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + N * B2 t ∧
      ComputesZMod P' outW (fun x =>
        match (List.finRange N).find? (fun i => pickF i x) with
        | some i => valF i x
        | none => 0) := by
  have haux : ∀ r (hr : r ≤ N),
      ∃ (P' : NandProg n) (accW : Fin t → ℕ),
        P'.Extends P ∧ P'.size ≤ P.size + r * B2 t ∧
        ComputesZMod P' accW (fun x =>
          match ((List.finRange N).take r).find? (fun i => pickF i x) with
          | some i => valF i x
          | none => 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P, constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P, by omega, ?_⟩
      simpa using computesZMod_const P wF hwF (0 : ZMod p)
    | succ r ih =>
      intro hr
      obtain ⟨P0, acc0, h0ext, h0sz, hacc0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin N := ⟨r, hr⟩
      obtain ⟨P1, acc1, h1ext, h1sz, hacc1⟩ :=
        exists_addFieldMux P0 ((hpick i₀).mono h0ext) hacc0 ((hval i₀).mono h0ext)
      refine ⟨P1, acc1, h1ext.trans h0ext, by rw [Nat.succ_mul]; omega, hacc1.1, fun x j => ?_⟩
      rw [hacc1.2 x j]
      congr 1
      dsimp only
      have htake : (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [i₀] := by
        have hlen : r < (List.finRange N).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]
        simp [i₀]
      rw [htake, List.find?_append]
      cases hprev : ((List.finRange N).take r).find? (fun i => pickF i x) with
      | none =>
        simp only [Option.none_or, List.find?_singleton]
        cases hp : pickF i₀ x <;> simp
      | some i₁ =>
        simp only [Option.some_or]
        have hi₁_true : pickF i₁ x = true := List.find?_some (p := fun i => pickF i x) hprev
        have hi₁_mem : i₁ ∈ (List.finRange N).take r := List.mem_of_find?_eq_some hprev
        have hi₁_lt : i₁.val < r := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hi₁_mem
          simp only [List.length_take, List.length_finRange] at hidx
          simp only [List.getElem_take, List.getElem_finRange]
          change idx < r; omega
        have hi₀_false : pickF i₀ x = false := by
          cases hp : pickF i₀ x
          · rfl
          · have heq := hunique x i₁ i₀ hi₁_true hp
            have : i₁.val = r := congrArg Fin.val heq
            omega
        simp [hi₀_false]
  obtain ⟨P', outW, hExt, hsz, hout⟩ := haux N le_rfl
  refine ⟨P', outW, hExt, hsz, hout.1, fun x j => ?_⟩
  rw [hout.2 x j]
  have htake : (List.finRange N).take N = List.finRange N := by
    rw [List.take_of_length_le (by simp)]
  rw [htake]

/-- Build a one-hot `firstTrue` wire array (`pick i = true` iff `i` is the first index with `cond i = true`)
plus a `found` wire (`any cond`), using `≤ 4 * N * B2 t` gates. -/
theorem exists_addFirstOneHot {n : ℕ} (t : ℕ) (P : NandProg n)
    (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (N : ℕ) (condW : Fin N → ℕ) (condF : Fin N → (Fin n → Bool) → Bool)
    (hcond : ∀ i, ComputesBool P (condW i) (condF i)) :
    ∃ (P' : NandProg n) (pickW : Fin N → ℕ) (foundW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 4 * N * B2 t ∧
      (∀ i, ComputesBool P' (pickW i) (fun x =>
        match (List.finRange N).find? (fun j => condF j x) with
        | some j => decide (i = j)
        | none => false)) ∧
      ComputesBool P' foundW (fun x => ((List.finRange N).find? (fun j => condF j x)).isSome) := by
  have haux : ∀ r (hr : r ≤ N),
      ∃ (P' : NandProg n) (pickW : Fin N → ℕ) (foundW : ℕ),
        P'.Extends P ∧ P'.size ≤ P.size + 4 * r * B2 t ∧
        (∀ i : Fin N, i.val < r → ComputesBool P' (pickW i) (fun x =>
          match (List.finRange N).find? (fun j => condF j x) with
          | some j => decide (i = j)
          | none => false)) ∧
        ComputesBool P' foundW (fun x => (((List.finRange N).take r).find? (fun j => condF j x)).isSome) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P, fun _ => wF, wF, NandProg.Extends.refl P, by omega, fun _ h => by omega, ?_⟩
      simpa using hwF
    | succ r ih =>
      intro hr
      obtain ⟨P0, pick0, found0, h0ext, h0sz, hpick0, hfound0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin N := ⟨r, hr⟩
      -- `cand := !found0 && cond i₀`, `found1 := found0 || cond i₀`
      obtain ⟨P1, candW, h1ext, h1sz, hcand⟩ :=
        exists_addBoolBin t P0 hfound0 ((hcond i₀).mono h0ext) (fun f c => !f && c)
      obtain ⟨P2, found1, h2ext, h2sz, hfound1⟩ :=
        exists_addBoolBin t P1 (hfound0.mono h1ext) ((hcond i₀).mono (h1ext.trans h0ext)) (· || ·)
      let pick1 : Fin N → ℕ := fun i => if i.val = r then candW else pick0 i
      refine ⟨P2, pick1, found1, h2ext.trans (h1ext.trans h0ext), ?_, ?_, ?_⟩
      · have : 4 * (r + 1) * B2 t = 4 * r * B2 t + 4 * B2 t := by ring
        omega
      · intro i hi
        dsimp only [pick1]
        by_cases hieq : i.val = r
        · rw [if_pos hieq]
          have hie : i = i₀ := Fin.ext hieq
          rw [hie]
          refine ⟨le_trans hcand.1 (by have := h2ext.1; omega), fun x => ?_⟩
          rw [h2ext.2 x candW hcand.1, hcand.2 x]
          dsimp only
          have hsplit : List.finRange N = (List.finRange N).take r ++ i₀ :: (List.finRange N).drop (r + 1) := by
            have hlen : r < (List.finRange N).length := by simp; omega
            have hdrop := List.drop_eq_getElem_cons hlen
            have hget : (List.finRange N)[r]'hlen = i₀ := by simp [i₀]
            have h1 := List.take_append_drop r (List.finRange N)
            rw [hdrop, hget] at h1
            exact h1.symm
          conv_rhs => rw [hsplit, List.find?_append]
          cases hprev : ((List.finRange N).take r).find? (fun j => condF j x) with
          | none =>
            simp only [Option.isSome_none, Bool.not_false, Bool.true_and, Option.none_or, List.find?_cons]
            cases hc : condF i₀ x <;> simp
            · cases htail : ((List.finRange N).drop (r + 1)).find? (fun j => condF j x) with
              | none => rfl
              | some j =>
                have hjmem := List.mem_of_find?_eq_some htail
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hjmem
                simp only [List.length_drop, List.length_finRange] at hidx
                simp only [List.getElem_drop, List.getElem_finRange]
                have hne : i₀ ≠ ⟨r + 1 + idx, by omega⟩ := fun heq => by
                  have := congrArg Fin.val heq; dsimp only [i₀] at this; omega
                simp only [Fin.cast_mk]
                exact decide_eq_false hne
          | some j =>
            simp only [Option.isSome_some, Bool.not_true, Bool.false_and, Option.some_or]
            have hjmem := List.mem_of_find?_eq_some hprev
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hjmem
            simp only [List.length_take, List.length_finRange] at hidx
            simp only [List.getElem_take, List.getElem_finRange]
            have hne : i₀ ≠ ⟨idx, by omega⟩ := fun heq => by
              have := congrArg Fin.val heq; dsimp only [i₀] at this; omega
            simp only [Fin.cast_mk]
            exact (decide_eq_false hne).symm
        · rw [if_neg hieq]
          exact (hpick0 i (by omega)).mono (h2ext.trans h1ext)
      · refine ⟨hfound1.1, fun x => ?_⟩
        rw [hfound1.2 x]
        dsimp only
        have htake : (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [i₀] := by
          have hlen : r < (List.finRange N).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlen]; simp [i₀]
        rw [htake, List.find?_append]
        cases h1 : ((List.finRange N).take r).find? (fun j => condF j x) <;> cases h2 : condF i₀ x <;> simp [h2]
  obtain ⟨P', pickW, foundW, hExt, hsz, hpick, hfound⟩ := haux N le_rfl
  have htake : (List.finRange N).take N = List.finRange N := by rw [List.take_of_length_le (by simp)]
  exact ⟨P', pickW, foundW, hExt, hsz, fun i => hpick i i.isLt, by simpa [htake] using hfound⟩

/- ### 4. Compiling Oblivious Gauss–Jordan (`gjKernel`) into `NandProg n` -/

/-- Wire representation of `GJState p (p + 1) (ZMod p)` using one-hot pivot row indicators. -/
structure GJWires (p t : ℕ) where
  matW : Fin p → Fin (p + 1) → Fin t → ℕ
  usedW : Fin p → ℕ
  isPivW : Fin (p + 1) → ℕ
  pivOneHotW : Fin (p + 1) → Fin p → ℕ

def ComputesGJState {n p t : ℕ} (P : NandProg n) (W : GJWires p t)
    (stF : (Fin n → Bool) → GJState p (p + 1) (ZMod p)) : Prop :=
  (∀ i j, ComputesZMod P (W.matW i j) (fun x => (stF x).mat i j)) ∧
  (∀ i, ComputesBool P (W.usedW i) (fun x => (stF x).used i)) ∧
  (∀ c, ComputesBool P (W.isPivW c) (fun x => (stF x).isPivotCol c)) ∧
  (∀ c i, ComputesBool P (W.pivOneHotW c i) (fun x =>
    (stF x).isPivotCol c && decide ((stF x).pivRow c = i)))

/-- Compile one `gjStep` on column `c₀` into `NandProg n` using `≤ 12 * p * (p + 1) * B2 t` gates. -/
theorem exists_addGJStep {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t) (hp1 : 1 ≤ p)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (W : GJWires p t) (stF : (Fin n → Bool) → GJState p (p + 1) (ZMod p))
    (hW : ComputesGJState P W stF) (c₀ : Fin (p + 1)) :
    ∃ (P' : NandProg n) (W' : GJWires p t),
      P'.Extends P ∧ P'.size ≤ P.size + 12 * p * (p + 1) * B2 t ∧
      ComputesGJState P' W' (fun x => gjStep (stF x) c₀) := by
  -- Step 1: Compute `cand i = !used i && (mat i c₀ ≠ 0)` for all `i : Fin p` (`≤ 2 * p * B2 t`)
  have hcand_all : ∀ r (hr : r ≤ p),
      ∃ (P1 : NandProg n) (candW : Fin p → ℕ),
        P1.Extends P ∧ P1.size ≤ P.size + 2 * r * B2 t ∧
        ∀ i : Fin p, i.val < r →
          ComputesBool P1 (candW i) (fun x => !(stF x).used i && decide ((stF x).mat i c₀ ≠ 0)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P, fun _ => wF, NandProg.Extends.refl P, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, cw0, h0ext, h0sz, hcw0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin p := ⟨r, hr⟩
      obtain ⟨P1, nzW, h1ext, h1sz, hnz⟩ :=
        exists_addFieldTest hp P0 ((hW.1 i₀ c₀).mono h0ext) (fun a => decide (a ≠ 0))
      obtain ⟨P2, cW, h2ext, h2sz, hc⟩ :=
        exists_addBoolBin t P1 ((hW.2.1 i₀).mono (h1ext.trans h0ext)) hnz (fun u b => !u && b)
      let cw1 : Fin p → ℕ := fun i => if i.val = r then cW else cw0 i
      refine ⟨P2, cw1, h2ext.trans (h1ext.trans h0ext), ?_, fun i hi => ?_⟩
      · have : 2 * (r + 1) * B2 t = 2 * r * B2 t + 2 * B2 t := by ring
        omega
      dsimp only [cw1]
      by_cases hieq : i.val = r
      · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hc
      · rw [if_neg hieq]; exact (hcw0 i (by omega)).mono (h2ext.trans h1ext)
  obtain ⟨P1, candW, h1ext, h1sz, hcand⟩ := hcand_all p le_rfl
  -- Step 2: `firstOneHot` over `candW` gives `pickW` (unique pivot row) and `foundW` (`≤ 4 * p * B2 t`)
  obtain ⟨P2, pickW, foundW, h2ext, h2sz, hpick, hfound⟩ :=
    exists_addFirstOneHot t P1 wF (hwF.mono h1ext) p candW _ (fun i => hcand i i.isLt)
  have h21ext := h2ext.trans h1ext
  -- Step 3: Select `pivVal = mat i₀ c₀`, invert to `invPiv`, and compute `rowPiv j = invPiv * mat i₀ j` (`≤ (2 * p + 2) * (p + 1) * B2 t`? Even tighter: `(p + 1) * (p + 1) * B2 t`)
  have hpick_uniq : ∀ x (i₁ i₂ : Fin p),
      (match (List.finRange p).find? (fun j => !(stF x).used j && decide ((stF x).mat j c₀ ≠ 0)) with
       | some j => decide (i₁ = j) | none => false) = true →
      (match (List.finRange p).find? (fun j => !(stF x).used j && decide ((stF x).mat j c₀ ≠ 0)) with
       | some j => decide (i₂ = j) | none => false) = true → i₁ = i₂ := by
    intro x i₁ i₂ h1 h2
    cases hf : (List.finRange p).find? (fun j => !(stF x).used j && decide ((stF x).mat j c₀ ≠ 0)) with
    | none => rw [hf] at h1; exact (Bool.false_ne_true h1).elim
    | some j =>
      rw [hf] at h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
  have hpick_find : ∀ x,
      (List.finRange p).find? (fun i =>
        match (List.finRange p).find? (fun j => !(stF x).used j && decide ((stF x).mat j c₀ ≠ 0)) with
        | some j => decide (i = j) | none => false) =
      findPivotRow (stF x) c₀ := by
    intro x
    dsimp only [findPivotRow]
    cases hf : (List.finRange p).find? (fun j => !(stF x).used j && decide ((stF x).mat j c₀ ≠ 0)) with
    | none => simp
    | some j =>
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp, (List.finRange p).take j.val, (List.finRange p).drop (j.val + 1), ?_, ?_⟩
      · have hlen : j.val < (List.finRange p).length := by simp
        have hdrop := List.drop_eq_getElem_cons hlen
        have hget : (List.finRange p)[j.val]'hlen = j := by simp
        have h1 := List.take_append_drop j.val (List.finRange p)
        rw [hdrop, hget] at h1
        exact h1.symm
      · intro i hi
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hi
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange]
        have hne : (⟨idx, by omega⟩ : Fin p) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [hne]
  obtain ⟨P3, pivValW, h3ext, h3sz, hpivVal⟩ :=
    exists_addOneHotSelect P2 wF (hwF.mono h21ext) p pickW _ hpick
      (fun i => W.matW i c₀) (fun i x => (stF x).mat i c₀) (fun i => (hW.1 i c₀).mono h21ext) hpick_uniq
  obtain ⟨P4, invPivW, h4ext, h4sz, hinvPiv⟩ :=
    exists_addFieldUn hp P3 hpivVal (fun a => a⁻¹)
  have h42ext := h4ext.trans h3ext
  have h40ext := h42ext.trans h21ext
  -- Compute `rowPivW j` for `j : Fin (p + 1)` (`≤ (p + 1) * (p + 1) * B2 t`)
  have hrowPiv_all : ∀ r (hr : r ≤ p + 1),
      ∃ (P5 : NandProg n) (rpW : Fin (p + 1) → Fin t → ℕ),
        P5.Extends P4 ∧ P5.size ≤ P4.size + r * (p + 1) * B2 t ∧
        ∀ j : Fin (p + 1), j.val < r →
          ComputesZMod P5 (rpW j) (fun x =>
            match findPivotRow (stF x) c₀ with
            | some i₀ => ((stF x).mat i₀ c₀)⁻¹ * (stF x).mat i₀ j
            | none => 0) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P4, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P4, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, rp0, h0ext, h0sz, hrp0⟩ := ih (Nat.le_of_succ_le hr)
      let j₀ : Fin (p + 1) := ⟨r, hr⟩
      obtain ⟨P_sel, selW, hsext, hssz, hsel⟩ :=
        exists_addOneHotSelect P0 wF (hwF.mono (h0ext.trans h40ext)) p pickW _
          (fun i => (hpick i).mono (h0ext.trans h42ext))
          (fun i => W.matW i j₀) (fun i x => (stF x).mat i j₀)
          (fun i => (hW.1 i j₀).mono (h0ext.trans h40ext)) hpick_uniq
      obtain ⟨P_mul, mulW, hmext, hmsz, hmul⟩ :=
        exists_addFieldBin hp P_sel (hinvPiv.mono (hsext.trans h0ext)) hsel (· * ·)
      let rp1 : Fin (p + 1) → Fin t → ℕ := fun j => if j.val = r then mulW else rp0 j
      refine ⟨P_mul, rp1, hmext.trans (hsext.trans h0ext), ?_, fun j hj => ?_⟩
      · have : (r + 1) * (p + 1) * B2 t = r * (p + 1) * B2 t + (p * B2 t + B2 t) := by ring
        omega
      · dsimp only [rp1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq, show j = j₀ from Fin.ext hjeq]
          refine ⟨hmul.1, fun x b => ?_⟩
          rw [hmul.2 x b]
          dsimp only
          rw [hpick_find x]
          cases findPivotRow (stF x) c₀ <;> simp
        · rw [if_neg hjeq]; exact (hrp0 j (by omega)).mono (hmext.trans hsext)
  obtain ⟨P5, rowPivW, h5ext, h5sz, hrowPiv⟩ := hrowPiv_all (p + 1) le_rfl
  have h50ext := h5ext.trans h40ext
  -- Step 4: Update `matW` (`p × (p + 1)` entries, 4 ops each = `≤ 4 * p * (p + 1) * B2 t`)
  have hmat_all : ∀ r (hr : r ≤ p * (p + 1)),
      ∃ (P6 : NandProg n) (mW : Fin p → Fin (p + 1) → Fin t → ℕ),
        P6.Extends P5 ∧ P6.size ≤ P5.size + 4 * r * B2 t ∧
        ∀ (i : Fin p) (j : Fin (p + 1)), i.val * (p + 1) + j.val < r →
          ComputesZMod P6 (mW i j) (fun x => (gjStep (stF x) c₀).mat i j) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P5, fun _ _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P5, by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, m0, h0ext, h0sz, hm0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin p := ⟨r / (p + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let j₀ : Fin (p + 1) := ⟨r % (p + 1), Nat.mod_lt r (by omega)⟩
      have h0ext5 := h0ext.trans h50ext
      obtain ⟨Pa, prodW, haext, hasz, hprod⟩ :=
        exists_addFieldBin hp P0 ((hW.1 i₀ c₀).mono h0ext5) ((hrowPiv j₀ j₀.isLt).mono h0ext) (· * ·)
      obtain ⟨Pb, subW, hbext, hbsz, hsub⟩ :=
        exists_addFieldBin hp Pa ((hW.1 i₀ j₀).mono (haext.trans h0ext5)) hprod (· - ·)
      obtain ⟨Pc, fndW, hcext, hcsz, hfnd⟩ :=
        exists_addFieldMux Pb ((hfound.mono (hbext.trans (haext.trans (h0ext.trans (h5ext.trans h42ext))))))
          ((hW.1 i₀ j₀).mono (hbext.trans (haext.trans h0ext5))) hsub
      obtain ⟨Pd, finW, hdext, hdsz, hfin⟩ :=
        exists_addFieldMux Pc ((hpick i₀).mono (hcext.trans (hbext.trans (haext.trans (h0ext.trans (h5ext.trans h42ext))))))
          hfnd ((hrowPiv j₀ j₀.isLt).mono (hcext.trans (hbext.trans (haext.trans h0ext))))
      let m1 : Fin p → Fin (p + 1) → Fin t → ℕ :=
        fun i j => if i = i₀ ∧ j = j₀ then finW else m0 i j
      refine ⟨Pd, m1, hdext.trans (hcext.trans (hbext.trans (haext.trans h0ext))), ?_, fun i j hij => ?_⟩
      · have : 4 * (r + 1) * B2 t = 4 * r * B2 t + 4 * B2 t := by ring
        omega
      · dsimp only [m1]
        by_cases hcur : i = i₀ ∧ j = j₀
        · rw [if_pos hcur, hcur.1, hcur.2]
          refine ⟨hfin.1, fun x b => ?_⟩
          rw [hfin.2 x b]
          congr 1
          dsimp only [gjStep, findPivotRow]
          cases hfind : (List.finRange p).find? (fun k => !(stF x).used k && decide ((stF x).mat k c₀ ≠ 0)) with
          | none => simp
          | some pRow =>
            simp only [Option.isSome_some, ↓reduceIte]
            by_cases hi : i₀ = pRow
            · subst hi; simp
            · simp [hi]
        · rw [if_neg hcur]
          have hlt : i.val * (p + 1) + j.val < r := by
            by_contra hge
            have heq : i.val * (p + 1) + j.val = r := by omega
            have hi_eq : i = i₀ := Fin.ext (by
              dsimp only [i₀]
              have hdiv : (i.val * (p + 1) + j.val) / (p + 1) = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              rw [← heq, hdiv])
            have hj_eq : j = j₀ := Fin.ext (by
              dsimp only [j₀]
              have hmod : (i.val * (p + 1) + j.val) % (p + 1) = j.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              rw [← heq, hmod])
            exact hcur ⟨hi_eq, hj_eq⟩
          exact (hm0 i j hlt).mono (hdext.trans (hcext.trans (hbext.trans haext)))
  obtain ⟨P6, matW', h6ext, h6sz, hmat'⟩ := hmat_all (p * (p + 1)) le_rfl
  have h60ext := h6ext.trans h50ext
  have h62ext := h6ext.trans (h5ext.trans h42ext)
  -- Step 5: Update `usedW` (`≤ p * B2 t`), `isPivW` (`≤ B2 t`), and `pivOneHotW` (wiring only — 0 gates!)
  have hused_all : ∀ r (hr : r ≤ p),
      ∃ (P7 : NandProg n) (uW : Fin p → ℕ),
        P7.Extends P6 ∧ P7.size ≤ P6.size + r * B2 t ∧
        ∀ i : Fin p, i.val < r → ComputesBool P7 (uW i) (fun x => (gjStep (stF x) c₀).used i) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P6, fun _ => wF, NandProg.Extends.refl P6, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, u0, h0ext, h0sz, hu0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin p := ⟨r, hr⟩
      obtain ⟨P1, uw, h1ext, h1sz, huw⟩ :=
        exists_addBoolBin t P0 ((hpick i₀).mono (h0ext.trans h62ext))
          ((hW.2.1 i₀).mono (h0ext.trans h60ext)) (· || ·)
      let u1 : Fin p → ℕ := fun i => if i.val = r then uw else u0 i
      refine ⟨P1, u1, h1ext.trans h0ext, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
      dsimp only [u1]
      by_cases hieq : i.val = r
      · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
        refine ⟨huw.1, fun x => ?_⟩
        rw [huw.2 x]
        dsimp only [gjStep, findPivotRow]
        cases (List.finRange p).find? (fun k => !(stF x).used k && decide ((stF x).mat k c₀ ≠ 0)) with
        | none => simp
        | some pRow => by_cases hi : i₀ = pRow <;> simp [hi]
      · rw [if_neg hieq]; exact (hu0 i (by omega)).mono h1ext
  obtain ⟨P7, usedW', h7ext, h7sz, hused'⟩ := hused_all p le_rfl
  obtain ⟨P8, isPivC0W, h8ext, h8sz, hisPivC0⟩ :=
    exists_addBoolBin t P7 (hfound.mono (h7ext.trans h62ext))
      ((hW.2.2.1 c₀).mono (h7ext.trans h60ext)) (· || ·)
  have h87ext := h8ext.trans h7ext
  have h80ext := h87ext.trans h60ext
  have h82ext := h87ext.trans h62ext
  let isPivW' : Fin (p + 1) → ℕ := fun c => if c = c₀ then isPivC0W else W.isPivW c
  -- For `pivOneHotW' c₀ i`: if `found` then `pickW i` else `W.pivOneHotW c₀ i` (Wait: `pickW i` is ALREADY `false` when `!found`, so `pickW i || W.pivOneHotW c₀ i` when `c = c₀`! Wait: if `c₀` was already a pivot col and `found`, we want `pickW i`, so 1 bool mux `if found then pick i else old`! Since `gjRun` only calls `gjStep` once per column, we can just do `p` bool ops for `c₀`!)
  have hpoh_all : ∀ r (hr : r ≤ p),
      ∃ (P9 : NandProg n) (pohW : Fin p → ℕ),
        P9.Extends P8 ∧ P9.size ≤ P8.size + 2 * r * B2 t ∧
        ∀ i : Fin p, i.val < r →
          ComputesBool P9 (pohW i) (fun x =>
            (gjStep (stF x) c₀).isPivotCol c₀ && decide ((gjStep (stF x) c₀).pivRow c₀ = i)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P8, fun _ => wF, NandProg.Extends.refl P8, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, poh0, h0ext, h0sz, hpoh0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin p := ⟨r, hr⟩
      -- `if found then pick i₀ else old_poh c₀ i₀`:
      -- `(!found && old) || pick i₀` (since `pick i₀ = true → found = true`!)
      obtain ⟨Pa, notFndOldW, haext, hasz, hnotFndOld⟩ :=
        exists_addBoolBin t P0 (hfound.mono (h0ext.trans h82ext))
          ((hW.2.2.2 c₀ i₀).mono (h0ext.trans h80ext)) (fun f old => !f && old)
      obtain ⟨Pb, outW, hbext, hbsz, hout⟩ :=
        exists_addBoolBin t Pa ((hpick i₀).mono (haext.trans (h0ext.trans h82ext))) hnotFndOld (· || ·)
      let poh1 : Fin p → ℕ := fun i => if i.val = r then outW else poh0 i
      refine ⟨Pb, poh1, hbext.trans (haext.trans h0ext), ?_, fun i hi => ?_⟩
      · have : 2 * (r + 1) * B2 t = 2 * r * B2 t + 2 * B2 t := by ring
        omega
      · dsimp only [poh1]
        by_cases hieq : i.val = r
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
          refine ⟨hout.1, fun x => ?_⟩
          rw [hout.2 x]
          dsimp only [gjStep, findPivotRow]
          have hopt : ∀ o : Option (Fin p),
              ((match o with | some j => decide (i₀ = j) | none => false) ||
               (!o.isSome && ((stF x).isPivotCol c₀ && decide ((stF x).pivRow c₀ = i₀)))) =
              ((match o with
                | none => stF x
                | some pRow =>
                  { mat := fun i j => if i = pRow then ((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j
                      else (stF x).mat i j - (stF x).mat i c₀ * (((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j)
                    used := fun i => if i = pRow then true else (stF x).used i
                    isPivotCol := fun j => if j = c₀ then true else (stF x).isPivotCol j
                    pivRow := fun j => if j = c₀ then pRow else (stF x).pivRow j }).isPivotCol c₀ &&
               decide ((match o with
                | none => stF x
                | some pRow =>
                  { mat := fun i j => if i = pRow then ((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j
                      else (stF x).mat i j - (stF x).mat i c₀ * (((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j)
                    used := fun i => if i = pRow then true else (stF x).used i
                    isPivotCol := fun j => if j = c₀ then true else (stF x).isPivotCol j
                    pivRow := fun j => if j = c₀ then pRow else (stF x).pivRow j }).pivRow c₀ = i₀)) := by
            intro o; cases o with
            | none => simp
            | some pRow => by_cases hi : i₀ = pRow <;> simp [hi, Ne.symm]
          exact hopt ((List.finRange p).find? (fun k => !(stF x).used k && decide ((stF x).mat k c₀ ≠ 0)))
        · rw [if_neg hieq]; exact (hpoh0 i (by omega)).mono (hbext.trans haext)
  obtain ⟨P9, pohC0W, h9ext, h9sz, hpohC0⟩ := hpoh_all p le_rfl
  let pivOneHotW' : Fin (p + 1) → Fin p → ℕ := fun c i => if c = c₀ then pohC0W i else W.pivOneHotW c i
  have h90ext := h9ext.trans h80ext
  refine ⟨P9, ⟨matW', usedW', isPivW', pivOneHotW'⟩, h90ext, ?_, ?_, ?_, ?_, ?_⟩
  · -- Total gates: `2p + 4p + p + 1 + (p+1)^2 + 4p(p+1) + p + 1 + 2p ≤ 12 * p * (p + 1)`
    have hcalc : 2 * p * B2 t + 4 * p * B2 t + p * B2 t + B2 t + (p + 1) * (p + 1) * B2 t +
        4 * (p * (p + 1)) * B2 t + p * B2 t + B2 t + 2 * p * B2 t ≤ 12 * p * (p + 1) * B2 t := by
      have hcoef : 2 * p + 4 * p + p + 1 + (p + 1) * (p + 1) + 4 * (p * (p + 1)) + p + 1 + 2 * p ≤
          12 * p * (p + 1) := by
        have h1 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
        have h2 : 4 * (p * (p + 1)) = 4 * (p * p) + 4 * p := by ring
        have h3 : 12 * p * (p + 1) = 12 * (p * p) + 12 * p := by ring
        have hp2 : 1 ≤ p * p := by nlinarith
        nlinarith
      have hlhs : 2 * p * B2 t + 4 * p * B2 t + p * B2 t + B2 t + (p + 1) * (p + 1) * B2 t +
          4 * (p * (p + 1)) * B2 t + p * B2 t + B2 t + 2 * p * B2 t =
          (2 * p + 4 * p + p + 1 + (p + 1) * (p + 1) + 4 * (p * (p + 1)) + p + 1 + 2 * p) * B2 t := by ring
      rw [hlhs]
      exact Nat.mul_le_mul_right (B2 t) hcoef
    omega
  · intro i j
    have hij : i.val * (p + 1) + j.val < p * (p + 1) := by
      have : (i.val + 1) * (p + 1) ≤ p * (p + 1) := Nat.mul_le_mul_right (p + 1) i.isLt
      have : (i.val + 1) * (p + 1) = i.val * (p + 1) + (p + 1) := by ring
      omega
    exact (hmat' i j hij).mono (h9ext.trans h87ext)
  · intro i; exact (hused' i i.isLt).mono (h9ext.trans h8ext)
  · intro c
    dsimp only [isPivW']
    by_cases hc : c = c₀
    · rw [if_pos hc, hc]
      refine ⟨le_trans hisPivC0.1 (by have := h9ext.1; omega), fun x => ?_⟩
      rw [h9ext.2 x isPivC0W hisPivC0.1, hisPivC0.2 x]
      dsimp only [gjStep, findPivotRow]
      cases (List.finRange p).find? (fun k => !(stF x).used k && decide ((stF x).mat k c₀ ≠ 0)) <;> simp
    · rw [if_neg hc]
      refine ⟨le_trans (hW.2.2.1 c).1 (by have := h90ext.1; omega), fun x => ?_⟩
      rw [h90ext.2 x (W.isPivW c) (hW.2.2.1 c).1, (hW.2.2.1 c).2 x]
      dsimp only [gjStep]
      have hopt : ∀ o : Option (Fin p),
          (stF x).isPivotCol c =
          (match o with
           | none => stF x
           | some pRow =>
             { mat := fun i j => if i = pRow then ((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j
                 else (stF x).mat i j - (stF x).mat i c₀ * (((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j)
               used := fun i => if i = pRow then true else (stF x).used i
               isPivotCol := fun j => if j = c₀ then true else (stF x).isPivotCol j
               pivRow := fun j => if j = c₀ then pRow else (stF x).pivRow j }).isPivotCol c := by
        intro o; cases o <;> simp [hc]
      exact hopt (findPivotRow (stF x) c₀)
  · intro c i
    dsimp only [pivOneHotW']
    by_cases hc : c = c₀
    · rw [if_pos hc, hc]; exact hpohC0 i i.isLt
    · rw [if_neg hc]
      refine ⟨le_trans (hW.2.2.2 c i).1 (by have := h90ext.1; omega), fun x => ?_⟩
      rw [h90ext.2 x (W.pivOneHotW c i) (hW.2.2.2 c i).1, (hW.2.2.2 c i).2 x]
      dsimp only [gjStep]
      have hopt : ∀ o : Option (Fin p),
          ((stF x).isPivotCol c && decide ((stF x).pivRow c = i)) =
          ((match o with
            | none => stF x
            | some pRow =>
              { mat := fun i j => if i = pRow then ((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j
                  else (stF x).mat i j - (stF x).mat i c₀ * (((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j)
                used := fun i => if i = pRow then true else (stF x).used i
                isPivotCol := fun j => if j = c₀ then true else (stF x).isPivotCol j
                pivRow := fun j => if j = c₀ then pRow else (stF x).pivRow j }).isPivotCol c &&
           decide ((match o with
            | none => stF x
            | some pRow =>
              { mat := fun i j => if i = pRow then ((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j
                  else (stF x).mat i j - (stF x).mat i c₀ * (((stF x).mat pRow c₀)⁻¹ * (stF x).mat pRow j)
                used := fun i => if i = pRow then true else (stF x).used i
                isPivotCol := fun j => if j = c₀ then true else (stF x).isPivotCol j
                pivRow := fun j => if j = c₀ then pRow else (stF x).pivRow j }).pivRow c = i)) := by
        intro o; cases o <;> simp [hc]
      exact hopt (findPivotRow (stF x) c₀)

/-- Compile the entire `gjKernel hp A` on a `p × (p + 1)` matrix into `NandProg n` using
`≤ 18 * p * (p + 1) ^ 2 * B2 t` gates! -/
theorem exists_addGJKernel {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t) (hp0 : 0 < p)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (AW : Fin p → Fin (p + 1) → Fin t → ℕ) (AF : (Fin n → Bool) → Fin p → Fin (p + 1) → ZMod p)
    (hA : ∀ i j, ComputesZMod P (AW i j) (fun x => AF x i j)) :
    ∃ (P' : NandProg n) (qW : Fin (p + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 18 * p * (p + 1) ^ 2 * B2 t ∧
      ∀ j : Fin (p + 1), ComputesZMod P' (qW j) (fun x => gjKernel hp0 (AF x) j) := by
  -- Run `gjRun` for `r = 0 .. p + 1`
  have hrun : ∀ r (hr : r ≤ p + 1),
      ∃ (Pr : NandProg n) (Wr : GJWires p t),
        Pr.Extends P ∧ Pr.size ≤ P.size + r * (12 * p * (p + 1) * B2 t) ∧
        ComputesGJState Pr Wr (fun x => gjRun hp0 (AF x) r hr) := by
    intro r
    induction r with
    | zero =>
      intro _
      let W0 : GJWires p t := ⟨AW, fun _ => wF, fun _ => wF, fun _ _ => wF⟩
      refine ⟨P, W0, NandProg.Extends.refl P, by omega, hA, fun _ => hwF, fun _ => hwF, fun _ _ => ?_⟩
      simpa [gjRun, gjInit] using hwF
    | succ r ih =>
      intro hr
      obtain ⟨P0, W0, h0ext, h0sz, hW0⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨P1, W1, h1ext, h1sz, hW1⟩ :=
        exists_addGJStep hp hp0 P0 wF (hwF.mono h0ext) W0 _ hW0 ⟨r, hr⟩
      refine ⟨P1, W1, h1ext.trans h0ext, ?_, hW1⟩
      have : (r + 1) * (12 * p * (p + 1) * B2 t) = r * (12 * p * (p + 1) * B2 t) + 12 * p * (p + 1) * B2 t := by ring
      omega
  obtain ⟨P1, W1, h1ext, h1sz, hW1⟩ := hrun (p + 1) le_rfl
  set stF := fun x => gjRun hp0 (AF x) (p + 1) le_rfl
  -- Find first non-pivot column `cStar` as one-hot `pickColW`
  have hnotPiv_all : ∀ r (hr : r ≤ p + 1),
      ∃ (Pa : NandProg n) (npW : Fin (p + 1) → ℕ),
        Pa.Extends P1 ∧ Pa.size ≤ P1.size + r * B2 t ∧
        ∀ c : Fin (p + 1), c.val < r → ComputesBool Pa (npW c) (fun x => !(stF x).isPivotCol c) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P1, fun _ => wF, NandProg.Extends.refl P1, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, np0, h0ext, h0sz, hnp0⟩ := ih (Nat.le_of_succ_le hr)
      let c₀ : Fin (p + 1) := ⟨r, hr⟩
      obtain ⟨Pa, wNot, haext, hasz, hnot⟩ :=
        exists_addBoolBin t P0 ((hW1.2.2.1 c₀).mono h0ext) (hwF.mono (h0ext.trans h1ext)) (fun b _ => !b)
      let np1 : Fin (p + 1) → ℕ := fun c => if c.val = r then wNot else np0 c
      refine ⟨Pa, np1, haext.trans h0ext, by rw [Nat.succ_mul]; omega, fun c hc => ?_⟩
      dsimp only [np1]
      by_cases hceq : c.val = r
      · rw [if_pos hceq, show c = c₀ from Fin.ext hceq]; exact hnot
      · rw [if_neg hceq]; exact (hnp0 c (by omega)).mono haext
  obtain ⟨P2, notPivW, h2ext, h2sz, hnotPiv⟩ := hnotPiv_all (p + 1) le_rfl
  obtain ⟨P3, pickColW, foundColW, h3ext, h3sz, hpickCol, hfoundCol⟩ :=
    exists_addFirstOneHot t P2 wF (hwF.mono (h2ext.trans h1ext)) (p + 1) notPivW _ (fun c => hnotPiv c c.isLt)
  have h31ext := h3ext.trans h2ext
  have h30ext := h31ext.trans h1ext
  -- `cStarOneHot c := if foundCol then pickCol c else decide (c = 0)` matches `decide (c = cStar)` unconditionally!
  let cStarF : (Fin n → Bool) → Fin (p + 1) := fun x =>
    ((List.finRange (p + 1)).find? (fun c => !(stF x).isPivotCol c)).getD ⟨0, by omega⟩
  obtain ⟨P3b, c0W, h3bext, h3bsz, hc0⟩ :=
    exists_addBoolBin t P3 hfoundCol (hpickCol ⟨0, by omega⟩) (fun f p0 => if f then p0 else true)
  let cStarW : Fin (p + 1) → ℕ := fun c => if c.val = 0 then c0W else pickColW c
  have hcStar : ∀ c : Fin (p + 1), ComputesBool P3b (cStarW c) (fun x => decide (c = cStarF x)) := by
    intro c
    dsimp only [cStarW]
    by_cases hc0z : c.val = 0
    · rw [if_pos hc0z]
      have hce : c = ⟨0, by omega⟩ := Fin.ext hc0z
      rw [hce]
      refine ⟨hc0.1, fun x => ?_⟩
      rw [hc0.2 x]
      dsimp only [cStarF]
      have hopt : ∀ o : Option (Fin (p + 1)),
          (if o.isSome then (match o with | some j => decide ((⟨0, by omega⟩ : Fin (p + 1)) = j) | none => false) else true) =
          decide ((⟨0, by omega⟩ : Fin (p + 1)) = o.getD ⟨0, by omega⟩) := by
        intro o; cases o <;> simp
      convert hopt ((List.finRange (p + 1)).find? (fun j => !(stF x).isPivotCol j))
      cases (List.finRange (p + 1)).find? (fun j => !(stF x).isPivotCol j) <;> rfl
    · rw [if_neg hc0z]
      refine ⟨le_trans (hpickCol c).1 (by have := h3bext.1; omega), fun x => ?_⟩
      rw [h3bext.2 x (pickColW c) (hpickCol c).1, (hpickCol c).2 x]
      have hne : c ≠ ⟨0, by omega⟩ := fun h => hc0z (congrArg Fin.val h)
      have hopt : ∀ o : Option (Fin (p + 1)),
          (match o with | some j => decide (c = j) | none => false) =
          decide (c = o.getD ⟨0, by omega⟩) := by
        intro o
        cases o with
        | none => exact (decide_eq_false hne).symm
        | some j => rfl
      dsimp only [cStarF]
      convert hopt ((List.finRange (p + 1)).find? (fun j => !(stF x).isPivotCol j))
      cases (List.finRange (p + 1)).find? (fun j => !(stF x).isPivotCol j) <;> rfl
  have h3b1ext := h3bext.trans h31ext
  have h3b0ext := h3bext.trans h30ext
  -- Extract column `cStar` of `st.mat`: `colStarW i = st.mat i (cStarF x)` (`≤ p * (p + 1) * B2 t`)
  have hcStar_uniq : ∀ x (c₁ c₂ : Fin (p + 1)),
      decide (c₁ = cStarF x) = true → decide (c₂ = cStarF x) = true → c₁ = c₂ := by
    intro x c₁ c₂ h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    exact h1.trans h2.symm
  have hcStar_find : ∀ x,
      (List.finRange (p + 1)).find? (fun c => decide (c = cStarF x)) = some (cStarF x) := by
    intro x
    rw [List.find?_eq_some_iff_append]
    let cs := cStarF x
    refine ⟨by simp, (List.finRange (p + 1)).take cs.val, (List.finRange (p + 1)).drop (cs.val + 1), ?_, ?_⟩
    · have hlen : cs.val < (List.finRange (p + 1)).length := by rw [List.length_finRange]; exact cs.isLt
      have hdrop := List.drop_eq_getElem_cons hlen
      have hget : (List.finRange (p + 1))[cs.val]'hlen = cs := by simp
      have h1 := List.take_append_drop cs.val (List.finRange (p + 1))
      rw [hdrop, hget] at h1
      exact h1.symm
    · intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_take, List.length_finRange] at hidx
      simp only [List.getElem_take, List.getElem_finRange]
      have hne : (⟨idx, by omega⟩ : Fin (p + 1)) ≠ cs := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [Fin.cast_mk, Bool.not_eq_true']
      exact decide_eq_false hne
  have hcolStar_all : ∀ r (hr : r ≤ p),
      ∃ (P4 : NandProg n) (csW : Fin p → Fin t → ℕ),
        P4.Extends P3b ∧ P4.size ≤ P3b.size + r * (p + 1) * B2 t ∧
        ∀ i : Fin p, i.val < r → ComputesZMod P4 (csW i) (fun x => (stF x).mat i (cStarF x)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P3b, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P3b, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, cs0, h0ext, h0sz, hcs0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin p := ⟨r, hr⟩
      obtain ⟨Pa, selW, haext, hasz, hsel⟩ :=
        exists_addOneHotSelect P0 wF (hwF.mono (h0ext.trans h3b0ext)) (p + 1) cStarW _
          (fun c => (hcStar c).mono h0ext)
          (fun c => W1.matW i₀ c) (fun c x => (stF x).mat i₀ c)
          (fun c => (hW1.1 i₀ c).mono (h0ext.trans h3b1ext)) hcStar_uniq
      let cs1 : Fin p → Fin t → ℕ := fun i => if i.val = r then selW else cs0 i
      refine ⟨Pa, cs1, haext.trans h0ext, ?_, fun i hi => ?_⟩
      · have : (r + 1) * (p + 1) * B2 t = r * (p + 1) * B2 t + (p + 1) * B2 t := by ring
        omega
      · dsimp only [cs1]
        by_cases hieq : i.val = r
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
          refine ⟨hsel.1, fun x b => ?_⟩
          rw [hsel.2 x b]
          dsimp only
          rw [hcStar_find x]
        · rw [if_neg hieq]; exact (hcs0 i (by omega)).mono haext
  obtain ⟨P4, colStarW, h4ext, h4sz, hcolStar⟩ := hcolStar_all p le_rfl
  have h41ext := h4ext.trans h3b1ext
  have h40ext := h4ext.trans h3b0ext
  -- Assemble `qW j = gjKernel hp0 (AF x) j` for each `j : Fin (p + 1)` (`≤ (p + 1) * (p + 3) * B2 t`)
  have hq_all : ∀ r (hr : r ≤ p + 1),
      ∃ (P5 : NandProg n) (qW : Fin (p + 1) → Fin t → ℕ),
        P5.Extends P4 ∧ P5.size ≤ P4.size + r * (p + 3) * B2 t ∧
        ∀ j : Fin (p + 1), j.val < r → ComputesZMod P5 (qW j) (fun x => gjKernel hp0 (AF x) j) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P4, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P4, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, q0, h0ext, h0sz, hq0⟩ := ih (Nat.le_of_succ_le hr)
      let j₀ : Fin (p + 1) := ⟨r, hr⟩
      have hpoh_uniq : ∀ x (i₁ i₂ : Fin p),
          ((stF x).isPivotCol j₀ && decide ((stF x).pivRow j₀ = i₁)) = true →
          ((stF x).isPivotCol j₀ && decide ((stF x).pivRow j₀ = i₂)) = true → i₁ = i₂ := by
        intro x i₁ i₂ h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        exact h1.2.symm.trans h2.2
      obtain ⟨Pa, entryW, haext, hasz, hentry⟩ :=
        exists_addOneHotSelect P0 wF (hwF.mono (h0ext.trans h40ext)) p (W1.pivOneHotW j₀) _
          (fun i => (hW1.2.2.2 j₀ i).mono (h0ext.trans h41ext))
          colStarW (fun i x => (stF x).mat i (cStarF x))
          (fun i => (hcolStar i i.isLt).mono h0ext) hpoh_uniq
      obtain ⟨Pb, negW, hbext, hbsz, hneg⟩ := exists_addFieldUn hp Pa hentry (fun a => -a)
      obtain ⟨Pc, pivOrZeroW, hcext, hcsz, hpivOrZero⟩ :=
        exists_addFieldMux Pb ((hW1.2.2.1 j₀).mono (hbext.trans (haext.trans (h0ext.trans h41ext))))
          (computesZMod_const Pb wF (hwF.mono (hbext.trans (haext.trans (h0ext.trans h40ext)))) (0 : ZMod p))
          hneg
      obtain ⟨Pd, finW, hdext, hdsz, hfin⟩ :=
        exists_addFieldMux Pc ((hcStar j₀).mono (hcext.trans (hbext.trans (haext.trans (h0ext.trans h4ext)))))
          hpivOrZero
          (computesZMod_const Pc wF (hwF.mono (hcext.trans (hbext.trans (haext.trans (h0ext.trans h40ext))))) (1 : ZMod p))
      let q1 : Fin (p + 1) → Fin t → ℕ := fun j => if j.val = r then finW else q0 j
      refine ⟨Pd, q1, hdext.trans (hcext.trans (hbext.trans (haext.trans h0ext))), ?_, fun j hj => ?_⟩
      · have : (r + 1) * (p + 3) * B2 t = r * (p + 3) * B2 t + (p * B2 t + B2 t + B2 t + B2 t) := by ring
        omega
      · dsimp only [q1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq, show j = j₀ from Fin.ext hjeq]
          refine ⟨hfin.1, fun x b => ?_⟩
          rw [hfin.2 x b]
          congr 1
          dsimp only [gjKernel]
          change (if decide (j₀ = cStarF x) then 1 else if (stF x).isPivotCol j₀ then _ else 0) =
            if j₀ = cStarF x then 1 else if (stF x).isPivotCol j₀ then -((stF x).mat ((stF x).pivRow j₀) (cStarF x)) else 0
          by_cases hjs : j₀ = cStarF x
          · simp [hjs]
          · simp only [hjs, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hjp : (stF x).isPivotCol j₀ with
            | false => simp
            | true =>
              simp only [↓reduceIte, Bool.true_and]
              have hfind_piv : (List.finRange p).find? (fun i => decide ((stF x).pivRow j₀ = i)) =
                  some ((stF x).pivRow j₀) := by
                rw [List.find?_eq_some_iff_append]
                let pr := (stF x).pivRow j₀
                refine ⟨by simp, (List.finRange p).take pr.val, (List.finRange p).drop (pr.val + 1), ?_, ?_⟩
                · have hlen : pr.val < (List.finRange p).length := by rw [List.length_finRange]; exact pr.isLt
                  have hdrop := List.drop_eq_getElem_cons hlen
                  have hget : (List.finRange p)[pr.val]'hlen = pr := by simp
                  have h1 := List.take_append_drop pr.val (List.finRange p)
                  rw [hdrop, hget] at h1
                  exact h1.symm
                · intro i hi
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hi
                  simp only [List.length_take, List.length_finRange] at hidx
                  simp only [List.getElem_take, List.getElem_finRange]
                  have hne : pr ≠ ⟨idx, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp only at this; omega
                  simp only [Fin.cast_mk, Bool.not_eq_true']
                  exact decide_eq_false hne
              rw [hfind_piv]
        · rw [if_neg hjeq]; exact (hq0 j (by omega)).mono (hdext.trans (hcext.trans (hbext.trans haext)))
  obtain ⟨P5, qW, h5ext, h5sz, hq⟩ := hq_all (p + 1) le_rfl
  refine ⟨P5, qW, h5ext.trans h40ext, ?_, fun j => hq j j.isLt⟩
  -- Total gate bound: `(p+1)*12*p*(p+1) + (p+1) + 4*(p+1) + 1 + p*(p+1) + (p+1)*(p+3) ≤ 18 * p * (p + 1)^2`
  have hcoef : (p + 1) * (12 * p * (p + 1)) + (p + 1) + 4 * (p + 1) + 1 + p * (p + 1) +
      (p + 1) * (p + 3) ≤ 18 * p * (p + 1) ^ 2 := by
    have h1 : 1 ≤ p := hp0
    nlinarith
  have hsum_eq : (p + 1) * (12 * p * (p + 1) * B2 t) + (p + 1) * B2 t + 4 * (p + 1) * B2 t + B2 t +
      p * (p + 1) * B2 t + (p + 1) * (p + 3) * B2 t =
      ((p + 1) * (12 * p * (p + 1)) + (p + 1) + 4 * (p + 1) + 1 + p * (p + 1) +
        (p + 1) * (p + 3)) * B2 t := by ring
  have hmul_le := Nat.mul_le_mul_right (B2 t) hcoef
  omega

/- ### 5. Compiling Shifted Hensel Lifting (`shiftUnivar`, `shiftBiv`, `truncEvalBiv`, `henselDecode`) -/

/-- Compute powers `(f x) ^ k` for `k : Fin (N + 1)` using `≤ N * B2 t` gates. -/
theorem exists_addPowers {n p t : ℕ} [NeZero p] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (N : ℕ) (w : Fin t → ℕ) (f : (Fin n → Bool) → ZMod p) (hw : ComputesZMod P w f) :
    ∃ (P' : NandProg n) (powW : Fin (N + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + N * B2 t ∧
      ∀ k : Fin (N + 1), ComputesZMod P' (powW k) (fun x => (f x) ^ k.val) := by
  have haux : ∀ r (hr : r ≤ N),
      ∃ (Pr : NandProg n) (pw : Fin (N + 1) → Fin t → ℕ),
        Pr.Extends P ∧ Pr.size ≤ P.size + r * B2 t ∧
        ∀ k : Fin (N + 1), k.val ≤ r → ComputesZMod Pr (pw k) (fun x => (f x) ^ k.val) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P, fun _ => constZModWires t wF (1 : ZMod p), NandProg.Extends.refl P, by omega, fun k hk => ?_⟩
      have hk0 : k.val = 0 := by omega
      rw [hk0]
      simpa using computesZMod_const P wF hwF (1 : ZMod p)
    | succ r ih =>
      intro hr
      obtain ⟨P0, pw0, h0ext, h0sz, hpw0⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨P1, nextW, h1ext, h1sz, hnext⟩ :=
        exists_addFieldBin hp P0 (hpw0 ⟨r, by omega⟩ le_rfl) (hw.mono h0ext) (· * ·)
      let pw1 : Fin (N + 1) → Fin t → ℕ := fun k => if k.val = r + 1 then nextW else pw0 k
      refine ⟨P1, pw1, h1ext.trans h0ext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
      dsimp only [pw1]
      by_cases hkeq : k.val = r + 1
      · rw [if_pos hkeq, hkeq]
        refine ⟨hnext.1, fun x b => ?_⟩
        rw [hnext.2 x b]
        dsimp only
        rw [pow_succ]
      · rw [if_neg hkeq]
        exact (hpw0 k (by omega)).mono h1ext
  obtain ⟨P', powW, hExt, hsz, hpow⟩ := haux N le_rfl
  exact ⟨P', powW, hExt, hsz, fun k => hpow k (Nat.le_of_lt_succ k.isLt)⟩

/-- Compile `shiftUnivar D aF lamF` using `≤ 4 * (D + 1) ^ 2 * B2 t` gates. -/
theorem exists_addShiftUnivar {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (D : ℕ) (aW : Fin (D + 1) → Fin t → ℕ) (aF : (Fin n → Bool) → Fin (D + 1) → ZMod p)
    (ha : ∀ i, ComputesZMod P (aW i) (fun x => aF x i))
    (lamW : Fin t → ℕ) (lamF : (Fin n → Bool) → ZMod p) (hlam : ComputesZMod P lamW lamF) :
    ∃ (P' : NandProg n) (outW : Fin (D + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 4 * (D + 1) ^ 2 * B2 t ∧
      ∀ k : Fin (D + 1), ComputesZMod P' (outW k) (fun x => shiftUnivar D (aF x) (lamF x) k) := by
  obtain ⟨P1, powW, h1ext, h1sz, hpow⟩ := exists_addPowers hp P wF hwF D lamW lamF hlam
  have hall : ∀ r (hr : r ≤ D + 1),
      ∃ (Pr : NandProg n) (oW : Fin (D + 1) → Fin t → ℕ),
        Pr.Extends P1 ∧ Pr.size ≤ P1.size + r * (3 * (D + 1) * B2 t) ∧
        ∀ k : Fin (D + 1), k.val < r → ComputesZMod Pr (oW k) (fun x => shiftUnivar D (aF x) (lamF x) k) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P1, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P1, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, o0, h0ext, h0sz, ho0⟩ := ih (Nat.le_of_succ_le hr)
      let k₀ : Fin (D + 1) := ⟨r, hr⟩
      have hterms : ∀ m (hm : m ≤ D + 1),
          ∃ (Pm : NandProg n) (tW : Fin (D + 1) → Fin t → ℕ),
            Pm.Extends P0 ∧ Pm.size ≤ P0.size + m * (2 * B2 t) ∧
            ∀ i : Fin (D + 1), i.val < m →
              ComputesZMod Pm (tW i) (fun x =>
                if k₀.val ≤ i.val then aF x i * (Nat.choose i.val k₀.val : ZMod p) * (lamF x) ^ (i.val - k₀.val) else 0) := by
        intro m
        induction m with
        | zero =>
          intro _; exact ⟨P0, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P0, by omega, fun _ h => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Pa, tw0, haext, hasz, htw0⟩ := ihm (Nat.le_of_succ_le hm)
          let i₀ : Fin (D + 1) := ⟨m, hm⟩
          by_cases hki : k₀.val ≤ i₀.val
          · obtain ⟨Pb, cW, hbext, hbsz, hc⟩ :=
              exists_addFieldUn hp Pa ((ha i₀).mono (haext.trans (h0ext.trans h1ext)))
                (fun z => z * (Nat.choose i₀.val k₀.val : ZMod p))
            obtain ⟨Pc, prodW, hcext, hcsz, hprod⟩ :=
              exists_addFieldBin hp Pb hc
                ((hpow ⟨i₀.val - k₀.val, by omega⟩).mono (hbext.trans (haext.trans h0ext))) (· * ·)
            let tw1 : Fin (D + 1) → Fin t → ℕ := fun i => if i.val = m then prodW else tw0 i
            refine ⟨Pc, tw1, hcext.trans (hbext.trans haext), ?_, fun i hi => ?_⟩
            · have : (m + 1) * (2 * B2 t) = m * (2 * B2 t) + 2 * B2 t := by ring
              omega
            · dsimp only [tw1]
              by_cases hieq : i.val = m
              · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
                refine ⟨hprod.1, fun x b => ?_⟩
                rw [hprod.2 x b]; dsimp only; rw [if_pos hki]
              · rw [if_neg hieq]; exact (htw0 i (by omega)).mono (hcext.trans hbext)
          · let tw1 : Fin (D + 1) → Fin t → ℕ := fun i => if i.val = m then constZModWires t wF (0 : ZMod p) else tw0 i
            refine ⟨Pa, tw1, haext, ?_, fun i hi => ?_⟩
            · have : (m + 1) * (2 * B2 t) = m * (2 * B2 t) + 2 * B2 t := by ring
              omega
            · dsimp only [tw1]
              by_cases hieq : i.val = m
              · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
                have hconst := computesZMod_const (t := t) Pa wF (hwF.mono (haext.trans (h0ext.trans h1ext))) (0 : ZMod p)
                refine ⟨hconst.1, fun x b => ?_⟩
                rw [hconst.2 x b]; dsimp only; rw [if_neg hki]
              · rw [if_neg hieq]; exact htw0 i (by omega)
      obtain ⟨P_t, tW, htext, htsz, ht⟩ := hterms (D + 1) le_rfl
      obtain ⟨P_s, sW, hsext, hssz, hs⟩ :=
        exists_addFieldSum hp P_t wF (hwF.mono (htext.trans (h0ext.trans h1ext))) (D + 1) tW _ (fun i => ht i i.isLt)
      let o1 : Fin (D + 1) → Fin t → ℕ := fun k => if k.val = r then sW else o0 k
      refine ⟨P_s, o1, hsext.trans (htext.trans h0ext), ?_, fun k hk => ?_⟩
      · have : (r + 1) * (3 * (D + 1) * B2 t) = r * (3 * (D + 1) * B2 t) + ((D + 1) * (2 * B2 t) + (D + 1) * B2 t) := by ring
        omega
      · dsimp only [o1]
        by_cases hkeq : k.val = r
        · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]; exact hs
        · rw [if_neg hkeq]; exact (ho0 k (by omega)).mono (hsext.trans htext)
  obtain ⟨P2, outW, h2ext, h2sz, hout⟩ := hall (D + 1) le_rfl
  refine ⟨P2, outW, h2ext.trans h1ext, ?_, fun k => hout k k.isLt⟩
  have hcoef : D + (D + 1) * (3 * (D + 1)) ≤ 4 * (D + 1) ^ 2 := by nlinarith
  have heq : D * B2 t + (D + 1) * (3 * (D + 1) * B2 t) = (D + (D + 1) * (3 * (D + 1))) * B2 t := by ring
  have hmul := Nat.mul_le_mul_right (B2 t) hcoef
  omega

/-- Compile `shiftBiv D ℓ qF lamF y0F` using `≤ 4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) * B2 t` gates. -/
theorem exists_addShiftBiv {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (D ℓ : ℕ) (qW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ)
    (qF : (Fin n → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p)
    (hq : ∀ i j, ComputesZMod P (qW i j) (fun x => qF x i j))
    (lamW y0W : Fin t → ℕ) (lamF y0F : (Fin n → Bool) → ZMod p)
    (hlam : ComputesZMod P lamW lamF) (hy0 : ComputesZMod P y0W y0F) :
    ∃ (P' : NandProg n) (qtW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) * B2 t ∧
      ∀ i j, ComputesZMod P' (qtW i j) (fun x => shiftBiv D ℓ (qF x) (lamF x) (y0F x) i j) := by
  let qTF : (Fin n → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p :=
    fun x i j => shiftUnivar D (fun u => qF x u j) (lamF x) i
  have hstep1 : ∀ r (hr : r ≤ ℓ + 1),
      ∃ (P1 : NandProg n) (qTW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ),
        P1.Extends P ∧ P1.size ≤ P.size + r * (4 * (D + 1) ^ 2 * B2 t) ∧
        ∀ (i : Fin (D + 1)) (j : Fin (ℓ + 1)), j.val < r → ComputesZMod P1 (qTW i j) (fun x => qTF x i j) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P, fun _ _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P, by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, qT0, h0ext, h0sz, hqT0⟩ := ih (Nat.le_of_succ_le hr)
      let j₀ : Fin (ℓ + 1) := ⟨r, hr⟩
      obtain ⟨Pa, colW, haext, hasz, hcol⟩ :=
        exists_addShiftUnivar hp P0 wF (hwF.mono h0ext) D (fun i => qW i j₀) (fun x i => qF x i j₀)
          (fun i => (hq i j₀).mono h0ext) lamW lamF (hlam.mono h0ext)
      let qT1 : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ := fun i j => if j.val = r then colW i else qT0 i j
      refine ⟨Pa, qT1, haext.trans h0ext, ?_, fun i j hj => ?_⟩
      · have : (r + 1) * (4 * (D + 1) ^ 2 * B2 t) = r * (4 * (D + 1) ^ 2 * B2 t) + 4 * (D + 1) ^ 2 * B2 t := by ring
        omega
      · dsimp only [qT1]
        by_cases hjeq : j.val = r
        · rw [if_pos hjeq, show j = j₀ from Fin.ext hjeq]; exact hcol i
        · rw [if_neg hjeq]; exact (hqT0 i j (by omega)).mono haext
  obtain ⟨P1, qTW, h1ext, h1sz, hqT⟩ := hstep1 (ℓ + 1) le_rfl
  have hstep2 : ∀ r (hr : r ≤ D + 1),
      ∃ (P2 : NandProg n) (qtW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ),
        P2.Extends P1 ∧ P2.size ≤ P1.size + r * (4 * (ℓ + 1) ^ 2 * B2 t) ∧
        ∀ (i : Fin (D + 1)) (j : Fin (ℓ + 1)), i.val < r →
          ComputesZMod P2 (qtW i j) (fun x => shiftBiv D ℓ (qF x) (lamF x) (y0F x) i j) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P1, fun _ _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P1, by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, qt0, h0ext, h0sz, hqt0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin (D + 1) := ⟨r, hr⟩
      obtain ⟨Pa, rowW, haext, hasz, hrow⟩ :=
        exists_addShiftUnivar hp P0 wF (hwF.mono (h0ext.trans h1ext)) ℓ (fun j => qTW i₀ j) (fun x j => qTF x i₀ j)
          (fun j => (hqT i₀ j j.isLt).mono h0ext) y0W y0F (hy0.mono (h0ext.trans h1ext))
      let qt1 : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ := fun i j => if i.val = r then rowW j else qt0 i j
      refine ⟨Pa, qt1, haext.trans h0ext, ?_, fun i j hi => ?_⟩
      · have : (r + 1) * (4 * (ℓ + 1) ^ 2 * B2 t) = r * (4 * (ℓ + 1) ^ 2 * B2 t) + 4 * (ℓ + 1) ^ 2 * B2 t := by ring
        omega
      · dsimp only [qt1]
        by_cases hieq : i.val = r
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hrow j
        · rw [if_neg hieq]; exact (hqt0 i j (by omega)).mono haext
  obtain ⟨P2, qtW, h2ext, h2sz, hqt⟩ := hstep2 (D + 1) le_rfl
  refine ⟨P2, qtW, h2ext.trans h1ext, ?_, fun i j => hqt i j i.isLt⟩
  have hsum : (ℓ + 1) * (4 * (D + 1) ^ 2 * B2 t) + (D + 1) * (4 * (ℓ + 1) ^ 2 * B2 t) =
      4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) * B2 t := by ring
  omega

/-- Compile `truncMul d aF bF` using `≤ 2 * (d + 1) ^ 2 * B2 t` gates. -/
theorem exists_addTruncMul {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (d : ℕ) (aW bW : Fin (d + 1) → Fin t → ℕ)
    (aF bF : (Fin n → Bool) → Fin (d + 1) → ZMod p)
    (ha : ∀ i, ComputesZMod P (aW i) (fun x => aF x i))
    (hb : ∀ i, ComputesZMod P (bW i) (fun x => bF x i)) :
    ∃ (P' : NandProg n) (outW : Fin (d + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 2 * (d + 1) ^ 2 * B2 t ∧
      ∀ k : Fin (d + 1), ComputesZMod P' (outW k) (fun x => truncMul d (aF x) (bF x) k) := by
  have hall : ∀ r (hr : r ≤ d + 1),
      ∃ (Pr : NandProg n) (oW : Fin (d + 1) → Fin t → ℕ),
        Pr.Extends P ∧ Pr.size ≤ P.size + r * (2 * (d + 1) * B2 t) ∧
        ∀ k : Fin (d + 1), k.val < r → ComputesZMod Pr (oW k) (fun x => truncMul d (aF x) (bF x) k) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, o0, h0ext, h0sz, ho0⟩ := ih (Nat.le_of_succ_le hr)
      let k₀ : Fin (d + 1) := ⟨r, hr⟩
      have hterms : ∀ m (hm : m ≤ d + 1),
          ∃ (Pm : NandProg n) (tW : Fin (d + 1) → Fin t → ℕ),
            Pm.Extends P0 ∧ Pm.size ≤ P0.size + m * B2 t ∧
            ∀ i : Fin (d + 1), i.val < m →
              ComputesZMod Pm (tW i) (fun x =>
                if hi : i.val ≤ k₀.val then aF x i * bF x ⟨k₀.val - i.val, by omega⟩ else 0) := by
        intro m
        induction m with
        | zero =>
          intro _; exact ⟨P0, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P0, by omega, fun _ h => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Pa, tw0, haext, hasz, htw0⟩ := ihm (Nat.le_of_succ_le hm)
          let i₀ : Fin (d + 1) := ⟨m, hm⟩
          by_cases hik : i₀.val ≤ k₀.val
          · obtain ⟨Pb, prodW, hbext, hbsz, hprod⟩ :=
              exists_addFieldBin hp Pa ((ha i₀).mono (haext.trans h0ext))
                ((hb ⟨k₀.val - i₀.val, by omega⟩).mono (haext.trans h0ext)) (· * ·)
            let tw1 : Fin (d + 1) → Fin t → ℕ := fun i => if i.val = m then prodW else tw0 i
            refine ⟨Pb, tw1, hbext.trans haext, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
            dsimp only [tw1]
            by_cases hieq : i.val = m
            · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
              refine ⟨hprod.1, fun x b => ?_⟩
              rw [hprod.2 x b]; dsimp only; rw [dif_pos hik]
            · rw [if_neg hieq]; exact (htw0 i (by omega)).mono hbext
          · let tw1 : Fin (d + 1) → Fin t → ℕ := fun i => if i.val = m then constZModWires t wF (0 : ZMod p) else tw0 i
            refine ⟨Pa, tw1, haext, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
            dsimp only [tw1]
            by_cases hieq : i.val = m
            · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
              have hconst := computesZMod_const (t := t) Pa wF (hwF.mono (haext.trans h0ext)) (0 : ZMod p)
              refine ⟨hconst.1, fun x b => ?_⟩
              rw [hconst.2 x b]; dsimp only; rw [dif_neg hik]
            · rw [if_neg hieq]; exact htw0 i (by omega)
      obtain ⟨P_t, tW, htext, htsz, ht⟩ := hterms (d + 1) le_rfl
      obtain ⟨P_s, sW, hsext, hssz, hs⟩ :=
        exists_addFieldSum hp P_t wF (hwF.mono (htext.trans h0ext)) (d + 1) tW _ (fun i => ht i i.isLt)
      let o1 : Fin (d + 1) → Fin t → ℕ := fun k => if k.val = r then sW else o0 k
      refine ⟨P_s, o1, hsext.trans (htext.trans h0ext), ?_, fun k hk => ?_⟩
      · have : (r + 1) * (2 * (d + 1) * B2 t) = r * (2 * (d + 1) * B2 t) + ((d + 1) * B2 t + (d + 1) * B2 t) := by ring
        omega
      · dsimp only [o1]
        by_cases hkeq : k.val = r
        · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]; exact hs
        · rw [if_neg hkeq]; exact (ho0 k (by omega)).mono (hsext.trans htext)
  obtain ⟨P', outW, hExt, hsz, hout⟩ := hall (d + 1) le_rfl
  refine ⟨P', outW, hExt, ?_, fun k => hout k k.isLt⟩
  have heq : (d + 1) * (2 * (d + 1) * B2 t) = 2 * (d + 1) ^ 2 * B2 t := by ring
  omega

/-- Compile `truncEvalBiv D ℓ d rF hF` using `≤ 3 * (ℓ + 1) * (d + 1) ^ 2 * B2 t` gates. -/
theorem exists_addTruncEvalBiv {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (D ℓ d : ℕ) (rW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ)
    (rF : (Fin n → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p)
    (hr : ∀ i j, ComputesZMod P (rW i j) (fun x => rF x i j))
    (hW : Fin (d + 1) → Fin t → ℕ) (hF : (Fin n → Bool) → Fin (d + 1) → ZMod p)
    (hh : ∀ k, ComputesZMod P (hW k) (fun x => hF x k)) :
    ∃ (P' : NandProg n) (outW : Fin (d + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 3 * (ℓ + 1) * (d + 1) ^ 2 * B2 t ∧
      ∀ k : Fin (d + 1), ComputesZMod P' (outW k) (fun x => truncEvalBiv D ℓ d (rF x) (hF x) k) := by
  have hfold : ∀ (l : List (Fin (ℓ + 1))) (Pa : NandProg n)
      (haext : Pa.Extends P)
      (accW : Fin (d + 1) → Fin t → ℕ) (accF : (Fin n → Bool) → Fin (d + 1) → ZMod p)
      (hacc : ∀ k, ComputesZMod Pa (accW k) (fun x => accF x k)),
      ∃ (Pb : NandProg n) (outW : Fin (d + 1) → Fin t → ℕ),
        Pb.Extends Pa ∧ Pb.size ≤ Pa.size + l.length * (3 * (d + 1) ^ 2 * B2 t) ∧
        ∀ k : Fin (d + 1), ComputesZMod Pb (outW k) (fun x =>
          (l.foldl (fun a j =>
            let prod := truncMul d a (hF x)
            fun u => prod u + if hu : u.val ≤ D then rF x ⟨u.val, by omega⟩ j else 0) (accF x)) k) := by
    intro l
    induction l with
    | nil =>
      intro Pa _ accW accF hacc
      exact ⟨Pa, accW, NandProg.Extends.refl Pa, by omega, hacc⟩
    | cons j js ih =>
      intro Pa haext accW accF hacc
      obtain ⟨P1, prodW, h1ext, h1sz, hprod⟩ :=
        exists_addTruncMul hp Pa wF (hwF.mono haext) d accW hW accF hF hacc (fun k => (hh k).mono haext)
      have hadd_all : ∀ m (hm : m ≤ d + 1),
          ∃ (P2 : NandProg n) (nxtW : Fin (d + 1) → Fin t → ℕ),
            P2.Extends P1 ∧ P2.size ≤ P1.size + m * B2 t ∧
            ∀ k : Fin (d + 1), k.val < m →
              ComputesZMod P2 (nxtW k) (fun x =>
                truncMul d (accF x) (hF x) k + if hk : k.val ≤ D then rF x ⟨k.val, by omega⟩ j else 0) := by
        intro m
        induction m with
        | zero =>
          intro _; exact ⟨P1, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P1, by omega, fun _ h => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Pc, n0, hcext, hcsz, hn0⟩ := ihm (Nat.le_of_succ_le hm)
          let k₀ : Fin (d + 1) := ⟨m, hm⟩
          by_cases hkD : k₀.val ≤ D
          · obtain ⟨Pd, sumW, hdext, hdsz, hsum⟩ :=
              exists_addFieldBin hp Pc ((hprod k₀).mono hcext)
                ((hr ⟨k₀.val, by omega⟩ j).mono (hcext.trans (h1ext.trans haext))) (· + ·)
            let n1 : Fin (d + 1) → Fin t → ℕ := fun k => if k.val = m then sumW else n0 k
            refine ⟨Pd, n1, hdext.trans hcext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
            dsimp only [n1]
            by_cases hkeq : k.val = m
            · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]
              refine ⟨hsum.1, fun x b => ?_⟩
              rw [hsum.2 x b]; dsimp only; rw [dif_pos hkD]
            · rw [if_neg hkeq]; exact (hn0 k (by omega)).mono hdext
          · let n1 : Fin (d + 1) → Fin t → ℕ := fun k => if k.val = m then prodW k₀ else n0 k
            refine ⟨Pc, n1, hcext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
            dsimp only [n1]
            by_cases hkeq : k.val = m
            · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]
              have hp0 := (hprod k₀).mono hcext
              refine ⟨hp0.1, fun x b => ?_⟩
              rw [hp0.2 x b]; dsimp only; rw [dif_neg hkD, add_zero]
            · rw [if_neg hkeq]; exact hn0 k (by omega)
      obtain ⟨P2, nxtW, h2ext, h2sz, hnxt⟩ := hadd_all (d + 1) le_rfl
      obtain ⟨P3, outW, h3ext, h3sz, hout⟩ :=
        ih P2 (h2ext.trans (h1ext.trans haext)) nxtW
          (fun x k => truncMul d (accF x) (hF x) k + if hk : k.val ≤ D then rF x ⟨k.val, by omega⟩ j else 0)
          (fun k => hnxt k k.isLt)
      refine ⟨P3, outW, h3ext.trans (h2ext.trans h1ext), ?_, fun k => ?_⟩
      · have hle : 2 * (d + 1) ^ 2 + (d + 1) ≤ 3 * (d + 1) ^ 2 := by nlinarith
        have heq1 : 2 * (d + 1) ^ 2 * B2 t + (d + 1) * B2 t = (2 * (d + 1) ^ 2 + (d + 1)) * B2 t := by ring
        have hmul := Nat.mul_le_mul_right (B2 t) hle
        simp only [List.length_cons]
        have heq2 : (js.length + 1) * (3 * (d + 1) ^ 2 * B2 t) =
            js.length * (3 * (d + 1) ^ 2 * B2 t) + 3 * (d + 1) ^ 2 * B2 t := by ring
        omega
      · exact hout k
  obtain ⟨P', outW, hExt, hsz, hout⟩ :=
    hfold (List.finRange (ℓ + 1)).reverse P (NandProg.Extends.refl P)
      (fun _ => constZModWires t wF (0 : ZMod p)) (fun _ _ => 0)
      (fun _ => computesZMod_const P wF hwF (0 : ZMod p))
  refine ⟨P', outW, hExt, ?_, hout⟩
  simp only [List.length_reverse, List.length_finRange] at hsz
  have heq : (ℓ + 1) * (3 * (d + 1) ^ 2 * B2 t) = 3 * (ℓ + 1) * (d + 1) ^ 2 * B2 t := by ring
  omega

/-- Compile a single `henselStep D ℓ d rtF invR01F hF k` using `≤ 5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t` gates. -/
theorem exists_addHenselStep {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (D ℓ d : ℕ) (rtW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ)
    (rtF : (Fin n → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p)
    (hrt : ∀ i j, ComputesZMod P (rtW i j) (fun x => rtF x i j))
    (invW : Fin t → ℕ) (invF : (Fin n → Bool) → ZMod p) (hinv : ComputesZMod P invW invF)
    (hW : Fin (d + 1) → Fin t → ℕ) (hF : (Fin n → Bool) → Fin (d + 1) → ZMod p)
    (hh : ∀ s, ComputesZMod P (hW s) (fun x => hF x s))
    (k : ℕ) :
    ∃ (P' : NandProg n) (outW : Fin (d + 1) → Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t ∧
      ∀ s : Fin (d + 1), ComputesZMod P' (outW s) (fun x => henselStep D ℓ d (rtF x) (invF x) (hF x) k s) := by
  by_cases hk : k ≤ d
  · obtain ⟨P1, evW, h1ext, h1sz, hev⟩ :=
      exists_addTruncEvalBiv hp P wF hwF D ℓ d rtW rtF hrt hW hF hh
    obtain ⟨P2, prodW, h2ext, h2sz, hprod⟩ :=
      exists_addFieldBin hp P1 (hev ⟨k, by omega⟩) (hinv.mono h1ext) (· * ·)
    obtain ⟨P3, negW, h3ext, h3sz, hneg⟩ :=
      exists_addFieldUn hp P2 hprod (fun z => -z)
    let outW : Fin (d + 1) → Fin t → ℕ := fun s => if s.val = k then negW else hW s
    refine ⟨P3, outW, h3ext.trans (h2ext.trans h1ext), ?_, fun s => ?_⟩
    · have h1le : 1 ≤ (ℓ + 1) * (d + 1) ^ 2 := by nlinarith
      have hcoef : 3 * (ℓ + 1) * (d + 1) ^ 2 + 2 ≤ 5 * (ℓ + 1) * (d + 1) ^ 2 := by nlinarith
      have heq : 3 * (ℓ + 1) * (d + 1) ^ 2 * B2 t + B2 t + B2 t =
          (3 * (ℓ + 1) * (d + 1) ^ 2 + 2) * B2 t := by ring
      have hmul := Nat.mul_le_mul_right (B2 t) hcoef
      omega
    · dsimp only [outW]
      by_cases hsk : s.val = k
      · rw [if_pos hsk]
        refine ⟨hneg.1, fun x b => ?_⟩
        rw [hneg.2 x b]; dsimp only [henselStep]; rw [dif_pos hk, if_pos hsk]
      · rw [if_neg hsk]
        have hhs := (hh s).mono (h3ext.trans (h2ext.trans h1ext))
        refine ⟨hhs.1, fun x b => ?_⟩
        rw [hhs.2 x b]; dsimp only [henselStep]; rw [dif_pos hk, if_neg hsk]
  · refine ⟨P, hW, NandProg.Extends.refl P, by omega, fun s => ?_⟩
    refine ⟨(hh s).1, fun x b => ?_⟩
    rw [(hh s).2 x b]; dsimp only [henselStep]; rw [dif_neg hk]

/-- Compile the entire `henselDecode D ℓ d qF lamF y0F` into `NandProg n`! -/
theorem exists_addHenselDecode {n p t : ℕ} [Fact p.Prime] (hp : p ≤ 2 ^ t)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (D ℓ d : ℕ) (qW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ)
    (qF : (Fin n → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p)
    (hq : ∀ i j, ComputesZMod P (qW i j) (fun x => qF x i j))
    (lamW y0W : Fin t → ℕ) (lamF y0F : (Fin n → Bool) → ZMod p)
    (hlam : ComputesZMod P lamW lamF) (hy0 : ComputesZMod P y0W y0F) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧
      P'.size ≤ P.size +
        (7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d * (ℓ + 1) * (d + 1) ^ 2 +
         5 * (ℓ + 1) + 5 * (d + 1)) * B2 t ∧
      ComputesZMod P' outW (fun x => henselDecode D ℓ d (qF x) (lamF x) (y0F x)) := by
  -- Step 1: `qt = shiftBiv D ℓ q lam y0`
  obtain ⟨P1, qtW, h1ext, h1sz, hqt⟩ :=
    exists_addShiftBiv hp P wF hwF D ℓ qW qF hq lamW y0W lamF y0F hlam hy0
  let qtF := fun x => shiftBiv D ℓ (qF x) (lamF x) (y0F x)
  -- Step 2: Find `m0` as one-hot `pickM0W` and `foundM0W`
  have hnz_all : ∀ r (hr : r ≤ ℓ + 1),
      ∃ (Pa : NandProg n) (nzW : Fin (ℓ + 1) → ℕ),
        Pa.Extends P1 ∧ Pa.size ≤ P1.size + r * B2 t ∧
        ∀ j : Fin (ℓ + 1), j.val < r →
          ComputesBool Pa (nzW j) (fun x => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P1, fun _ => wF, NandProg.Extends.refl P1, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, nz0, h0ext, h0sz, hnz0⟩ := ih (Nat.le_of_succ_le hr)
      let j₀ : Fin (ℓ + 1) := ⟨r, hr⟩
      obtain ⟨Pa, w, haext, hasz, hw⟩ :=
        exists_addFieldTest hp P0 ((hqt ⟨0, Nat.zero_lt_succ D⟩ j₀).mono h0ext) (fun a => decide (a ≠ 0))
      let nz1 : Fin (ℓ + 1) → ℕ := fun j => if j.val = r then w else nz0 j
      refine ⟨Pa, nz1, haext.trans h0ext, by rw [Nat.succ_mul]; omega, fun j hj => ?_⟩
      dsimp only [nz1]
      by_cases hjeq : j.val = r
      · rw [if_pos hjeq, show j = j₀ from Fin.ext hjeq]; exact hw
      · rw [if_neg hjeq]; exact (hnz0 j (by omega)).mono haext
  obtain ⟨P2, nzW, h2ext, h2sz, hnz⟩ := hnz_all (ℓ + 1) le_rfl
  obtain ⟨P3, pickM0W, foundM0W, h3ext, h3sz, hpickM0, hfoundM0⟩ :=
    exists_addFirstOneHot t P2 wF (hwF.mono (h2ext.trans h1ext)) (ℓ + 1) nzW _ (fun j => hnz j j.isLt)
  have h31ext := h3ext.trans h2ext
  have h30ext := h31ext.trans h1ext
  -- Step 3: Compute `rt = derivVBiv D ℓ qt (m0 - 1)`
  let m0F : (Fin n → Bool) → ℕ := fun x =>
    match (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
    | some j => j.val
    | none => 1
  set rtF := fun x => derivVBiv D ℓ (qtF x) (m0F x - 1)
  have hpickM0_uniq : ∀ x (k₁ k₂ : Fin (ℓ + 1)),
      (match (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
       | some j => decide (k₁ = j) | none => false) = true →
      (match (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
       | some j => decide (k₂ = j) | none => false) = true → k₁ = k₂ := by
    intro x k₁ k₂ h1 h2
    cases hf : (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
    | none => rw [hf] at h1; exact (Bool.false_ne_true h1).elim
    | some j =>
      rw [hf] at h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
  have hpickM0_find : ∀ x,
      (List.finRange (ℓ + 1)).find? (fun k =>
        match (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
        | some j => decide (k = j) | none => false) =
      (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) := by
    intro x
    cases hf : (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
    | none => simp
    | some j =>
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp, (List.finRange (ℓ + 1)).take j.val, (List.finRange (ℓ + 1)).drop (j.val + 1), ?_, ?_⟩
      · have hlen : j.val < (List.finRange (ℓ + 1)).length := by rw [List.length_finRange]; exact j.isLt
        have hdrop := List.drop_eq_getElem_cons hlen
        have hget : (List.finRange (ℓ + 1))[j.val]'hlen = j := by simp
        have h1 := List.take_append_drop j.val (List.finRange (ℓ + 1))
        rw [hdrop, hget] at h1
        exact h1.symm
      · intro k hk
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hk
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange]
        have hne : (⟨idx, by omega⟩ : Fin (ℓ + 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Fin.cast_mk, Bool.not_eq_true']
        exact decide_eq_false hne
  have hrt_all : ∀ r (hr : r ≤ (D + 1) * (ℓ + 1)),
      ∃ (P4 : NandProg n) (rtW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ),
        P4.Extends P3 ∧ P4.size ≤ P3.size + r * (3 * (ℓ + 1) * B2 t) ∧
        ∀ (i : Fin (D + 1)) (j : Fin (ℓ + 1)), i.val * (ℓ + 1) + j.val < r →
          ComputesZMod P4 (rtW i j) (fun x => rtF x i j) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨P3, fun _ _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P3, by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, rt0, h0ext, h0sz, hrt0⟩ := ih (Nat.le_of_succ_le hr)
      let i₀ : Fin (D + 1) := ⟨r / (ℓ + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let j₀ : Fin (ℓ + 1) := ⟨r % (ℓ + 1), Nat.mod_lt r (by omega)⟩
      have hcand : ∀ m (hm : m ≤ ℓ + 1),
          ∃ (Pm : NandProg n) (cW : Fin (ℓ + 1) → Fin t → ℕ),
            Pm.Extends P0 ∧ Pm.size ≤ P0.size + m * B2 t ∧
            ∀ k : Fin (ℓ + 1), k.val < m →
              ComputesZMod Pm (cW k) (fun x => derivVBiv D ℓ (qtF x) (k.val - 1) i₀ j₀) := by
        intro m
        induction m with
        | zero =>
          intro _; exact ⟨P0, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P0, by omega, fun _ h => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Pa, c0, haext, hasz, hc0⟩ := ihm (Nat.le_of_succ_le hm)
          let k₀ : Fin (ℓ + 1) := ⟨m, hm⟩
          by_cases hjk : j₀.val + (k₀.val - 1) ≤ ℓ
          · obtain ⟨Pb, valW, hbext, hbsz, hval⟩ :=
              exists_addFieldUn hp Pa ((hqt i₀ ⟨j₀.val + (k₀.val - 1), by omega⟩).mono (haext.trans (h0ext.trans h31ext)))
                (fun z => (Nat.descFactorial (j₀.val + (k₀.val - 1)) (k₀.val - 1) : ZMod p) * z)
            let c1 : Fin (ℓ + 1) → Fin t → ℕ := fun k => if k.val = m then valW else c0 k
            refine ⟨Pb, c1, hbext.trans haext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
            dsimp only [c1]
            by_cases hkeq : k.val = m
            · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]
              refine ⟨hval.1, fun x b => ?_⟩
              rw [hval.2 x b]; dsimp only [derivVBiv]; rw [dif_pos hjk]
            · rw [if_neg hkeq]; exact (hc0 k (by omega)).mono hbext
          · let c1 : Fin (ℓ + 1) → Fin t → ℕ := fun k => if k.val = m then constZModWires t wF (0 : ZMod p) else c0 k
            refine ⟨Pa, c1, haext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
            dsimp only [c1]
            by_cases hkeq : k.val = m
            · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]
              have hconst := computesZMod_const (t := t) Pa wF (hwF.mono (haext.trans (h0ext.trans h30ext))) (0 : ZMod p)
              refine ⟨hconst.1, fun x b => ?_⟩
              rw [hconst.2 x b]; dsimp only [derivVBiv]; rw [dif_neg hjk]
            · rw [if_neg hkeq]; exact hc0 k (by omega)
      obtain ⟨Pc, cW, hcext, hcsz, hc⟩ := hcand (ℓ + 1) le_rfl
      obtain ⟨Ps, selW, hsext, hssz, hsel⟩ :=
        exists_addOneHotSelect Pc wF (hwF.mono (hcext.trans (h0ext.trans h30ext))) (ℓ + 1) pickM0W
          (fun k x => match (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) with
            | some j => decide (k = j) | none => false)
          (fun k => by
            convert (hpickM0 k).mono (hcext.trans h0ext)
            rename_i x
            cases (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) <;> rfl)
          cW (fun k x => derivVBiv D ℓ (qtF x) (k.val - 1) i₀ j₀)
          (fun k => hc k k.isLt) hpickM0_uniq
      obtain ⟨Pm, finW, hmext, hmsz, hfin⟩ :=
        exists_addFieldMux Ps (hfoundM0.mono (hsext.trans (hcext.trans h0ext)))
          ((hqt i₀ j₀).mono (hsext.trans (hcext.trans (h0ext.trans h31ext)))) hsel
      let rt1 : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ := fun i j => if i = i₀ ∧ j = j₀ then finW else rt0 i j
      refine ⟨Pm, rt1, hmext.trans (hsext.trans (hcext.trans h0ext)), ?_, fun i j hij => ?_⟩
      · have h1 : (ℓ + 1) + (ℓ + 1) + 1 ≤ 3 * (ℓ + 1) := by omega
        have heq1 : (ℓ + 1) * B2 t + (ℓ + 1) * B2 t + B2 t = ((ℓ + 1) + (ℓ + 1) + 1) * B2 t := by ring
        have hmul := Nat.mul_le_mul_right (B2 t) h1
        have heq2 : (r + 1) * (3 * (ℓ + 1) * B2 t) = r * (3 * (ℓ + 1) * B2 t) + 3 * (ℓ + 1) * B2 t := by ring
        omega
      · dsimp only [rt1]
        by_cases hcur : i = i₀ ∧ j = j₀
        · rw [if_pos hcur, hcur.1, hcur.2]
          refine ⟨hfin.1, fun x b => ?_⟩
          rw [hfin.2 x b]
          congr 1
          dsimp only [rtF, m0F]
          rw [hpickM0_find x]
          have hopt : ∀ o : Option (Fin (ℓ + 1)),
              (if o.isSome then (match o with | some k => derivVBiv D ℓ (qtF x) (k.val - 1) i₀ j₀ | none => 0)
               else qtF x i₀ j₀) =
              derivVBiv D ℓ (qtF x) ((match o with | some j => j.val | none => 1) - 1) i₀ j₀ := by
            intro o
            cases o with
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, derivVBiv,
                Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul]
              rw [dif_pos (Nat.le_of_lt_succ j₀.isLt)]
            | some k => simp
          convert hopt ((List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)))
          cases (List.finRange (ℓ + 1)).find? (fun j => decide (qtF x ⟨0, Nat.zero_lt_succ D⟩ j ≠ 0)) <;> rfl
        · rw [if_neg hcur]
          have hlt : i.val * (ℓ + 1) + j.val < r := by
            by_contra hge
            have heq : i.val * (ℓ + 1) + j.val = r := by omega
            have hi_eq : i = i₀ := Fin.ext (by
              dsimp only [i₀]
              have hdiv : (i.val * (ℓ + 1) + j.val) / (ℓ + 1) = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              rw [← heq, hdiv])
            have hj_eq : j = j₀ := Fin.ext (by
              dsimp only [j₀]
              have hmod : (i.val * (ℓ + 1) + j.val) % (ℓ + 1) = j.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              rw [← heq, hmod])
            exact hcur ⟨hi_eq, hj_eq⟩
          exact (hrt0 i j hlt).mono (hmext.trans (hsext.trans hcext))
  obtain ⟨P4, rtW, h4ext, h4sz, hrt_raw⟩ := hrt_all ((D + 1) * (ℓ + 1)) le_rfl
  have hrt : ∀ i j, ComputesZMod P4 (rtW i j) (fun x => rtF x i j) := by
    intro i j
    have hij : i.val * (ℓ + 1) + j.val < (D + 1) * (ℓ + 1) := by
      have : (i.val + 1) * (ℓ + 1) ≤ (D + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) i.isLt
      have : (i.val + 1) * (ℓ + 1) = i.val * (ℓ + 1) + (ℓ + 1) := by ring
      omega
    exact hrt_raw i j hij
  have h40ext := h4ext.trans h30ext
  -- Step 4: `r01` and `invR01 = r01⁻¹`
  let r01F : (Fin n → Bool) → ZMod p := fun x =>
    if h1 : 1 ≤ ℓ then rtF x ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ else 0
  let r01W : Fin t → ℕ :=
    if h1 : 1 ≤ ℓ then rtW ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩ else constZModWires t wF (0 : ZMod p)
  have hr01 : ComputesZMod P4 r01W r01F := by
    dsimp only [r01W, r01F]
    split_ifs with h1
    · exact hrt ⟨0, Nat.zero_lt_succ D⟩ ⟨1, by omega⟩
    · exact computesZMod_const P4 wF (hwF.mono h40ext) (0 : ZMod p)
  obtain ⟨P5, invR01W, h5ext, h5sz, hinvR01⟩ := exists_addFieldUn hp P4 hr01 (fun z => z⁻¹)
  have h50ext := h5ext.trans h40ext
  -- Step 5: Fold `henselStep` over `List.range d`
  have hsteps : ∀ r (hr : r ≤ d),
      ∃ (P6 : NandProg n) (hW : Fin (d + 1) → Fin t → ℕ),
        P6.Extends P5 ∧ P6.size ≤ P5.size + r * (5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t) ∧
        ∀ s : Fin (d + 1), ComputesZMod P6 (hW s) (fun x =>
          ((List.range r).foldl (fun h idx => henselStep D ℓ d (rtF x) (r01F x)⁻¹ h (idx + 1)) (fun _ => 0)) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨P5, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P5, by omega, fun _ => ?_⟩
      simpa using computesZMod_const P5 wF (hwF.mono h50ext) (0 : ZMod p)
    | succ r ih =>
      intro hr
      obtain ⟨P0, h0W, h0ext, h0sz, hh0⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨P1, h1W, h1ext, h1sz, hh1⟩ :=
        exists_addHenselStep hp P0 wF (hwF.mono (h0ext.trans h50ext)) D ℓ d rtW rtF
          (fun i j => (hrt i j).mono (h0ext.trans h5ext))
          invR01W (fun x => (r01F x)⁻¹) (hinvR01.mono h0ext)
          h0W _ hh0 (r + 1)
      refine ⟨P1, h1W, h1ext.trans h0ext, ?_, fun s => ?_⟩
      · have : (r + 1) * (5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t) =
            r * (5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t) + 5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t := by ring
        omega
      · refine ⟨(hh1 s).1, fun x b => ?_⟩
        rw [(hh1 s).2 x b]
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨P6, hFinW, h6ext, h6sz, hhFin⟩ := hsteps d le_rfl
  set hFinF := fun x => (List.range d).foldl (fun h idx => henselStep D ℓ d (rtF x) (r01F x)⁻¹ h (idx + 1)) (fun _ => 0)
  have h60ext := h6ext.trans h50ext
  -- Step 6: Evaluate `(∑ k : Fin (d + 1), hFin k * (-lam) ^ k) + y0`
  obtain ⟨P7, negLamW, h7ext, h7sz, hnegLam⟩ := exists_addFieldUn hp P6 (hlam.mono h60ext) (fun z => -z)
  obtain ⟨P8, negPowW, h8ext, h8sz, hnegPow⟩ :=
    exists_addPowers hp P7 wF (hwF.mono (h7ext.trans h60ext)) d negLamW (fun x => -(lamF x)) hnegLam
  have h86ext := h8ext.trans h7ext
  have h80ext := h86ext.trans h60ext
  have hterms_ev : ∀ r (hr : r ≤ d + 1),
      ∃ (P9 : NandProg n) (tW : Fin (d + 1) → Fin t → ℕ),
        P9.Extends P8 ∧ P9.size ≤ P8.size + r * B2 t ∧
        ∀ k : Fin (d + 1), k.val < r →
          ComputesZMod P9 (tW k) (fun x => hFinF x k * (-(lamF x)) ^ k.val) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨P8, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P8, by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨P0, t0, h0ext, h0sz, ht0⟩ := ih (Nat.le_of_succ_le hr)
      let k₀ : Fin (d + 1) := ⟨r, hr⟩
      obtain ⟨Pa, prodW, haext, hasz, hprod⟩ :=
        exists_addFieldBin hp P0 ((hhFin k₀).mono (h0ext.trans h86ext)) ((hnegPow k₀).mono h0ext) (· * ·)
      let t1 : Fin (d + 1) → Fin t → ℕ := fun k => if k.val = r then prodW else t0 k
      refine ⟨Pa, t1, haext.trans h0ext, by rw [Nat.succ_mul]; omega, fun k hk => ?_⟩
      dsimp only [t1]
      by_cases hkeq : k.val = r
      · rw [if_pos hkeq, show k = k₀ from Fin.ext hkeq]; exact hprod
      · rw [if_neg hkeq]; exact (ht0 k (by omega)).mono haext
  obtain ⟨P9, evTermsW, h9ext, h9sz, hevTerms⟩ := hterms_ev (d + 1) le_rfl
  obtain ⟨P10, sumW, h10ext, h10sz, hsum⟩ :=
    exists_addFieldSum hp P9 wF (hwF.mono (h9ext.trans h80ext)) (d + 1) evTermsW _ (fun k => hevTerms k k.isLt)
  obtain ⟨P11, outW, h11ext, h11sz, hout⟩ :=
    exists_addFieldBin hp P10 hsum (hy0.mono (h10ext.trans (h9ext.trans h80ext))) (· + ·)
  refine ⟨P11, outW, h11ext.trans (h10ext.trans (h9ext.trans h80ext)), ?_, hout⟩
  have hcoef :
      4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + (ℓ + 1) + 4 * (ℓ + 1) +
      (D + 1) * (ℓ + 1) * (3 * (ℓ + 1)) + 1 + d * (5 * (ℓ + 1) * (d + 1) ^ 2) +
      1 + d + (d + 1) + (d + 1) + 1 ≤
      7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d * (ℓ + 1) * (d + 1) ^ 2 +
      5 * (ℓ + 1) + 5 * (d + 1) := by
    have h1a : ℓ + 1 ≤ D + ℓ + 2 := by omega
    have h1 : (D + 1) * (ℓ + 1) * (3 * (ℓ + 1)) ≤ 3 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) := by
      calc (D + 1) * (ℓ + 1) * (3 * (ℓ + 1))
          = 3 * (D + 1) * (ℓ + 1) * (ℓ + 1) := by ring
        _ ≤ 3 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) := Nat.mul_le_mul_left _ h1a
    have h2 : 1 + 1 + d + (d + 1) + (d + 1) + 1 ≤ 5 * (d + 1) := by omega
    nlinarith
  have heq :
      4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) * B2 t + (ℓ + 1) * B2 t + 4 * (ℓ + 1) * B2 t +
      (D + 1) * (ℓ + 1) * (3 * (ℓ + 1) * B2 t) + B2 t + d * (5 * (ℓ + 1) * (d + 1) ^ 2 * B2 t) +
      B2 t + d * B2 t + (d + 1) * B2 t + (d + 1) * B2 t + B2 t =
      (4 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + (ℓ + 1) + 4 * (ℓ + 1) +
       (D + 1) * (ℓ + 1) * (3 * (ℓ + 1)) + 1 + d * (5 * (ℓ + 1) * (d + 1) ^ 2) +
       1 + d + (d + 1) + (d + 1) + 1) * B2 t := by ring
  have hmul := Nat.mul_le_mul_right (B2 t) hcoef
  omega

/- ### 6. Shifted Multi-Output Oracle Compilation (`embedPt`, `oracleEval`, `exists_addOracleCall`) -/

/-- Shifted `t`-bit encoding of a single `ZMod p` coordinate `a` with shift bit `b`. -/
def embedCoord (p t : ℕ) (b : Bool) (a : ZMod p) : Fin t → Bool :=
  let v := if b && decide (a.val + p < 2 ^ t) then a.val + p else a.val
  fun j => v.testBit j.val

/-- Shifted embedding of `(y : Fin r → ZMod p)` into `{0, 1} ^ m` with fixed shifts `(b₀, rem₀)`. -/
def embedPt (p t m r : ℕ) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool) (y : Fin r → ZMod p) : Fin m → Bool :=
  fun pos =>
    if hpos : pos.val < r * t then
      let i : Fin r := ⟨pos.val / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos)⟩
      let j : Fin t := ⟨pos.val % t, Nat.mod_lt pos.val ht0⟩
      embedCoord p t (b₀ i) (y i) j
    else
      rem₀ ⟨pos.val - r * t, by omega⟩

/-- Evaluate an external multi-output NAND circuit `(Pext, out)` on `embedPt ... y` and decode
the first `t` output bits into `ZMod p`. -/
def oracleEval {p t m r : ℕ} [NeZero p] (Pext : NandProg m) (out : Fin m → ℕ)
    (ht_le_m : t ≤ m) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool) (y : Fin r → ZMod p) : ZMod p :=
  zmodOfBits p t (fun j : Fin t =>
    evalWire Pext (embedPt p t m r hrt ht0 b₀ rem₀ y) (out ⟨j.val, by omega⟩))

/-- Compile a call to `oracleEval Pext out ... (yF x)` into `P : NandProg n` using
`≤ Pext.size + (r + 1) * B2 t` gates! -/
theorem exists_addOracleCall {n p t m r : ℕ} [NeZero p] (hp : p ≤ 2 ^ t)
    (Pext : NandProg m) (out : Fin m → ℕ) (hout : ∀ j : Fin m, out j ≤ m + Pext.size)
    (ht_le_m : t ≤ m) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool)
    (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (yW : Fin r → Fin t → ℕ) (yF : (Fin n → Bool) → Fin r → ZMod p)
    (hy : ∀ i, ComputesZMod P (yW i) (fun x => yF x i)) :
    ∃ (P' : NandProg n) (outW : Fin t → ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + Pext.size + (r + 1) * B2 t ∧
      ComputesZMod P' outW (fun x => oracleEval Pext out ht_le_m hrt ht0 b₀ rem₀ (yF x)) := by
  -- Step 1: Compute shifted embedded bits `embW i` for each coordinate `i : Fin r` (`≤ r * B2 t`)
  have hemb_all : ∀ k (hk : k ≤ r),
      ∃ (P1 : NandProg n) (embW : Fin r → Fin t → ℕ),
        P1.Extends P ∧ P1.size ≤ P.size + k * B2 t ∧
        ∀ i : Fin r, i.val < k →
          (∀ j : Fin t, embW i j ≤ n + P1.size) ∧
          ∀ x (j : Fin t), evalWire P1 x (embW i j) = embedCoord p t (b₀ i) (yF x i) j := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P, fun _ _ => 0, NandProg.Extends.refl P, by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨P0, emb0, h0ext, h0sz, hemb0⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin r := ⟨k, hk⟩
      have hy0 := (hy i₀).mono h0ext
      obtain ⟨P1, wVec, h1ext, h1sz, hwVec, hevVec⟩ :=
        exists_addVecLookup P0 (yW i₀) hy0.1 (fun b => embedCoord p t (b₀ i₀) (zmodOfBits p t b))
      have hpow : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : 6 * t * 2 ^ t ≤ B2 t := by
        dsimp only [B2]
        have := Nat.mul_le_mul_left (6 * t) hpow
        omega
      let emb1 : Fin r → Fin t → ℕ := fun i => if i.val = k then wVec else emb0 i
      refine ⟨P1, emb1, h1ext.trans h0ext, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
      dsimp only [emb1]
      by_cases hieq : i.val = k
      · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]
        refine ⟨hwVec, fun x j => ?_⟩
        rw [hevVec x j]
        have hb : (fun b' : Fin t => evalWire P0 x (yW i₀ b')) = bitsOfZMod t (yF x i₀) :=
          funext (hy0.2 x)
        rw [hb, zmodOfBits_bitsOfZMod hp]
      · rw [if_neg hieq]
        obtain ⟨hbd, hev⟩ := hemb0 i (by omega)
        exact ⟨fun j => le_trans (hbd j) (by have := h1ext.1; omega),
               fun x j => (h1ext.2 x (emb0 i j) (hbd j)).trans (hev x j)⟩
  obtain ⟨P1, embW, h1ext, h1sz, hemb⟩ := hemb_all r le_rfl
  -- Step 2: Wire `inW : Fin m → ℕ` for the `m` inputs of `Pext` (0 gates!)
  let inW : Fin m → ℕ := fun pos =>
    if hpos : pos.val < r * t then
      embW ⟨pos.val / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos)⟩
           ⟨pos.val % t, Nat.mod_lt pos.val ht0⟩
    else if rem₀ ⟨pos.val - r * t, by omega⟩ then 0 else wF
  have hin_le : ∀ pos : Fin m, inW pos ≤ n + P1.size := by
    intro pos
    dsimp only [inW]
    split_ifs with hpos
    · exact (hemb _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos))).1 _
    · omega
    · exact (hwF.mono h1ext).1
  have hin_ev : ∀ x (pos : Fin m),
      evalWire P1 x (inW pos) = embedPt p t m r hrt ht0 b₀ rem₀ (yF x) pos := by
    intro x pos
    dsimp only [inW, embedPt]
    split_ifs with hpos hrem
    · exact (hemb _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos))).2 x _
    · rw [evalWire_zero, hrem]
    · rw [(hwF.mono h1ext).2 x]; cases h : rem₀ ⟨pos.val - r * t, by omega⟩ <;> simp_all
  -- Step 3: Relocate `Pext` into `P1` (`Pext.size` gates!)
  let base := n + P1.size
  let remap : ℕ → ℕ := fun w =>
    if w = 0 then 0
    else if hw : w ≤ m then inW ⟨w - 1, by omega⟩
    else base + (w - m)
  have hremap_lt : ∀ w u, base < w → w ≤ base + Pext.size → u < m + (w - base) → remap u < w := by
    intro w u hw1 _ hu
    dsimp only [remap]
    split_ifs with hu0 hum
    · omega
    · have := hin_le ⟨u - 1, by omega⟩; omega
    · omega
  let P2 := P1.append Pext.size
    (fun w => (remap (Pext.gates (m + (w - base))).1, remap (Pext.gates (m + (w - base))).2))
    (fun w hw1 hw2 => by
      have hg := Pext.wf (m + (w - base)) (by omega) (by omega)
      exact ⟨hremap_lt w _ hw1 hw2 hg.1, hremap_lt w _ hw1 hw2 hg.2⟩)
  have h2ext : P2.Extends P1 := P1.extends_append _ _ _
  have hremap_le : ∀ w, w ≤ m + Pext.size → remap w ≤ n + P2.size := by
    intro w hw
    dsimp only [remap, P2, NandProg.append, base]
    split_ifs with hw0 hwm
    · omega
    · have := hin_le ⟨w - 1, by omega⟩; omega
    · omega
  have hremap_ev : ∀ x w, w ≤ m + Pext.size →
      evalWire P2 x (remap w) = evalWire Pext (embedPt p t m r hrt ht0 b₀ rem₀ (yF x)) w := by
    intro x w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro hw
      by_cases hw0 : w = 0
      · subst hw0; simp only [remap, ↓reduceIte, evalWire_zero]
      · by_cases hwm : w ≤ m
        · have hrm : remap w = inW ⟨w - 1, by omega⟩ := by
            dsimp only [remap]; rw [if_neg hw0, dif_pos hwm]
          rw [hrm, h2ext.2 x _ (hin_le _), hin_ev x]
          have hidx : (⟨w - 1, by omega⟩ : Fin m).val + 1 = w := by dsimp only; omega
          have hev := evalWire_input Pext (embedPt p t m r hrt ht0 b₀ rem₀ (yF x)) ⟨w - 1, by omega⟩
          rw [hidx] at hev
          exact hev.symm
        · have hgt : m < w := by omega
          have hrm : remap w = base + (w - m) := by
            dsimp only [remap]; rw [if_neg hw0, dif_neg hwm]
          have hg := Pext.wf w hgt hw
          have hw_gt : n < base + (w - m) := by dsimp only [base]; omega
          have hw_le : base + (w - m) ≤ n + P2.size := by
            dsimp only [P2, NandProg.append, base]; omega
          rw [hrm, evalWire_gate P2 x _ hw_gt hw_le, evalWire_gate Pext _ w hgt hw]
          have hgate : P2.gates (base + (w - m)) = (remap (Pext.gates w).1, remap (Pext.gates w).2) := by
            dsimp only [P2, NandProg.append]
            rw [if_neg (by dsimp only [base]; omega)]
            have hsub : m + (base + (w - m) - base) = w := by omega
            rw [hsub]
          rw [hgate, ih _ hg.1 (by omega), ih _ hg.2 (by omega)]
  -- Step 4: Normalize the first `t` output bits into canonical `bitsOfZMod t (zmodOfBits p t ...)` (`≤ B2 t`)
  let rawW : Fin t → ℕ := fun j => remap (out ⟨j.val, by omega⟩)
  have hraw_le : ∀ j : Fin t, rawW j ≤ n + P2.size := fun j => hremap_le _ (hout ⟨j.val, by omega⟩)
  obtain ⟨P3, outW, h3ext, h3sz, houtW, hevOut⟩ :=
    exists_addVecLookup P2 rawW hraw_le (fun b => bitsOfZMod t (zmodOfBits p t b))
  have hpow : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle : 6 * t * 2 ^ t ≤ B2 t := by
    dsimp only [B2]
    have := Nat.mul_le_mul_left (6 * t) hpow
    omega
  refine ⟨P3, outW, h3ext.trans (h2ext.trans h1ext), ?_, houtW, fun x j => ?_⟩
  · dsimp only [P2, NandProg.append] at h3sz
    have : (r + 1) * B2 t = r * B2 t + B2 t := by ring
    omega
  · rw [hevOut x j]
    congr 2
    funext b
    exact hremap_ev x (out ⟨b.val, by omega⟩) (hout ⟨b.val, by omega⟩)

/- ### 7. Single-Trial STV01 Decoder (`stvSingleEval`) and Majority-Amplified Worst-Case Circuit -/

theorem bitsToNat_lt : ∀ {u : ℕ} (f : Fin u → Bool), bitsToNat f < 2 ^ u
  | 0, _ => by simp [bitsToNat]
  | u + 1, f => by
    simp only [bitsToNat, pow_succ']
    have hrec := bitsToNat_lt (fun i : Fin u => f i.succ)
    cases f 0 <;> simp <;> omega

theorem testBit_bitsToNat : ∀ {u : ℕ} (f : Fin u → Bool) (k : ℕ),
    (bitsToNat f).testBit k = if hk : k < u then f ⟨k, hk⟩ else false
  | 0, _, k => by simp [bitsToNat]
  | u + 1, f, 0 => by
    simp only [bitsToNat, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceDIte]
    cases h : f 0
    · simp [h]
    · simp [h]
  | u + 1, f, k + 1 => by
    simp only [bitsToNat, Nat.testBit_succ]
    have hdiv : ((if f 0 = true then 1 else 0) + 2 * bitsToNat (fun i : Fin u => f i.succ)) / 2 =
        bitsToNat (fun i : Fin u => f i.succ) := by
      cases f 0 <;> simp <;> omega
    rw [hdiv, testBit_bitsToNat]
    by_cases hk : k < u
    · rw [dif_pos hk, dif_pos (Nat.succ_lt_succ hk)]; rfl
    · rw [dif_neg hk, dif_neg (by omega)]

/-- Embed input `x : Fin (r * u) → Bool` into `H ^ r ⊆ (ZMod p) ^ r` (`H = {0, ..., 2 ^ u - 1}`). -/
def xPt (r u p : ℕ) (x : Fin (r * u) → Bool) : Fin r → ZMod p :=
  fun i => (bitsToNat (fun j : Fin u => x ⟨i.val * u + j.val, by
    have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
    have : (i.val + 1) * u = i.val * u + u := by ring
    omega⟩) : ZMod p)

/-- Wire bundle for `xPt r u p x i` directly from input wires + `wF` (**0 gates!**). -/
def xPtWires {r : ℕ} (u t wF : ℕ) (i : Fin r) : Fin t → ℕ :=
  fun j => if j.val < u then i.val * u + j.val + 1 else wF

theorem computesZMod_xPt {r u t p : ℕ} [NeZero p] (h2u : 2 ^ u ≤ p)
    (P : NandProg (r * u)) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false)) (i : Fin r) :
    ComputesZMod P (xPtWires u t wF i) (fun x => xPt r u p x i) := by
  refine ⟨fun j => ?_, fun x j => ?_⟩
  · dsimp only [xPtWires]
    split_ifs with hj
    · have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
      have : (i.val + 1) * u = i.val * u + u := by ring
      omega
    · exact hwF.1
  · dsimp only [xPtWires, xPt, bitsOfZMod]
    have hlt : bitsToNat (fun j' : Fin u => x ⟨i.val * u + j'.val, by
        have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
        have : (i.val + 1) * u = i.val * u + u := by ring
        omega⟩) < p := lt_of_lt_of_le (bitsToNat_lt _) h2u
    rw [ZMod.val_natCast_of_lt hlt, testBit_bitsToNat]
    split_ifs with hj
    · have hlt_ru : i.val * u + j.val < r * u := by
        have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
        have : (i.val + 1) * u = i.val * u + u := by ring
        omega
      exact evalWire_input P x ⟨i.val * u + j.val, hlt_ru⟩
    · exact hwF.2 x

/-- Pure mathematical specification of a single-trial STV01 canonical-parabola Hensel local decoder:
given advice `(a, b, y0)` with `y0 = fHat(a)`, sets `w = a - b - xp`, normalizes `w = lam • u₁`
(`lam = w iStar ≠ 0`) and `b = lam ^ 2 • u₂`, interpolates along the degree-2 curve
`C(τ) = xp + τ • u₁ + τ ^ 2 • u₂` (which satisfies `C(0) = xp` and `C(lam) = a`), and runs
`henselDecode` at `(lam, y0)` to recover `fHat(xp)`. -/
def stvSingleEval {r u p D ℓ d : ℕ} [Fact p.Prime] (hp0 : 0 < p)
    (O : (Fin r → ZMod p) → ZMod p) (a b : Fin r → ZMod p) (y0 : ZMod p)
    (x : Fin (r * u) → Bool) : Bool :=
  let xp := xPt r u p x
  let w : Fin r → ZMod p := fun i => (a i - b i) - xp i
  match (List.finRange r).find? (fun i => decide (w i ≠ 0)) with
  | none => decide (y0 ≠ 0)
  | some iStar =>
    let lam := w iStar
    let u1 : Fin r → ZMod p := fun i => lam⁻¹ * w i
    let u2 : Fin r → ZMod p := fun i => (lam⁻¹ * lam⁻¹) * b i
    let ys : Fin p → ZMod p := fun τ =>
      O (fun i => xp i + (τ.val : ZMod p) * u1 i + ((τ.val : ZMod p) ^ 2) * u2 i)
    let A : Fin p → Fin (p + 1) → ZMod p := fun row col =>
      (row.val : ZMod p) ^ (col.val / (ℓ + 1)) * (ys row) ^ (col.val % (ℓ + 1))
    let qVec := gjKernel hp0 A
    let q : Fin (D + 1) → Fin (ℓ + 1) → ZMod p := fun i j =>
      if h : i.val * (ℓ + 1) + j.val < p + 1 then qVec ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0
    decide (henselDecode D ℓ d q lam y0 ≠ 0)

/-- Explicit gate budget for one single-trial STV01 canonical-parabola decoder. -/
def stvSingleBudget (r p t D ℓ d s : ℕ) : ℕ :=
  p * s +
  (9 * r + 2 + p * (5 * r + 1) + p * (p + 1) + 18 * p * (p + 1) ^ 2 +
   7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d * (ℓ + 1) * (d + 1) ^ 2 +
   5 * (ℓ + 1) + 5 * (d + 1) + 2) * B2 t

/-- Compile one single-trial STV01 canonical-parabola decoder `stvSingleEval` into `NandProg (r * u)`! -/
theorem exists_addStvSingleAdvice {r u t m p D ℓ d : ℕ} [Fact p.Prime]
    (hp : p ≤ 2 ^ t) (hp0 : 0 < p) (h2u : 2 ^ u ≤ p)
    (Pext : NandProg m) (out : Fin m → ℕ) (hout : ∀ j : Fin m, out j ≤ m + Pext.size)
    (ht_le_m : t ≤ m) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool)
    (a b : Fin r → ZMod p) (y0 : ZMod p)
    (P : NandProg (r * u)) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false)) :
    ∃ (P' : NandProg (r * u)) (outW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + stvSingleBudget r p t D ℓ d Pext.size ∧
      ComputesBool P' outW
        (stvSingleEval (D := D) (ℓ := ℓ) (d := d) hp0
          (oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀) a b y0) := by
  let O := oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀
  let xpF : (Fin (r * u) → Bool) → Fin r → ZMod p := xPt r u p
  let wF_vec : (Fin (r * u) → Bool) → Fin r → ZMod p := fun x i => (a i - b i) - xpF x i
  let xpW : Fin r → Fin t → ℕ := fun i => xPtWires u t wF i
  have hxp : ∀ i, ComputesZMod P (xpW i) (fun x => xpF x i) :=
    fun i => computesZMod_xPt h2u P wF hwF i
  -- Step 1: `w i = (a i - b i) - xp i` and `nz i = decide (w i ≠ 0)` (`≤ 2 * r * B2 t`)
  have hw_all : ∀ k (hk : k ≤ r),
      ∃ (P1 : NandProg (r * u)) (wW : Fin r → Fin t → ℕ) (nzW : Fin r → ℕ),
        P1.Extends P ∧ P1.size ≤ P.size + 2 * k * B2 t ∧
        (∀ i : Fin r, i.val < k → ComputesZMod P1 (wW i) (fun x => wF_vec x i)) ∧
        (∀ i : Fin r, i.val < k → ComputesBool P1 (nzW i) (fun x => decide (wF_vec x i ≠ 0))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P, fun _ => constZModWires t wF (0 : ZMod p), fun _ => wF,
        NandProg.Extends.refl P, by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨P0, d0, nz0, h0ext, h0sz, hd0, hnz0⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin r := ⟨k, hk⟩
      obtain ⟨Pa, dw, haext, hasz, hdw⟩ :=
        exists_addFieldUn hp P0 ((hxp i₀).mono h0ext) (fun z => (a i₀ - b i₀) - z)
      obtain ⟨Pb, nw, hbext, hbsz, hnw⟩ :=
        exists_addFieldTest hp Pa hdw (fun z => decide (z ≠ 0))
      let d1 : Fin r → Fin t → ℕ := fun i => if i.val = k then dw else d0 i
      let nz1 : Fin r → ℕ := fun i => if i.val = k then nw else nz0 i
      refine ⟨Pb, d1, nz1, hbext.trans (haext.trans h0ext), ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have : 2 * (k + 1) * B2 t = 2 * k * B2 t + 2 * B2 t := by ring
        omega
      · dsimp only [d1]
        by_cases hieq : i.val = k
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hdw.mono hbext
        · rw [if_neg hieq]; exact (hd0 i (by omega)).mono (hbext.trans haext)
      · dsimp only [nz1]
        by_cases hieq : i.val = k
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hnw
        · rw [if_neg hieq]; exact (hnz0 i (by omega)).mono (hbext.trans haext)
  obtain ⟨P1, wVecW, nzW, h1ext, h1sz, hwVec, hnz⟩ := hw_all r le_rfl
  -- Step 2: Canonical parabola (`pickDir`, `foundDir`, `lam`, `invLam`, `invLam2`, `u1`, `u2`) (`≤ (7 * r + 2) * B2 t`)
  obtain ⟨P2, pickDirW, foundDirW, h2ext, h2sz, hpickDir, hfoundDir⟩ :=
    exists_addFirstOneHot t P1 wF (hwF.mono h1ext) r nzW _ (fun i => hnz i i.isLt)
  have h20ext := h2ext.trans h1ext
  have hpick_uniq : ∀ x (i₁ i₂ : Fin r),
      (match (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
       | some j => decide (i₁ = j) | none => false) = true →
      (match (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
       | some j => decide (i₂ = j) | none => false) = true → i₁ = i₂ := by
    intro x i₁ i₂ h1 h2
    cases hf : (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
    | none => rw [hf] at h1; exact (Bool.false_ne_true h1).elim
    | some j => rw [hf] at h1 h2; simp only [decide_eq_true_eq] at h1 h2; exact h1.trans h2.symm
  have hpick_find : ∀ x,
      (List.finRange r).find? (fun i =>
        match (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
        | some j => decide (i = j) | none => false) =
      (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) := by
    intro x
    cases hf : (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
    | none => simp
    | some j =>
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp, (List.finRange r).take j.val, (List.finRange r).drop (j.val + 1), ?_, ?_⟩
      · have hlen : j.val < (List.finRange r).length := by rw [List.length_finRange]; exact j.isLt
        have hdrop := List.drop_eq_getElem_cons hlen
        have hget : (List.finRange r)[j.val]'hlen = j := by simp
        have h1 := List.take_append_drop j.val (List.finRange r)
        rw [hdrop, hget] at h1
        exact h1.symm
      · intro k hk
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hk
        simp only [List.length_take, List.length_finRange] at hidx
        simp only [List.getElem_take, List.getElem_finRange]
        have hne : (⟨idx, by omega⟩ : Fin r) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Fin.cast_mk, Bool.not_eq_true']
        exact decide_eq_false hne
  obtain ⟨P3, lamW, h3ext, h3sz, hlam_raw⟩ :=
    exists_addOneHotSelect P2 wF (hwF.mono h20ext) r pickDirW
      (fun i x => match (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
        | some j => decide (i = j) | none => false)
      hpickDir wVecW (fun i x => wF_vec x i) (fun i => (hwVec i i.isLt).mono h2ext) hpick_uniq
  let lamF : (Fin (r * u) → Bool) → ZMod p := fun x =>
    match (List.finRange r).find? (fun j => decide (wF_vec x j ≠ 0)) with
    | some iStar => wF_vec x iStar
    | none => 0
  have hlam : ComputesZMod P3 lamW lamF := by
    refine ⟨hlam_raw.1, fun x b => ?_⟩
    rw [hlam_raw.2 x b]; dsimp only [lamF]; rw [hpick_find x]
  obtain ⟨P4, invLamW, h4ext, h4sz, hinvLam⟩ := exists_addFieldUn hp P3 hlam (fun z => z⁻¹)
  obtain ⟨P4b, invLam2W, h4bext, h4bsz, hinvLam2⟩ := exists_addFieldUn hp P4 hinvLam (fun z => z * z)
  have h4b1ext := h4bext.trans (h4ext.trans (h3ext.trans h2ext))
  have h4b0ext := h4b1ext.trans h1ext
  let u1F : (Fin (r * u) → Bool) → Fin r → ZMod p := fun x i => (lamF x)⁻¹ * wF_vec x i
  let u2F : (Fin (r * u) → Bool) → Fin r → ZMod p := fun x i => ((lamF x)⁻¹ * (lamF x)⁻¹) * b i
  have hu_all : ∀ k (hk : k ≤ r),
      ∃ (P5 : NandProg (r * u)) (u1W u2W : Fin r → Fin t → ℕ),
        P5.Extends P4b ∧ P5.size ≤ P4b.size + 2 * k * B2 t ∧
        (∀ i : Fin r, i.val < k → ComputesZMod P5 (u1W i) (fun x => u1F x i)) ∧
        (∀ i : Fin r, i.val < k → ComputesZMod P5 (u2W i) (fun x => u2F x i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨P4b, fun _ => constZModWires t wF (0 : ZMod p), fun _ => constZModWires t wF (0 : ZMod p),
        NandProg.Extends.refl P4b, by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨P0, u10, u20, h0ext, h0sz, hu10, hu20⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin r := ⟨k, hk⟩
      obtain ⟨Pa, w1, haext, hasz, hw1⟩ :=
        exists_addFieldBin hp P0 (hinvLam.mono (h0ext.trans h4bext))
          ((hwVec i₀ i₀.isLt).mono (h0ext.trans h4b1ext)) (· * ·)
      obtain ⟨Pb, w2, hbext, hbsz, hw2⟩ :=
        exists_addFieldUn hp Pa (hinvLam2.mono (haext.trans h0ext)) (fun z => z * b i₀)
      let u11 : Fin r → Fin t → ℕ := fun i => if i.val = k then w1 else u10 i
      let u21 : Fin r → Fin t → ℕ := fun i => if i.val = k then w2 else u20 i
      refine ⟨Pb, u11, u21, hbext.trans (haext.trans h0ext), ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have : 2 * (k + 1) * B2 t = 2 * k * B2 t + 2 * B2 t := by ring
        omega
      · dsimp only [u11]
        by_cases hieq : i.val = k
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hw1.mono hbext
        · rw [if_neg hieq]; exact (hu10 i (by omega)).mono (hbext.trans haext)
      · dsimp only [u21]
        by_cases hieq : i.val = k
        · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hw2
        · rw [if_neg hieq]; exact (hu20 i (by omega)).mono (hbext.trans haext)
  obtain ⟨P5, u1W, u2W, h5ext, h5sz, hu1, hu2⟩ := hu_all r le_rfl
  have h50ext := h5ext.trans h4b0ext
  -- Step 3: Query `O` on all `p` points `xp + τ * u1 + τ^2 * u2` (`≤ p * (Pext.size + (5 * r + 1) * B2 t)`)
  let ysF : (Fin (r * u) → Bool) → Fin p → ZMod p := fun x τ =>
    O (fun i => xpF x i + (τ.val : ZMod p) * u1F x i + ((τ.val : ZMod p) ^ 2) * u2F x i)
  have hys_all : ∀ k (hk : k ≤ p),
      ∃ (P6 : NandProg (r * u)) (yW : Fin p → Fin t → ℕ),
        P6.Extends P5 ∧ P6.size ≤ P5.size + k * (Pext.size + (5 * r + 1) * B2 t) ∧
        ∀ τ : Fin p, τ.val < k → ComputesZMod P6 (yW τ) (fun x => ysF x τ) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨P5, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P5, by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨P0, y0W, h0ext, h0sz, hy0W⟩ := ih (Nat.le_of_succ_le hk)
      let τ₀ : Fin p := ⟨k, hk⟩
      have hpt_all : ∀ c (hc : c ≤ r),
          ∃ (Pc : NandProg (r * u)) (ptW : Fin r → Fin t → ℕ),
            Pc.Extends P0 ∧ Pc.size ≤ P0.size + 4 * c * B2 t ∧
            ∀ i : Fin r, i.val < c →
              ComputesZMod Pc (ptW i) (fun x =>
                xpF x i + (τ₀.val : ZMod p) * u1F x i + ((τ₀.val : ZMod p) ^ 2) * u2F x i) := by
        intro c
        induction c with
        | zero => intro _; exact ⟨P0, fun _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P0, by omega, fun _ h => by omega⟩
        | succ c ihc =>
          intro hc
          obtain ⟨Pa, pt0, haext, hasz, hpt0⟩ := ihc (Nat.le_of_succ_le hc)
          let i₀ : Fin r := ⟨c, hc⟩
          obtain ⟨Pb, sc1W, hbext, hbsz, hsc1⟩ :=
            exists_addFieldUn hp Pa ((hu1 i₀ i₀.isLt).mono (haext.trans h0ext))
              (fun z => (τ₀.val : ZMod p) * z)
          obtain ⟨Pc, sc2W, hcext, hcsz, hsc2⟩ :=
            exists_addFieldUn hp Pb ((hu2 i₀ i₀.isLt).mono (hbext.trans (haext.trans h0ext)))
              (fun z => ((τ₀.val : ZMod p) ^ 2) * z)
          obtain ⟨Pd, add1W, hdext, hdsz, hadd1⟩ :=
            exists_addFieldBin hp Pc ((hxp i₀).mono (hcext.trans (hbext.trans (haext.trans (h0ext.trans h50ext)))))
              (hsc1.mono hcext) (· + ·)
          obtain ⟨Pe, add2W, heext, hesz, hadd2⟩ :=
            exists_addFieldBin hp Pd hadd1 (hsc2.mono hdext) (· + ·)
          let pt1 : Fin r → Fin t → ℕ := fun i => if i.val = c then add2W else pt0 i
          refine ⟨Pe, pt1, heext.trans (hdext.trans (hcext.trans (hbext.trans haext))), ?_, fun i hi => ?_⟩
          · have : 4 * (c + 1) * B2 t = 4 * c * B2 t + 4 * B2 t := by ring
            omega
          · dsimp only [pt1]
            by_cases hieq : i.val = c
            · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hadd2
            · rw [if_neg hieq]; exact (hpt0 i (by omega)).mono (heext.trans (hdext.trans (hcext.trans hbext)))
      obtain ⟨Ppt, ptW, hptext, hptsz, hpt⟩ := hpt_all r le_rfl
      obtain ⟨Po, oW, hoext, hosz, ho⟩ :=
        exists_addOracleCall hp Pext out hout ht_le_m hrt ht0 b₀ rem₀
          Ppt wF (hwF.mono (hptext.trans (h0ext.trans h50ext))) ptW _ (fun i => hpt i i.isLt)
      let y1W : Fin p → Fin t → ℕ := fun τ => if τ.val = k then oW else y0W τ
      refine ⟨Po, y1W, hoext.trans (hptext.trans h0ext), ?_, fun τ hτ => ?_⟩
      · have h1 : (k + 1) * (Pext.size + (5 * r + 1) * B2 t) =
            k * (Pext.size + (5 * r + 1) * B2 t) + (Pext.size + (4 * r * B2 t + (r + 1) * B2 t)) := by ring
        omega
      · dsimp only [y1W]
        by_cases hτeq : τ.val = k
        · rw [if_pos hτeq, show τ = τ₀ from Fin.ext hτeq]; exact ho
        · rw [if_neg hτeq]; exact (hy0W τ (by omega)).mono (hoext.trans hptext)
  obtain ⟨P6, ysW, h6ext, h6sz, hys⟩ := hys_all p le_rfl
  have h60ext := h6ext.trans h50ext
  -- Step 4: Build interpolation matrix `A` (`p * (p + 1)` unary field ops = `≤ p * (p + 1) * B2 t`)
  let AF : (Fin (r * u) → Bool) → Fin p → Fin (p + 1) → ZMod p := fun x row col =>
    (row.val : ZMod p) ^ (col.val / (ℓ + 1)) * (ysF x row) ^ (col.val % (ℓ + 1))
  have hA_all : ∀ k (hk : k ≤ p * (p + 1)),
      ∃ (P7 : NandProg (r * u)) (AW : Fin p → Fin (p + 1) → Fin t → ℕ),
        P7.Extends P6 ∧ P7.size ≤ P6.size + k * B2 t ∧
        ∀ (row : Fin p) (col : Fin (p + 1)), row.val * (p + 1) + col.val < k →
          ComputesZMod P7 (AW row col) (fun x => AF x row col) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨P6, fun _ _ => constZModWires t wF (0 : ZMod p), NandProg.Extends.refl P6, by omega, fun _ _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨P0, A0, h0ext, h0sz, hA0⟩ := ih (Nat.le_of_succ_le hk)
      let row₀ : Fin p := ⟨k / (p + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let col₀ : Fin (p + 1) := ⟨k % (p + 1), Nat.mod_lt k (by omega)⟩
      obtain ⟨Pa, eW, haext, hasz, he⟩ :=
        exists_addFieldUn hp P0 ((hys row₀ row₀.isLt).mono h0ext)
          (fun z => (row₀.val : ZMod p) ^ (col₀.val / (ℓ + 1)) * z ^ (col₀.val % (ℓ + 1)))
      let A1 : Fin p → Fin (p + 1) → Fin t → ℕ := fun row col => if row = row₀ ∧ col = col₀ then eW else A0 row col
      refine ⟨Pa, A1, haext.trans h0ext, by rw [Nat.succ_mul]; omega, fun row col hrc => ?_⟩
      dsimp only [A1]
      by_cases hcur : row = row₀ ∧ col = col₀
      · rw [if_pos hcur, hcur.1, hcur.2]; exact he
      · rw [if_neg hcur]
        have hlt : row.val * (p + 1) + col.val < k := by
          by_contra hge
          have heq : row.val * (p + 1) + col.val = k := by omega
          have hreq : row = row₀ := Fin.ext (by
            dsimp only [row₀]
            have hdiv : (row.val * (p + 1) + col.val) / (p + 1) = row.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt col.isLt, Nat.add_zero]
            rw [← heq, hdiv])
          have hceq : col = col₀ := Fin.ext (by
            dsimp only [col₀]
            have hmod : (row.val * (p + 1) + col.val) % (p + 1) = col.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
            rw [← heq, hmod])
          exact hcur ⟨hreq, hceq⟩
        exact (hA0 row col hlt).mono haext
  obtain ⟨P7, AW, h7ext, h7sz, hA_raw⟩ := hA_all (p * (p + 1)) le_rfl
  have hA : ∀ row col, ComputesZMod P7 (AW row col) (fun x => AF x row col) := by
    intro row col
    have hrc : row.val * (p + 1) + col.val < p * (p + 1) := by
      have : (row.val + 1) * (p + 1) ≤ p * (p + 1) := Nat.mul_le_mul_right (p + 1) row.isLt
      have : (row.val + 1) * (p + 1) = row.val * (p + 1) + (p + 1) := by ring
      omega
    exact hA_raw row col hrc
  have h70ext := h7ext.trans h60ext
  -- Step 5: `gjKernel` (`≤ 18 * p * (p + 1) ^ 2 * B2 t`)
  obtain ⟨P8, qVecW, h8ext, h8sz, hqVec⟩ :=
    exists_addGJKernel hp hp0 P7 wF (hwF.mono h70ext) AW AF hA
  have h80ext := h8ext.trans h70ext
  -- Unpack `q` (0 gates!)
  let qF : (Fin (r * u) → Bool) → Fin (D + 1) → Fin (ℓ + 1) → ZMod p := fun x i j =>
    if h : i.val * (ℓ + 1) + j.val < p + 1 then gjKernel hp0 (AF x) ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0
  let qW : Fin (D + 1) → Fin (ℓ + 1) → Fin t → ℕ := fun i j =>
    if h : i.val * (ℓ + 1) + j.val < p + 1 then qVecW ⟨i.val * (ℓ + 1) + j.val, h⟩ else constZModWires t wF (0 : ZMod p)
  have hq : ∀ i j, ComputesZMod P8 (qW i j) (fun x => qF x i j) := by
    intro i j
    dsimp only [qW, qF]
    split_ifs with h
    · exact hqVec ⟨i.val * (ℓ + 1) + j.val, h⟩
    · exact computesZMod_const P8 wF (hwF.mono h80ext) (0 : ZMod p)
  -- Step 6: `henselDecode`
  have h83ext := h8ext.trans (h7ext.trans (h6ext.trans (h5ext.trans (h4bext.trans h4ext))))
  obtain ⟨P9, decW, h9ext, h9sz, hdec⟩ :=
    exists_addHenselDecode hp P8 wF (hwF.mono h80ext) D ℓ d qW qF hq
      lamW (constZModWires t wF y0) lamF (fun _ => y0) (hlam.mono h83ext)
      (computesZMod_const P8 wF (hwF.mono h80ext) y0)
  -- Step 7: Select `if foundDir then dec else y0` (`B2 t`) and test `≠ 0` (`B2 t`)
  have h92ext := h9ext.trans (h83ext.trans h3ext)
  have h90ext := h9ext.trans h80ext
  obtain ⟨P10, valW, h10ext, h10sz, hval⟩ :=
    exists_addFieldMux P9 (hfoundDir.mono h92ext) (computesZMod_const P9 wF (hwF.mono h90ext) y0) hdec
  obtain ⟨P11, bitW, h11ext, h11sz, hbit⟩ :=
    exists_addFieldTest hp P10 hval (fun z => decide (z ≠ 0))
  refine ⟨P11, bitW, h11ext.trans (h10ext.trans h90ext), ?_, hbit.1, fun x => ?_⟩
  · dsimp only [stvSingleBudget]
    have heq :
        2 * r * B2 t + 4 * r * B2 t + r * B2 t + B2 t + B2 t + 2 * r * B2 t +
        p * (Pext.size + (5 * r + 1) * B2 t) + p * (p + 1) * B2 t +
        18 * p * (p + 1) ^ 2 * B2 t +
        (7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d * (ℓ + 1) * (d + 1) ^ 2 +
         5 * (ℓ + 1) + 5 * (d + 1)) * B2 t + B2 t + B2 t =
        p * Pext.size +
        (9 * r + 2 + p * (5 * r + 1) + p * (p + 1) + 18 * p * (p + 1) ^ 2 +
         7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d * (ℓ + 1) * (d + 1) ^ 2 +
         5 * (ℓ + 1) + 5 * (d + 1) + 2) * B2 t := by ring
    omega
  · rw [hbit.2 x]
    dsimp only [stvSingleEval, xpF, wF_vec, lamF, u1F, u2F, ysF, AF, qF, O]
    have hopt : ∀ o : Option (Fin r),
        decide ((if o.isSome then
          henselDecode D ℓ d
            (fun i j => if h : i.val * (ℓ + 1) + j.val < p + 1 then
              gjKernel hp0 (fun row col =>
                (row.val : ZMod p) ^ (col.val / (ℓ + 1)) *
                (O (fun k => xpF x k + (row.val : ZMod p) * ((match o with | some iStar => wF_vec x iStar | none => 0)⁻¹ * wF_vec x k) +
                  ((row.val : ZMod p) ^ 2) * (((match o with | some iStar => wF_vec x iStar | none => 0)⁻¹ * (match o with | some iStar => wF_vec x iStar | none => 0)⁻¹) * b k))) ^ (col.val % (ℓ + 1)))
              ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0)
            (match o with | some iStar => wF_vec x iStar | none => 0) y0
        else y0) ≠ 0) =
        (match o with
         | none => decide (y0 ≠ 0)
         | some iStar =>
           decide (henselDecode D ℓ d
             (fun i j => if h : i.val * (ℓ + 1) + j.val < p + 1 then
               gjKernel hp0 (fun row col =>
                 (row.val : ZMod p) ^ (col.val / (ℓ + 1)) *
                 (O (fun k => xpF x k + (row.val : ZMod p) * ((wF_vec x iStar)⁻¹ * wF_vec x k) +
                   ((row.val : ZMod p) ^ 2) * (((wF_vec x iStar)⁻¹ * (wF_vec x iStar)⁻¹) * b k))) ^ (col.val % (ℓ + 1)))
               ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0)
             (wF_vec x iStar) y0 ≠ 0)) := by
      intro o; cases o <;> rfl
    exact hopt ((List.finRange r).find? (fun i => decide (wF_vec x i ≠ 0)))

/-- DP unary-counter majority vote over `T` Boolean wires (`1 ≤ T`) using `≤ 4 * T * T` gates! -/
theorem exists_addMajDP {n : ℕ} (P : NandProg n) (wF : ℕ) (hwF : ComputesBool P wF (fun _ => false))
    (T : ℕ) (hT : 1 ≤ T) (inW : Fin T → ℕ) (inF : Fin T → (Fin n → Bool) → Bool)
    (hin : ∀ i, ComputesBool P (inW i) (inF i)) :
    ∃ (P' : NandProg n) (outW : ℕ),
      P'.Extends P ∧ P'.size ≤ P.size + 4 * T * T ∧
      ComputesBool P' outW (fun x =>
        decide (T / 2 + 1 ≤ (Finset.univ.filter (fun i : Fin T => inF i x = true)).card)) := by
  have hdp : ∀ m (hm : m ≤ T),
      ∃ (Pm : NandProg n) (dpW : Fin (T + 1) → ℕ),
        Pm.Extends P ∧ Pm.size ≤ P.size + 4 * m * T ∧
        ∀ k : Fin (T + 1), ComputesBool Pm (dpW k) (fun x =>
          decide (k.val ≤ (Finset.univ.filter (fun i : Fin T => i.val < m ∧ inF i x = true)).card)) := by
    intro m
    induction m with
    | zero =>
      intro _
      let dp0 : Fin (T + 1) → ℕ := fun k => if k.val = 0 then 0 else wF
      refine ⟨P, dp0, NandProg.Extends.refl P, by omega, fun k => ?_⟩
      dsimp only [dp0]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0, hk0]
        exact ⟨Nat.zero_le _, fun x => by rw [evalWire_zero]; simp⟩
      · rw [if_neg hk0]
        refine ⟨hwF.1, fun x => ?_⟩
        rw [hwF.2 x]
        dsimp only
        have hemp : (Finset.univ.filter (fun i : Fin T => i.val < 0 ∧ inF i x = true)) = ∅ := by
          ext i; simp
        rw [hemp, Finset.card_empty]
        exact (decide_eq_false (by omega)).symm
    | succ m ih =>
      intro hm
      obtain ⟨P0, dp0, h0ext, h0sz, hdp0⟩ := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin T := ⟨m, hm⟩
      have hlayer : ∀ c (hc : c ≤ T),
          ∃ (Pc : NandProg n) (dp1 : Fin (T + 1) → ℕ),
            Pc.Extends P0 ∧ Pc.size ≤ P0.size + 4 * c ∧
            ∀ k : Fin (T + 1), k.val ≤ c → ComputesBool Pc (dp1 k) (fun x =>
              decide (k.val ≤ (Finset.univ.filter (fun i : Fin T => i.val < m + 1 ∧ inF i x = true)).card)) := by
        intro c
        induction c with
        | zero =>
          intro _
          refine ⟨P0, fun _ => 0, NandProg.Extends.refl P0, by omega, fun k hk => ?_⟩
          have hk0 : k.val = 0 := by omega
          rw [hk0]
          exact ⟨Nat.zero_le _, fun x => by rw [evalWire_zero]; simp⟩
        | succ c ihc =>
          intro hc
          obtain ⟨Pa, d1, haext, hasz, hd1⟩ := ihc (Nat.le_of_succ_le hc)
          let k₀ : Fin (T + 1) := ⟨c + 1, by omega⟩
          let kPrev : Fin (T + 1) := ⟨c, by omega⟩
          have hsel : inW i₀ ≤ n + Pa.size := ((hin i₀).mono (haext.trans h0ext)).1
          have hw0 : dp0 k₀ ≤ n + Pa.size := (hdp0 k₀).mono haext |>.1
          have hw1 : dp0 kPrev ≤ n + Pa.size := (hdp0 kPrev).mono haext |>.1
          let Pb := Pa.addMuxGate (inW i₀) (dp0 k₀) (dp0 kPrev) hsel hw0 hw1
          have hbext : Pb.Extends Pa := Pa.extends_addMuxGate (inW i₀) (dp0 k₀) (dp0 kPrev) hsel hw0 hw1
          let d2 : Fin (T + 1) → ℕ := fun k => if k.val = c + 1 then n + Pa.size + 4 else d1 k
          refine ⟨Pb, d2, hbext.trans haext,
            by dsimp only [Pb, NandProg.addMuxGate, NandProg.append]; omega, fun k hk => ?_⟩
          dsimp only [d2]
          by_cases hkeq : k.val = c + 1
          · rw [if_pos hkeq, hkeq]
            refine ⟨by dsimp only [Pb, NandProg.addMuxGate, NandProg.append]; omega, fun x => ?_⟩
            rw [Pa.evalWire_addMuxGate_new (inW i₀) (dp0 k₀) (dp0 kPrev) hsel hw0 hw1 x,
              ((hin i₀).mono (haext.trans h0ext)).2 x,
              ((hdp0 k₀).mono haext).2 x, ((hdp0 kPrev).mono haext).2 x]
            dsimp only
            set Sm := Finset.univ.filter (fun i : Fin T => i.val < m ∧ inF i x = true)
            set Sm1 := Finset.univ.filter (fun i : Fin T => i.val < m + 1 ∧ inF i x = true)
            cases hb : inF i₀ x with
            | false =>
              have hSeq : Sm1 = Sm := by
                ext i; simp only [Sm1, Sm, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hlt, ht⟩
                  have hne : i.val ≠ m := fun heq => by
                    have : i = i₀ := Fin.ext heq; rw [this, hb] at ht; cases ht
                  exact ⟨by omega, ht⟩
                · rintro ⟨hlt, ht⟩; exact ⟨by omega, ht⟩
              rw [hSeq]; simp [k₀]
            | true =>
              have hSeq : Sm1 = insert i₀ Sm := by
                ext i; simp only [Sm1, Sm, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hlt, ht⟩
                  by_cases heq : i.val = m
                  · left; exact Fin.ext heq
                  · right; exact ⟨by omega, ht⟩
                · rintro (rfl | ⟨hlt, ht⟩)
                  · exact ⟨by dsimp only [i₀]; omega, hb⟩
                  · exact ⟨by omega, ht⟩
              have hnotmem : i₀ ∉ Sm := by simp [Sm, i₀]
              rw [hSeq, Finset.card_insert_of_notMem hnotmem]
              simp only [↓reduceIte, kPrev]
              have hiff : c ≤ Sm.card ↔ c + 1 ≤ Sm.card + 1 := by omega
              exact decide_eq_decide.mpr hiff
          · rw [if_neg hkeq]; exact (hd1 k (by omega)).mono hbext
      obtain ⟨P1, dp1, h1ext, h1sz, hdp1⟩ := hlayer T le_rfl
      refine ⟨P1, dp1, h1ext.trans h0ext, ?_, fun k => hdp1 k (Nat.le_of_lt_succ k.isLt)⟩
      have : 4 * (m + 1) * T = 4 * m * T + 4 * T := by ring
      omega
  obtain ⟨P', dpW, hExt, hsz, hdpFinal⟩ := hdp T le_rfl
  refine ⟨P', dpW ⟨T / 2 + 1, by omega⟩, hExt, hsz, ?_⟩
  have h1 := hdpFinal ⟨T / 2 + 1, by omega⟩
  refine ⟨h1.1, fun x => ?_⟩
  rw [h1.2 x]
  dsimp only
  have hfilt : (Finset.univ.filter (fun i : Fin T => i.val < T ∧ inF i x = true)) =
      Finset.univ.filter (fun i : Fin T => inF i x = true) := by
    ext i; simp
  rw [hfilt]

/-- Explicit gate budget for the full `T`-trial majority-amplified STV01 worst-case NAND circuit. -/
def stvMajorityBudget (T r p t D ℓ d s : ℕ) : ℕ :=
  1 + T * stvSingleBudget r p t D ℓ d s + 4 * T * T + 2

/-- **Main STV01 Circuit Theorem**: given ANY external multi-output NAND circuit `(Pext, out)`
on `m` inputs, shift advice `(b₀, rem₀)`, and `T ≥ 1` parabola-advice triples `adv = (a, b, y0)`,
there exists a standard worst-case NAND circuit `(s_wc, g_wc)` on `n = r * u` inputs with
`s_wc ≤ stvMajorityBudget T r p t D ℓ d Pext.size` whose final output wire `v (n + s_wc)` computes
the majority vote of `T` STV01 single-trial decoders on every `x : Fin (r * u) → Bool`! -/
theorem exists_stvMajorityCircuit {r u t m p D ℓ d T : ℕ} [Fact p.Prime]
    (hp : p ≤ 2 ^ t) (hp0 : 0 < p) (h2u : 2 ^ u ≤ p) (hT : 1 ≤ T)
    (Pext : NandProg m) (out : Fin m → ℕ) (hout : ∀ j : Fin m, out j ≤ m + Pext.size)
    (ht_le_m : t ≤ m) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool)
    (adv : Fin T → (Fin r → ZMod p) × (Fin r → ZMod p) × ZMod p) :
    ∃ (s_wc : ℕ) (g_wc : ℕ → ℕ × ℕ),
      s_wc ≤ stvMajorityBudget T r p t D ℓ d Pext.size ∧
      (∀ w, r * u < w → w ≤ r * u + s_wc → (g_wc w).1 < w ∧ (g_wc w).2 < w) ∧
      ∀ (x : Fin (r * u) → Bool) (v : ℕ → Bool),
        v 0 = true → (∀ i : Fin (r * u), v (i.val + 1) = x i) →
        (∀ w, r * u < w → w ≤ r * u + s_wc → v w = !(v (g_wc w).1 && v (g_wc w).2)) →
        v (r * u + s_wc) =
          decide (T / 2 + 1 ≤ (Finset.univ.filter (fun i : Fin T =>
            stvSingleEval (D := D) (ℓ := ℓ) (d := d) hp0
              (oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀) (adv i).1 (adv i).2.1 (adv i).2.2 x = true)).card) := by
  let P0 := NandProg.init (r * u)
  have hwF : ComputesBool P0 (r * u + 1) (fun _ => false) :=
    ⟨by dsimp only [P0, NandProg.init]; omega, fun x => NandProg.evalWire_init_false (r * u) x⟩
  have htrials : ∀ k (hk : k ≤ T),
      ∃ (Pk : NandProg (r * u)) (tW : Fin T → ℕ),
        Pk.Extends P0 ∧ Pk.size ≤ P0.size + k * stvSingleBudget r p t D ℓ d Pext.size ∧
        ∀ i : Fin T, i.val < k →
          ComputesBool Pk (tW i)
            (stvSingleEval (D := D) (ℓ := ℓ) (d := d) hp0
              (oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀) (adv i).1 (adv i).2.1 (adv i).2.2) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨P0, fun _ => r * u + 1, NandProg.Extends.refl P0, by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨Pa, tw0, haext, hasz, htw0⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin T := ⟨k, hk⟩
      obtain ⟨Pb, w, hbext, hbsz, hw⟩ :=
        exists_addStvSingleAdvice (D := D) (ℓ := ℓ) (d := d) hp hp0 h2u Pext out hout ht_le_m hrt ht0
          b₀ rem₀ (adv i₀).1 (adv i₀).2.1 (adv i₀).2.2 Pa (r * u + 1) (hwF.mono haext)
      let tw1 : Fin T → ℕ := fun i => if i.val = k then w else tw0 i
      refine ⟨Pb, tw1, hbext.trans haext, by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
      dsimp only [tw1]
      by_cases hieq : i.val = k
      · rw [if_pos hieq, show i = i₀ from Fin.ext hieq]; exact hw
      · rw [if_neg hieq]; exact (htw0 i (by omega)).mono hbext
  obtain ⟨P1, trialW, h1ext, h1sz, htr⟩ := htrials T le_rfl
  obtain ⟨P2, majW, h2ext, h2sz, hmaj⟩ :=
    exists_addMajDP P1 (r * u + 1) (hwF.mono h1ext) T hT trialW _ (fun i => htr i i.isLt)
  -- Copy `majW` to the very last wire using double-NAND (`2` gates)
  let P3 := P2.addNand majW majW hmaj.1 hmaj.1
  have hnot_le : r * u + P2.size + 1 ≤ r * u + P3.size := by
    dsimp only [P3, NandProg.addNand, NandProg.append]; omega
  let P4 := P3.addNand (r * u + P2.size + 1) (r * u + P2.size + 1) hnot_le hnot_le
  refine ⟨P4.size, P4.gates, ?_, P4.wf, fun x v hv0 hvx hvg => ?_⟩
  · dsimp only [P4, P3, P0, NandProg.addNand, NandProg.append, NandProg.init, stvMajorityBudget] at *
    omega
  · rw [evalWire_eq_of_valid P4 x v hv0 hvx hvg (r * u + P4.size) le_rfl]
    have hlast : r * u + P4.size = r * u + P3.size + 1 := by
      dsimp only [P4, NandProg.addNand, NandProg.append]; omega
    rw [hlast, P3.evalWire_addNand_new _ _ hnot_le hnot_le x,
      P2.evalWire_addNand_new majW majW hmaj.1 hmaj.1 x, hmaj.2 x]
    dsimp only
    cases decide (T / 2 + 1 ≤ (Finset.univ.filter (fun i : Fin T =>
      stvSingleEval (D := D) (ℓ := ℓ) (d := d) hp0
        (oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀) (adv i).1 (adv i).2.1 (adv i).2.2 x = true)).card) <;> rfl

end OMA.STV01Circuits

/-
# STV01 Part 4: Reed–Muller Low-Degree Extension, Quadratic-Curve Pairwise Independence,
and Majority-Amplified Local List-Decoding Security

Proves the complete cryptographic/complexity reduction of Sudan–Trevisan–Vadhan (2001):
1. Explicit 1D Lagrange basis (`lagrange1D`) and multivariate Reed–Muller low-degree extension
   `rmEvalZMod r u p f : (Fin r → ZMod p) → ZMod p`, agreeing with `f` on `H ^ r` (`rmEvalZMod_xPt`)
   and restricting along any parabola `xp + T • u1 + T ^ 2 • u2` to a polynomial `rmCurvePoly`
   of degree `≤ 2 * r * (2 ^ u - 1)`.
2. Shift-averaging over `(b₀, rem₀)` (`exists_good_shift`): any `1 / (s + 1)`-agreement multi-output
   circuit on `{0, 1} ^ m` yields a shifted oracle agreeing with `rmEvalZMod` on `≥ 1 / (2 ^ r * (s + 1))`
   fraction of `(ZMod p) ^ r`.
3. Exact pairwise independence on random parabolas (`sum_N_raw`, `sum_N_raw_sq`, `bad_parabola_card_le`):
   pure-`ℕ` Chebyshev bound `B_bad.card * (p - 1) ≤ 4 * K * p ^ (2 * r)`.
4. Canonical parabola bijection `(a, b) ↔ (lam, u1, u2)` + Sudan vanishing + shifted Hensel lifting
   (`single_trial_fail_card_le`): every `x` fails on `≤ 1 / 16` of advice pairs `(a, b)`.
5. `T = 2 * n + 1` majority amplification & union bound (`exists_good_stv_advice`), combined with
   Part 3 (`exists_stvMajorityCircuit`) and pure-`Nat` parameter bounds (`stv01_no_poly_agree_circuit`).
-/

namespace OMA.STV01Prob

open OMA.STV01Algebra
open OMA.STV01Circuits

/- ### 1. Reed–Muller Low-Degree Extension and Parabola Restriction -/

/-- 1D Lagrange basis polynomial at `a ∈ H = {0, ..., 2 ^ u - 1}` evaluated at `y : ZMod p`. -/
def lagrange1D (u p : ℕ) [Fact p.Prime] (a : Fin (2 ^ u)) (y : ZMod p) : ZMod p :=
  ∏ b ∈ Finset.univ.erase a, (y - (b.val : ZMod p)) * ((a.val : ZMod p) - (b.val : ZMod p))⁻¹

theorem zmod_natCast_ne_of_fin_ne {h p : ℕ} [NeZero p] (hh : h ≤ p) {a b : Fin h} (hab : a ≠ b) :
    (a.val : ZMod p) ≠ (b.val : ZMod p) := by
  intro heq
  have ha : a.val < p := lt_of_lt_of_le a.isLt hh
  have hb : b.val < p := lt_of_lt_of_le b.isLt hh
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab (Fin.ext hv)

theorem lagrange1D_self {u p : ℕ} [Fact p.Prime] (h2u : 2 ^ u ≤ p) (a : Fin (2 ^ u)) :
    lagrange1D u p a (a.val : ZMod p) = 1 := by
  dsimp only [lagrange1D]
  apply Finset.prod_eq_one
  intro b hb
  have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hnz : (a.val : ZMod p) - (b.val : ZMod p) ≠ 0 :=
    sub_ne_zero.mpr (zmod_natCast_ne_of_fin_ne h2u hne)
  exact mul_inv_cancel₀ hnz

theorem lagrange1D_ne {u p : ℕ} [Fact p.Prime] {a b : Fin (2 ^ u)} (hab : b ≠ a) :
    lagrange1D u p a (b.val : ZMod p) = 0 := by
  dsimp only [lagrange1D]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩) (by simp)

/-- `i`-th `u`-bit block of `z : Fin (r * u) → Bool`, decoded into `Fin (2 ^ u)`. -/
def blockIdx (r u : ℕ) (i : Fin r) (z : Fin (r * u) → Bool) : Fin (2 ^ u) :=
  ⟨bitsToNat (fun j : Fin u => z ⟨i.val * u + j.val, by
    have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
    have : (i.val + 1) * u = i.val * u + u := by ring
    omega⟩), bitsToNat_lt _⟩

theorem eq_of_blockIdx_eq {r u : ℕ} {z x : Fin (r * u) → Bool}
    (h : ∀ i : Fin r, blockIdx r u i z = blockIdx r u i x) : z = x := by
  funext pos
  have hu0 : 0 < u := by
    by_contra hu
    have : u = 0 := by omega
    subst this; exact pos.elim0
  have hpos_lt : pos.val < u * r := by
    rw [Nat.mul_comm u r]
    exact pos.isLt
  let i : Fin r := ⟨pos.val / u, Nat.div_lt_of_lt_mul hpos_lt⟩
  let j : Fin u := ⟨pos.val % u, Nat.mod_lt pos.val hu0⟩
  have hval := congrArg Fin.val (h i)
  dsimp only [blockIdx] at hval
  have htb := congrArg (fun n => n.testBit j.val) hval
  rw [testBit_bitsToNat, testBit_bitsToNat, dif_pos j.isLt, dif_pos j.isLt] at htb
  have hpos : i.val * u + j.val = pos.val := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod pos.val u
  have hfin : (⟨i.val * u + j.val, by
      have : (i.val + 1) * u ≤ r * u := Nat.mul_le_mul_right u i.isLt
      have : (i.val + 1) * u = i.val * u + u := by ring
      omega⟩ : Fin (r * u)) = pos := Fin.ext hpos
  simpa [hfin] using htb

/-- Reed–Muller low-degree extension of `f : (Fin (r * u) → Bool) → Bool` over `(ZMod p) ^ r`. -/
def rmEvalZMod (r u p : ℕ) [Fact p.Prime] (f : (Fin (r * u) → Bool) → Bool)
    (y : Fin r → ZMod p) : ZMod p :=
  ∑ z : Fin (r * u) → Bool,
    (if f z then (1 : ZMod p) else 0) * ∏ i : Fin r, lagrange1D u p (blockIdx r u i z) (y i)

theorem rmEvalZMod_xPt {r u p : ℕ} [Fact p.Prime] (h2u : 2 ^ u ≤ p)
    (f : (Fin (r * u) → Bool) → Bool) (x : Fin (r * u) → Bool) :
    rmEvalZMod r u p f (xPt r u p x) = if f x then 1 else 0 := by
  dsimp only [rmEvalZMod]
  rw [Finset.sum_eq_single x]
  · have hprod : ∏ i : Fin r, lagrange1D u p (blockIdx r u i x) (xPt r u p x i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact lagrange1D_self h2u (blockIdx r u i x)
    rw [hprod, mul_one]
  · intro z _ hne
    have hex : ∃ i : Fin r, blockIdx r u i x ≠ blockIdx r u i z := by
      by_contra hall
      push_neg at hall
      exact hne (eq_of_blockIdx_eq (fun i => (hall i).symm))
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod : ∏ i : Fin r, lagrange1D u p (blockIdx r u i z) (xPt r u p x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (lagrange1D_ne hi₀)
    rw [hprod, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Univariate polynomial version of `lagrange1D` composed with a polynomial `L : Polynomial (ZMod p)`. -/
noncomputable def lagrange1DPoly (u p : ℕ) [Fact p.Prime] (a : Fin (2 ^ u))
    (L : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∏ b ∈ Finset.univ.erase a,
    (L - Polynomial.C (b.val : ZMod p)) * Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹)

/-- Restriction of `rmEvalZMod r u p f` along the parabola `xp + T • u1 + T ^ 2 • u2`. -/
noncomputable def rmCurvePoly (r u p : ℕ) [Fact p.Prime] (f : (Fin (r * u) → Bool) → Bool)
    (xp u1 u2 : Fin r → ZMod p) : Polynomial (ZMod p) :=
  ∑ z : Fin (r * u) → Bool,
    Polynomial.C (if f z then (1 : ZMod p) else 0) *
      ∏ i : Fin r, lagrange1DPoly u p (blockIdx r u i z)
        (Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X + Polynomial.C (u2 i) * Polynomial.X ^ 2)

theorem rmCurvePoly_eval {r u p : ℕ} [Fact p.Prime] (f : (Fin (r * u) → Bool) → Bool)
    (xp u1 u2 : Fin r → ZMod p) (τ : ZMod p) :
    (rmCurvePoly r u p f xp u1 u2).eval τ =
      rmEvalZMod r u p f (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) := by
  dsimp only [rmCurvePoly, rmEvalZMod]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro z _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  dsimp only [lagrange1DPoly, lagrange1D]
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl; intro b _
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem rmCurvePoly_natDegree_le {r u p : ℕ} [Fact p.Prime] (f : (Fin (r * u) → Bool) → Bool)
    (xp u1 u2 : Fin r → ZMod p) :
    (rmCurvePoly r u p f xp u1 u2).natDegree ≤ 2 * r * (2 ^ u - 1) := by
  dsimp only [rmCurvePoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
  calc (Polynomial.C (if f z then (1 : ZMod p) else 0) * _).natDegree
      ≤ (Polynomial.C (if f z then (1 : ZMod p) else 0)).natDegree +
        (∏ i : Fin r, lagrange1DPoly u p (blockIdx r u i z)
          (Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X + Polynomial.C (u2 i) * Polynomial.X ^ 2)).natDegree :=
        Polynomial.natDegree_mul_le
    _ = (∏ i : Fin r, lagrange1DPoly u p (blockIdx r u i z)
          (Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X + Polynomial.C (u2 i) * Polynomial.X ^ 2)).natDegree := by
        rw [Polynomial.natDegree_C, zero_add]
    _ ≤ ∑ i : Fin r, (lagrange1DPoly u p (blockIdx r u i z)
          (Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X + Polynomial.C (u2 i) * Polynomial.X ^ 2)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin r, 2 * (2 ^ u - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [lagrange1DPoly]
        set L : Polynomial (ZMod p) :=
          Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X + Polynomial.C (u2 i) * Polynomial.X ^ 2
        have hL : L.natDegree ≤ 2 := by
          dsimp only [L]
          have h1 : (Polynomial.C (xp i) + Polynomial.C (u1 i) * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          have h2 : (Polynomial.C (u2 i) * Polynomial.X ^ 2).natDegree ≤ 2 :=
            le_trans Polynomial.natDegree_mul_le (by simp)
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) h2)
        calc (∏ b ∈ Finset.univ.erase (blockIdx r u i z),
                (L - Polynomial.C (b.val : ZMod p)) * Polynomial.C (((blockIdx r u i z).val - (b.val : ZMod p))⁻¹)).natDegree
            ≤ ∑ b ∈ Finset.univ.erase (blockIdx r u i z),
                ((L - Polynomial.C (b.val : ZMod p)) * Polynomial.C (((blockIdx r u i z).val - (b.val : ZMod p))⁻¹)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _b ∈ Finset.univ.erase (blockIdx r u i z), 2 := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hsub : (L - Polynomial.C (b.val : ZMod p)).natDegree ≤ 2 :=
                le_trans (Polynomial.natDegree_sub_le _ _) (max_le hL (by simp))
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_C, add_zero]
              exact hsub
          _ = (Finset.univ.erase (blockIdx r u i z)).card * 2 := by simp
          _ = (2 ^ u - 1) * 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          _ = 2 * (2 ^ u - 1) := by ring
    _ = 2 * r * (2 ^ u - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/- ### 2. Output Bit-Encoding & Shift-Averaging Over `(b₀, rem₀)` -/

/-- Decode `x : Fin m → Bool` into `r` coordinates of `ZMod p` by reading `r` consecutive `t`-bit blocks. -/
def decodePt (p t m r : ℕ) [NeZero p] (hrt : r * t ≤ m) (x : Fin m → Bool) : Fin r → ZMod p :=
  fun i => zmodOfBits p t (fun j : Fin t => x ⟨i.val * t + j.val, by
    have : (i.val + 1) * t ≤ r * t := Nat.mul_le_mul_right t i.isLt
    have : (i.val + 1) * t = i.val * t + t := by ring
    omega⟩)

/-- Canonical `m`-bit output of the Reed–Muller string function: `bitsOfZMod t (rmEvalZMod f (decodePt x))`
on the first `t` bits and `false` on the remaining `m - t` bits. -/
def rmOutBits (r u t m p : ℕ) [Fact p.Prime] (hrt : r * t ≤ m)
    (f : (Fin (r * u) → Bool) → Bool) (x : Fin m → Bool) : Fin m → Bool :=
  let val := rmEvalZMod r u p f (decodePt p t m r hrt x)
  fun j => if hj : j.val < t then bitsOfZMod t val ⟨j.val, hj⟩ else false

private theorem bitsToNat_testBit_eq {t : ℕ} (v : ℕ) (hv : v < 2 ^ t) :
    bitsToNat (fun j : Fin t => v.testBit j.val) = v := by
  induction t generalizing v with
  | zero => simp only [pow_zero] at hv; simp [bitsToNat]; omega
  | succ t ih =>
    simp only [bitsToNat, Fin.val_zero, Fin.val_succ]
    have hdiv : v / 2 < 2 ^ t := by rw [pow_succ'] at hv; omega
    have hfun : (fun i : Fin t => v.testBit (i.val + 1)) = (fun i : Fin t => (v / 2).testBit i.val) := by
      funext i; rw [Nat.testBit_succ]
    simp only [hfun, ih (v / 2) hdiv, Nat.testBit_zero]
    by_cases hmod : v % 2 = 1
    · simp [hmod]; omega
    · have h0 : v % 2 = 0 := by omega
      simp [h0]; omega

theorem decodePt_embedPt {p t m r : ℕ} [NeZero p] (hp : p ≤ 2 ^ t) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (b : Fin r → Bool) (rem : Fin (m - r * t) → Bool) (y : Fin r → ZMod p) :
    decodePt p t m r hrt (embedPt p t m r hrt ht0 b rem y) = y := by
  funext i
  dsimp only [decodePt, zmodOfBits]
  have hblock : (fun j : Fin t => embedPt p t m r hrt ht0 b rem y ⟨i.val * t + j.val, by
      have : (i.val + 1) * t ≤ r * t := Nat.mul_le_mul_right t i.isLt
      have : (i.val + 1) * t = i.val * t + t := by ring
      omega⟩) = embedCoord p t (b i) (y i) := by
    funext j
    dsimp only [embedPt]
    have hlt : i.val * t + j.val < r * t := by
      have : (i.val + 1) * t ≤ r * t := Nat.mul_le_mul_right t i.isLt
      have : (i.val + 1) * t = i.val * t + t := by ring
      omega
    rw [dif_pos hlt]
    have hdiv : (i.val * t + j.val) / t = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * t + j.val) % t = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hlt' : i.val * t + j.val < t * r := by rw [Nat.mul_comm t r]; exact hlt
    have hi_eq : (⟨(i.val * t + j.val) / t, Nat.div_lt_of_lt_mul hlt'⟩ : Fin r) = i :=
      Fin.ext hdiv
    have hj_eq : (⟨(i.val * t + j.val) % t, Nat.mod_lt _ ht0⟩ : Fin t) = j := Fin.ext hmod
    rw [hi_eq, hj_eq]
  rw [hblock]
  dsimp only [embedCoord]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rw [bitsToNat_testBit_eq _ hcond.2, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  · rw [bitsToNat_testBit_eq _ (lt_of_lt_of_le (ZMod.val_lt (y i)) hp), ZMod.natCast_zmod_val]

theorem embedPt_surj {p t m r : ℕ} [NeZero p] (hp_lo : 2 ^ (t - 1) < p) (hp_hi : p ≤ 2 ^ t)
    (hrt : r * t ≤ m) (ht0 : 0 < t) (x : Fin m → Bool) :
    ∃ (b : Fin r → Bool) (rem : Fin (m - r * t) → Bool) (y : Fin r → ZMod p),
      embedPt p t m r hrt ht0 b rem y = x := by
  have h2p : 2 ^ t < 2 * p := by
    have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  let natVal : Fin r → ℕ := fun i =>
    bitsToNat (fun j : Fin t => x ⟨i.val * t + j.val, by
      have : (i.val + 1) * t ≤ r * t := Nat.mul_le_mul_right t i.isLt
      have : (i.val + 1) * t = i.val * t + t := by ring
      omega⟩)
  let b : Fin r → Bool := fun i => decide (p ≤ natVal i)
  let y : Fin r → ZMod p := fun i => (natVal i : ZMod p)
  let rem : Fin (m - r * t) → Bool := fun k => x ⟨r * t + k.val, by omega⟩
  refine ⟨b, rem, y, ?_⟩
  funext pos
  dsimp only [embedPt]
  by_cases hpos : pos.val < r * t
  · rw [dif_pos hpos]
    let i : Fin r := ⟨pos.val / t, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos)⟩
    let j : Fin t := ⟨pos.val % t, Nat.mod_lt pos.val ht0⟩
    have hnv_lt : natVal i < 2 ^ t := bitsToNat_lt _
    have hv_eq : (if b i && decide ((y i).val + p < 2 ^ t) then (y i).val + p else (y i).val) = natVal i := by
      by_cases hge : p ≤ natVal i
      · have hsub_lt : natVal i - p < p := by omega
        have hyval : (y i).val = natVal i - p := by
          dsimp only [y]
          have hcast : (natVal i : ZMod p) = ((natVal i - p : ℕ) : ZMod p) := by
            have hadd : natVal i = (natVal i - p) + p := by omega
            conv_lhs => rw [hadd]
            rw [Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [hcast, ZMod.val_natCast_of_lt hsub_lt]
        have hbi : b i = true := decide_eq_true hge
        have hcond : (y i).val + p < 2 ^ t := by omega
        simp only [hbi, Bool.true_and, decide_eq_true hcond, ↓reduceIte]
        omega
      · have hbi : b i = false := decide_eq_false hge
        simp only [hbi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ZMod.val_natCast_of_lt (by omega)
    dsimp only [embedCoord]
    rw [hv_eq]
    dsimp only [natVal]
    rw [testBit_bitsToNat, dif_pos j.isLt]
    congr 1
    apply Fin.ext
    dsimp only [i, j]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod pos.val t
  · rw [dif_neg hpos]
    dsimp only [rem]
    congr 1; apply Fin.ext; dsimp only; omega

private lemma exists_ge_of_sum_ge {α : Type*} [Fintype α] [Nonempty α]
    (cnt : α → ℕ) (M K : ℕ) (h : Fintype.card α * M ≤ (∑ a : α, cnt a) * K) :
    ∃ a : α, M ≤ cnt a * K := by
  by_contra hno
  push_neg at hno
  have hlt : (∑ a : α, cnt a) * K < Fintype.card α * M := by
    rw [Finset.sum_mul]
    calc ∑ a : α, cnt a * K < ∑ _a : α, M :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hno a)
      _ = Fintype.card α * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- **Shift-Averaging Lemma**: if `(Pext, out)` agrees with `rmOutBits` on `≥ 1 / (s + 1)` fraction
of `{0, 1} ^ m`, there exist fixed `(b₀, rem₀)` such that `oracleEval Pext out ... b₀ rem₀` agrees
with `rmEvalZMod r u p f` on at least `p ^ r / (2 ^ r * (s + 1))` points of `(ZMod p) ^ r`! -/
theorem exists_good_shift {r u t m p : ℕ} [Fact p.Prime]
    (hp_lo : 2 ^ (t - 1) < p) (hp_hi : p ≤ 2 ^ t)
    (ht_le_m : t ≤ m) (hrt : r * t ≤ m) (ht0 : 0 < t)
    (Pext : NandProg m) (out : Fin m → ℕ)
    (h_out : List Bool → List Bool)
    (h_circ : ∀ (x : Fin m → Bool),
      h_out (List.ofFn x) = List.ofFn (fun j : Fin m => evalWire Pext x (out j)))
    (f : (Fin (r * u) → Bool) → Bool)
    (h_agree : 2 ^ m ≤ (Finset.univ.filter (fun x : Fin m → Bool =>
      h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))).card * (Pext.size + 1)) :
    ∃ (b₀ : Fin r → Bool) (rem₀ : Fin (m - r * t) → Bool),
      p ^ r ≤ (Finset.univ.filter (fun y : Fin r → ZMod p =>
        oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀ y = rmEvalZMod r u p f y)).card *
        (2 ^ r * (Pext.size + 1)) := by
  set GoodX := Finset.univ.filter (fun x : Fin m → Bool =>
    h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))
  let GoodY : (Fin r → Bool) → (Fin (m - r * t) → Bool) → Finset (Fin r → ZMod p) :=
    fun b rem => Finset.univ.filter (fun y : Fin r → ZMod p =>
      oracleEval (p := p) Pext out ht_le_m hrt ht0 b rem y = rmEvalZMod r u p f y)
  -- Every `x ∈ GoodX` has a preimage `(b, rem, y)` with `y ∈ GoodY b rem`
  set GoodTriples := Finset.univ.filter (fun tri : ((Fin r → Bool) × (Fin (m - r * t) → Bool)) × (Fin r → ZMod p) =>
    oracleEval (p := p) Pext out ht_le_m hrt ht0 tri.1.1 tri.1.2 tri.2 = rmEvalZMod r u p f tri.2)
  have hsub : GoodX ⊆ GoodTriples.image (fun tri => embedPt p t m r hrt ht0 tri.1.1 tri.1.2 tri.2) := by
    intro x hx
    simp only [GoodX, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨b, rem, y, hxy⟩ := embedPt_surj hp_lo hp_hi hrt ht0 x
    refine Finset.mem_image.mpr ⟨((b, rem), y), ?_, hxy⟩
    simp only [GoodTriples, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_circ x] at hx
    have hfun := List.ofFn_injective hx
    dsimp only [oracleEval]
    rw [hxy]
    have hbits : (fun j : Fin t => evalWire Pext x (out ⟨j.val, by omega⟩)) =
        bitsOfZMod t (rmEvalZMod r u p f y) := by
      funext j
      have hj := congrFun hfun ⟨j.val, by omega⟩
      dsimp only [rmOutBits] at hj
      rw [dif_pos j.isLt] at hj
      rw [hj, ← hxy, decodePt_embedPt hp_hi hrt ht0]
    rw [hbits, zmodOfBits_bitsOfZMod hp_hi]
  have hcard_le : GoodX.card ≤ GoodTriples.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- Rewrite `GoodTriples.card` as a sum over `(b, rem)`
  have hsum_tri : GoodTriples.card =
      ∑ br : (Fin r → Bool) × (Fin (m - r * t) → Bool), (GoodY br.1 br.2).card := by
    have h1 : GoodTriples.card = ∑ tri : ((Fin r → Bool) × (Fin (m - r * t) → Bool)) × (Fin r → ZMod p),
        if oracleEval (p := p) Pext out ht_le_m hrt ht0 tri.1.1 tri.1.2 tri.2 = rmEvalZMod r u p f tri.2 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro br _
    rw [Finset.card_filter]
  -- Pigeonhole over `(b, rem)`
  have hcard_br : Fintype.card ((Fin r → Bool) × (Fin (m - r * t) → Bool)) = 2 ^ r * 2 ^ (m - r * t) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
  have hpr : p ^ r ≤ 2 ^ (r * t) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hp_hi r
  have h2m : 2 ^ r * 2 ^ (m - r * t) * p ^ r ≤ 2 ^ r * 2 ^ m := by
    calc 2 ^ r * 2 ^ (m - r * t) * p ^ r
        ≤ 2 ^ r * 2 ^ (m - r * t) * 2 ^ (r * t) := Nat.mul_le_mul_left _ hpr
      _ = 2 ^ r * (2 ^ (m - r * t) * 2 ^ (r * t)) := by ring
      _ = 2 ^ r * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hrt]
  have hmul_gx : 2 ^ r * 2 ^ m ≤ GoodTriples.card * (2 ^ r * (Pext.size + 1)) := by
    calc 2 ^ r * 2 ^ m
        ≤ 2 ^ r * (GoodX.card * (Pext.size + 1)) := Nat.mul_le_mul_left _ h_agree
      _ = GoodX.card * (2 ^ r * (Pext.size + 1)) := by ring
      _ ≤ GoodTriples.card * (2 ^ r * (Pext.size + 1)) := Nat.mul_le_mul_right _ hcard_le
  have hsum_ge : Fintype.card ((Fin r → Bool) × (Fin (m - r * t) → Bool)) * p ^ r ≤
      (∑ br : (Fin r → Bool) × (Fin (m - r * t) → Bool), (GoodY br.1 br.2).card) *
        (2 ^ r * (Pext.size + 1)) := by
    rw [hcard_br, ← hsum_tri]
    exact le_trans h2m hmul_gx
  obtain ⟨⟨b₀, rem₀⟩, hbr⟩ :=
    exists_ge_of_sum_ge (fun br : (Fin r → Bool) × (Fin (m - r * t) → Bool) => (GoodY br.1 br.2).card)
      (p ^ r) (2 ^ r * (Pext.size + 1)) hsum_ge
  exact ⟨b₀, rem₀, hbr⟩

/- ### 3. Exact Pairwise Independence on Random Parabolas and Pure-`ℕ` Chebyshev Bound -/

/-- Number of nonzero `σ : ZMod p` where the raw parabola `xp + σ • v1 + σ ^ 2 • v2` hits `A`. -/
def Nraw {r p : ℕ} [Fact p.Prime] (A : Finset (Fin r → ZMod p)) (xp v1 v2 : Fin r → ZMod p) : ℕ :=
  (Finset.univ.filter (fun σ : ZMod p => σ ≠ 0 ∧ (fun i => xp i + σ * v1 i + σ ^ 2 * v2 i) ∈ A)).card

private theorem card_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun σ : ZMod p => σ ≠ 0)).card = p - 1 := by
  have heq : Finset.univ.filter (fun σ : ZMod p => σ ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
    ext σ; simp
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private theorem parabola_single_bijection {r p : ℕ} [Fact p.Prime]
    (xp : Fin r → ZMod p) (σ : ZMod p) (hσ : σ ≠ 0) :
    Function.Bijective (fun p12 : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      ((fun i => xp i + σ * p12.1 i + σ ^ 2 * p12.2 i), p12.2)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
    ((fun i => σ⁻¹ * (q.1 i - xp i - σ ^ 2 * q.2 i)), q.2), ?_, ?_⟩
  · intro ⟨v1, v2⟩
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only
    have : xp i + σ * v1 i + σ ^ 2 * v2 i - xp i - σ ^ 2 * v2 i = σ * v1 i := by ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
  · intro ⟨q1, v2⟩
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]; ring

private theorem parabola_pair_bijection {r p : ℕ} [Fact p.Prime]
    (xp : Fin r → ZMod p) (σ₁ σ₂ : ZMod p) (h1 : σ₁ ≠ 0) (h2 : σ₂ ≠ 0) (hne : σ₁ ≠ σ₂) :
    Function.Bijective (fun p12 : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      ((fun i => xp i + σ₁ * p12.1 i + σ₁ ^ 2 * p12.2 i),
       (fun i => xp i + σ₂ * p12.1 i + σ₂ ^ 2 * p12.2 i))) := by
  set det : ZMod p := σ₁ * σ₂ * (σ₂ - σ₁)
  have hdet : det ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) (sub_ne_zero.mpr hne.symm)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
    ((fun i => det⁻¹ * (σ₂ ^ 2 * (q.1 i - xp i) - σ₁ ^ 2 * (q.2 i - xp i))),
     (fun i => det⁻¹ * (σ₁ * (q.2 i - xp i) - σ₂ * (q.1 i - xp i)))), ?_, ?_⟩
  · intro ⟨v1, v2⟩
    apply Prod.ext <;> (funext i; dsimp only)
    · have hnum : σ₂ ^ 2 * (xp i + σ₁ * v1 i + σ₁ ^ 2 * v2 i - xp i) -
          σ₁ ^ 2 * (xp i + σ₂ * v1 i + σ₂ ^ 2 * v2 i - xp i) = det * v1 i := by
        dsimp only [det]; ring
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    · have hnum : σ₁ * (xp i + σ₂ * v1 i + σ₂ ^ 2 * v2 i - xp i) -
          σ₂ * (xp i + σ₁ * v1 i + σ₁ ^ 2 * v2 i - xp i) = det * v2 i := by
        dsimp only [det]; ring
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  · intro ⟨q1, q2⟩
    apply Prod.ext <;> (funext i; dsimp only)
    · have hnum : σ₁ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i)) +
          σ₁ ^ 2 * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i)) = det * (q1 i - xp i) := by
        dsimp only [det]; ring
      calc xp i + σ₁ * (det⁻¹ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i))) +
            σ₁ ^ 2 * (det⁻¹ * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i)))
          = xp i + det⁻¹ * (σ₁ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i)) +
              σ₁ ^ 2 * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i))) := by ring
        _ = xp i + det⁻¹ * (det * (q1 i - xp i)) := by rw [hnum]
        _ = xp i + (q1 i - xp i) := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
        _ = q1 i := by ring
    · have hnum : σ₂ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i)) +
          σ₂ ^ 2 * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i)) = det * (q2 i - xp i) := by
        dsimp only [det]; ring
      calc xp i + σ₂ * (det⁻¹ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i))) +
            σ₂ ^ 2 * (det⁻¹ * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i)))
          = xp i + det⁻¹ * (σ₂ * (σ₂ ^ 2 * (q1 i - xp i) - σ₁ ^ 2 * (q2 i - xp i)) +
              σ₂ ^ 2 * (σ₁ * (q2 i - xp i) - σ₂ * (q1 i - xp i))) := by ring
        _ = xp i + det⁻¹ * (det * (q2 i - xp i)) := by rw [hnum]
        _ = xp i + (q2 i - xp i) := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
        _ = q2 i := by ring

theorem sum_Nraw {r p : ℕ} [Fact p.Prime] (A : Finset (Fin r → ZMod p)) (xp : Fin r → ZMod p) :
    ∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p), Nraw A xp p12.1 p12.2 =
      (p - 1) * p ^ r * A.card := by
  have hexp : ∀ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
      Nraw A xp p12.1 p12.2 =
        ∑ σ ∈ Finset.univ.filter (fun σ : ZMod p => σ ≠ 0),
          if (fun i => xp i + σ * p12.1 i + σ ^ 2 * p12.2 i) ∈ A then 1 else 0 := by
    intro p12
    dsimp only [Nraw]
    rw [Finset.card_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro σ _
    by_cases hσ : σ ≠ 0 <;> simp [hσ]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ σ ∈ Finset.univ.filter (fun σ : ZMod p => σ ≠ 0),
      (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
        if (fun i => xp i + σ * p12.1 i + σ ^ 2 * p12.2 i) ∈ A then 1 else 0) =
      p ^ r * A.card := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := (Finset.mem_filter.mp hσ).2
    let e := Equiv.ofBijective _ (parabola_single_bijection xp σ hσ0)
    have hbij : (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
        if (e p12).1 ∈ A then 1 else 0) =
        ∑ q : (Fin r → ZMod p) × (Fin r → ZMod p), if q.1 ∈ A then 1 else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    change (∑ p12, if (e p12).1 ∈ A then 1 else 0) = _
    rw [hbij, Fintype.sum_prod_type]
    have hconst : ∀ x : Fin r → ZMod p,
        (∑ _y : Fin r → ZMod p, if x ∈ A then (1 : ℕ) else 0) = if x ∈ A then p ^ r else 0 := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      split_ifs <;> simp
    simp_rw [hconst]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      show (Finset.univ.filter (· ∈ A)) = A by ext; simp]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_zmod_ne_zero, smul_eq_mul]
  ring

theorem sum_Nraw_sq {r p : ℕ} [Fact p.Prime] (A : Finset (Fin r → ZMod p)) (xp : Fin r → ZMod p) :
    ∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p), (Nraw A xp p12.1 p12.2) ^ 2 =
      (p - 1) * p ^ r * A.card + (p - 1) * (p - 2) * A.card ^ 2 := by
  set S := Finset.univ.filter (fun σ : ZMod p => σ ≠ 0)
  have hexp : ∀ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
      (Nraw A xp p12.1 p12.2) ^ 2 =
        ∑ σ₁ ∈ S, ∑ σ₂ ∈ S,
          if (fun i => xp i + σ₁ * p12.1 i + σ₁ ^ 2 * p12.2 i) ∈ A ∧
             (fun i => xp i + σ₂ * p12.1 i + σ₂ ^ 2 * p12.2 i) ∈ A then 1 else 0 := by
    intro p12
    have h1 : Nraw A xp p12.1 p12.2 =
        ∑ σ ∈ S, if (fun i => xp i + σ * p12.1 i + σ ^ 2 * p12.2 i) ∈ A then 1 else 0 := by
      dsimp only [Nraw, S]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro σ _; by_cases hσ : σ ≠ 0 <;> simp [hσ]
    rw [sq, h1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro σ₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ₂ _
    split_ifs <;> simp_all
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ σ₁ ∈ S,
      (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p), ∑ σ₂ ∈ S,
        if (fun i => xp i + σ₁ * p12.1 i + σ₁ ^ 2 * p12.2 i) ∈ A ∧
           (fun i => xp i + σ₂ * p12.1 i + σ₂ ^ 2 * p12.2 i) ∈ A then 1 else 0) =
      p ^ r * A.card + (p - 2) * A.card ^ 2 := by
    intro σ₁ hσ₁
    have h1 : σ₁ ≠ 0 := (Finset.mem_filter.mp hσ₁).2
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hσ₁]
    congr 1
    · let e := Equiv.ofBijective _ (parabola_single_bijection xp σ₁ h1)
      have hbij : (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
          if (e p12).1 ∈ A ∧ (e p12).1 ∈ A then 1 else 0) =
          ∑ q : (Fin r → ZMod p) × (Fin r → ZMod p), if q.1 ∈ A then 1 else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => by simp)
      change (∑ p12, if (e p12).1 ∈ A ∧ (e p12).1 ∈ A then 1 else 0) = _
      rw [hbij, Fintype.sum_prod_type]
      have hconst : ∀ x : Fin r → ZMod p,
          (∑ _y : Fin r → ZMod p, if x ∈ A then (1 : ℕ) else 0) = if x ∈ A then p ^ r else 0 := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        split_ifs <;> simp
      simp_rw [hconst]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        show (Finset.univ.filter (· ∈ A)) = A by ext; simp]
      ring
    · have hoff : ∀ σ₂ ∈ S.erase σ₁,
          (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
            if (fun i => xp i + σ₁ * p12.1 i + σ₁ ^ 2 * p12.2 i) ∈ A ∧
               (fun i => xp i + σ₂ * p12.1 i + σ₂ ^ 2 * p12.2 i) ∈ A then 1 else 0) =
          A.card ^ 2 := by
        intro σ₂ hσ₂
        have hne : σ₁ ≠ σ₂ := (Finset.ne_of_mem_erase hσ₂).symm
        have h2 : σ₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hσ₂)).2
        let e := Equiv.ofBijective _ (parabola_pair_bijection xp σ₁ σ₂ h1 h2 hne)
        have hbij : (∑ p12 : (Fin r → ZMod p) × (Fin r → ZMod p),
            if (e p12).1 ∈ A ∧ (e p12).2 ∈ A then 1 else 0) =
            ∑ q : (Fin r → ZMod p) × (Fin r → ZMod p), if q.1 ∈ A ∧ q.2 ∈ A then 1 else 0 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        change (∑ p12, if (e p12).1 ∈ A ∧ (e p12).2 ∈ A then 1 else 0) = _
        rw [hbij, Fintype.sum_prod_type]
        have hinner2 : ∀ q1 : Fin r → ZMod p,
            (∑ q2 : Fin r → ZMod p, if q1 ∈ A ∧ q2 ∈ A then 1 else 0) =
            if q1 ∈ A then A.card else 0 := by
          intro q1
          by_cases hq1 : q1 ∈ A
          · simp only [hq1, true_and, ↓reduceIte, ← Finset.card_filter]
            congr 1; ext; simp
          · simp [hq1]
        simp_rw [hinner2]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          show (Finset.univ.filter (· ∈ A)) = A by ext; simp, sq]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hσ₁,
        card_zmod_ne_zero, smul_eq_mul]
      have hp2 : p - 1 - 1 = p - 2 := by omega
      rw [hp2]
  rw [Finset.sum_congr rfl hswap, Finset.sum_const, card_zmod_ne_zero, smul_eq_mul]
  ring

/-- **Pure-`ℕ` Chebyshev Bound on Bad Parabolas**:
if `p ^ r ≤ A.card * K` (`1 ≤ K`), then the set of `(a, b)` whose raw parabola hits `A` fewer than
`(p - 1) / (2 * K)` times satisfies `B_bad.card * (p - 1) ≤ 4 * K * p ^ (2 * r)`! -/
theorem bad_parabola_card_le {r p K : ℕ} [Fact p.Prime]
    (A : Finset (Fin r → ZMod p)) (xp : Fin r → ZMod p)
    (hK : 1 ≤ K) (hA : p ^ r ≤ A.card * K) :
    (Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      2 * K * Nraw A xp (fun i => ab.1 i - ab.2 i - xp i) ab.2 < p - 1)).card * (p - 1) ≤
      4 * K * p ^ (2 * r) := by
  -- Reindex `(a, b) ↦ (a - b - xp, b)`
  let e : ((Fin r → ZMod p) × (Fin r → ZMod p)) ≃ ((Fin r → ZMod p) × (Fin r → ZMod p)) :=
    { toFun := fun ab => (fun i => ab.1 i - ab.2 i - xp i, ab.2)
      invFun := fun v => (fun i => v.1 i + v.2 i + xp i, v.2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by dsimp only; ring) rfl
      right_inv := fun ⟨v1, v2⟩ => Prod.ext (funext fun i => by dsimp only; ring) rfl }
  set Bv := Finset.univ.filter (fun v : (Fin r → ZMod p) × (Fin r → ZMod p) =>
    2 * K * Nraw A xp v.1 v.2 < p - 1)
  have hcard_eq : (Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      2 * K * Nraw A xp (fun i => ab.1 i - ab.2 i - xp i) ab.2 < p - 1)).card = Bv.card := by
    refine Finset.card_bij (fun ab _ => e ab) (fun ab hab => ?_) (fun _ _ _ _ h => e.injective h)
      (fun v hv => ⟨e.symm v, ?_, e.apply_symm_apply v⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Bv, Finset.mem_filter, Finset.mem_univ, true_and, e]; exact hab
    · simp only [Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (fun i => (e.symm v).1 i - (e.symm v).2 i - xp i) = v.1 := by
        funext i; change (v.1 i + v.2 i + xp i) - v.2 i - xp i = v.1 i; ring
      rw [heq]; exact hv
  rw [hcard_eq]
  -- Cast to `ℚ` for exact Chebyshev variance identity
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hpr_pos : (0 : ℚ) < (p : ℚ) ^ r := pow_pos hp_pos r
  have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  set μ : ℚ := ((p - 1 : ℕ) : ℚ) * (A.card : ℚ) / (p : ℚ) ^ r
  have hA_q : (p : ℚ) ^ r ≤ (A.card : ℚ) * (K : ℚ) := by exact_mod_cast hA
  have hμ_ge : ((p - 1 : ℕ) : ℚ) / (K : ℚ) ≤ μ := by
    dsimp only [μ]
    rw [div_le_div_iff₀ hK_pos hpr_pos]
    have h1 := mul_le_mul_of_nonneg_left hA_q (le_of_lt hp1_pos)
    linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hp1_pos hK_pos) hμ_ge
  -- Exact sum of `(Nraw - μ)^2` over `v`
  have hsum1_q : (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), (Nraw A xp v.1 v.2 : ℚ)) =
      ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ) := by
    exact_mod_cast sum_Nraw A xp
  have hsum2_q : (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), ((Nraw A xp v.1 v.2 : ℚ) ^ 2)) =
      ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ) +
      ((p - 1 : ℕ) : ℚ) * ((p - 2 : ℕ) : ℚ) * (A.card : ℚ) ^ 2 := by
    have h := sum_Nraw_sq A xp
    have hcast : ((∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), (Nraw A xp v.1 v.2) ^ 2 : ℕ) : ℚ) =
        (((p - 1) * p ^ r * A.card + (p - 1) * (p - 2) * A.card ^ 2 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hcard_univ : (Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p)) : ℚ) = (p : ℚ) ^ (2 * r) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, ← two_mul]
    push_cast; rfl
  have hvar_le : (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), ((Nraw A xp v.1 v.2 : ℚ) - μ) ^ 2) ≤
      (p : ℚ) ^ (2 * r) * μ := by
    have hexpand : (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), ((Nraw A xp v.1 v.2 : ℚ) - μ) ^ 2) =
        (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), (Nraw A xp v.1 v.2 : ℚ) ^ 2) -
        2 * μ * (∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), (Nraw A xp v.1 v.2 : ℚ)) +
        (Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p)) : ℚ) * μ ^ 2 := by
      have hsub_sq : ∀ v : (Fin r → ZMod p) × (Fin r → ZMod p),
          ((Nraw A xp v.1 v.2 : ℚ) - μ) ^ 2 =
          (Nraw A xp v.1 v.2 : ℚ) ^ 2 - (2 * μ) * (Nraw A xp v.1 v.2 : ℚ) + μ ^ 2 := fun v => by ring
      simp_rw [hsub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexpand, hsum1_q, hsum2_q, hcard_univ]
    have hpr2 : (p : ℚ) ^ (2 * r) = (p : ℚ) ^ r * (p : ℚ) ^ r := by rw [two_mul, pow_add]
    have hp2_le : ((p - 2 : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : p - 2 ≤ p - 1)
    have hμ_def : (p : ℚ) ^ r * μ = ((p - 1 : ℕ) : ℚ) * (A.card : ℚ) := by
      dsimp only [μ]; field_simp [ne_of_gt hpr_pos]
    have hmid : -2 * μ * (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ)) +
        (p : ℚ) ^ (2 * r) * μ ^ 2 = -(((p - 1 : ℕ) : ℚ) ^ 2 * (A.card : ℚ) ^ 2) := by
      rw [hpr2]
      calc -2 * μ * (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ)) + (p : ℚ) ^ r * (p : ℚ) ^ r * μ ^ 2
          = -2 * ((p : ℚ) ^ r * μ) * (((p - 1 : ℕ) : ℚ) * (A.card : ℚ)) + ((p : ℚ) ^ r * μ) ^ 2 := by ring
        _ = -(((p - 1 : ℕ) : ℚ) ^ 2 * (A.card : ℚ) ^ 2) := by rw [hμ_def]; ring
    have hrhs : (p : ℚ) ^ (2 * r) * μ = ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ) := by
      rw [hpr2, mul_assoc, hμ_def]; ring
    have hnonpos : ((p - 1 : ℕ) : ℚ) * ((p - 2 : ℕ) : ℚ) * (A.card : ℚ) ^ 2 -
        ((p - 1 : ℕ) : ℚ) ^ 2 * (A.card : ℚ) ^ 2 ≤ 0 := by
      have hfac : ((p - 1 : ℕ) : ℚ) * ((p - 2 : ℕ) : ℚ) * (A.card : ℚ) ^ 2 -
          ((p - 1 : ℕ) : ℚ) ^ 2 * (A.card : ℚ) ^ 2 =
          (((p - 2 : ℕ) : ℚ) - ((p - 1 : ℕ) : ℚ)) * (((p - 1 : ℕ) : ℚ) * (A.card : ℚ) ^ 2) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (le_of_lt hp1_pos) (sq_nonneg _))
    have hrearr :
        (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ) +
          ((p - 1 : ℕ) : ℚ) * ((p - 2 : ℕ) : ℚ) * (A.card : ℚ) ^ 2) -
        2 * μ * (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ)) + (p : ℚ) ^ (2 * r) * μ ^ 2 =
        ((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ) +
        ((p - 1 : ℕ) : ℚ) * ((p - 2 : ℕ) : ℚ) * (A.card : ℚ) ^ 2 +
        (-2 * μ * (((p - 1 : ℕ) : ℚ) * (p : ℚ) ^ r * (A.card : ℚ)) + (p : ℚ) ^ (2 * r) * μ ^ 2) := by ring
    rw [hrearr, hmid, hrhs]
    linarith
  -- Lower bound the sum over `Bv`
  let sqDiff : (Fin r → ZMod p) × (Fin r → ZMod p) → ℚ := fun v => ((Nraw A xp v.1 v.2 : ℚ) - μ) ^ 2
  have hlow : (Bv.card : ℚ) * (μ / 2) ^ 2 ≤ ∑ v : (Fin r → ZMod p) × (Fin r → ZMod p), sqDiff v := by
    calc (Bv.card : ℚ) * (μ / 2) ^ 2
        = ∑ _v ∈ Bv, (μ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Bv, sqDiff v := by
          refine Finset.sum_le_sum fun v hv => ?_
          dsimp only [sqDiff]
          have hlt : 2 * K * Nraw A xp v.1 v.2 < p - 1 := (Finset.mem_filter.mp hv).2
          have hlt_q : 2 * (K : ℚ) * (Nraw A xp v.1 v.2 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hlt
          have hN_lt : (Nraw A xp v.1 v.2 : ℚ) < μ / 2 := by
            have h1 : (Nraw A xp v.1 v.2 : ℚ) < ((p - 1 : ℕ) : ℚ) / (2 * (K : ℚ)) := by
              rw [lt_div_iff₀ (by linarith)]; linarith
            have h2 : ((p - 1 : ℕ) : ℚ) / (2 * (K : ℚ)) = (((p - 1 : ℕ) : ℚ) / (K : ℚ)) / 2 := by ring
            linarith
          have hdiff : μ / 2 ≤ μ - (Nraw A xp v.1 v.2 : ℚ) := by linarith
          have hsq : (μ / 2) ^ 2 ≤ (μ - (Nraw A xp v.1 v.2 : ℚ)) ^ 2 := by nlinarith
          have hsym : ((Nraw A xp v.1 v.2 : ℚ) - μ) ^ 2 = (μ - (Nraw A xp v.1 v.2 : ℚ)) ^ 2 := by ring
          linarith
      _ ≤ ∑ v ∈ Finset.univ, sqDiff v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bv) (fun _ _ _ => sq_nonneg _)
  -- Conclude `Bv.card * μ ≤ 4 * p ^ (2 * r)`, then use `(p - 1) / K ≤ μ`
  have hbv_μ : (Bv.card : ℚ) * μ ≤ 4 * (p : ℚ) ^ (2 * r) := by
    have htr : (Bv.card : ℚ) * (μ / 2) ^ 2 ≤ (p : ℚ) ^ (2 * r) * μ := le_trans hlow hvar_le
    have h1 : (Bv.card : ℚ) * μ ^ 2 ≤ 4 * (p : ℚ) ^ (2 * r) * μ := by linarith
    nlinarith
  have hbv_q : (Bv.card : ℚ) * ((p - 1 : ℕ) : ℚ) ≤ 4 * (K : ℚ) * (p : ℚ) ^ (2 * r) := by
    have h1 : (Bv.card : ℚ) * (((p - 1 : ℕ) : ℚ) / (K : ℚ)) ≤ (Bv.card : ℚ) * μ :=
      mul_le_mul_of_nonneg_left hμ_ge (Nat.cast_nonneg _)
    have h2 : (Bv.card : ℚ) * (((p - 1 : ℕ) : ℚ) / (K : ℚ)) ≤ 4 * (p : ℚ) ^ (2 * r) := le_trans h1 hbv_μ
    have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hK_pos)
    have hlhs : (Bv.card : ℚ) * (((p - 1 : ℕ) : ℚ) / (K : ℚ)) * (K : ℚ) =
        (Bv.card : ℚ) * ((p - 1 : ℕ) : ℚ) := by field_simp [ne_of_gt hK_pos]
    linarith
  exact_mod_cast hbv_q

/- ### 4. Canonical Parabola Bijection, Sudan + Hensel Correctness, and Single-Trial Error Bound -/

/-- Canonical direction set: nonzero vectors `u1 : Fin r → ZMod p` whose first nonzero coordinate is `1`. -/
def isCanonDir {r p : ℕ} [Fact p.Prime] (u1 : Fin r → ZMod p) : Bool :=
  match (List.finRange r).find? (fun i => decide (u1 i ≠ 0)) with
  | some iStar => decide (u1 iStar = 1)
  | none => false

private theorem find?_scale_eq {r p : ℕ} [Fact p.Prime] (lam : ZMod p) (hlam : lam ≠ 0)
    (u1 : Fin r → ZMod p) :
    (List.finRange r).find? (fun i => decide (lam * u1 i ≠ 0)) =
      (List.finRange r).find? (fun i => decide (u1 i ≠ 0)) := by
  congr 1; funext i
  by_cases hu : u1 i = 0
  · simp [hu]
  · simp [hu, mul_ne_zero hlam hu]

private theorem toBivPoly_unpack_ne_zero {p D ℓ : ℕ} [Fact p.Prime]
    (hp_grid : p + 1 ≤ (D + 1) * (ℓ + 1)) (qVec : Fin (p + 1) → ZMod p) (hnz : qVec ≠ 0) :
    let q : Fin (D + 1) → Fin (ℓ + 1) → ZMod p := fun i j =>
      if h : i.val * (ℓ + 1) + j.val < p + 1 then qVec ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0
    toBivPoly q ≠ 0 := by
  intro q hzero
  have hex : ∃ col : Fin (p + 1), qVec col ≠ 0 := by
    by_contra hall; push_neg at hall; exact hnz (funext hall)
  obtain ⟨col, hcol⟩ := hex
  let i₀ : Fin (D + 1) := ⟨col.val / (ℓ + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
  let j₀ : Fin (ℓ + 1) := ⟨col.val % (ℓ + 1), Nat.mod_lt col.val (by omega)⟩
  have hidx : i₀.val * (ℓ + 1) + j₀.val = col.val := by
    dsimp only [i₀, j₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod col.val (ℓ + 1)
  have hqij : q i₀ j₀ = qVec col := by
    dsimp only [q]
    rw [dif_pos (by omega : i₀.val * (ℓ + 1) + j₀.val < p + 1)]
    congr 1; exact Fin.ext hidx
  have hcoeff : ((toBivPoly q).coeff j₀.val).coeff i₀.val = q i₀ j₀ := by
    dsimp only [toBivPoly]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j₀ (fun j _ hne => by simp [Fin.val_ne_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [Fin.val_ne_of_ne hne])
      (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
  rw [hzero, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff
  exact hcol (hqij.symm.trans hcoeff.symm)

private theorem evalBiv_eq_eval_comp' {𝔽 : Type*} [Field 𝔽] (Q : Polynomial (Polynomial 𝔽))
    (g : Polynomial 𝔽) (t : 𝔽) :
    (Q.eval g).eval t = evalBiv Q t (g.eval t) := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, evalBiv, Polynomial.map_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, evalBiv, Polynomial.map_monomial,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.coe_evalRingHom]

private theorem evalBiv_unpack_eq_zero {p D ℓ : ℕ} [Fact p.Prime] (hp0 : 0 < p)
    (hp_grid : p + 1 ≤ (D + 1) * (ℓ + 1)) (ys : Fin p → ZMod p) (row : Fin p) :
    let A : Fin p → Fin (p + 1) → ZMod p := fun r' col =>
      (r'.val : ZMod p) ^ (col.val / (ℓ + 1)) * (ys r') ^ (col.val % (ℓ + 1))
    let qVec := gjKernel hp0 A
    let q : Fin (D + 1) → Fin (ℓ + 1) → ZMod p := fun i j =>
      if h : i.val * (ℓ + 1) + j.val < p + 1 then qVec ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0
    evalBiv (toBivPoly q) (row.val : ZMod p) (ys row) = 0 := by
  intro A qVec q
  rw [toBivPoly_evalBiv]
  have hker := gjKernel_spec hp0 A row
  rw [← hker]
  -- Biject nonzero terms `(i, j)` with `i * (ℓ + 1) + j < p + 1` to `col : Fin (p + 1)`
  have hsum_prod : (∑ j : Fin (ℓ + 1), (∑ i : Fin (D + 1), q i j * (row.val : ZMod p) ^ i.val) * (ys row) ^ j.val) =
      ∑ ij : Fin (D + 1) × Fin (ℓ + 1), q ij.1 ij.2 * (row.val : ZMod p) ^ ij.1.val * (ys row) ^ ij.2.val := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [hsum_prod]
  let S_lt := Finset.univ.filter (fun ij : Fin (D + 1) × Fin (ℓ + 1) => ij.1.val * (ℓ + 1) + ij.2.val < p + 1)
  have hsub : (∑ ij : Fin (D + 1) × Fin (ℓ + 1),
      q ij.1 ij.2 * (row.val : ZMod p) ^ ij.1.val * (ys row) ^ ij.2.val) =
      ∑ ij ∈ S_lt, q ij.1 ij.2 * (row.val : ZMod p) ^ ij.1.val * (ys row) ^ ij.2.val := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ij _ hnot => ?_
    have hge : ¬ ij.1.val * (ℓ + 1) + ij.2.val < p + 1 := by
      simpa [S_lt] using hnot
    dsimp only [q]; rw [dif_neg hge, zero_mul, zero_mul]
  rw [hsub]
  refine Finset.sum_bij
    (fun ij hij => ⟨ij.1.val * (ℓ + 1) + ij.2.val, (Finset.mem_filter.mp hij).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq => by
      have hv : i₁.val * (ℓ + 1) + j₁.val = i₂.val * (ℓ + 1) + j₂.val := congrArg Fin.val heq
      have hi : i₁.val = i₂.val := by
        have h1 : (i₁.val * (ℓ + 1) + j₁.val) / (ℓ + 1) = i₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
        have h2 : (i₂.val * (ℓ + 1) + j₂.val) / (ℓ + 1) = i₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
        rw [← h1, hv, h2]
      have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj))
    (fun col _ => by
      let i₀ : Fin (D + 1) := ⟨col.val / (ℓ + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let j₀ : Fin (ℓ + 1) := ⟨col.val % (ℓ + 1), Nat.mod_lt col.val (by omega)⟩
      have hidx : i₀.val * (ℓ + 1) + j₀.val = col.val := by
        dsimp only [i₀, j₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod col.val (ℓ + 1)
      exact ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext hidx⟩)
    (fun ⟨i, j⟩ hij => by
      have hlt : i.val * (ℓ + 1) + j.val < p + 1 := (Finset.mem_filter.mp hij).2
      dsimp only [q, A]
      rw [dif_pos hlt]
      have hdiv : (i.val * (ℓ + 1) + j.val) / (ℓ + 1) = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * (ℓ + 1) + j.val) % (ℓ + 1) = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [hdiv, hmod]; ring)

/-- **Single-Trial Error Bound**: under explicit parameter inequalities, for EVERY input
`x : Fin (r * u) → Bool`, at most `p ^ (2 * r) / 16` advice pairs `(a, b)` fail to decode `f x`! -/
theorem single_trial_fail_card_le {r u p D ℓ K : ℕ} [Fact p.Prime]
    (hp0 : 0 < p) (h2u : 2 ^ u ≤ p) (hℓ_lt_p : ℓ < p)
    (hp_grid : p + 1 ≤ (D + 1) * (ℓ + 1)) (hK : 1 ≤ K)
    (O : (Fin r → ZMod p) → ZMod p) (f : (Fin (r * u) → Bool) → Bool)
    (hO : p ^ r ≤ (Finset.univ.filter (fun y : Fin r → ZMod p => O y = rmEvalZMod r u p f y)).card * K)
    (h_deg_cond : 2 * K * (D + ℓ * (2 * r * (2 ^ u - 1))) + 1 < p - 1)
    (h_cheb_cond : 192 * K ≤ p - 1)
    (h_lam_cond : 48 * (D + ℓ * (2 * r * (2 ^ u - 1))) ≤ p - 1)
    (h_zero_cond : 48 ≤ p ^ r)
    (x : Fin (r * u) → Bool) :
    16 * (Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
      stvSingleEval (D := D) (ℓ := ℓ) (d := 2 * r * (2 ^ u - 1)) hp0 O ab.1 ab.2
        (rmEvalZMod r u p f ab.1) x ≠ f x)).card ≤ p ^ (2 * r) := by
  set d_c := 2 * r * (2 ^ u - 1)
  set W := D + ℓ * d_c
  set xp := xPt r u p x
  set A := Finset.univ.filter (fun y : Fin r → ZMod p => O y = rmEvalZMod r u p f y)
  set Fail := Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
    stvSingleEval (D := D) (ℓ := ℓ) (d := d_c) hp0 O ab.1 ab.2 (rmEvalZMod r u p f ab.1) x ≠ f x)
  -- Partition `Fail` into 3 pieces:
  -- (1) `E_zero`: `a - b - xp = 0`
  -- (2) `E_cheb`: `2 * K * Nraw A xp (a - b - xp) b < p - 1`
  -- (3) `E_lam`: `a - b - xp ≠ 0 ∧ p - 1 ≤ 2 * K * Nraw A xp (a - b - xp) b ∧ ab ∈ Fail`
  set E_zero := Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
    (fun i => ab.1 i - ab.2 i - xp i) = 0)
  set E_cheb := Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
    2 * K * Nraw A xp (fun i => ab.1 i - ab.2 i - xp i) ab.2 < p - 1)
  set E_lam := Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
    (fun i => ab.1 i - ab.2 i - xp i) ≠ 0 ∧
    p - 1 ≤ 2 * K * Nraw A xp (fun i => ab.1 i - ab.2 i - xp i) ab.2 ∧
    stvSingleEval (D := D) (ℓ := ℓ) (d := d_c) hp0 O ab.1 ab.2 (rmEvalZMod r u p f ab.1) x ≠ f x)
  have hcover : Fail ⊆ E_zero ∪ (E_cheb ∪ E_lam) := by
    intro ab hab
    simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp only [Finset.mem_union, E_zero, E_cheb, E_lam, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : (fun i => ab.1 i - ab.2 i - xp i) = 0
    · left; exact hw
    · right
      by_cases hch : 2 * K * Nraw A xp (fun i => ab.1 i - ab.2 i - xp i) ab.2 < p - 1
      · left; exact hch
      · right; exact ⟨hw, by omega, hab⟩
  have hfail_le : Fail.card ≤ E_zero.card + E_cheb.card + E_lam.card := by
    calc Fail.card ≤ (E_zero ∪ (E_cheb ∪ E_lam)).card := Finset.card_le_card hcover
      _ ≤ E_zero.card + (E_cheb ∪ E_lam).card := Finset.card_union_le _ _
      _ ≤ E_zero.card + (E_cheb.card + E_lam.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E_zero.card + E_cheb.card + E_lam.card := by omega
  -- Bound (1): `E_zero.card = p ^ r`
  have hE_zero : E_zero.card ≤ p ^ r := by
    have hbij : E_zero.card = (Finset.univ : Finset (Fin r → ZMod p)).card := by
      refine Finset.card_bij (fun ab _ => ab.2) (fun _ _ => Finset.mem_univ _)
        (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hbeq => by
          dsimp only at hbeq; subst hbeq
          simp only [E_zero, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          refine Prod.ext (funext fun i => ?_) rfl
          have h1i : a₁ i - b₁ i - xp i = 0 := congrFun h1 i
          have h2i : a₂ i - b₁ i - xp i = 0 := congrFun h2 i
          linear_combination h1i - h2i)
        (fun b _ => ⟨(fun i => b i + xp i, b), by
          simp only [E_zero, Finset.mem_filter, Finset.mem_univ, true_and]
          funext i; dsimp only [Pi.zero_apply]; ring, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  -- Bound (2): `E_cheb.card * (p - 1) ≤ 4 * K * p ^ (2 * r)`
  have hE_cheb : E_cheb.card * (p - 1) ≤ 4 * K * p ^ (2 * r) :=
    bad_parabola_card_le A xp hK hO
  -- Bound (3): `E_lam.card * (p - 1) ≤ W * p ^ (2 * r)`
  have hE_lam : E_lam.card * (p - 1) ≤ W * p ^ (2 * r) := by
    set CanonDir := Finset.univ.filter (fun u1 : Fin r → ZMod p => isCanonDir u1 = true)
    set ZStar := Finset.univ.filter (fun lam : ZMod p => lam ≠ 0)
    -- Canonical bijection `(CanonDir × (Fin r → ZMod p)) × ZStar → {(a, b) | a - b - xp ≠ 0}`
    let toAB : ((Fin r → ZMod p) × (Fin r → ZMod p)) × ZMod p → (Fin r → ZMod p) × (Fin r → ZMod p) :=
      fun t => ((fun i => xp i + t.2 * t.1.1 i + t.2 ^ 2 * t.1.2 i), (fun i => t.2 ^ 2 * t.1.2 i))
    -- First show `CanonDir.card * (p - 1) ≤ p ^ r`
    have hcanon_card : CanonDir.card * (p - 1) ≤ p ^ r := by
      have hinj : (CanonDir ×ˢ ZStar).card ≤ (Finset.univ : Finset (Fin r → ZMod p)).card := by
        have h1 := Finset.card_le_card (Finset.subset_univ ((CanonDir ×ˢ ZStar).image (fun p' => fun i => p'.2 * p'.1 i)))
        rw [Finset.card_image_of_injOn] at h1
        · exact h1
        · intro ⟨u₁, l₁⟩ h1 ⟨u₂, l₂⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, CanonDir, ZStar, Finset.mem_filter,
            Finset.mem_univ, true_and] at h1 h2
          have hl1 : l₁ ≠ 0 := h1.2
          have hl2 : l₂ ≠ 0 := h2.2
          have hfind : (List.finRange r).find? (fun i => decide (u₁ i ≠ 0)) =
              (List.finRange r).find? (fun i => decide (u₂ i ≠ 0)) := by
            have hfun : (fun i => decide (l₁ * u₁ i ≠ 0)) = (fun i => decide (l₂ * u₂ i ≠ 0)) := by
              funext i
              have hi := congrFun heq i
              dsimp only at hi
              rw [hi]
            rw [← find?_scale_eq l₁ hl1 u₁, ← find?_scale_eq l₂ hl2 u₂, hfun]
          dsimp only [isCanonDir] at h1 h2
          cases hf1 : (List.finRange r).find? (fun i => decide (u₁ i ≠ 0)) with
          | none => rw [hf1] at h1; exact (Bool.false_ne_true h1.1).elim
          | some iStar =>
            rw [hf1] at h1 hfind
            rw [← hfind] at h2
            simp only [decide_eq_true_eq] at h1 h2
            have hle : l₁ = l₂ := by
              have hval := congrFun heq iStar
              dsimp only at hval
              rw [h1.1, h2.1, mul_one, mul_one] at hval
              exact hval
            subst hle
            refine Prod.ext (funext fun i => ?_) rfl
            have hval := congrFun heq i
            dsimp only at hval
            exact mul_left_cancel₀ hl1 hval
      rw [Finset.card_product, card_zmod_ne_zero, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card] at hinj
      exact hinj
    -- For each `u12 = (u1, u2) ∈ CanonDir × univ`, count how many `lam ∈ ZStar` land in `E_lam`
    let badLams : (Fin r → ZMod p) × (Fin r → ZMod p) → Finset (ZMod p) := fun u12 =>
      ZStar.filter (fun lam => toAB (u12, lam) ∈ E_lam)
    have hbad_le_W : ∀ u12 ∈ CanonDir ×ˢ (Finset.univ : Finset (Fin r → ZMod p)),
        (badLams u12).card ≤ W := by
      intro ⟨u1, u2⟩ hu12
      by_cases hemp : (badLams (u1, u2)).Nonempty
      · obtain ⟨lam₀, hlam₀⟩ := hemp
        simp only [badLams, ZStar, E_lam, Finset.mem_filter, Finset.mem_univ, true_and] at hlam₀
        obtain ⟨hlam₀_nz, _, hcheb₀, _⟩ := hlam₀
        -- Look at the fixed curve `C(τ) = xp + τ • u1 + τ ^ 2 • u2` (independent of `lam`!)
        let ys : Fin p → ZMod p := fun τ =>
          O (fun i => xp i + (τ.val : ZMod p) * u1 i + ((τ.val : ZMod p) ^ 2) * u2 i)
        let Amat : Fin p → Fin (p + 1) → ZMod p := fun row col =>
          (row.val : ZMod p) ^ (col.val / (ℓ + 1)) * (ys row) ^ (col.val % (ℓ + 1))
        let qVec := gjKernel hp0 Amat
        let q : Fin (D + 1) → Fin (ℓ + 1) → ZMod p := fun i j =>
          if h : i.val * (ℓ + 1) + j.val < p + 1 then qVec ⟨i.val * (ℓ + 1) + j.val, h⟩ else 0
        let Q := toBivPoly q
        let g := rmCurvePoly r u p f xp u1 u2
        have hQnz : Q ≠ 0 := toBivPoly_unpack_ne_zero hp_grid qVec (gjKernel_ne_zero hp0 Amat)
        have hQW : HasWeightedDeg d_c W Q := by
          have h := toBivPoly_hasWeightedDeg (d := d_c) q
          rwa [Nat.mul_comm] at h
        have hg_deg : g.natDegree ≤ d_c := rmCurvePoly_natDegree_le f xp u1 u2
        -- Count good `τ ≠ 0` on this canonical curve: equals `Nraw A xp (lam₀ • u1) (lam₀^2 • u2)`!
        set S_good := Finset.univ.filter (fun τ : ZMod p =>
          τ ≠ 0 ∧ (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) ∈ A)
        have hS_eq : S_good.card =
            Nraw A xp (fun i => (toAB ((u1, u2), lam₀)).1 i - (toAB ((u1, u2), lam₀)).2 i - xp i)
              (toAB ((u1, u2), lam₀)).2 := by
          dsimp only [Nraw, toAB]
          refine Finset.card_bij (fun τ _ => lam₀⁻¹ * τ)
            (fun τ hτ => ?_)
            (fun τ₁ _ τ₂ _ heq => mul_left_cancel₀ (inv_ne_zero hlam₀_nz) heq)
            (fun σ hσ => ⟨lam₀ * σ, ?_, by rw [← mul_assoc, inv_mul_cancel₀ hlam₀_nz, one_mul]⟩)
          · simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨mul_ne_zero (inv_ne_zero hlam₀_nz) hτ.1, ?_⟩
            have hpt : (fun i => xp i + lam₀⁻¹ * τ * (xp i + lam₀ * u1 i + lam₀ ^ 2 * u2 i - lam₀ ^ 2 * u2 i - xp i) +
                (lam₀⁻¹ * τ) ^ 2 * (lam₀ ^ 2 * u2 i)) = (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) := by
              funext i
              have h1 : xp i + lam₀ * u1 i + lam₀ ^ 2 * u2 i - lam₀ ^ 2 * u2 i - xp i = lam₀ * u1 i := by ring
              rw [h1]
              have h2 : lam₀⁻¹ * τ * (lam₀ * u1 i) = (lam₀⁻¹ * lam₀) * (τ * u1 i) := by ring
              have h3 : (lam₀⁻¹ * τ) ^ 2 * (lam₀ ^ 2 * u2 i) = (lam₀⁻¹ * lam₀) ^ 2 * (τ ^ 2 * u2 i) := by ring
              rw [h2, h3, inv_mul_cancel₀ hlam₀_nz, one_pow, one_mul, one_mul]
            rw [hpt]; exact hτ.2
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨mul_ne_zero hlam₀_nz hσ.1, ?_⟩
            have hpt : (fun i => xp i + lam₀ * σ * u1 i + (lam₀ * σ) ^ 2 * u2 i) =
                (fun i => xp i + σ * (xp i + lam₀ * u1 i + lam₀ ^ 2 * u2 i - lam₀ ^ 2 * u2 i - xp i) +
                  σ ^ 2 * (lam₀ ^ 2 * u2 i)) := by
              funext i; ring
            rw [hpt]; exact hσ.2
        have hW_lt_S : W < S_good.card := by
          rw [hS_eq]
          have : 2 * K * W < 2 * K * Nraw A xp
              (fun i => (toAB ((u1, u2), lam₀)).1 i - (toAB ((u1, u2), lam₀)).2 i - xp i)
              (toAB ((u1, u2), lam₀)).2 := by omega
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        have hvan : ∀ τ ∈ S_good, evalBiv Q τ (g.eval τ) = 0 := by
          intro τ hτ
          have hmemA : (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) ∈ A :=
            (Finset.mem_filter.mp hτ).2.2
          have hOeq : O (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) =
              rmEvalZMod r u p f (fun i => xp i + τ * u1 i + τ ^ 2 * u2 i) :=
            (Finset.mem_filter.mp hmemA).2
          rw [rmCurvePoly_eval, ← hOeq]
          let row : Fin p := ⟨τ.val, ZMod.val_lt τ⟩
          have hrow : (row.val : ZMod p) = τ := ZMod.natCast_zmod_val τ
          have hev := evalBiv_unpack_eq_zero (D := D) (ℓ := ℓ) hp0 hp_grid ys row
          dsimp only [Q, q, qVec, Amat, ys] at hev ⊢
          rw [hrow] at hev
          exact hev
        have hQroot : Q.eval g = 0 := sudan_bivariate_vanish hQW hg_deg S_good hW_lt_S hvan
        obtain ⟨m₀, Sfac, hm₀1, hm₀_deg, hfac, hSnz, hSW⟩ :=
          exists_factor_sub_C hQnz hQroot hQW hg_deg
        have hQdeg_le : Q.natDegree ≤ ℓ := by
          dsimp only [Q, toBivPoly]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
          exact le_trans (Polynomial.natDegree_monomial_le _) (Nat.le_of_lt_succ j.isLt)
        have hm₀_le : m₀ ≤ ℓ := le_trans hm₀_deg hQdeg_le
        have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ((m.factorial : ℕ) : ZMod p) ≠ 0 := by
          intro m _ hm_le hz
          have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff m.factorial p).mp hz
          have hle : p ≤ m := ((Fact.out : p.Prime).dvd_factorial).mp hdvd
          omega
        -- Every `lam ∈ badLams (u1, u2)` MUST be a root of `Sfac.eval g`!
        have hsub_roots : badLams (u1, u2) ⊆ (Sfac.eval g).roots.toFinset := by
          intro lam hlam
          simp only [badLams, ZStar, E_lam, Finset.mem_filter, Finset.mem_univ, true_and] at hlam
          obtain ⟨hlam_nz, _, _, hfail_lam⟩ := hlam
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hSnz, Polynomial.IsRoot.def, evalBiv_eq_eval_comp']
          by_contra hSval_nz
          -- Then `henselDecode` succeeds and `stvSingleEval` returns `f x`, contradiction!
          have hdec := henselDecode_correct q g lam hQnz hQroot hg_deg hchar m₀ Sfac hm₀1 hm₀_le hfac hSval_nz
          have hu1_canon : isCanonDir u1 = true := (Finset.mem_filter.mp (Finset.mem_product.mp hu12).1).2
          dsimp only [isCanonDir] at hu1_canon
          cases hf_u1 : (List.finRange r).find? (fun i => decide (u1 i ≠ 0)) with
          | none => rw [hf_u1] at hu1_canon; exact (Bool.false_ne_true hu1_canon).elim
          | some iStar =>
            rw [hf_u1, decide_eq_true_eq] at hu1_canon
            have hstev : stvSingleEval (D := D) (ℓ := ℓ) (d := d_c) hp0 O
                (toAB ((u1, u2), lam)).1 (toAB ((u1, u2), lam)).2
                (rmEvalZMod r u p f (toAB ((u1, u2), lam)).1) x = f x := by
              dsimp only [stvSingleEval, toAB]
              have hw_eq : ∀ i, xp i + lam * u1 i + lam ^ 2 * u2 i - lam ^ 2 * u2 i - xPt r u p x i =
                  lam * u1 i := fun i => by dsimp only [xp]; ring
              simp_rw [hw_eq]
              rw [find?_scale_eq lam hlam_nz u1, hf_u1]
              dsimp only
              have hlam_eq : lam * u1 iStar = lam := by rw [hu1_canon, mul_one]
              rw [hlam_eq]
              have hu1_eq : ∀ i, lam⁻¹ * (lam * u1 i) = u1 i := fun i => by
                rw [← mul_assoc, inv_mul_cancel₀ hlam_nz, one_mul]
              have hu2_eq : ∀ i, lam⁻¹ * lam⁻¹ * (lam ^ 2 * u2 i) = u2 i := fun i => by
                have : lam⁻¹ * lam⁻¹ * (lam ^ 2 * u2 i) = (lam⁻¹ * lam) ^ 2 * u2 i := by ring
                rw [this, inv_mul_cancel₀ hlam_nz, one_pow, one_mul]
              have hy0_eq : rmEvalZMod r u p f (fun i => xp i + lam * u1 i + lam ^ 2 * u2 i) = g.eval lam :=
                (rmCurvePoly_eval f xp u1 u2 lam).symm
              simp_rw [hu1_eq, hu2_eq]
              change decide (henselDecode D ℓ d_c q lam (rmEvalZMod r u p f (fun i => xp i + lam * u1 i + lam ^ 2 * u2 i)) ≠ 0) = f x
              rw [hy0_eq, hdec, rmCurvePoly_eval]
              have h0 : (fun i => xp i + 0 * u1 i + 0 ^ 2 * u2 i) = xPt r u p x := by funext i; simp [xp]
              rw [h0, rmEvalZMod_xPt h2u]
              cases f x <;> simp
            exact hfail_lam hstev
        calc (badLams (u1, u2)).card
            ≤ (Sfac.eval g).roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ (Sfac.eval g).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Sfac.eval g).natDegree := Polynomial.card_roots' _
          _ ≤ W := natDegree_eval_le_of_hasWeightedDeg hSW hg_deg
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le _
    -- Every `ab ∈ E_lam` lies in `toAB '' ((CanonDir × univ) × ZStar)` with `lam ∈ badLams u12`
    set BadTri := ((CanonDir ×ˢ (Finset.univ : Finset (Fin r → ZMod p))).sigma badLams)
    have hsub_elam : E_lam ⊆ BadTri.image (fun s => toAB (s.1, s.2)) := by
      intro ⟨a, b⟩ hab
      have hab' := hab
      simp only [E_lam, Finset.mem_filter, Finset.mem_univ, true_and] at hab'
      obtain ⟨hw_nz, _, _⟩ := hab'
      -- Extract `iStar`, `lam`, `u1`, `u2`
      have hex_nz : ∃ i : Fin r, a i - b i - xp i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hw_nz (funext hall)
      cases hf : (List.finRange r).find? (fun i => decide (a i - b i - xp i ≠ 0)) with
      | none =>
        obtain ⟨i₀, hi₀⟩ := hex_nz
        have hnot := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
        exact (hnot (decide_eq_true hi₀)).elim
      | some iStar =>
        have hlam_nz : a iStar - b iStar - xp iStar ≠ 0 :=
          of_decide_eq_true (List.find?_some (p := fun i => decide (a i - b i - xp i ≠ 0)) hf)
        let lam := a iStar - b iStar - xp iStar
        let u1 : Fin r → ZMod p := fun i => lam⁻¹ * (a i - b i - xp i)
        let u2 : Fin r → ZMod p := fun i => (lam⁻¹) ^ 2 * b i
        have hu1_canon : isCanonDir u1 = true := by
          dsimp only [isCanonDir, u1]
          rw [find?_scale_eq lam⁻¹ (inv_ne_zero hlam_nz), hf]
          simp only [decide_eq_true_eq]
          exact inv_mul_cancel₀ hlam_nz
        have hto : toAB ((u1, u2), lam) = (a, b) := by
          dsimp only [toAB, u1, u2]
          apply Prod.ext <;> (funext i; dsimp only)
          · have h1 : lam * (lam⁻¹ * (a i - b i - xp i)) = a i - b i - xp i := by
              rw [← mul_assoc, mul_inv_cancel₀ hlam_nz, one_mul]
            have h2 : lam ^ 2 * ((lam⁻¹) ^ 2 * b i) = b i := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_nz, one_pow, one_mul]
            rw [h1, h2]; ring
          · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam_nz, one_pow, one_mul]
        refine Finset.mem_image.mpr ⟨⟨(u1, u2), lam⟩, ?_, hto⟩
        simp only [BadTri, Finset.mem_sigma, Finset.mem_product, CanonDir, Finset.mem_filter,
          Finset.mem_univ, true_and, badLams, ZStar]
        exact ⟨⟨hu1_canon, trivial⟩, hlam_nz, hto.symm ▸ hab⟩
    have helam_le : E_lam.card ≤ CanonDir.card * p ^ r * W := by
      calc E_lam.card
          ≤ (BadTri.image (fun s => toAB (s.1, s.2))).card := Finset.card_le_card hsub_elam
        _ ≤ BadTri.card := Finset.card_image_le
        _ = ∑ u12 ∈ CanonDir ×ˢ (Finset.univ : Finset (Fin r → ZMod p)), (badLams u12).card :=
            Finset.card_sigma _ _
        _ ≤ ∑ _u12 ∈ CanonDir ×ˢ (Finset.univ : Finset (Fin r → ZMod p)), W :=
            Finset.sum_le_sum hbad_le_W
        _ = (CanonDir ×ˢ (Finset.univ : Finset (Fin r → ZMod p))).card * W := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = CanonDir.card * p ^ r * W := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    calc E_lam.card * (p - 1)
        ≤ CanonDir.card * p ^ r * W * (p - 1) := Nat.mul_le_mul_right _ helam_le
      _ = (CanonDir.card * (p - 1)) * p ^ r * W := by ring
      _ ≤ p ^ r * p ^ r * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcanon_card)
      _ = W * p ^ (2 * r) := by rw [two_mul, pow_add]; ring
  -- Combine all 3 bounds: each is `≤ p ^ (2 * r) * (p - 1) / 48`!
  have hp1_pos : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have h1 : 48 * E_zero.card * (p - 1) ≤ p ^ (2 * r) * (p - 1) := by
    have hpr : 48 * E_zero.card ≤ p ^ (2 * r) := by
      calc 48 * E_zero.card ≤ 48 * p ^ r := Nat.mul_le_mul_left 48 hE_zero
        _ ≤ p ^ r * p ^ r := Nat.mul_le_mul_right _ h_zero_cond
        _ = p ^ (2 * r) := by rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right (p - 1) hpr
  have h2 : 48 * E_cheb.card * (p - 1) ≤ p ^ (2 * r) * (p - 1) := by
    calc 48 * E_cheb.card * (p - 1)
        = 48 * (E_cheb.card * (p - 1)) := by ring
      _ ≤ 48 * (4 * K * p ^ (2 * r)) := Nat.mul_le_mul_left 48 hE_cheb
      _ = (192 * K) * p ^ (2 * r) := by ring
      _ ≤ (p - 1) * p ^ (2 * r) := Nat.mul_le_mul_right _ h_cheb_cond
      _ = p ^ (2 * r) * (p - 1) := by ring
  have h3 : 48 * E_lam.card * (p - 1) ≤ p ^ (2 * r) * (p - 1) := by
    calc 48 * E_lam.card * (p - 1)
        = 48 * (E_lam.card * (p - 1)) := by ring
      _ ≤ 48 * (W * p ^ (2 * r)) := Nat.mul_le_mul_left 48 hE_lam
      _ = (48 * W) * p ^ (2 * r) := by ring
      _ ≤ (p - 1) * p ^ (2 * r) := Nat.mul_le_mul_right _ h_lam_cond
      _ = p ^ (2 * r) * (p - 1) := by ring
  have htot : 48 * Fail.card * (p - 1) ≤ 3 * (p ^ (2 * r) * (p - 1)) := by
    calc 48 * Fail.card * (p - 1)
        ≤ 48 * (E_zero.card + E_cheb.card + E_lam.card) * (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hfail_le)
      _ = 48 * E_zero.card * (p - 1) + 48 * E_cheb.card * (p - 1) + 48 * E_lam.card * (p - 1) := by ring
      _ ≤ p ^ (2 * r) * (p - 1) + p ^ (2 * r) * (p - 1) + p ^ (2 * r) * (p - 1) := by omega
      _ = 3 * (p ^ (2 * r) * (p - 1)) := by ring
  have hcancel : 48 * Fail.card ≤ 3 * p ^ (2 * r) := by
    have : 48 * Fail.card * (p - 1) ≤ (3 * p ^ (2 * r)) * (p - 1) := by linarith
    exact Nat.le_of_mul_le_mul_right this hp1_pos
  omega

/- ### 5. `T = 2 * n + 1` Majority Amplification & Union Bound Over All `2 ^ n` Inputs -/

/-- **Majority Amplification & Union Bound**: if every `x : Fin n → Bool` has failure fraction `≤ 1 / 16`
over a finite advice space `Ω`, then with `T = 2 * n + 1` independent trials there exists a fixed
advice tuple `adv : Fin T → Ω` whose majority vote equals `f x` on EVERY `x : Fin n → Bool`! -/
theorem exists_good_majority_advice {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω)
    (eval : Ω → (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool)
    (hfail : ∀ x : Fin n → Bool,
      16 * (Finset.univ.filter (fun ω : Ω => eval ω x ≠ f x)).card ≤ Fintype.card Ω) :
    ∃ adv : Fin (2 * n + 1) → Ω,
      ∀ x : Fin n → Bool,
        decide ((2 * n + 1) / 2 + 1 ≤
          (Finset.univ.filter (fun i : Fin (2 * n + 1) => eval (adv i) x = true)).card) = f x := by
  set T := 2 * n + 1
  have hhalf : T / 2 + 1 = n + 1 := by omega
  let MajFail : (Fin n → Bool) → Finset (Fin T → Ω) := fun x =>
    Finset.univ.filter (fun adv : Fin T → Ω =>
      decide (T / 2 + 1 ≤ (Finset.univ.filter (fun i : Fin T => eval (adv i) x = true)).card) ≠ f x)
  have hmaj_bound : ∀ x : Fin n → Bool,
      16 ^ (n + 1) * (MajFail x).card ≤ 2 ^ T * (Fintype.card Ω) ^ T := by
    intro x
    set Fx := Finset.univ.filter (fun ω : Ω => eval ω x ≠ f x)
    -- Every `adv ∈ MajFail x` has at least `n + 1` coordinates in `Fx`
    have hfail_ge : ∀ adv ∈ MajFail x,
        ∃ S : Finset (Fin T), S.card = n + 1 ∧ ∀ i ∈ S, adv i ∈ Fx := by
      intro adv hadv
      simp only [MajFail, Finset.mem_filter, Finset.mem_univ, true_and] at hadv
      set BadI := Finset.univ.filter (fun i : Fin T => eval (adv i) x ≠ f x)
      have hBad_ge : n + 1 ≤ BadI.card := by
        set TruI := Finset.univ.filter (fun i : Fin T => eval (adv i) x = true)
        have hpart : TruI.card + (Finset.univ.filter (fun i : Fin T => eval (adv i) x = false)).card = T := by
          have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin T)))
            (p := fun i => eval (adv i) x = true) (f := fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
          have heq : Finset.univ.filter (fun i : Fin T => ¬ eval (adv i) x = true) =
              Finset.univ.filter (fun i : Fin T => eval (adv i) x = false) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases eval (adv i) x <;> simp
          rw [heq] at h1; exact h1
        cases hf : f x with
        | false =>
          rw [hf, ne_eq, decide_eq_false_iff_not, not_not, hhalf] at hadv
          have hBad_eq : BadI = TruI := by
            ext i; simp only [BadI, TruI, Finset.mem_filter, Finset.mem_univ, true_and, hf, Bool.eq_true_eq_not_eq_false]
          rw [hBad_eq]; exact hadv
        | true =>
          rw [hf, ne_eq, decide_eq_true_eq, hhalf] at hadv
          have hBad_eq : BadI = Finset.univ.filter (fun i : Fin T => eval (adv i) x = false) := by
            ext i; simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, hf]
            cases eval (adv i) x <;> simp
          rw [hBad_eq]; omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hBad_ge
      refine ⟨S, hScard, fun i hi => ?_⟩
      have hbi := hSsub hi
      simp only [BadI, Fx, Finset.mem_filter, Finset.mem_univ, true_and] at hbi ⊢
      exact hbi
    -- Union bound over subsets `S ⊆ Fin T` of size `n + 1`
    set Subsets := (Finset.univ : Finset (Fin T)).powerset.filter (fun S => S.card = n + 1)
    let Slice : Finset (Fin T) → Finset (Fin T → Ω) := fun S =>
      Finset.univ.filter (fun adv : Fin T → Ω => ∀ i ∈ S, adv i ∈ Fx)
    have hcov : MajFail x ⊆ Subsets.biUnion Slice := by
      intro adv hadv
      obtain ⟨S, hScard, hSall⟩ := hfail_ge adv hadv
      refine Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩
      · simp [Subsets, hScard]
      · simp only [Slice, Finset.mem_filter, Finset.mem_univ, true_and]; exact hSall
    have hslice_card : ∀ S ∈ Subsets, (Slice S).card = Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n := by
      intro S hS
      have hScard : S.card = n + 1 := (Finset.mem_filter.mp hS).2
      have hpi : (Slice S).card = ∏ i : Fin T, (if i ∈ S then Fx else Finset.univ).card := by
        have heq : Slice S = Fintype.piFinset (fun i : Fin T => if i ∈ S then Fx else Finset.univ) := by
          ext adv
          simp only [Slice, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · intro h i
            split_ifs with hi
            · exact h i hi
            · exact Finset.mem_univ _
          · intro h i hi; specialize h i; rw [if_pos hi] at h; exact h
        rw [heq, Fintype.card_piFinset]
      rw [hpi]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin T)))
        (p := fun i => i ∈ S) (f := fun i => (if i ∈ S then Fx else Finset.univ).card)
      rw [← hsplit]
      have h1 : (∏ i ∈ Finset.univ.filter (· ∈ S), (if i ∈ S then Fx else Finset.univ).card) =
          Fx.card ^ (n + 1) := by
        have hf : Finset.univ.filter (· ∈ S) = S := by ext i; simp
        rw [hf, Finset.prod_congr rfl (fun i hi => by rw [if_pos hi]), Finset.prod_const, hScard]
      have h2 : (∏ i ∈ Finset.univ.filter (· ∉ S), (if i ∈ S then Fx else Finset.univ).card) =
          (Fintype.card Ω) ^ n := by
        have hcomp : (Finset.univ.filter (· ∉ S)).card = n := by
          have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin T)))
            (p := fun i => i ∈ S) (f := fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hadd
          have hf : Finset.univ.filter (· ∈ S) = S := by ext i; simp
          rw [hf, hScard] at hadd; omega
        rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]),
          Finset.prod_const, Finset.card_univ, hcomp]
      rw [h1, h2]
    have hsub_card : Subsets.card ≤ 2 ^ T := by
      calc Subsets.card ≤ (Finset.univ : Finset (Fin T)).powerset.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ T := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    have hmaj_le : (MajFail x).card ≤ 2 ^ T * (Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n) := by
      calc (MajFail x).card
          ≤ (Subsets.biUnion Slice).card := Finset.card_le_card hcov
        _ ≤ ∑ S ∈ Subsets, (Slice S).card := Finset.card_biUnion_le
        _ = ∑ _S ∈ Subsets, (Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n) :=
            Finset.sum_congr rfl hslice_card
        _ = Subsets.card * (Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ T * (Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n) :=
            Nat.mul_le_mul_right _ hsub_card
    calc 16 ^ (n + 1) * (MajFail x).card
        ≤ 16 ^ (n + 1) * (2 ^ T * (Fx.card ^ (n + 1) * (Fintype.card Ω) ^ n)) :=
          Nat.mul_le_mul_left _ hmaj_le
      _ = 2 ^ T * ((16 * Fx.card) ^ (n + 1) * (Fintype.card Ω) ^ n) := by rw [mul_pow]; ring
      _ ≤ 2 ^ T * ((Fintype.card Ω) ^ (n + 1) * (Fintype.card Ω) ^ n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hfail x) (n + 1)))
      _ = 2 ^ T * (Fintype.card Ω) ^ T := by rw [← pow_add, show n + 1 + n = T by omega]
  -- Union bound over all `2 ^ n` inputs `x : Fin n → Bool`
  set AllBad := (Finset.univ : Finset (Fin n → Bool)).biUnion MajFail
  have hall_lt : 16 ^ (n + 1) * AllBad.card < 16 ^ (n + 1) * (Fintype.card Ω) ^ T := by
    have h1 : 16 ^ (n + 1) * AllBad.card ≤ 2 ^ n * 2 ^ T * (Fintype.card Ω) ^ T := by
      calc 16 ^ (n + 1) * AllBad.card
          ≤ 16 ^ (n + 1) * ∑ x : Fin n → Bool, (MajFail x).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ x : Fin n → Bool, 16 ^ (n + 1) * (MajFail x).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _x : Fin n → Bool, 2 ^ T * (Fintype.card Ω) ^ T :=
            Finset.sum_le_sum (fun x _ => hmaj_bound x)
        _ = 2 ^ n * 2 ^ T * (Fintype.card Ω) ^ T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]; ring
    have hpow_lt : 2 ^ n * 2 ^ T < 16 ^ (n + 1) := by
      have hl : 2 ^ n * 2 ^ T = 2 ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
      have hr : 16 ^ (n + 1) = 2 ^ (4 * n + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, mul_add, mul_one]
      rw [hl, hr]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hΩT : 0 < (Fintype.card Ω) ^ T := pow_pos hΩ T
    exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hpow_lt hΩT)
  have hall_card_lt : AllBad.card < (Finset.univ : Finset (Fin T → Ω)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left hall_lt
  obtain ⟨adv, _, hadv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_card_lt
  refine ⟨adv, fun x => ?_⟩
  by_contra hne
  have hmem : adv ∈ AllBad := Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, by
    simp only [MajFail, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne⟩
  exact hadv_not hmem

/- ### 6. Pure-`Nat` Parameter Dominance and Main STV01 Security Theorem -/

private theorem two_mul_lt_pow_two {k : ℕ} (hk : 3 ≤ k) : k < 2 ^ k := Nat.lt_two_pow_self

/-- **Main STV01 Security Theorem**: for `r = 120 * c`, `c' = 12000 * c`, `t = m / r`, `u = t / 12`,
and `u ≥ max (r + 10) 30` (with prime `p ∈ (2 ^ (t - 1), 2 ^ t)`), if `f` has worst-case NAND-circuit
hardness `s_wc ^ c < 2 ^ (r * u)`, then NO multi-output NAND circuit of size `s` (`s ^ c' < 2 ^ m`)
agrees with `rmOutBits r u t m p hrt f` on `≥ 1 / (s + 1)` fraction of `{0, 1} ^ m`! -/
theorem stv01_no_poly_agree_circuit {c m p : ℕ} [Fact p.Prime]
    (hc : 1 ≤ c)
    (hm_lo : 12 * (120 * c) * max (120 * c + 10) 30 ≤ m)
    (hp_lo : 2 ^ (m / (120 * c) - 1) < p)
    (hp_hi : p < 2 ^ (m / (120 * c)))
    (f : (Fin (120 * c * (m / (120 * c) / 12)) → Bool) → Bool)
    (h_wc : ∀ (s_wc : ℕ) (g_wc : ℕ → ℕ × ℕ),
      s_wc ^ c < 2 ^ (120 * c * (m / (120 * c) / 12)) →
      (∀ w, 120 * c * (m / (120 * c) / 12) < w →
        w ≤ 120 * c * (m / (120 * c) / 12) + s_wc → (g_wc w).1 < w ∧ (g_wc w).2 < w) →
      ∃ (z : Fin (120 * c * (m / (120 * c) / 12)) → Bool) (v : ℕ → Bool),
        v 0 = true ∧ (∀ i, v (i.val + 1) = z i) ∧
        (∀ w, 120 * c * (m / (120 * c) / 12) < w →
          w ≤ 120 * c * (m / (120 * c) / 12) + s_wc → v w = !(v (g_wc w).1 && v (g_wc w).2)) ∧
        v (120 * c * (m / (120 * c) / 12) + s_wc) ≠ f z)
    (s : ℕ) (g : ℕ → ℕ × ℕ) (out : Fin m → ℕ) (h_out : List Bool → List Bool)
    (hs : s ^ (12000 * c) < 2 ^ m)
    (hg_wf : ∀ w, m < w → w ≤ m + s → (g w).1 < w ∧ (g w).2 < w)
    (hout : ∀ j : Fin m, out j ≤ m + s)
    (h_circ : ∀ (x : Fin m → Bool) (v : ℕ → Bool),
      v 0 = true → (∀ i : Fin m, v (i.val + 1) = x i) →
      (∀ w, m < w → w ≤ m + s → v w = !(v (g w).1 && v (g w).2)) →
      h_out (List.ofFn x) = List.ofFn (fun j : Fin m => v (out j))) :
    let r := 120 * c
    let t := m / r
    let hrt : r * t ≤ m := Nat.mul_div_le m r
    ((Finset.univ.filter fun x : Fin m → Bool =>
        h_out (List.ofFn x) = List.ofFn (rmOutBits r (t / 12) t m p hrt f x)).card : ℚ) /
      (2 : ℚ) ^ m * ((s + 1 : ℕ) : ℚ) < 1 := by
  intro r t hrt
  let u := t / 12
  let n := r * u
  have hr_ge : 120 ≤ r := by dsimp only [r]; omega
  have hu_ge : max (r + 10) 30 ≤ u := by
    have ht_ge : 12 * max (r + 10) 30 ≤ t := by
      dsimp only [t]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]
      have hmul : 12 * max (r + 10) 30 * r = 12 * r * max (r + 10) 30 := by ring
      rw [hmul]
      exact hm_lo
    dsimp only [u]; omega
  have hu_ge_r10 : r + 10 ≤ u := le_trans (le_max_left _ _) hu_ge
  have hu_ge30 : 30 ≤ u := le_trans (le_max_right _ _) hu_ge
  have ht_lo : 12 * u ≤ t := by dsimp only [u]; omega
  have ht_hi : t ≤ 12 * u + 11 := by dsimp only [u]; omega
  have ht0 : 0 < t := by omega
  have ht_le_m : t ≤ m := by
    have : 1 * t ≤ r * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp_lo' : 2 ^ (t - 1) < p := hp_lo
  have hp_hi' : p < 2 ^ t := hp_hi
  have hp_hi_le : p ≤ 2 ^ t := le_of_lt hp_hi'
  have hp_gt : 2 ^ (12 * u - 1) < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hp_lo'
  have hp_lt : p < 2 ^ (12 * u + 11) := lt_of_lt_of_le hp_hi' (Nat.pow_le_pow_right (by omega) ht_hi)
  have h2u_le_p : 2 ^ u ≤ p := le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hp_gt)
  -- Assume for contradiction that agreement fraction is `≥ 1 / (s + 1)`
  by_contra hnot_lt
  push_neg at hnot_lt
  have h_agree : 2 ^ m ≤ (Finset.univ.filter (fun x : Fin m → Bool =>
      h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))).card * (s + 1) := by
    have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnot_lt (le_of_lt h2m_pos)
    have hlhs : ((Finset.univ.filter (fun x : Fin m → Bool =>
        h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))).card : ℚ) /
        (2 : ℚ) ^ m * ((s + 1 : ℕ) : ℚ) * (2 : ℚ) ^ m =
        ((Finset.univ.filter (fun x : Fin m → Bool =>
          h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))).card : ℚ) * ((s + 1 : ℕ) : ℚ) := by
      field_simp [ne_of_gt h2m_pos]
    change 1 * (2 : ℚ) ^ m ≤ ((Finset.univ.filter (fun x : Fin m → Bool =>
        h_out (List.ofFn x) = List.ofFn (rmOutBits r u t m p hrt f x))).card : ℚ) /
        (2 : ℚ) ^ m * ((s + 1 : ℕ) : ℚ) * (2 : ℚ) ^ m at h1
    rw [hlhs, one_mul] at h1
    exact_mod_cast h1
  -- Package `(s, g)` as `Pext : NandProg m`
  let Pext : NandProg m := ⟨s, g, hg_wf⟩
  have hcirc_eval : ∀ x : Fin m → Bool,
      h_out (List.ofFn x) = List.ofFn (fun j : Fin m => evalWire Pext x (out j)) := by
    intro x
    exact h_circ x (evalWire Pext x) (evalWire_zero Pext x) (evalWire_input Pext x)
      (fun w hw1 hw2 => evalWire_gate Pext x w hw1 hw2)
  -- Step 1: Shift-averaging gives `(b₀, rem₀)` with `p ^ r ≤ |A| * (2 ^ r * (s + 1))`
  obtain ⟨b₀, rem₀, hO_good⟩ :=
    exists_good_shift hp_lo hp_hi_le ht_le_m hrt ht0 Pext out h_out hcirc_eval f h_agree
  -- Step 2: Set Sudan parameters `ℓ = 2 ^ (4 * u)`, `D = p / 2 ^ (4 * u) + 1`, `d_c = 2 * r * (2 ^ u - 1)`
  set ℓ := 2 ^ (4 * u)
  set D := p / 2 ^ (4 * u) + 1
  set d_c := 2 * r * (2 ^ u - 1)
  set K := 2 ^ r * (s + 1)
  set W := D + ℓ * d_c
  -- Prove `s < 2 ^ u` from `s ^ (100 * r) < 2 ^ m`
  have hs_lt : s < 2 ^ u := by
    by_contra hge
    push_neg at hge
    have hpow1 : (2 ^ u) ^ (12000 * c) ≤ s ^ (12000 * c) := Nat.pow_le_pow_left hge _
    have hm_lt : m < r * (t + 1) := Nat.lt_mul_div_succ m (by omega : 0 < r)
    have h12000 : 12000 * c = 100 * r := by dsimp only [r]; ring
    have hexp : m < u * (12000 * c) := by
      have : r * (t + 1) ≤ r * (12 * u + 12) := Nat.mul_le_mul_left r (by omega)
      have : r * (12 * u + 12) ≤ u * (100 * r) := by nlinarith
      rw [h12000]; omega
    have hpow2 : 2 ^ m < (2 ^ u) ^ (12000 * c) := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by omega) hexp
    omega
  -- Elementary `2 ^ u` bounds
  have hr_lt_2u : r < 2 ^ u := lt_trans (by omega : r < u) Nat.lt_two_pow_self
  have h2r_le : 2 ^ r * 2 ^ 10 ≤ 2 ^ u := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hu_ge_r10
  have h2r_lt : 2 ^ r < 2 ^ u := by
    have : 1 ≤ 2 ^ 10 := by norm_num
    nlinarith
  have hK_le : K ≤ 2 ^ (2 * u) := by
    dsimp only [K]
    calc 2 ^ r * (s + 1) ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul (le_of_lt h2r_lt) (by omega)
      _ = 2 ^ (2 * u) := by rw [← pow_add, two_mul]
  have hdc_lt : d_c < 2 ^ (2 * u) := by
    dsimp only [d_c]
    have h2r : 2 * r < 2 ^ u := by
      have h1 : 2 * r ≤ 2 ^ r := by
        have : r ≤ 2 ^ (r - 1) := by
          have := Nat.lt_two_pow_self (n := r - 1)
          omega
        calc 2 * r ≤ 2 * 2 ^ (r - 1) := Nat.mul_le_mul_left 2 this
          _ = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    calc 2 * r * (2 ^ u - 1) ≤ 2 * r * 2 ^ u := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < 2 ^ u * 2 ^ u := Nat.mul_lt_mul_of_pos_right h2r (by positivity)
      _ = 2 ^ (2 * u) := by rw [← pow_add, two_mul]
  have hD_le : D ≤ 2 ^ (8 * u + 11) + 1 := by
    dsimp only [D]
    have hdiv : p / 2 ^ (4 * u) ≤ 2 ^ (8 * u + 11) := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have hmul : 2 ^ (4 * u) * 2 ^ (8 * u + 11) = 2 ^ (12 * u + 11) := by rw [← pow_add]; congr 1; ring
      have hle : p ≤ 2 ^ (4 * u) * 2 ^ (8 * u + 11) := by rw [hmul]; exact le_of_lt hp_lt
      omega
    omega
  have hW_lt : W < 2 ^ (8 * u + 12) := by
    dsimp only [W, ℓ]
    have h1 : 2 ^ (4 * u) * d_c ≤ 2 ^ (6 * u) := by
      calc 2 ^ (4 * u) * d_c ≤ 2 ^ (4 * u) * 2 ^ (2 * u) := Nat.mul_le_mul_left _ (le_of_lt hdc_lt)
        _ = 2 ^ (6 * u) := by rw [← pow_add]; congr 1; ring
    have h2 : 2 ^ (6 * u) + 1 < 2 ^ (8 * u + 11) := by
      have : 2 ^ (6 * u) * 2 ≤ 2 ^ (8 * u + 11) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 < 2 ^ (6 * u) := by
        have := Nat.pow_lt_pow_right (a := 2) (by omega) (show 0 < 6 * u by omega)
        simpa using this
      omega
    have h3 : 2 ^ (8 * u + 11) + 2 ^ (8 * u + 11) = 2 ^ (8 * u + 12) := by rw [pow_succ]; ring
    omega
  have hp_grid : p + 1 ≤ (D + 1) * (ℓ + 1) := by
    dsimp only [D, ℓ]
    have hmod := Nat.div_add_mod p (2 ^ (4 * u))
    have hrem : p % 2 ^ (4 * u) < 2 ^ (4 * u) := Nat.mod_lt p (by positivity)
    calc p + 1 ≤ 2 ^ (4 * u) * (p / 2 ^ (4 * u)) + 2 ^ (4 * u) := by omega
      _ = (p / 2 ^ (4 * u) + 1) * 2 ^ (4 * u) := by ring
      _ ≤ (p / 2 ^ (4 * u) + 1 + 1) * (2 ^ (4 * u) + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hℓ_lt_p : ℓ < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hp_gt
  have hK_pos : 1 ≤ K := by
    dsimp only [K]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    exact Nat.mul_pos h1 (by omega)
  have h_deg_cond : 2 * K * W + 1 < p - 1 := by
    have h1 : 2 * K * W + 1 < 2 ^ (10 * u + 14) := by
      have hmul : 2 * K * W < 2 ^ (10 * u + 13) := by
        calc 2 * K * W < 2 * 2 ^ (2 * u) * 2 ^ (8 * u + 12) := by
              have hKw := Nat.mul_le_mul_left 2 hK_le
              calc 2 * K * W < 2 * K * 2 ^ (8 * u + 12) := Nat.mul_lt_mul_of_pos_left hW_lt (by omega)
                _ ≤ 2 * 2 ^ (2 * u) * 2 ^ (8 * u + 12) := Nat.mul_le_mul_right _ hKw
          _ = 2 ^ (10 * u + 13) := by
              rw [← pow_succ', ← pow_add]; congr 1; ring
      have : 2 ^ (10 * u + 13) + 2 ^ (10 * u + 13) = 2 ^ (10 * u + 14) := by rw [pow_succ]; ring
      have : 1 < 2 ^ (10 * u + 13) := by
        have := Nat.pow_lt_pow_right (a := 2) (by omega) (show 0 < 10 * u + 13 by omega); simpa using this
      omega
    have h2 : 2 ^ (10 * u + 14) ≤ 2 ^ (12 * u - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_cheb_cond : 192 * K ≤ p - 1 := by
    have h1 : 192 * K ≤ 2 ^ (2 * u + 8) := by
      calc 192 * K ≤ 256 * 2 ^ (2 * u) := Nat.mul_le_mul (by omega) hK_le
        _ = 2 ^ (2 * u + 8) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; ring
    have h2 : 2 ^ (2 * u + 8) ≤ 2 ^ (12 * u - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_lam_cond : 48 * W ≤ p - 1 := by
    have h1 : 48 * W ≤ 2 ^ (8 * u + 18) := by
      calc 48 * W ≤ 64 * 2 ^ (8 * u + 12) := Nat.mul_le_mul (by omega) (le_of_lt hW_lt)
        _ = 2 ^ (8 * u + 18) := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; ring
    have h2 : 2 ^ (8 * u + 18) ≤ 2 ^ (12 * u - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_zero_cond : 48 ≤ p ^ r := by
    have h1 : 48 ≤ p := by
      have : 48 < 2 ^ (12 * u - 1) := lt_of_lt_of_le (by norm_num : 48 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    exact le_trans h1 (Nat.le_self_pow (by omega : r ≠ 0) p)
  -- Step 3: Apply `single_trial_fail_card_le` and `exists_good_majority_advice`
  let O := oracleEval (p := p) Pext out ht_le_m hrt ht0 b₀ rem₀
  have hfail_all : ∀ x : Fin n → Bool,
      16 * (Finset.univ.filter (fun ab : (Fin r → ZMod p) × (Fin r → ZMod p) =>
        stvSingleEval (D := D) (ℓ := ℓ) (d := d_c) hp0 O ab.1 ab.2 (rmEvalZMod r u p f ab.1) x ≠ f x)).card ≤
      Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p)) := by
    intro x
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, ← two_mul]
    exact single_trial_fail_card_le hp0 h2u_le_p hℓ_lt_p hp_grid hK_pos O f hO_good
      h_deg_cond h_cheb_cond h_lam_cond h_zero_cond x
  have hΩ_pos : 0 < Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]; positivity
  obtain ⟨adv0, hadv0⟩ := exists_good_majority_advice hΩ_pos
    (fun ab x => stvSingleEval (D := D) (ℓ := ℓ) (d := d_c) hp0 O ab.1 ab.2 (rmEvalZMod r u p f ab.1) x)
    f hfail_all
  -- Step 4: Compile the majority circuit using Part 3 (`exists_stvMajorityCircuit`)
  let adv : Fin (2 * n + 1) → (Fin r → ZMod p) × (Fin r → ZMod p) × ZMod p :=
    fun i => ((adv0 i).1, (adv0 i).2, rmEvalZMod r u p f (adv0 i).1)
  obtain ⟨s_wc, g_wc, hs_wc_le, hg_wc_wf, hwc_eval⟩ :=
    exists_stvMajorityCircuit (D := D) (ℓ := ℓ) (d := d_c) hp_hi_le hp0 h2u_le_p (by omega : 1 ≤ 2 * n + 1)
      Pext out hout ht_le_m hrt ht0 b₀ rem₀ adv
  -- Step 5: Prove `s_wc ^ c < 2 ^ n` (`= 2 ^ (120 * c * u)`)!
  have hs_wc_lt : s_wc < 2 ^ (120 * u) := by
    have hB2_le : B2 t ≤ 2 ^ (26 * u) := by
      dsimp only [B2]
      have h6t : 6 * t ≤ 2 ^ u := by
        have : 6 * t ≤ 72 * u + 66 := by omega
        have h72 : 72 * u + 66 ≤ 2 ^ u := by
          have hu2 : 2 ^ u ≥ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hu_ge30
          -- For `u ≥ 30`, `72 * u + 66 < 2 ^ u` via `Nat.lt_two_pow_self` on `u - 7`
          have hsub : u - 7 < 2 ^ (u - 7) := Nat.lt_two_pow_self
          have h128 : 128 * (u - 7) < 2 ^ u := by
            calc 128 * (u - 7) < 2 ^ 7 * 2 ^ (u - 7) := Nat.mul_lt_mul_of_pos_left hsub (by norm_num)
              _ = 2 ^ u := by rw [← pow_add, show 7 + (u - 7) = u by omega]
          omega
        omega
      have h2t : 2 ^ (2 * t) ≤ 2 ^ (24 * u + 22) := Nat.pow_le_pow_right (by omega) (by omega)
      have hprod : 6 * t * 2 ^ (2 * t) ≤ 2 ^ (25 * u + 22) := by
        calc 6 * t * 2 ^ (2 * t) ≤ 2 ^ u * 2 ^ (24 * u + 22) := Nat.mul_le_mul h6t h2t
          _ = 2 ^ (25 * u + 22) := by rw [← pow_add]; congr 1; ring
      have h24 : 24 ≤ 2 ^ (25 * u + 22) := le_trans (by norm_num : 24 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have hsum : 2 ^ (25 * u + 22) + 2 ^ (25 * u + 22) = 2 ^ (25 * u + 23) := by rw [pow_succ]; ring
      have hfin : 2 ^ (25 * u + 23) ≤ 2 ^ (26 * u) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hp1_le : p + 1 ≤ 2 ^ (12 * u + 12) := by
      have h2eq : 2 ^ (12 * u + 12) = 2 ^ (12 * u + 11) * 2 := by
        rw [show 12 * u + 12 = (12 * u + 11) + 1 by omega, pow_succ]
      have h1 : 1 ≤ 2 ^ (12 * u + 11) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hD1_le : D + 1 ≤ 2 ^ (8 * u + 12) := by
      have h2eq : 2 ^ (8 * u + 12) = 2 ^ (8 * u + 11) * 2 := by
        rw [show 8 * u + 12 = (8 * u + 11) + 1 by omega, pow_succ]
      have h2 : 2 ≤ 2 ^ (8 * u + 11) := le_trans (by norm_num : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hℓ1_le : ℓ + 1 ≤ 2 ^ (4 * u + 1) := by
      dsimp only [ℓ]; rw [pow_succ]; have : 1 ≤ 2 ^ (4 * u) := Nat.one_le_pow _ 2 (by omega); omega
    have hdc1_le : d_c + 1 ≤ 2 ^ (2 * u) := hdc_lt
    -- Bound the sum of B2-coefficients in `stvSingleBudget` by `2 ^ (40 * u)`
    have hcoeff_le :
        9 * r + 2 + p * (5 * r + 1) + p * (p + 1) + 18 * p * (p + 1) ^ 2 +
        7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d_c * (ℓ + 1) * (d_c + 1) ^ 2 +
        5 * (ℓ + 1) + 5 * (d_c + 1) + 2 ≤ 2 ^ (40 * u) := by
      -- Each of the 9 terms is `≤ 2 ^ (36 * u + 42)`
      have hB : 2 ^ (36 * u + 42) * 16 ≤ 2 ^ (40 * u) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have ht1 : 9 * r + 2 ≤ 2 ^ (36 * u + 42) := by
        have : 9 * r + 2 ≤ 16 * 2 ^ u := by omega
        calc 9 * r + 2 ≤ 2 ^ 4 * 2 ^ u := this
          _ = 2 ^ (u + 4) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht2 : p * (5 * r + 1) ≤ 2 ^ (36 * u + 42) := by
        have : 5 * r + 1 ≤ 8 * 2 ^ u := by omega
        calc p * (5 * r + 1) ≤ 2 ^ (12 * u + 11) * (2 ^ 3 * 2 ^ u) := Nat.mul_le_mul (le_of_lt hp_lt) this
          _ = 2 ^ (13 * u + 14) := by rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht3 : p * (p + 1) ≤ 2 ^ (36 * u + 42) := by
        calc p * (p + 1) ≤ 2 ^ (12 * u + 11) * 2 ^ (12 * u + 12) := Nat.mul_le_mul (le_of_lt hp_lt) hp1_le
          _ = 2 ^ (24 * u + 23) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht4 : 18 * p * (p + 1) ^ 2 ≤ 2 ^ (36 * u + 42) := by
        have hsq : (p + 1) ^ 2 ≤ 2 ^ (24 * u + 24) := by
          calc (p + 1) ^ 2 ≤ (2 ^ (12 * u + 12)) ^ 2 := Nat.pow_le_pow_left hp1_le 2
            _ = 2 ^ (24 * u + 24) := by rw [← pow_mul]; congr 1; ring
        calc 18 * p * (p + 1) ^ 2
            ≤ 2 ^ 5 * 2 ^ (12 * u + 11) * 2 ^ (24 * u + 24) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (le_of_lt hp_lt)) hsq
          _ = 2 ^ (36 * u + 40) := by rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht5 : 7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) ≤ 2 ^ (36 * u + 42) := by
        have hDℓ : D + ℓ + 2 ≤ 2 ^ (8 * u + 13) := by
          have : ℓ + 1 ≤ 2 ^ (8 * u + 12) := le_trans hℓ1_le (Nat.pow_le_pow_right (by omega) (by omega))
          have : 2 ^ (8 * u + 12) + 2 ^ (8 * u + 12) = 2 ^ (8 * u + 13) := by rw [pow_succ]; ring
          omega
        calc 7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2)
            ≤ 2 ^ 3 * 2 ^ (8 * u + 12) * 2 ^ (4 * u + 1) * 2 ^ (8 * u + 13) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hD1_le) hℓ1_le) hDℓ
          _ = 2 ^ (20 * u + 29) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht6 : 5 * d_c * (ℓ + 1) * (d_c + 1) ^ 2 ≤ 2 ^ (36 * u + 42) := by
        have hsq : (d_c + 1) ^ 2 ≤ 2 ^ (4 * u) := by
          calc (d_c + 1) ^ 2 ≤ (2 ^ (2 * u)) ^ 2 := Nat.pow_le_pow_left hdc1_le 2
            _ = 2 ^ (4 * u) := by rw [← pow_mul]; congr 1; ring
        calc 5 * d_c * (ℓ + 1) * (d_c + 1) ^ 2
            ≤ 2 ^ 3 * 2 ^ (2 * u) * 2 ^ (4 * u + 1) * 2 ^ (4 * u) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (le_of_lt hdc_lt)) hℓ1_le) hsq
          _ = 2 ^ (10 * u + 4) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      have ht7 : 5 * (ℓ + 1) + 5 * (d_c + 1) + 2 ≤ 2 ^ (36 * u + 42) := by
        have h1 : ℓ + 1 ≤ 2 ^ (4 * u + 1) := hℓ1_le
        have h2 : d_c + 1 ≤ 2 ^ (4 * u + 1) := le_trans hdc1_le (Nat.pow_le_pow_right (by omega) (by omega))
        have : 5 * (ℓ + 1) + 5 * (d_c + 1) + 2 ≤ 16 * 2 ^ (4 * u + 1) := by
          have : 1 ≤ 2 ^ (4 * u + 1) := Nat.one_le_pow _ 2 (by omega); omega
        calc 5 * (ℓ + 1) + 5 * (d_c + 1) + 2 ≤ 2 ^ 4 * 2 ^ (4 * u + 1) := this
          _ = 2 ^ (4 * u + 5) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (36 * u + 42) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsing_le : stvSingleBudget r p t D ℓ d_c Pext.size ≤ 2 ^ (67 * u) := by
      dsimp only [stvSingleBudget, Pext]
      have hps : p * s ≤ 2 ^ (13 * u + 11) := by
        calc p * s ≤ 2 ^ (12 * u + 11) * 2 ^ u := Nat.mul_le_mul (le_of_lt hp_lt) (le_of_lt hs_lt)
          _ = 2 ^ (13 * u + 11) := by rw [← pow_add]; congr 1; ring
      have hps_le : p * s ≤ 2 ^ (66 * u) := le_trans hps (Nat.pow_le_pow_right (by omega) (by omega))
      have hbig : (9 * r + 2 + p * (5 * r + 1) + p * (p + 1) + 18 * p * (p + 1) ^ 2 +
          7 * (D + 1) * (ℓ + 1) * (D + ℓ + 2) + 5 * d_c * (ℓ + 1) * (d_c + 1) ^ 2 +
          5 * (ℓ + 1) + 5 * (d_c + 1) + 2) * B2 t ≤ 2 ^ (66 * u) := by
        calc _ ≤ 2 ^ (40 * u) * 2 ^ (26 * u) := Nat.mul_le_mul hcoeff_le hB2_le
          _ = 2 ^ (66 * u) := by rw [← pow_add]; congr 1; ring
      have hadd : 2 ^ (66 * u) + 2 ^ (66 * u) ≤ 2 ^ (67 * u) := by
        rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hT_le : 2 * n + 1 ≤ 2 ^ (2 * u + 2) := by
      have hn : n < 2 ^ (2 * u) := by
        dsimp only [n]
        calc r * u < 2 ^ u * 2 ^ u := Nat.mul_lt_mul'' hr_lt_2u Nat.lt_two_pow_self
          _ = 2 ^ (2 * u) := by rw [← pow_add, two_mul]
      have : 2 * 2 ^ (2 * u) ≤ 2 ^ (2 * u + 2) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmaj_le : stvMajorityBudget (2 * n + 1) r p t D ℓ d_c Pext.size < 2 ^ (120 * u) := by
      dsimp only [stvMajorityBudget]
      have h1 : (2 * n + 1) * stvSingleBudget r p t D ℓ d_c Pext.size ≤ 2 ^ (69 * u + 2) := by
        calc _ ≤ 2 ^ (2 * u + 2) * 2 ^ (67 * u) := Nat.mul_le_mul hT_le hsing_le
          _ = 2 ^ (69 * u + 2) := by rw [← pow_add]; congr 1; ring
      have h2 : 4 * (2 * n + 1) * (2 * n + 1) ≤ 2 ^ (4 * u + 6) := by
        have hsq : (2 * n + 1) * (2 * n + 1) ≤ 2 ^ (4 * u + 4) := by
          calc _ ≤ 2 ^ (2 * u + 2) * 2 ^ (2 * u + 2) := Nat.mul_le_mul hT_le hT_le
            _ = 2 ^ (4 * u + 4) := by rw [← pow_add]; congr 1; ring
        calc 4 * (2 * n + 1) * (2 * n + 1) = 4 * ((2 * n + 1) * (2 * n + 1)) := by ring
          _ ≤ 2 ^ 2 * 2 ^ (4 * u + 4) := Nat.mul_le_mul_left 4 hsq
          _ = 2 ^ (4 * u + 6) := by rw [← pow_add]; congr 1; ring
      have h3 : 1 + 2 ^ (69 * u + 2) + 2 ^ (4 * u + 6) + 2 < 2 ^ (120 * u) := by
        have ha : 2 ^ (4 * u + 6) ≤ 2 ^ (69 * u + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : 3 < 2 ^ (69 * u + 2) := lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have hc_lt : 3 * 2 ^ (69 * u + 2) < 2 ^ (120 * u) := by
          calc 3 * 2 ^ (69 * u + 2) < 2 ^ 2 * 2 ^ (69 * u + 2) :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
            _ = 2 ^ (69 * u + 4) := by rw [← pow_add]; congr 1; ring
            _ < 2 ^ (120 * u) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      omega
    exact lt_of_le_of_lt hs_wc_le hmaj_le
  have hs_wc_pow : s_wc ^ c < 2 ^ n := by
    calc s_wc ^ c < (2 ^ (120 * u)) ^ c := Nat.pow_lt_pow_left hs_wc_lt (by omega)
      _ = 2 ^ n := by rw [← pow_mul]; congr 1; dsimp only [n, r]; ring
  -- Step 6: Contradict `h_wc`!
  obtain ⟨z, v, hv0, hvx, hvg, hneq⟩ := h_wc s_wc g_wc hs_wc_pow hg_wc_wf
  have heq := hwc_eval z v hv0 hvx hvg
  rw [hadv0 z] at heq
  exact hneq heq

end OMA.STV01Prob


namespace OMA.STV01DecodeBridge
open OMA.STV01Circuits OMA.STV01Prob

private theorem bitsToNat_eq_sum : ∀ {k : ℕ} (g : Fin k → Bool),
    bitsToNat g = ∑ l : Fin k, if g l then 2 ^ l.val else 0
  | 0, _ => by simp [bitsToNat]
  | k + 1, g => by
    rw [Fin.sum_univ_succ]; dsimp only [bitsToNat]
    rw [bitsToNat_eq_sum (fun i => g i.succ)]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring

private theorem lagrange1D_eq_range (u p : ℕ) [Fact p.Prime] (a : Fin (2 ^ u)) (y : ZMod p) :
    lagrange1D u p a y =
      ∏ b ∈ (Finset.range (2 ^ u)).erase a.val, (y - (b : ZMod p)) * ((a.val : ZMod p) - (b : ZMod p))⁻¹ := by
  dsimp only [lagrange1D]
  refine Finset.prod_bij (fun b _ => b.val)
    (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (Fin.ext h), Finset.mem_range.mpr b.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp (Finset.mem_of_mem_erase hb)⟩,
      Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hb) (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

theorem rmOutBits_eq_inline (r m p : ℕ) [Fact p.Prime] (f : (Fin (r * (m / r / 12)) → Bool) → Bool)
    (x : Fin m → Bool) :
    rmOutBits r (m / r / 12) (m / r) m p (Nat.mul_div_le m r) f x =
    fun j : Fin m =>
      if j.val < m / r then
        (∑ z : Fin (r * (m / r / 12)) → Bool,
          (if f z then (1 : ZMod p) else 0) *
          ∏ i : Fin r,
            let a := ∑ l : Fin (m / r / 12), if z ⟨i.val * (m / r / 12) + l.val, by nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0
            let y : ZMod p := (∑ l : Fin (m / r), if x ⟨i.val * (m / r) + l.val, by have : r * (m / r) ≤ m := Nat.mul_div_le m r; nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 : ℕ)
            ∏ b ∈ (Finset.range (2 ^ (m / r / 12))).erase a, (y - (b : ZMod p)) * ((a : ZMod p) - (b : ZMod p))⁻¹).val.testBit j.val
      else false := by
  funext j
  dsimp only [rmOutBits, bitsOfZMod, rmEvalZMod, decodePt, zmodOfBits]
  by_cases hj : j.val < m / r
  · rw [dif_pos hj, if_pos hj]
    congr 2
    apply Finset.sum_congr rfl; intro z _
    congr 1
    apply Finset.prod_congr rfl; intro i _
    rw [lagrange1D_eq_range]
    have ha : (blockIdx r (m / r / 12) i z).val =
        ∑ l : Fin (m / r / 12), if z ⟨i.val * (m / r / 12) + l.val, by nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 := by
      dsimp only [blockIdx]; rw [bitsToNat_eq_sum]
    have hy : (bitsToNat (fun l : Fin (m / r) => x ⟨i.val * (m / r) + l.val, by
        have : (i.val + 1) * (m / r) ≤ r * (m / r) := Nat.mul_le_mul_right (m / r) i.isLt
        have : (i.val + 1) * (m / r) = i.val * (m / r) + (m / r) := by ring
        have := Nat.mul_div_le m r
        omega⟩) : ZMod p) =
        ((∑ l : Fin (m / r), if x ⟨i.val * (m / r) + l.val, by have : r * (m / r) ≤ m := Nat.mul_div_le m r; nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 : ℕ) : ZMod p) := by
      congr 1; rw [bitsToNat_eq_sum]
    rw [ha, hy]
  · rw [dif_neg hj, if_neg hj]

end OMA.STV01DecodeBridge

/-- **Proof of `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2`**
(Sudan–Trevisan–Vadhan 2001 Local List-Decoding of the Reed–Muller Low-Degree Extension). -/
theorem OMA.solution :
    OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro c m p hc hm r t u hp hp_lo hp_hi f hwc s g out h_out hs hg hout hh
  have : Fact p.Prime := ⟨hp⟩
  have hmain := OMA.STV01Prob.stv01_no_poly_agree_circuit hc hm hp_lo hp_hi f hwc s g out h_out hs hg hout hh
  have hrm : ∀ x : Fin m → Bool,
      List.ofFn (OMA.STV01Prob.rmOutBits (120 * c) (m / (120 * c) / 12) (m / (120 * c)) m p
        (Nat.mul_div_le m (120 * c)) f x) =
      List.ofFn (fun j : Fin m =>
        if j.val < m / (120 * c) then
          (∑ z : Fin (120 * c * (m / (120 * c) / 12)) → Bool,
            (if f z then (1 : ZMod p) else 0) *
            ∏ i : Fin (120 * c),
              let a := ∑ l : Fin (m / (120 * c) / 12),
                if z ⟨i.val * (m / (120 * c) / 12) + l.val, by nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0
              let y : ZMod p := (∑ l : Fin (m / (120 * c)),
                if x ⟨i.val * (m / (120 * c)) + l.val, by have : 120 * c * (m / (120 * c)) ≤ m := Nat.mul_div_le m (120 * c); nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 : ℕ)
              ∏ b ∈ (Finset.range (2 ^ (m / (120 * c) / 12))).erase a, (y - (b : ZMod p)) * ((a : ZMod p) - (b : ZMod p))⁻¹).val.testBit j.val
        else false) :=
    fun x => congrArg List.ofFn (OMA.STV01DecodeBridge.rmOutBits_eq_inline (120 * c) m p f x)
  simpa only [hrm] using hmain
