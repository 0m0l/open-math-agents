import OMAReductions.R_arxiv_2609_27836_R1_H1_R1

-- Step arxiv-2609.27836.R1.H1.R1.H1 (reduction arxiv-2609.27836.R1.H1.R1 of step arxiv-2609.27836.R1.H1).
-- Credit: @mjkang-estrella

open OMA.S_arxiv_2609_27836

open scoped BigOperators

/-! ## T1: spectral setup without spectral theory (toolbox lane oM33)
Elementary proofs: the base Poincaré inequality is the definition of `baseGap` as an infimum;
positivity comes from a path (canonical-path) bound using irreducibility; `baseGap ≤ 2` from
`(a-b)^2 ≤ 2a^2+2b^2`. -/

namespace OMA.S_arxiv_2609_27836.TB

variable {m : ℕ}

/-- Twice the Dirichlet form of the base chain. -/
def dir2 (P : StateKernel m) (π : Fin m → ℝ) (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

theorem rk_stationary {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (j : Fin m) : ∑ i, π i * P i j = π j := by
  obtain ⟨-, -, -, hrow, hdb, -⟩ := hP
  calc ∑ i, π i * P i j = ∑ i, π j * P j i := Finset.sum_congr rfl (fun i _ => hdb i j)
    _ = π j * ∑ i, P j i := by rw [Finset.mul_sum]
    _ = π j := by rw [hrow j, mul_one]

theorem rk_pi_le_one {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (i : Fin m) : π i ≤ 1 := by
  rw [← hP.2.1]
  exact Finset.single_le_sum (fun j _ => (hP.1 j).le) (Finset.mem_univ i)

theorem variance_nonneg' {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : α → ℝ) : 0 ≤ variance p f := by
  simp only [variance]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem sum_sq_sub_expand {α : Type*} [Fintype α] (p f : α → ℝ) (c : ℝ) :
    ∑ i, p i * (f i - c) ^ 2 =
      ∑ i, p i * f i ^ 2 - 2 * c * ∑ i, p i * f i + c ^ 2 * ∑ i, p i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `variance p f = Σ p f² − (Σ p f)²` for a probability vector `p`. -/
theorem variance_eq_sub {α : Type*} [Fintype α] {p : α → ℝ} (hp1 : ∑ i, p i = 1)
    (f : α → ℝ) : variance p f = ∑ i, p i * f i ^ 2 - (∑ i, p i * f i) ^ 2 := by
  simp only [variance]
  rw [sum_sq_sub_expand, hp1]
  ring

/-- The variance is at most the second moment about any constant (probability weights). -/
theorem variance_le_sum_sq_sub {α : Type*} [Fintype α] {p : α → ℝ} (hp1 : ∑ i, p i = 1)
    (f : α → ℝ) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  rw [variance_eq_sub hp1, sum_sq_sub_expand, hp1]
  nlinarith [sq_nonneg (∑ i, p i * f i - c)]

theorem dir2_nonneg {P : StateKernel m} {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hP0 : ∀ i j, 0 ≤ P i j) (f : Fin m → ℝ) : 0 ≤ dir2 P π f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ i) (hP0 i j)) (sq_nonneg _)

theorem dir2_edge_le {P : StateKernel m} {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hP0 : ∀ i j, 0 ≤ P i j) (f : Fin m → ℝ) (a b : Fin m) :
    π a * P a b * (f a - f b) ^ 2 ≤ dir2 P π f := by
  have hnn : ∀ a b, 0 ≤ π a * P a b * (f a - f b) ^ 2 := fun a b =>
    mul_nonneg (mul_nonneg (hπ a) (hP0 a b)) (sq_nonneg _)
  calc π a * P a b * (f a - f b) ^ 2 ≤ ∑ b, π a * P a b * (f a - f b) ^ 2 :=
        Finset.single_le_sum (fun b _ => hnn a b) (Finset.mem_univ b)
    _ ≤ dir2 P π f :=
        Finset.single_le_sum (f := fun a => ∑ b, π a * P a b * (f a - f b) ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ a)

/-- Path bound: a positive entry of `P ^ k` controls a squared difference by the Dirichlet form. -/
theorem path_bound {P : StateKernel m} {π : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    (hP0 : ∀ i j, 0 ≤ P i j) :
    ∀ (k : ℕ) (i j : Fin m), 0 < (P ^ k) i j → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin m → ℝ,
      (f i - f j) ^ 2 ≤ C * dir2 P π f := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have hij : i = j := by
      by_contra hij
      simp [Matrix.one_apply_ne hij] at h
    subst hij
    exact ⟨0, le_refl _, fun f => by simp⟩
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _l : Fin m, (0 : ℝ) < ∑ l, (P ^ k) i l * P l j by simpa using h)
    have hPlj : 0 < P l j := by
      rcases (hP0 l j).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
    have hk : 0 < (P ^ k) i l := pos_of_mul_pos_left hl hPlj.le
    obtain ⟨C, hC0, hC⟩ := ih i l hk
    have hw : 0 < π l * P l j := mul_pos (hπ l) hPlj
    refine ⟨2 * C + 2 / (π l * P l j), by positivity, fun f => ?_⟩
    have h1 := hC f
    have hedge := dir2_edge_le (fun i => (hπ i).le) hP0 f l j
    have h2 : (f l - f j) ^ 2 ≤ dir2 P π f / (π l * P l j) := by
      rw [le_div_iff₀ hw]; linarith
    calc (f i - f j) ^ 2 ≤ 2 * (f i - f l) ^ 2 + 2 * (f l - f j) ^ 2 := by
          nlinarith [sq_nonneg (f i - 2 * f l + f j)]
      _ ≤ 2 * (C * dir2 P π f) + 2 * (dir2 P π f / (π l * P l j)) := by linarith
      _ = (2 * C + 2 / (π l * P l j)) * dir2 P π f := by ring

/-- Uniform comparison `variance ≤ K · dir2` (the constant is not explicit). -/
theorem variance_le_K_dir2 {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hm : 1 ≤ m) : ∃ K : ℝ, 0 < K ∧ ∀ f : Fin m → ℝ, variance π f ≤ K * dir2 P π f := by
  obtain ⟨hπ, hπ1, hP0, -, -, hirr⟩ := hP
  set j0 : Fin m := ⟨0, by omega⟩
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin m → ℝ, (f i - f j0) ^ 2 ≤ C * dir2 P π f := by
    intro i
    obtain ⟨k, hk⟩ := hirr i j0
    exact path_bound hπ hP0 k i j0 hk
  choose C hC0 hCf using hC
  have hCs : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨∑ i, C i + 1, by linarith, fun f => ?_⟩
  have hD := dir2_nonneg (fun i => (hπ i).le) hP0 f
  have hπle : ∀ i, π i ≤ 1 := fun i => by
    rw [← hπ1]; exact Finset.single_le_sum (fun j _ => (hπ j).le) (Finset.mem_univ i)
  calc variance π f ≤ ∑ i, π i * (f i - f j0) ^ 2 := variance_le_sum_sq_sub hπ1 f (f j0)
    _ ≤ ∑ i, π i * (C i * dir2 P π f) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hCf i f) (hπ i).le
    _ ≤ ∑ i, C i * dir2 P π f := Finset.sum_le_sum fun i _ => by
        have := mul_nonneg (hC0 i) hD
        nlinarith [hπle i]
    _ = (∑ i, C i) * dir2 P π f := by rw [Finset.sum_mul]
    _ ≤ (∑ i, C i + 1) * dir2 P π f := by nlinarith

theorem sum_pi_P_left {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (g : Fin m → ℝ) : ∑ i, ∑ j, π i * P i j * g i = ∑ i, π i * g i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hP.2.2.2.1 i, mul_one]

theorem sum_pi_P_right {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (g : Fin m → ℝ) : ∑ i, ∑ j, π i * P i j * g j = ∑ i, π i * g i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, rk_stationary hP j]

/-- `dir2 ≤ 4 · variance`. -/
theorem dir2_le_four_variance {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Fin m → ℝ) : dir2 P π f ≤ 4 * variance π f := by
  have hL := sum_pi_P_left hP (fun i => (f i - ∑ k, π k * f k) ^ 2)
  have hR := sum_pi_P_right hP (fun i => (f i - ∑ k, π k * f k) ^ 2)
  have hvar : variance π f = ∑ i, π i * (f i - ∑ k, π k * f k) ^ 2 := rfl
  calc dir2 P π f ≤ ∑ i, ∑ j, (2 * (π i * P i j * (f i - ∑ k, π k * f k) ^ 2) +
        2 * (π i * P i j * (f j - ∑ k, π k * f k) ^ 2)) := by
        unfold dir2
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h0 : 0 ≤ π i * P i j := mul_nonneg (hP.1 i).le (hP.2.2.1 i j)
        nlinarith [mul_nonneg h0 (sq_nonneg (f i + f j - 2 * ∑ k, π k * f k))]
    _ = 2 * ∑ i, ∑ j, π i * P i j * (f i - ∑ k, π k * f k) ^ 2 +
          2 * ∑ i, ∑ j, π i * P i j * (f j - ∑ k, π k * f k) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 4 * variance π f := by
        rw [hL, hR, hvar]; ring

/-- The Dirichlet identity `½ Σ π P (f_i − f_j)² = Σ π f² − Σ π f (P f)`. -/
theorem half_dir2_eq {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Fin m → ℝ) :
    (1 / 2) * dir2 P π f = ∑ i, π i * f i ^ 2 - ∑ i, π i * f i * ∑ j, P i j * f j := by
  have hst := rk_stationary hP
  obtain ⟨-, -, -, hrow, -, -⟩ := hP
  have e1 : dir2 P π f = ∑ i, ∑ j, π i * P i j * f i ^ 2 + ∑ i, ∑ j, π i * P i j * f j ^ 2
      - 2 * ∑ i, ∑ j, π i * P i j * (f i * f j) := by
    unfold dir2
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, π i * P i j * f i ^ 2 = ∑ i, π i * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow i, mul_one]
  have e3 : ∑ i, ∑ j, π i * P i j * f j ^ 2 = ∑ i, π i * f i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hst j]
  have e4 : ∑ i, ∑ j, π i * P i j * (f i * f j) = ∑ i, π i * f i * ∑ j, P i j * f j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, e4]
  ring

/-! ### The rate `baseGap` -/

theorem baseGap_set_bddBelow {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    BddBelow {a : ℝ | ∃ f : Fin m → ℝ, 0 < variance π f ∧
      a = (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / (2 * variance π f)} := by
  refine ⟨0, ?_⟩
  rintro a ⟨f, hv, rfl⟩
  exact div_nonneg (dir2_nonneg (fun i => (hP.1 i).le) hP.2.2.1 f) (by linarith)

/-- **Base Poincaré inequality** (T1). -/
theorem base_poincare {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Fin m → ℝ) :
    baseGap P π * variance π f ≤ (1 / 2) * ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2 := by
  have hv0 := variance_nonneg' (fun i => (hP.1 i).le) f
  have hD := dir2_nonneg (fun i => (hP.1 i).le) hP.2.2.1 f
  rcases hv0.lt_or_eq with hv | hv
  · have hle : baseGap P π ≤ (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / (2 * variance π f) :=
      csInf_le (baseGap_set_bddBelow hP) ⟨f, hv, rfl⟩
    calc baseGap P π * variance π f
        ≤ (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / (2 * variance π f) * variance π f :=
          mul_le_mul_of_nonneg_right hle hv.le
      _ = (1 / 2) * ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2 := by
          field_simp
  · rw [← hv, mul_zero]
    exact mul_nonneg (by norm_num) hD

/-- A function with positive variance when `m ≥ 2`. -/
theorem exists_pos_variance {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hm : 2 ≤ m) : ∃ f : Fin m → ℝ, 0 < variance π f := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
  have hmean : ∑ i, π i * (if i = i0 then (1 : ℝ) else 0) = π i0 := by simp
  simp only [variance, hmean]
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ π i * ((if i = i0 then (1 : ℝ) else 0) - π i0) ^ 2 :=
    fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  have hle := Finset.single_le_sum hnn (Finset.mem_univ i1)
  have hpos : 0 < π i1 * ((if i1 = i0 then (1 : ℝ) else 0) - π i0) ^ 2 := by
    rw [if_neg h01, zero_sub, neg_sq]
    exact mul_pos (hP.1 i1) (pow_pos (hP.1 i0) 2)
  linarith

/-- **`0 < baseGap`** (T1). -/
theorem gap_pos {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hm : 2 ≤ m) : 0 < baseGap P π := by
  obtain ⟨K, hK, hKf⟩ := variance_le_K_dir2 hP (by omega)
  obtain ⟨f0, hf0⟩ := exists_pos_variance hP hm
  have hne : ({a : ℝ | ∃ f : Fin m → ℝ, 0 < variance π f ∧
      a = (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / (2 * variance π f)}).Nonempty :=
    ⟨_, f0, hf0, rfl⟩
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    refine le_csInf hne ?_
    rintro a ⟨f, hv, rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hKf f
    have : variance π f ≤ K * (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) := this
    nlinarith
  exact lt_of_lt_of_le (by positivity) hlow

/-- **`baseGap ≤ 2`** (T1). -/
theorem gap_le_two {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hm : 2 ≤ m) : baseGap P π ≤ 2 := by
  obtain ⟨f0, hf0⟩ := exists_pos_variance hP hm
  have hle : baseGap P π ≤ (∑ i, ∑ j, π i * P i j * (f0 i - f0 j) ^ 2) / (2 * variance π f0) :=
    csInf_le (baseGap_set_bddBelow hP) ⟨f0, hf0, rfl⟩
  have h4 := dir2_le_four_variance hP f0
  have : (∑ i, ∑ j, π i * P i j * (f0 i - f0 j) ^ 2) / (2 * variance π f0) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : dir2 P π f0 = ∑ i, ∑ j, π i * P i j * (f0 i - f0 j) ^ 2 := rfl
    linarith
  linarith

/-- Poincaré for mean-zero functions: `γ Σ π f² ≤ Σ π f² − Σ π f (P f)`. -/
theorem poincare_mean_zero {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (f : Fin m → ℝ) (hf : ∑ i, π i * f i = 0) :
    baseGap P π * ∑ i, π i * f i ^ 2 ≤
      ∑ i, π i * f i ^ 2 - ∑ i, π i * f i * ∑ j, P i j * f j := by
  have h1 := base_poincare hP f
  rw [variance_eq_sub hP.2.1, hf] at h1
  have h2 := half_dir2_eq hP f
  have : dir2 P π f = ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2 := rfl
  rw [← this] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
  linarith

end OMA.S_arxiv_2609_27836.TB

/-! ### Wrappers with the exact names requested by the main lane (INTERFACES 16:56 UTC) -/
namespace OMA.S_arxiv_2609_27836

theorem baseGap_pos {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : 0 < baseGap P π :=
  TB.gap_pos hP hm

theorem baseGap_le_two {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : baseGap P π ≤ 2 :=
  TB.gap_le_two hP hm

theorem baseGap_mul_variance_le {m : ℕ} (_hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (f : Fin m → ℝ) :
    baseGap P π * variance π f ≤
      (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / 2 := by
  have := TB.base_poincare hP f
  linarith

end OMA.S_arxiv_2609_27836

/-! ## T2: two adjacent blocks, Lemmas 3.1–3.2 (toolbox lane oM33)
Spectral data of `P` in `L²(π)` from Mathlib's spectral theorem for the symmetric matrix
`√π_i P_ij / √π_j`; eigen-coefficients above `ρ = 1 − γ` vanish for mean-zero vectors (Poincaré
inequality of T1); the test vector is the nonnegative spectral part `h₊`; the constant is
`c₀ = 1/4` via `(1 − γ)^n (1 + nγ) ≤ 1`. Uses T1 (`base_poincare`, `half_dir2_eq`,
`variance_eq_sub`, `rk_stationary`, `gap_pos`). -/

namespace OMA.S_arxiv_2609_27836.TB

section TwoBlock

/-- Orthonormal eigenbasis of a real symmetric matrix, in coordinates (Mathlib spectral theorem). -/
theorem sym_eigen {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hsym : ∀ i j, A j i = A i j) :
    ∃ (U : n → n → ℝ) (ev : n → ℝ),
      (∀ l l', ∑ i, U i l * U i l' = if l = l' then 1 else 0) ∧
      (∀ i j, ∑ l, U i l * U j l = if i = j then 1 else 0) ∧
      (∀ l i, ∑ j, A i j * U j l = ev l * U i l) := by
  have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hsym i j]
  refine ⟨fun i j => (hA.eigenvectorUnitary : Matrix n n ℝ) i j, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro l l'
    have h := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
    have := congrFun (congrFun h l) l'
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · intro i j
    have h := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
    have := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · intro l i
    have := congrFun (hA.mulVec_eigenvectorBasis l) i
    simpa [Matrix.mulVec, dotProduct] using this

/-- `L²(π)`-orthonormal eigenfunctions `φ l` of a reversible `P`, with completeness. -/
theorem P_eigen {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    ∃ (φ : Fin m → Fin m → ℝ) (ev : Fin m → ℝ),
      (∀ l l', ∑ i, π i * φ l i * φ l' i = if l = l' then 1 else 0) ∧
      (∀ (g : Fin m → ℝ) (i : Fin m), g i = ∑ l, (∑ j, π j * g j * φ l j) * φ l i) ∧
      (∀ l i, ∑ j, P i j * φ l j = ev l * φ l i) := by
  obtain ⟨hπ, -, -, -, hdb, -⟩ := hP
  obtain ⟨s, hs⟩ : ∃ s : Fin m → ℝ, s = fun i => Real.sqrt (π i) := ⟨_, rfl⟩
  have hs0 : ∀ i, 0 < s i := fun i => by rw [hs]; exact Real.sqrt_pos.2 (hπ i)
  have hss : ∀ i, s i * s i = π i := fun i => by rw [hs]; exact Real.mul_self_sqrt (hπ i).le
  obtain ⟨U, ev, hU1, hU2, hU3⟩ := sym_eigen (fun i j => s i * P i j / s j) (by
    intro i j
    show s j * P j i / s i = s i * P i j / s j
    rw [div_eq_div_iff (hs0 i).ne' (hs0 j).ne']
    have := hdb i j
    rw [← hss i, ← hss j] at this
    linarith)
  refine ⟨fun l i => U i l / s i, ev, ?_, ?_, ?_⟩
  · intro l l'
    rw [← hU1 l l']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi := (hs0 i).ne'
    rw [← hss i]
    simp only [div_eq_mul_inv]
    rw [show s i * s i * (U i l * (s i)⁻¹) * (U i l' * (s i)⁻¹) =
        (s i * (s i)⁻¹) * (s i * (s i)⁻¹) * (U i l * U i l') by ring, mul_inv_cancel₀ hsi,
      one_mul, one_mul]
  · intro g i
    have hsi := (hs0 i).ne'
    have e1 : ∀ l, (∑ j, π j * g j * (U j l / s j)) * (U i l / s i) =
        ∑ j, (s j * g j * (s i)⁻¹) * (U j l * U i l) := by
      intro l
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj := (hs0 j).ne'
      rw [← hss j]
      simp only [div_eq_mul_inv]
      rw [show s j * s j * g j * (U j l * (s j)⁻¹) * (U i l * (s i)⁻¹) =
          (s j * (s j)⁻¹) * (s j * g j * (s i)⁻¹ * (U j l * U i l)) by ring,
        mul_inv_cancel₀ hsj, one_mul]
    show g i = ∑ l, (∑ j, π j * g j * (U j l / s j)) * (U i l / s i)
    rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_comm]
    simp only [← Finset.mul_sum, hU2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [mul_comm (s i), mul_assoc, mul_inv_cancel₀ hsi, mul_one]
  · intro l i
    have hsi := (hs0 i).ne'
    have h := hU3 l i
    have e : ∑ j, s i * P i j / s j * U j l = s i * ∑ j, P i j * (U j l / s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j, P i j * (U j l / s j) = ev l * (U i l / s i)
    rw [e] at h
    generalize ∑ j, P i j * (U j l / s j) = X at h ⊢
    rw [eq_comm, ← mul_div_assoc, div_eq_iff hsi]
    linarith

theorem ed_pow {m : ℕ} {P : StateKernel m} (φ : Fin m → Fin m → ℝ) (ev : Fin m → ℝ)
    (heig : ∀ l i, ∑ j, P i j * φ l j = ev l * φ l i) :
    ∀ (j : ℕ) (l x : Fin m), ∑ y, (P ^ j) x y * φ l y = ev l ^ j * φ l x := by
  intro j
  induction j with
  | zero => intro l x; simp [Matrix.one_apply]
  | succ j ih =>
    intro l x
    have e : ∑ y, (P ^ (j + 1)) x y * φ l y = ∑ z, P x z * ∑ y, (P ^ j) z y * φ l y := by
      simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring)
    rw [e]
    simp only [ih]
    have e2 : ∑ z, P x z * (ev l ^ j * φ l z) = ev l ^ j * ∑ z, P x z * φ l z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e2, heig l x, pow_succ]; ring

theorem ed_synP {m : ℕ} {P : StateKernel m} (φ : Fin m → Fin m → ℝ) (ev : Fin m → ℝ)
    (heig : ∀ l i, ∑ j, P i j * φ l j = ev l * φ l i) (j : ℕ) (e : Fin m → ℝ) (x : Fin m) :
    ∑ y, (P ^ j) x y * ∑ l, e l * φ l y = ∑ l, e l * ev l ^ j * φ l x := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  calc ∑ y, (P ^ j) x y * (e l * φ l y) = e l * ∑ y, (P ^ j) x y * φ l y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = e l * ev l ^ j * φ l x := by rw [ed_pow φ ev heig j l x]; ring

theorem ed_ip {m : ℕ} (π : Fin m → ℝ) (φ : Fin m → Fin m → ℝ) (f d : Fin m → ℝ) :
    ∑ x, π x * (f x * ∑ l, d l * φ l x) = ∑ l, d l * ∑ x, π x * f x * φ l x := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring)

theorem ed_mean {m : ℕ} (π : Fin m → ℝ) (φ : Fin m → Fin m → ℝ) (d : Fin m → ℝ) :
    ∑ x, π x * ∑ l, d l * φ l x = ∑ l, d l * ∑ x, π x * φ l x := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring)

theorem ed_coef {m : ℕ} (π : Fin m → ℝ) (φ : Fin m → Fin m → ℝ)
    (horth : ∀ l l', ∑ i, π i * φ l i * φ l' i = if l = l' then 1 else 0)
    (d : Fin m → ℝ) (l : Fin m) : ∑ x, π x * (∑ l', d l' * φ l' x) * φ l x = d l := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ l', ∑ x, π x * (d l' * φ l' x) * φ l x = d l' * (if l' = l then 1 else 0) := by
    intro l'
    rw [← horth l' l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ed_norm {m : ℕ} (π : Fin m → ℝ) (φ : Fin m → Fin m → ℝ)
    (horth : ∀ l l', ∑ i, π i * φ l i * φ l' i = if l = l' then 1 else 0) (d : Fin m → ℝ) :
    ∑ x, π x * ((∑ l, d l * φ l x) * ∑ l, d l * φ l x) = ∑ l, d l * d l := by
  rw [ed_ip π φ (fun x => ∑ l, d l * φ l x) d]
  exact Finset.sum_congr rfl fun l _ => by rw [ed_coef π φ horth d l]

theorem ed_qf {m : ℕ} {P : StateKernel m} (π : Fin m → ℝ) (φ : Fin m → Fin m → ℝ)
    (ev : Fin m → ℝ)
    (horth : ∀ l l', ∑ i, π i * φ l i * φ l' i = if l = l' then 1 else 0)
    (heig : ∀ l i, ∑ j, P i j * φ l j = ev l * φ l i) (j : ℕ) (d e : Fin m → ℝ) :
    ∑ x, π x * ((∑ l, d l * φ l x) * ∑ y, (P ^ j) x y * ∑ l, e l * φ l y) =
      ∑ l, ev l ^ j * d l * e l := by
  simp only [ed_synP φ ev heig j e]
  rw [ed_ip π φ (fun x => ∑ l, d l * φ l x) (fun l => e l * ev l ^ j)]
  exact Finset.sum_congr rfl fun l _ => by rw [ed_coef π φ horth d l]; ring

theorem ed_mean_eig {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (φ : Fin m → Fin m → ℝ) (ev : Fin m → ℝ)
    (heig : ∀ l i, ∑ j, P i j * φ l j = ev l * φ l i) (l : Fin m) (hl : ev l ≠ 1) :
    ∑ x, π x * φ l x = 0 := by
  have e : ev l * ∑ x, π x * φ l x = ∑ x, π x * φ l x := by
    calc ev l * ∑ x, π x * φ l x = ∑ x, π x * ∑ y, P x y * φ l y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [heig l x]; ring
      _ = ∑ y, (∑ x, π x * P x y) * φ l y := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm.trans
            (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring)
      _ = ∑ y, π y * φ l y := by simp only [rk_stationary hP]
  have h2 : (ev l - 1) * ∑ x, π x * φ l x = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact absurd (by linarith : ev l = 1) hl
  · exact h'

/-- Poincaré inequality in quadratic-form shape:
`⟨g, P g⟩_π ≤ (1 − γ) ‖g‖²_π + γ (E_π g)²`. -/
theorem poincare_qf {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (g : Fin m → ℝ) :
    ∑ x, π x * (g x * ∑ y, P x y * g y) ≤
      (1 - baseGap P π) * ∑ x, π x * (g x * g x) + baseGap P π * (∑ x, π x * g x) ^ 2 := by
  have h1 := base_poincare hP g
  have h2 : (1 / 2) * ∑ i, ∑ j, π i * P i j * (g i - g j) ^ 2 =
      ∑ i, π i * g i ^ 2 - ∑ i, π i * g i * ∑ j, P i j * g j := half_dir2_eq hP g
  have h3 := variance_eq_sub hP.2.1 g
  have e1 : ∑ x, π x * (g x * ∑ y, P x y * g y) = ∑ i, π i * g i * ∑ j, P i j * g j :=
    Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, π x * (g x * g x) = ∑ i, π i * g i ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  rw [h3] at h1
  linarith

/-- **Core two-block estimate** (positive spectral part), for any `ρ < 1` satisfying the
Poincaré-type bound. With `r = max ρ 0`: `⟨h, P h⟩_π ≤ r (1 + r^k) / 2 · W`. -/
theorem two_block_rho {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (ρ : ℝ) (hρ1 : ρ < 1)
    (hpo : ∀ g : Fin m → ℝ, ∑ x, π x * (g x * ∑ y, P x y * g y) ≤
      ρ * ∑ x, π x * (g x * g x) + (1 - ρ) * (∑ x, π x * g x) ^ 2)
    (k : ℕ) (h : Fin m → ℝ) (hmean : ∑ x, π x * h x = 0) (W : ℝ) (hW : 0 ≤ W)
    (hcs : ∀ g : Fin m → ℝ, (∑ x, π x * (h x * g x)) ^ 2 ≤
      W / 2 * (∑ x, π x * (g x * g x) + ∑ x, π x * (g x * ∑ y, (P ^ k) x y * g y))) :
    ∑ x, π x * (h x * ∑ y, P x y * h y) ≤ max ρ 0 * (1 + max ρ 0 ^ k) / 2 * W := by
  obtain ⟨φ, ev, horth, hcomp, heig⟩ := P_eigen hP
  obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, c = fun l => ∑ j, π j * h j * φ l j := ⟨_, rfl⟩
  have hh : ∀ x, h x = ∑ l, c l * φ l x := fun x => by rw [hc]; exact hcomp h x
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max ρ 0 := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := hr ▸ le_max_right _ _
  have hρr : ρ ≤ r := hr ▸ le_max_left _ _
  -- (1) coefficients above ρ vanish
  have hvan : ∀ l, ρ < ev l → c l = 0 := by
    obtain ⟨d, hd⟩ : ∃ d : Fin m → ℝ, d = fun l => if ρ < ev l then c l else 0 := ⟨_, rfl⟩
    have hdm : ∀ l, d l * ∑ x, π x * φ l x = c l * ∑ x, π x * φ l x := by
      intro l
      rw [hd]; dsimp only
      by_cases hl : ρ < ev l
      · rw [if_pos hl]
      · rw [if_neg hl, ed_mean_eig hP φ ev heig l (by intro h1; rw [h1] at hl; exact hl hρ1)]
        simp
    have hmy : ∑ x, π x * ∑ l, d l * φ l x = 0 := by
      rw [ed_mean π φ d, Finset.sum_congr rfl fun l _ => hdm l, ← ed_mean π φ c, ← hmean]
      exact Finset.sum_congr rfl fun x _ => by rw [hh x]
    have hpy := hpo (fun x => ∑ l, d l * φ l x)
    rw [hmy] at hpy
    have hq1 := ed_qf π φ ev horth heig 1 d d
    simp only [pow_one] at hq1
    rw [hq1, ed_norm π φ horth d] at hpy
    have hnn : ∀ l, 0 ≤ (ev l - ρ) * (d l * d l) := by
      intro l; rw [hd]; dsimp only
      by_cases hl : ρ < ev l
      · rw [if_pos hl]; exact mul_nonneg (by linarith) (mul_self_nonneg _)
      · rw [if_neg hl]; simp
    have hsum : ∑ l, (ev l - ρ) * (d l * d l) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun l _ => hnn l)
      have e : ∑ l, (ev l - ρ) * (d l * d l) = ∑ l, ev l * d l * d l - ρ * ∑ l, d l * d l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e]; linarith
    intro l hl
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l)).1 hsum l (Finset.mem_univ l)
    rw [hd] at h0; dsimp only at h0
    rw [if_pos hl] at h0
    rcases mul_eq_zero.1 h0 with h' | h'
    · linarith
    · exact mul_self_eq_zero.1 h'
  -- (2) the nonnegative spectral part
  obtain ⟨e, he⟩ : ∃ e : Fin m → ℝ, e = fun l => if 0 ≤ ev l then c l else 0 := ⟨_, rfl⟩
  have ha0 : 0 ≤ ∑ l, e l * e l := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  have hhe : ∑ x, π x * (h x * ∑ l, e l * φ l x) = ∑ l, e l * e l := by
    rw [ed_ip π φ h e]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : ∑ x, π x * h x * φ l x = c l := by rw [hc]
    rw [this, he]
    by_cases hl : 0 ≤ ev l <;> simp [hl]
  have hee := ed_norm π φ horth e
  have hePk : ∑ x, π x * ((∑ l, e l * φ l x) * ∑ y, (P ^ k) x y * ∑ l, e l * φ l y) ≤
      r ^ k * ∑ l, e l * e l := by
    rw [ed_qf π φ ev horth heig k e e, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [he]; dsimp only
    by_cases hl : 0 ≤ ev l
    · rw [if_pos hl]
      by_cases hl2 : ρ < ev l
      · rw [hvan l hl2]; simp
      · push Not at hl2
        have hpk : ev l ^ k ≤ r ^ k := pow_le_pow_left₀ hl (hl2.trans hρr) k
        have := mul_le_mul_of_nonneg_right hpk (mul_self_nonneg (c l))
        linarith
    · rw [if_neg hl]; simp
  have hcsu := hcs (fun x => ∑ l, e l * φ l x)
  rw [hhe, hee] at hcsu
  have hK0 : 0 ≤ W / 2 * (1 + r ^ k) := by
    have := pow_nonneg hr0 k
    exact mul_nonneg (by linarith) (by linarith)
  have ha_le : ∑ l, e l * e l ≤ W / 2 * (1 + r ^ k) := by
    have h1 : (∑ l, e l * e l) * (∑ l, e l * e l) ≤
        W / 2 * (1 + r ^ k) * ∑ l, e l * e l := by
      have := mul_le_mul_of_nonneg_left hePk (by linarith : (0 : ℝ) ≤ W / 2)
      nlinarith
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]; exact hK0
    · exact le_of_mul_le_mul_right h1 hpos
  -- (3) the quadratic form of h
  have hPh : ∑ x, π x * (h x * ∑ y, P x y * h y) = ∑ l, ev l * c l * c l := by
    have := ed_qf π φ ev horth heig 1 c c
    simp only [pow_one] at this
    simp only [hh]; exact this
  rw [hPh]
  have hle : ∑ l, ev l * c l * c l ≤ r * ∑ l, e l * e l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [he]; dsimp only
    by_cases hl : 0 ≤ ev l
    · rw [if_pos hl]
      by_cases hl2 : ρ < ev l
      · rw [hvan l hl2]; simp
      · push Not at hl2
        have := mul_le_mul_of_nonneg_right (hl2.trans hρr) (mul_self_nonneg (c l))
        linarith
    · rw [if_neg hl]; push Not at hl
      nlinarith [mul_self_nonneg (c l)]
  calc ∑ l, ev l * c l * c l ≤ r * ∑ l, e l * e l := hle
    _ ≤ r * (W / 2 * (1 + r ^ k)) := mul_le_mul_of_nonneg_left ha_le hr0
    _ = r * (1 + r ^ k) / 2 * W := by ring

theorem bernoulli_le {γ : ℝ} (h1 : γ ≤ 1) :
    ∀ n : ℕ, (1 - γ) ^ n * (1 + n * γ) ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (1 - γ) ^ n := pow_nonneg (by linarith) n
    push_cast
    have e : (1 - γ) ^ (n + 1) * (1 + ((n : ℝ) + 1) * γ) =
        (1 - γ) ^ n * (1 + n * γ) - (1 - γ) ^ n * (((n : ℝ) + 1) * γ ^ 2) := by ring
    have : 0 ≤ (1 - γ) ^ n * (((n : ℝ) + 1) * γ ^ 2) := mul_nonneg hp (by positivity)
    linarith

/-- The constant: `(1 − γ)(1 + (1 − γ)^k)/2 ≤ 1 − min 1 ((k+1)γ)/4` for `0 ≤ γ ≤ 1`. -/
theorem gap_coeff {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    (1 - γ) * (1 + (1 - γ) ^ k) / 2 ≤ 1 - min 1 (((k : ℝ) + 1) * γ) / 4 := by
  have hb := bernoulli_le hγ1 (k + 1)
  push_cast at hb
  have hq0 : 0 ≤ (1 - γ) ^ (k + 1) := pow_nonneg (by linarith) _
  have e : (1 - γ) * (1 + (1 - γ) ^ k) = (1 - γ) + (1 - γ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [e]
  have ht0 : 0 ≤ ((k : ℝ) + 1) * γ := by positivity
  generalize (1 - γ) ^ (k + 1) = q at hb hq0 ⊢
  generalize ((k : ℝ) + 1) * γ = t at hb ht0 ⊢
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 h), mul_nonneg hγ0 ht0]
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 h)]

/-- **Lemma 3.1 with `c₀ = 1/4`**, abstract form: `h` mean zero and the Cauchy–Schwarz
constraint for every test vector `g`. Here `k + 1 = n` is the block length and `P ^ k` the
end-to-end kernel of one block. -/
theorem two_block_gap {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (h : Fin m → ℝ) (hmean : ∑ x, π x * h x = 0)
    (W : ℝ) (hW : 0 ≤ W)
    (hcs : ∀ g : Fin m → ℝ, (∑ x, π x * (h x * g x)) ^ 2 ≤
      W / 2 * (∑ x, π x * (g x * g x) + ∑ x, π x * (g x * ∑ y, (P ^ k) x y * g y))) :
    ∑ x, π x * (h x * ∑ y, P x y * h y) ≤
      (1 - min 1 (((k : ℝ) + 1) * baseGap P π) / 4) * W := by
  have hγ := gap_pos hP hm
  have hpo : ∀ g : Fin m → ℝ, ∑ x, π x * (g x * ∑ y, P x y * g y) ≤
      (1 - baseGap P π) * ∑ x, π x * (g x * g x) +
        (1 - (1 - baseGap P π)) * (∑ x, π x * g x) ^ 2 := by
    intro g; rw [sub_sub_cancel]; exact poincare_qf hP g
  have h1 := two_block_rho hP (1 - baseGap P π) (by linarith) hpo k h hmean W hW hcs
  refine h1.trans ?_
  by_cases hγ1 : baseGap P π ≤ 1
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - baseGap P π)]
    exact mul_le_mul_of_nonneg_right (gap_coeff hγ.le hγ1 k) hW
  · push Not at hγ1
    rw [max_eq_right (by linarith : 1 - baseGap P π ≤ 0)]
    have : (0 : ℝ) ≤ 1 - min 1 (((k : ℝ) + 1) * baseGap P π) / 4 := by
      have := min_le_left (1 : ℝ) (((k : ℝ) + 1) * baseGap P π); linarith
    simp only [zero_mul, zero_div]
    exact mul_nonneg this hW

/-- Weighted Cauchy–Schwarz. -/
theorem wcs {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (a b : Ω → ℝ) :
    (∑ ω, μ ω * (a ω * b ω)) ^ 2 ≤ (∑ ω, μ ω * a ω ^ 2) * ∑ ω, μ ω * b ω ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (μ ω) * a ω) (fun ω => Real.sqrt (μ ω) * b ω)
  have hs : ∀ ω, Real.sqrt (μ ω) ^ 2 = μ ω := fun ω => Real.sq_sqrt (hμ ω)
  have e1 : ∀ ω, Real.sqrt (μ ω) * a ω * (Real.sqrt (μ ω) * b ω) = μ ω * (a ω * b ω) :=
    fun ω => by
      calc Real.sqrt (μ ω) * a ω * (Real.sqrt (μ ω) * b ω) =
          Real.sqrt (μ ω) ^ 2 * (a ω * b ω) := by ring
        _ = μ ω * (a ω * b ω) := by rw [hs ω]
  have e2 : ∀ (ω : Ω) (u : Ω → ℝ), (Real.sqrt (μ ω) * u ω) ^ 2 = μ ω * u ω ^ 2 :=
    fun ω u => by
      calc (Real.sqrt (μ ω) * u ω) ^ 2 = Real.sqrt (μ ω) ^ 2 * u ω ^ 2 := by ring
        _ = μ ω * u ω ^ 2 := by rw [hs ω]
  simp only [e1, e2] at h
  exact h

theorem pow_row_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    ∀ (k : ℕ) (x : Fin m), ∑ y, (P ^ k) x y = 1 := by
  intro k
  induction k with
  | zero => intro x; simp [Matrix.one_apply]
  | succ k ih =>
    intro x
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP.2.2.2.1, mul_one]
    exact ih x

theorem pow_stat {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    ∀ (k : ℕ) (y : Fin m), ∑ x, π x * (P ^ k) x y = π y := by
  intro k
  induction k with
  | zero => intro y; simp [Matrix.one_apply]
  | succ k ih =>
    intro y
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, ih]
    exact rk_stationary hP y

/-- **Lemma 3.1 (`c₀ = 1/4`)**, probabilistic form on a finite weighted space `Ω`
(e.g. `Ω = Path m k`, `μ = pathWeight P π`, so `∑ ω, μ ω * g ω = wordExpect P π g`).
`H0` is the centred first block, `X0`, `Xe` its first and last site, `h x = E_x H0`. -/
theorem two_block {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (H0 : Ω → ℝ) (X0 Xe : Ω → Fin m) (k : ℕ) (h : Fin m → ℝ)
    (hmean : ∑ ω, μ ω * H0 ω = 0)
    (hstart : ∀ u : Fin m → ℝ, ∑ ω, μ ω * (H0 ω * u (X0 ω)) = ∑ x, π x * (h x * u x))
    (hend : ∀ u : Fin m → ℝ, ∑ ω, μ ω * (H0 ω * u (Xe ω)) = ∑ x, π x * (h x * u x))
    (hpair : ∀ f g : Fin m → ℝ, ∑ ω, μ ω * (f (X0 ω) * g (Xe ω)) =
      ∑ x, π x * (f x * ∑ y, (P ^ k) x y * g y)) :
    ∑ x, π x * (h x * ∑ y, P x y * h y) ≤
      (1 - min 1 (((k : ℝ) + 1) * baseGap P π) / 4) * ∑ ω, μ ω * H0 ω ^ 2 := by
  have hrow := pow_row_one hP k
  have hstat := pow_stat hP k
  have hmh : ∑ x, π x * h x = 0 := by
    have := hstart (fun _ => 1)
    simp only [mul_one] at this
    rw [← this]; exact hmean
  refine two_block_gap hm hP k h hmh _
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)) ?_
  intro g
  have e1 : 2 * ∑ x, π x * (h x * g x) =
      ∑ ω, μ ω * (H0 ω * (g (X0 ω) + g (Xe ω))) := by
    rw [two_mul]
    nth_rewrite 1 [← hstart g]
    rw [← hend g, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have a1 : ∑ ω, μ ω * (g (X0 ω) * g (X0 ω)) = ∑ x, π x * (g x * g x) := by
    have := hpair (fun x => g x * g x) (fun _ => 1)
    simp only [mul_one, hrow] at this
    exact this
  have a2 : ∑ ω, μ ω * (g (Xe ω) * g (Xe ω)) = ∑ x, π x * (g x * g x) := by
    have := hpair (fun _ => 1) (fun y => g y * g y)
    simp only [one_mul] at this
    rw [this]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hstat y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have a3 := hpair g g
  have e2 : ∑ ω, μ ω * (g (X0 ω) + g (Xe ω)) ^ 2 =
      2 * ∑ x, π x * (g x * g x) + 2 * ∑ x, π x * (g x * ∑ y, (P ^ k) x y * g y) := by
    rw [show ∑ ω, μ ω * (g (X0 ω) + g (Xe ω)) ^ 2 =
        ∑ ω, μ ω * (g (X0 ω) * g (X0 ω)) + 2 * ∑ ω, μ ω * (g (X0 ω) * g (Xe ω)) +
          ∑ ω, μ ω * (g (Xe ω) * g (Xe ω)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring]
    rw [a1, a2, a3]; ring
  have hcs := wcs μ hμ H0 (fun ω => g (X0 ω) + g (Xe ω))
  rw [← e1, e2] at hcs
  nlinarith [hcs]

/-- Energy form of Lemma 3.1: `D_n ≥ min(1, nγ)/4 · Var(H₀)` with `n = k + 1`, where
`D_n = Var(H₀) − ⟨h, P h⟩_π` (main lane: `adjacentBlock_energy_covariance`). -/
theorem two_block_energy {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (H0 : Ω → ℝ) (X0 Xe : Ω → Fin m) (k : ℕ) (h : Fin m → ℝ)
    (hmean : ∑ ω, μ ω * H0 ω = 0)
    (hstart : ∀ u : Fin m → ℝ, ∑ ω, μ ω * (H0 ω * u (X0 ω)) = ∑ x, π x * (h x * u x))
    (hend : ∀ u : Fin m → ℝ, ∑ ω, μ ω * (H0 ω * u (Xe ω)) = ∑ x, π x * (h x * u x))
    (hpair : ∀ f g : Fin m → ℝ, ∑ ω, μ ω * (f (X0 ω) * g (Xe ω)) =
      ∑ x, π x * (f x * ∑ y, (P ^ k) x y * g y)) :
    min 1 (((k : ℝ) + 1) * baseGap P π) / 4 * ∑ ω, μ ω * H0 ω ^ 2 ≤
      ∑ ω, μ ω * H0 ω ^ 2 - ∑ x, π x * (h x * ∑ y, P x y * h y) := by
  have := two_block hm hP μ hμ H0 X0 Xe k h hmean hstart hend hpair
  linarith

/-- Scalar step (3.8): from `min(1, nγ)/4 · V ≤ n² D₁` (Lemmas 3.1–3.2) and `nγ ≤ m`,
`γ V ≤ 4 m n D₁`. -/
theorem short_window_scalar {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {γ V D1 : ℝ} (hγ : 0 < γ)
    (hnγ : (n : ℝ) * γ ≤ m) (hV : 0 ≤ V)
    (h : min 1 ((n : ℝ) * γ) / 4 * V ≤ (n : ℝ) ^ 2 * D1) : γ * V ≤ 4 * m * n * D1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n := by linarith
  have hD : 0 ≤ D1 := by
    have h0 : 0 ≤ min 1 ((n : ℝ) * γ) / 4 * V :=
      mul_nonneg (div_nonneg (le_min zero_le_one (by positivity)) (by norm_num)) hV
    have h2 : 0 ≤ (n : ℝ) ^ 2 * D1 := h0.trans h
    by_contra hneg
    push Not at hneg
    have : (n : ℝ) ^ 2 * D1 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  rcases le_total ((n : ℝ) * γ) 1 with h1 | h1
  · rw [min_eq_right h1] at h
    have h3 : γ * V ≤ 4 * n * D1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm') hnpos.le) hD]
  · rw [min_eq_left h1] at h
    nlinarith [mul_le_mul_of_nonneg_left h hγ.le,
      mul_nonneg (sub_nonneg.2 hnγ) (mul_nonneg hnpos.le hD)]

end TwoBlock

end OMA.S_arxiv_2609_27836.TB

/-! ## T3: Green trace comparison, Lemma 3.3 (toolbox lane oM33)
`killedAt P v` is `P` with row and column `v` replaced by zero. For `x ≠ v`,
`∑ y, (killedAt P v ^ s) x y = P_x(T_v > s)`. We prove, by finite linear algebra only,
`∑_{s<N} P_x(T_v > s) ≤ (m − 2 + 1/π v)/γ` and `∑_{s<N} (2s+1) P_x(T_v > s) ≤ 2 τ²`.
Steps: minimum principle (irreducibility), `G = (1 − Q)⁻¹ ≥ 0`, `G x y ≤ G y y` (minimum principle
for the chain killed at `{v, y}`), `G y y ≤ (1 + π y/π v)/γ` (Poincaré inequality of T1 applied to
the column `G · y`, which vanishes at `v`), and truncated Neumann sums `≤ G 𝟙` by induction.
Uses T1 (`base_poincare`, `half_dir2_eq`, `dir2`). -/

namespace OMA.S_arxiv_2609_27836.TB

section Green

/-- `P` with the rows and columns of the killed set `K` replaced by zero. -/
def killedSet {m : ℕ} (P : StateKernel m) (K : Fin m → Prop) [DecidablePred K] : StateKernel m :=
  fun x z => if K x ∨ K z then 0 else P x z

/-- `P` killed at `v`: `killedAt P v x y = if x = v ∨ y = v then 0 else P x y`. -/
def killedAt {m : ℕ} (P : StateKernel m) (v : Fin m) : StateKernel m :=
  killedSet P (fun x => x = v)

theorem killedAt_apply {m : ℕ} (P : StateKernel m) (v x y : Fin m) :
    killedAt P v x y = if x = v ∨ y = v then 0 else P x y := rfl

theorem killedSet_nonneg {m : ℕ} {P : StateKernel m} (hP0 : ∀ i j, 0 ≤ P i j)
    (K : Fin m → Prop) [DecidablePred K] (x z : Fin m) : 0 ≤ killedSet P K x z := by
  unfold killedSet; split_ifs
  · exact le_refl 0
  · exact hP0 x z

theorem killedSet_le {m : ℕ} {P : StateKernel m} (hP0 : ∀ i j, 0 ≤ P i j)
    (K : Fin m → Prop) [DecidablePred K] (x z : Fin m) : killedSet P K x z ≤ P x z := by
  unfold killedSet; split_ifs
  · exact hP0 x z
  · exact le_refl _

/-- Sets closed under positive transitions contain everything reachable. -/
theorem reach_closed {m : ℕ} {P : StateKernel m} (hP0 : ∀ i j, 0 ≤ P i j)
    (S : Fin m → Prop) (hS : ∀ x z, S x → 0 < P x z → S z) :
    ∀ (k : ℕ) (i j : Fin m), S i → 0 < (P ^ k) i j → S j := by
  intro k
  induction k with
  | zero =>
    intro i j hi h
    have hij : i = j := by
      by_contra hij
      simp [Matrix.one_apply_ne hij] at h
    exact hij ▸ hi
  | succ k ih =>
    intro i j hi h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt
      (show ∑ _l : Fin m, (0 : ℝ) < ∑ l, (P ^ k) i l * P l j by simpa using h)
    have hPlj : 0 < P l j := by
      rcases (hP0 l j).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
    have hk : 0 < (P ^ k) i l := pos_of_mul_pos_left hl hPlj.le
    exact hS l j (ih i l hi hk) hPlj

/-- **Minimum principle** for a chain killed on a set containing `v`. -/
theorem min_principle {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (K : Fin m → Prop) [DecidablePred K] (v : Fin m) (hv : K v) (g : Fin m → ℝ)
    (hg : ∀ x, ∑ z, killedSet P K x z * g z ≤ g x) : ∀ x, 0 ≤ g x := by
  obtain ⟨-, -, hP0, hrow, -, hirr⟩ := hP
  have hK0 : ∀ x, K x → 0 ≤ g x := by
    intro x hx
    have h := hg x
    have : ∑ z, killedSet P K x z * g z = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [killedSet, hx]
    linarith
  by_contra hneg
  push Not at hneg
  obtain ⟨x1, hx1⟩ := hneg
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ g ⟨x1, Finset.mem_univ x1⟩
  set c := g x0 with hc
  have hcneg : c < 0 := lt_of_le_of_lt (hx0 x1 (Finset.mem_univ _)) hx1
  have hge : ∀ z, c ≤ g z := fun z => hx0 z (Finset.mem_univ z)
  have hclosed : ∀ x z, g x = c → 0 < P x z → g z = c := by
    intro x z hx hPxz
    have hxK : ¬ K x := fun h => by have := hK0 x h; linarith
    set A := ∑ z', killedSet P K x z' * (g z' - c) with hA
    set s := ∑ z', killedSet P K x z' with hs
    have hA0 : ∀ z', 0 ≤ killedSet P K x z' * (g z' - c) :=
      fun z' => mul_nonneg (killedSet_nonneg hP0 K x z') (by linarith [hge z'])
    have hAnn : 0 ≤ A := Finset.sum_nonneg fun z' _ => hA0 z'
    have hsplit : ∑ z', killedSet P K x z' * g z' = A + c * s := by
      rw [hA, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z' _ => by ring
    have hs1 : s ≤ 1 := by
      rw [hs, ← hrow x]
      exact Finset.sum_le_sum fun z' _ => killedSet_le hP0 K x z'
    have hgx := hg x
    rw [hsplit, hx] at hgx
    have hA_eq : A = 0 := by nlinarith
    have hs_eq : 1 ≤ s := by nlinarith
    have hzK : ¬ K z := by
      intro hzK
      have : s ≤ 1 - P x z := by
        have h1 : ∀ z', killedSet P K x z' ≤ (if z' = z then 0 else P x z') := by
          intro z'
          by_cases hz' : z' = z
          · subst hz'; simp [killedSet, hzK]
          · rw [if_neg hz']; exact killedSet_le hP0 K x z'
        have h2 : ∑ z', (if z' = z then 0 else P x z') = 1 - P x z := by
          have e : ∑ z', P x z' = ∑ z', (if z' = z then P x z' else 0) +
              ∑ z', (if z' = z then 0 else P x z') := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z' _ => by split_ifs <;> simp
          rw [hrow x, Finset.sum_ite_eq'] at e
          simp only [Finset.mem_univ, if_true] at e
          linarith
        calc s ≤ ∑ z', (if z' = z then 0 else P x z') := Finset.sum_le_sum fun z' _ => h1 z'
          _ = 1 - P x z := h2
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => hA0 z')).1 hA_eq z
      (Finset.mem_univ z)
    have hQ : killedSet P K x z = P x z := by simp [killedSet, hxK, hzK]
    rw [hQ] at hterm
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h hPxz.ne'
    · linarith
  obtain ⟨k, hk⟩ := hirr x0 v
  have hv' : g v = c := reach_closed hP0 (fun x => g x = c) hclosed k x0 v rfl hk
  have := hK0 v hv
  linarith

/-- `1 − Q` has trivial kernel for the chain killed at `v`. -/
theorem killed_ker {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (g : Fin m → ℝ) (h : ∀ x, g x = ∑ z, killedAt P v x z * g z) : g = 0 := by
  have h1 := min_principle hP (fun x => x = v) v rfl g (fun x => (h x).symm.le)
  have h2 := min_principle hP (fun x => x = v) v rfl (fun x => -g x) (fun x => by
    have := h x
    simp only [mul_neg, Finset.sum_neg_distrib]
    unfold killedAt at this
    linarith)
  funext x
  have := h1 x
  have := h2 x
  simp only [Pi.zero_apply]
  linarith

theorem killed_det_ne {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) : (1 - killedAt P v).det ≠ 0 := by
  intro hdet
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hg0
  apply killed_ker hP v g
  intro x
  have := congrFun hg x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sub_apply, Matrix.one_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at this
  linarith

/-- The Green matrix `G = (1 − Q)⁻¹`. -/
noncomputable def greenAt {m : ℕ} (P : StateKernel m) (v : Fin m) : StateKernel m :=
  (1 - killedAt P v)⁻¹

theorem green_eq {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v x y : Fin m) :
    greenAt P v x y = (if x = y then 1 else 0) + ∑ z, killedAt P v x z * greenAt P v z y := by
  have h := Matrix.mul_nonsing_inv (1 - killedAt P v) (isUnit_iff_ne_zero.2 (killed_det_ne hP v))
  have hxy := congrFun (congrFun h x) y
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at hxy
  unfold greenAt
  linarith

theorem green_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v x y : Fin m) : 0 ≤ greenAt P v x y := by
  refine min_principle hP (fun x => x = v) v rfl (fun x => greenAt P v x y) (fun x => ?_) x
  have := green_eq hP v x y
  have h0 : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> norm_num
  unfold killedAt at this
  linarith

theorem green_row_v {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v y : Fin m) (hy : y ≠ v) : greenAt P v v y = 0 := by
  have := green_eq hP v v y
  rw [if_neg (Ne.symm hy)] at this
  have h0 : ∑ z, killedAt P v v z * greenAt P v z y = 0 :=
    Finset.sum_eq_zero fun z _ => by simp [killedAt_apply]
  linarith

theorem green_col_v {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v x : Fin m) (hx : x ≠ v) : greenAt P v x v = 0 := by
  have h := killed_ker hP v (fun x => greenAt P v x v - (if x = v then 1 else 0)) (by
    intro x
    have e := green_eq hP v x v
    have hz : ∑ z, killedAt P v x z * (greenAt P v z v - (if z = v then 1 else 0)) =
        ∑ z, killedAt P v x z * greenAt P v z v := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z = v
      · subst hz; simp [killedAt_apply]
      · simp [hz]
    rw [hz]
    linarith)
  have := congrFun h x
  simp only [if_neg hx, sub_zero, Pi.zero_apply] at this
  exact this

/-- `G x y ≤ G y y`: minimum principle for the chain killed at `{v, y}`. -/
theorem green_le_diag {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v y : Fin m) (hy : y ≠ v) (x : Fin m) : greenAt P v x y ≤ greenAt P v y y := by
  have hrow := hP.2.2.2.1
  have hP0 := hP.2.2.1
  set g : Fin m → ℝ := fun x => greenAt P v x y with hgdef
  have hgy : 0 ≤ g y := green_nonneg hP v y y
  have hgv : g v = 0 := green_row_v hP v y hy
  have key := min_principle hP (fun x => x = v ∨ x = y) v (Or.inl rfl)
    (fun x => g y - g x) (by
      intro x
      by_cases hxK : x = v ∨ x = y
      · have : ∑ z, killedSet P (fun x => x = v ∨ x = y) x z * (g y - g z) = 0 :=
          Finset.sum_eq_zero fun z _ => by simp [killedSet, hxK]
        rw [this]
        rcases hxK with h | h
        · rw [h, hgv]; linarith
        · rw [h]; simp
      · push Not at hxK
        obtain ⟨hxv, hxy⟩ := hxK
        -- the equation for g at x
        have e := green_eq hP v x y
        rw [if_neg hxy] at e
        have e1 : ∑ z, killedAt P v x z * greenAt P v z y =
            ∑ z, killedSet P (fun x => x = v ∨ x = y) x z * g z + P x y * g y := by
          have : ∀ z, killedAt P v x z * greenAt P v z y =
              killedSet P (fun x => x = v ∨ x = y) x z * g z +
                (if z = y then P x y * g y else 0) := by
            intro z
            simp only [killedAt_apply, killedSet, hgdef]
            by_cases hzv : z = v
            · subst hzv; simp [hxv, hy.symm]
            · by_cases hzy : z = y
              · subst hzy; simp [hxv, hxy, hzv]
              · simp [hxv, hxy, hzv, hzy]
          rw [Finset.sum_congr rfl fun z _ => this z, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        have hs : ∑ z, killedSet P (fun x => x = v ∨ x = y) x z ≤ 1 - P x y := by
          have h1 : ∀ z, killedSet P (fun x => x = v ∨ x = y) x z ≤
              (if z = y then 0 else P x z) := by
            intro z
            by_cases hzy : z = y
            · subst hzy; simp [killedSet]
            · rw [if_neg hzy]; exact killedSet_le hP0 _ x z
          have h2 : ∑ z, (if z = y then 0 else P x z) = 1 - P x y := by
            have e : ∑ z, P x z = ∑ z, (if z = y then P x z else 0) +
                ∑ z, (if z = y then 0 else P x z) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
            rw [hrow x, Finset.sum_ite_eq'] at e
            simp only [Finset.mem_univ, if_true] at e
            linarith
          calc _ ≤ ∑ z, (if z = y then 0 else P x z) := Finset.sum_le_sum fun z _ => h1 z
            _ = 1 - P x y := h2
        have hexp : ∑ z, killedSet P (fun x => x = v ∨ x = y) x z * (g y - g z) =
            g y * ∑ z, killedSet P (fun x => x = v ∨ x = y) x z -
              ∑ z, killedSet P (fun x => x = v ∨ x = y) x z * g z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hexp]
        have hgx : g x = ∑ z, killedSet P (fun x => x = v ∨ x = y) x z * g z + P x y * g y := by
          simp only [hgdef]; rw [e, zero_add, e1]
        have := mul_le_mul_of_nonneg_left hs hgy
        linarith) x
  simp only [hgdef] at key
  linarith

/-- Diagonal bound from the Poincaré inequality: `G y y ≤ (1 + π y / π v) / γ`. -/
theorem green_diag_le {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (hy : y ≠ v) :
    greenAt P v y y ≤ (1 + π y / π v) / baseGap P π := by
  have hγ := gap_pos hP hm
  have hπ := hP.1
  set g : Fin m → ℝ := fun x => greenAt P v x y with hgdef
  have hgv : g v = 0 := green_row_v hP v y hy
  -- the energy identity  Σ π g² − Σ π g (P g) = π y g y
  have hIP : ∀ x, x ≠ v → g x - ∑ z, P x z * g z = if x = y then 1 else 0 := by
    intro x hxv
    have e := green_eq hP v x y
    have : ∑ z, killedAt P v x z * greenAt P v z y = ∑ z, P x z * g z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzv : z = v
      · subst hzv; simp only [killedAt_apply, or_true, if_true, zero_mul, hgdef]
        rw [show greenAt P z z y = g z from rfl, hgv, mul_zero]
      · simp [killedAt_apply, hxv, hzv, hgdef]
    simp only [hgdef]
    linarith
  have hE : ∑ i, π i * g i ^ 2 - ∑ i, π i * g i * ∑ j, P i j * g j = π y * g y := by
    have : ∀ i, π i * g i ^ 2 - π i * g i * ∑ j, P i j * g j =
        π i * g i * (if i = y then 1 else 0) := by
      intro i
      by_cases hiv : i = v
      · subst hiv; rw [hgv]; ring
      · rw [← hIP i hiv]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => this i]
    simp
  have hpoin := base_poincare hP g
  have hhalf := half_dir2_eq hP g
  have hD : (1 / 2) * ∑ i, ∑ j, π i * P i j * (g i - g j) ^ 2 = π y * g y := by
    rw [← hE]; exact hhalf
  -- variance lower bound from two coordinates
  set S := ∑ i, π i * g i with hS
  have hvar : π y * (g y - S) ^ 2 + π v * S ^ 2 ≤ variance π g := by
    have h2 : ∑ i ∈ ({y, v} : Finset (Fin m)), π i * (g i - S) ^ 2 ≤
        ∑ i, π i * (g i - S) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hπ i).le (sq_nonneg _))
    rw [Finset.sum_pair hy, hgv] at h2
    have : variance π g = ∑ i, π i * (g i - S) ^ 2 := rfl
    nlinarith
  set p := π y
  set q := π v
  set G0 := g y
  set γ := baseGap P π
  have hp := hπ y
  have hq := hπ v
  have hkey : p * q * G0 ^ 2 ≤ (p + q) * (p * (G0 - S) ^ 2 + q * S ^ 2) := by
    nlinarith [sq_nonneg (p * (G0 - S) - q * S)]
  have hγvar : γ * variance π g ≤ p * G0 := by linarith
  have hq' : 0 < q := hq
  rw [le_div_iff₀ hγ]
  show G0 * γ ≤ 1 + p / q
  have h4 : 1 + p / q = (p + q) / q := by rw [add_div, div_self hq'.ne', add_comm]
  rw [h4, le_div_iff₀ hq']
  by_cases hG : G0 ≤ 0
  · have := mul_nonneg (mul_nonneg (neg_nonneg.2 hG) hγ.le) hq'.le
    nlinarith
  · push Not at hG
    have h1 : γ * (p * q * G0 ^ 2) ≤ (p + q) * (p * G0) := by
      calc γ * (p * q * G0 ^ 2) ≤ γ * ((p + q) * (p * (G0 - S) ^ 2 + q * S ^ 2)) :=
            mul_le_mul_of_nonneg_left hkey hγ.le
        _ ≤ γ * ((p + q) * variance π g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar (by positivity)) hγ.le
        _ = (p + q) * (γ * variance π g) := by ring
        _ ≤ (p + q) * (p * G0) := mul_le_mul_of_nonneg_left hγvar (by positivity)
    have h2 : γ * q * G0 ≤ p + q := by
      have hpG : 0 < p * G0 := mul_pos hp hG
      nlinarith
    linarith

/-- Row sums of the Green matrix: `E_x T_v ≤ (m − 2 + 1/π v)/γ` for `x ≠ v`. -/
theorem green_row_sum_le {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (hx : x ≠ v) :
    ∑ y, greenAt P v x y ≤ ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  have hγ := gap_pos hP hm
  have hπ := hP.1
  have hle : ∀ y, greenAt P v x y ≤ (if y = v then 0 else (1 + π y / π v) / baseGap P π) := by
    intro y
    by_cases hyv : y = v
    · subst hyv; rw [if_pos rfl, green_col_v hP y x hx]
    · rw [if_neg hyv]
      exact (green_le_diag hP v y hyv x).trans (green_diag_le hm hP v y hyv)
  calc ∑ y, greenAt P v x y ≤ ∑ y, (if y = v then 0 else (1 + π y / π v) / baseGap P π) :=
        Finset.sum_le_sum fun y _ => hle y
    _ = ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
        have e : ∑ y, (1 + π y / π v) / baseGap P π =
            ∑ y, (if y = v then (1 + π y / π v) / baseGap P π else 0) +
              ∑ y, (if y = v then 0 else (1 + π y / π v) / baseGap P π) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        rw [Finset.sum_ite_eq'] at e
        simp only [Finset.mem_univ, if_true] at e
        have hsum : ∑ y, (1 + π y / π v) / baseGap P π =
            ((m : ℝ) + 1 / π v) / baseGap P π := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, hP.2.1]
          simp
        have hv1 : (1 + π v / π v) = 2 := by rw [div_self (hπ v).ne']; norm_num
        rw [hv1] at e
        rw [hsum] at e
        have : ((m : ℝ) - 2 + 1 / π v) / baseGap P π =
            ((m : ℝ) + 1 / π v) / baseGap P π - 2 / baseGap P π := by ring
        linarith

theorem tau_sum_eq {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) :
    ∑ y, (1 + π y / π v) / baseGap P π - (1 + π v / π v) / baseGap P π =
      ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, hP.2.1, div_self (hP.1 v).ne']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

end Green

/-! ### Generic truncated Neumann sums (any finite index type) -/

section Neumann

theorem row_pow_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (s : ℕ)
    (x : ι) : ∑ y, (Q ^ (s + 1)) x y = ∑ z, Q x z * ∑ y, (Q ^ s) z y := by
  simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem row_pow_add {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (a n : ℕ)
    (x : ι) : ∑ y, (Q ^ (a + n)) x y = ∑ z, (Q ^ a) x z * ∑ y, (Q ^ n) z y := by
  simp only [pow_add, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem pow_nonneg_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) : ∀ (s : ℕ) (x y : ι), 0 ≤ (Q ^ s) x y := by
  intro s
  induction s with
  | zero => intro x y; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ s ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ0 z y)

theorem row_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (s : ℕ) (x : ι) : 0 ≤ ∑ y, (Q ^ s) x y :=
  Finset.sum_nonneg fun y _ => pow_nonneg_entry Q hQ0 s x y

/-- One-step recursion of the truncated survival sums. -/
theorem trunc_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (N : ℕ) (x : ι) :
    ∑ s ∈ Finset.range (N + 1), ∑ y, (Q ^ s) x y =
      1 + ∑ z, Q x z * ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) z y := by
  rw [Finset.sum_range_succ', pow_zero]
  simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_comm]
  congr 1
  rw [Finset.sum_congr rfl fun s _ => row_pow_succ Q s x]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- One-step recursion of the truncated second-moment sums. -/
theorem second_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (N : ℕ) (x : ι) :
    ∑ s ∈ Finset.range (N + 1), (2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) x y =
      1 + ∑ z, Q x z * (∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) z y +
        2 * ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) z y) := by
  have h0 : (2 * ((0 : ℕ) : ℝ) + 1) * ∑ y, (Q ^ 0) x y = 1 := by
    simp [Matrix.one_apply]
  rw [Finset.sum_range_succ', h0, add_comm]
  congr 1
  have h : ∀ s : ℕ, (2 * ((s + 1 : ℕ) : ℝ) + 1) * ∑ y, (Q ^ (s + 1)) x y =
      ∑ z, Q x z * ((2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) z y + 2 * ∑ y, (Q ^ s) z y) := by
    intro s
    rw [row_pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast; ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If `M ≥ 0` solves `M = 1 + Q M` entrywise, truncated Neumann row sums are `≤` row sums of `M`. -/
theorem trunc_le_of_green {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (M : Matrix ι ι ℝ) (hM0 : ∀ x y, 0 ≤ M x y)
    (hM : ∀ x y, M x y = (if x = y then 1 else 0) + ∑ z, Q x z * M z y) :
    ∀ (N : ℕ) (x : ι), ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) x y ≤ ∑ y, M x y := by
  have hrow : ∀ x, ∑ y, M x y = 1 + ∑ z, Q x z * ∑ y, M z y := by
    intro x
    rw [Finset.sum_congr rfl fun y _ => hM x y, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, add_right_inj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  intro N
  induction N with
  | zero =>
    intro x
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun y _ => hM0 x y
  | succ N ih =>
    intro x
    rw [trunc_succ, hrow x]
    have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ih z) (hQ0 x z)
    linarith

/-- **Second moment** from a uniform first-moment bound:
if `∑_{s<N} (Q^s 𝟙)(x) ≤ H` for all `N, x`, then `∑_{s<N} (2s+1) (Q^s 𝟙)(x) ≤ 2 H²`. -/
theorem second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (H : ℝ)
    (hH : ∀ (N : ℕ) (x : ι), ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) x y ≤ H) :
    ∀ (N : ℕ) (x : ι), ∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) x y ≤ 2 * H ^ 2 := by
  have key : ∀ (N : ℕ) (x : ι),
      ∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) x y ≤
        2 * H * ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) x y := by
    intro N
    induction N with
    | zero => intro x; simp
    | succ N ih =>
      intro x
      rw [second_succ, trunc_succ]
      have hA := hH (N + 1) x
      rw [trunc_succ] at hA
      have h1 : ∑ z, Q x z * (∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (Q ^ s) z y +
            2 * ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) z y) ≤
          (2 * H + 2) * ∑ z, Q x z * ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) z y := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => by
          have := mul_le_mul_of_nonneg_left (ih z) (hQ0 x z)
          linarith
      linarith
  intro N x
  have hH0 : 0 ≤ H := by simpa using hH 0 x
  have h1 := key N x
  have h2 := mul_le_mul_of_nonneg_left (hH N x) (by linarith : (0 : ℝ) ≤ 2 * H)
  nlinarith

/-- **Block tail bound**: for a substochastic `Q ≥ 0` with `∑_{s<N} (Q^s 𝟙)(x) ≤ H` for all `N, x`,
and any states `xs j`, `∑_{j<N} (Q^j 𝟙)(xs j) ≤ 4 H + 2` (blocks of length `⌊2H⌋₊ + 1`). -/
theorem block_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ x, ∑ y, Q x y ≤ 1) (H : ℝ)
    (hH : ∀ (N : ℕ) (x : ι), ∑ s ∈ Finset.range N, ∑ y, (Q ^ s) x y ≤ H)
    (N : ℕ) (xs : ℕ → ι) : ∑ j ∈ Finset.range N, ∑ y, (Q ^ j) (xs j) y ≤ 4 * H + 2 := by
  have hH0 : 0 ≤ H := by simpa using hH 0 (xs 0)
  have hanti : ∀ (s : ℕ) (x : ι), ∑ y, (Q ^ (s + 1)) x y ≤ ∑ y, (Q ^ s) x y := by
    intro s x
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (hQ1 z) (pow_nonneg_entry Q hQ0 s x z)
    linarith
  have hle1 : ∀ (s : ℕ) (x : ι), ∑ y, (Q ^ s) x y ≤ 1 := by
    intro s
    induction s with
    | zero => intro x; simp [Matrix.one_apply]
    | succ s ih => intro x; exact (hanti s x).trans (ih x)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊2 * H⌋₊ + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hbR : 2 * H < (b : ℝ) := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have hbR' : (b : ℝ) ≤ 2 * H + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * H by linarith)]
  have hhalf : ∀ x, ∑ y, (Q ^ b) x y ≤ 1 / 2 := by
    intro x
    have hmono : ∀ s, s ≤ b → ∑ y, (Q ^ b) x y ≤ ∑ y, (Q ^ s) x y := fun s hs =>
      antitone_nat_of_succ_le (f := fun n => ∑ y, (Q ^ n) x y) (fun n => hanti n x) hs
    have hsum : ((b : ℝ) + 1) * ∑ y, (Q ^ b) x y ≤ H := by
      have h1 : ∑ s ∈ Finset.range (b + 1), ∑ y, (Q ^ b) x y ≤
          ∑ s ∈ Finset.range (b + 1), ∑ y, (Q ^ s) x y :=
        Finset.sum_le_sum fun s hs => hmono s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      push_cast at h1
      linarith [hH (b + 1) x]
    have hf0 := row_pow_nonneg Q hQ0 b x
    have hbpos : (0 : ℝ) < b + 1 := by positivity
    nlinarith
  have hK : ∀ (K r : ℕ) (x : ι), ∑ y, (Q ^ (K * b + r)) x y ≤ (1 / 2) ^ K := by
    intro K
    induction K with
    | zero => intro r x; simpa using hle1 r x
    | succ K ih =>
      intro r x
      rw [show (K + 1) * b + r = b + (K * b + r) by ring, row_pow_add]
      calc ∑ z, (Q ^ b) x z * ∑ y, (Q ^ (K * b + r)) z y ≤ ∑ z, (Q ^ b) x z * (1 / 2) ^ K :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ih r z) (pow_nonneg_entry Q hQ0 b x z)
        _ = (∑ z, (Q ^ b) x z) * (1 / 2) ^ K := by rw [Finset.sum_mul]
        _ ≤ (1 / 2) * (1 / 2) ^ K := mul_le_mul_of_nonneg_right (hhalf x) (by positivity)
        _ = (1 / 2) ^ (K + 1) := by ring
  have hblock : ∀ K : ℕ, ∑ j ∈ Finset.range (K * b), ∑ y, (Q ^ j) (xs j) y ≤
      2 * b * (1 - (1 / 2) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show (K + 1) * b = K * b + b by ring, Finset.sum_range_add]
      have h2 : ∑ r ∈ Finset.range b, ∑ y, (Q ^ (K * b + r)) (xs (K * b + r)) y ≤
          (b : ℝ) * (1 / 2) ^ K := by
        calc _ ≤ ∑ r ∈ Finset.range b, ((1 : ℝ) / 2) ^ K :=
              Finset.sum_le_sum fun r _ => hK K r _
          _ = (b : ℝ) * (1 / 2) ^ K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (2 : ℝ) * b * (1 - (1 / 2) ^ (K + 1)) =
          2 * b * (1 - (1 / 2) ^ K) + b * (1 / 2) ^ K := by ring
      linarith
  have hsub : ∑ j ∈ Finset.range N, ∑ y, (Q ^ j) (xs j) y ≤
      ∑ j ∈ Finset.range (N * b), ∑ y, (Q ^ j) (xs j) y :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (Nat.le_mul_of_pos_right N hb1))
      (fun j _ _ => row_pow_nonneg Q hQ0 j (xs j))
  have h3 := hblock N
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) h4]

end Neumann

/-! ### The chain killed at `v` (full index type `Fin m`) -/

section Killed

theorem killed_row_le_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) : ∑ y, killedAt P v x y ≤ 1 := by
  rw [← hP.2.2.2.1 x]
  exact Finset.sum_le_sum fun y _ => killedSet_le hP.2.2.1 _ x y

theorem trunc_le_green {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (N : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range N, ∑ y, (killedAt P v ^ s) x y ≤ ∑ y, greenAt P v x y :=
  trunc_le_of_green (killedAt P v) (killedSet_nonneg hP.2.2.1 _) (greenAt P v)
    (green_nonneg hP v) (green_eq hP v) N x

/-- **Lemma 3.3 (hitting bound), truncated form**: for `x ≠ v` and every horizon `N`,
`∑_{s<N} P_x(T_v > s) ≤ (m − 2 + 1/π v)/γ`. -/
theorem hitting_trunc_le {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (x : Fin m) (hx : x ≠ v) :
    ∑ s ∈ Finset.range N, ∑ y, (killedAt P v ^ s) x y ≤
      ((m : ℝ) - 2 + 1 / π v) / baseGap P π :=
  (trunc_le_green hP v N x).trans (green_row_sum_le hm hP v x hx)

theorem trunc_at_v {m : ℕ} (P : StateKernel m) (v : Fin m) (N : ℕ) : ∑ s ∈ Finset.range N, ∑ y, (killedAt P v ^ s) v y ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [trunc_succ]
    have : ∑ z, killedAt P v v z * ∑ s ∈ Finset.range N, ∑ y, (killedAt P v ^ s) z y = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [killedAt_apply]
    linarith

theorem one_le_tau {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) : 1 ≤ ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) v
  have h := hitting_trunc_le hm hP v 1 x hx
  simpa [Matrix.one_apply] using h

/-- The bound `τ` holds at every start, including `v` itself (where the sum is at most `1 ≤ τ`). -/
theorem hitting_trunc_le_all {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range N, ∑ y, (killedAt P v ^ s) x y ≤
      ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  by_cases hx : x = v
  · subst hx; exact (trunc_at_v P x N).trans (one_le_tau hm hP x)
  · exact hitting_trunc_le hm hP v N x hx

/-- Second moment: `∑_{s<N} (2s+1) P_x(T_v > s) ≤ 2 τ²`. -/
theorem hitting_second_moment {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (x : Fin m) :
    ∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (killedAt P v ^ s) x y ≤
      2 * (((m : ℝ) - 2 + 1 / π v) / baseGap P π) ^ 2 :=
  second_moment_le (killedAt P v) (killedSet_nonneg hP.2.2.1 _) _
    (hitting_trunc_le_all hm hP v) N x

/-- Block tail: `∑_{j<N} P_{xs j}(T_v > j) ≤ 4 τ + 2` for any choice of starts `xs j`. -/
theorem hitting_block_tail {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (xs : ℕ → Fin m) :
    ∑ j ∈ Finset.range N, ∑ y, (killedAt P v ^ j) (xs j) y ≤
      4 * (((m : ℝ) - 2 + 1 / π v) / baseGap P π) + 2 :=
  block_tail_le (killedAt P v) (killedSet_nonneg hP.2.2.1 _) (killed_row_le_one hP v) _
    (hitting_trunc_le_all hm hP v) N xs

end Killed

/-! ### The same chain on the subtype `{x // x ≠ v}` (main-lane shape) -/

section Sub

/-- `P` restricted to the non-anchor states (reducible; equals the main lane's `Q`). -/
abbrev subKernel {m : ℕ} (P : StateKernel m) (v : Fin m) :
    Matrix {z : Fin m // z ≠ v} {z : Fin m // z ≠ v} ℝ :=
  fun x y => P x.val y.val

theorem sum_sub_eq' {m : ℕ} (v : Fin m) (f : Fin m → ℝ) :
    ∑ z : {z : Fin m // z ≠ v}, f z.val = ∑ z, f z - f v := by
  rw [← Finset.sum_subtype (p := fun z => z ≠ v) (Finset.univ.erase v) (fun z => by simp) f,
    Finset.sum_erase_eq_sub (Finset.mem_univ v)]

theorem sub_green_eq {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (x y : {z : Fin m // z ≠ v}) :
    greenAt P v x.val y.val = (if x = y then 1 else 0) +
      ∑ z, subKernel P v x z * greenAt P v z.val y.val := by
  have h1 : ∑ z, subKernel P v x z * greenAt P v z.val y.val =
      ∑ z, killedAt P v x.val z * greenAt P v z y.val := by
    have e : ∀ z : {z : Fin m // z ≠ v}, subKernel P v x z * greenAt P v z.val y.val =
        killedAt P v x.val z.val * greenAt P v z.val y.val := fun z => by
      rw [killedAt_apply, if_neg (not_or.2 ⟨x.2, z.2⟩)]
    rw [Finset.sum_congr rfl fun z _ => e z,
      sum_sub_eq' v (fun z => killedAt P v x.val z * greenAt P v z y.val),
      killedAt_apply P v x.val v, if_pos (Or.inr rfl), zero_mul, sub_zero]
  rw [h1, green_eq hP v x.val y.val]
  congr 1
  by_cases hxy : x = y
  · rw [if_pos hxy, if_pos (congrArg Subtype.val hxy)]
  · rw [if_neg hxy, if_neg (fun h => hxy (Subtype.ext h))]

/-- The Green matrix restricted to the non-anchor states. -/
noncomputable abbrev subGreen {m : ℕ} (P : StateKernel m) (v : Fin m) :
    Matrix {z : Fin m // z ≠ v} {z : Fin m // z ≠ v} ℝ :=
  fun x y => greenAt P v x.val y.val

/-- The inverse of `1 − Q` on the non-anchor states is the restricted Green matrix. -/
theorem sub_inv_eq {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) : (1 - subKernel P v)⁻¹ = subGreen P v := by
  apply Matrix.inv_eq_right_inv
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have := sub_green_eq hP v x y
  linarith

theorem diag_bound_sum {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) :
    ∑ y : {z : Fin m // z ≠ v}, (1 + π y.val / π v) / baseGap P π =
      ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  rw [sum_sub_eq' v (fun y => (1 + π y / π v) / baseGap P π)]
  exact tau_sum_eq hP v

theorem sub_row_le_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (x : {z : Fin m // z ≠ v}) : ∑ y, subKernel P v x y ≤ 1 := by
  have e := sum_sub_eq' v (fun y => P x.val y)
  have := hP.2.2.1 x.val v
  have h1 := hP.2.2.2.1 x.val
  show ∑ y : {z : Fin m // z ≠ v}, P x.val y.val ≤ 1
  linarith

/-- First moment on the subtype: `∑_{s<N} (Q^s 𝟙)(x) ≤ τ` for every non-anchor `x`. -/
theorem sub_trunc_le {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (x : {z : Fin m // z ≠ v}) :
    ∑ s ∈ Finset.range N, ∑ y, (subKernel P v ^ s) x y ≤
      ((m : ℝ) - 2 + 1 / π v) / baseGap P π := by
  have h := trunc_le_of_green (subKernel P v) (fun _ _ => hP.2.2.1 _ _)
    (subGreen P v) (fun _ _ => green_nonneg hP v _ _) (fun x y => sub_green_eq hP v x y) N x
  refine h.trans ?_
  show ∑ y : {z : Fin m // z ≠ v}, greenAt P v x.val y.val ≤ _
  have e := sum_sub_eq' v (fun y => greenAt P v x.val y)
  rw [green_col_v hP v x.val x.2, sub_zero] at e
  rw [e]
  exact green_row_sum_le hm hP v x.val x.2

theorem sub_second_moment {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (x : {z : Fin m // z ≠ v}) :
    ∑ s ∈ Finset.range N, (2 * (s : ℝ) + 1) * ∑ y, (subKernel P v ^ s) x y ≤
      2 * (((m : ℝ) - 2 + 1 / π v) / baseGap P π) ^ 2 :=
  second_moment_le (subKernel P v) (fun _ _ => hP.2.2.1 _ _) _ (sub_trunc_le hm hP v) N x

theorem sub_block_tail {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (N : ℕ) (xs : ℕ → {z : Fin m // z ≠ v}) :
    ∑ j ∈ Finset.range N, ∑ y, (subKernel P v ^ j) (xs j) y ≤
      4 * (((m : ℝ) - 2 + 1 / π v) / baseGap P π) + 2 :=
  block_tail_le (subKernel P v) (fun _ _ => hP.2.2.1 _ _) (sub_row_le_one hP v) _
    (sub_trunc_le hm hP v) N xs

end Sub

end OMA.S_arxiv_2609_27836.TB

namespace OMA.S_arxiv_2609_27836

/-- Main-lane REQUEST 17:12 (Lemma 3.3 trace bound), in the exact requested shape. -/
theorem killedGreen_trace_bound {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (v : Fin m) :
    let Q : Matrix {x : Fin m // x ≠ v} {x : Fin m // x ≠ v} ℝ :=
      fun x y => P x.val y.val
    Matrix.trace ((1 - Q)⁻¹) ≤ ((π v)⁻¹ + (m : ℝ) - 2) / baseGap P π := by
  intro Q
  show Matrix.trace ((1 - TB.subKernel P v)⁻¹) ≤ _
  rw [TB.sub_inv_eq hP v]
  show ∑ x : {x : Fin m // x ≠ v}, TB.greenAt P v x.val x.val ≤ _
  calc ∑ x : {x : Fin m // x ≠ v}, TB.greenAt P v x.val x.val ≤
        ∑ x : {x : Fin m // x ≠ v}, (1 + π x.val / π v) / baseGap P π :=
        Finset.sum_le_sum fun x _ => TB.green_diag_le hm hP v x.val x.2
    _ = ((m : ℝ) - 2 + 1 / π v) / baseGap P π := TB.diag_bound_sum hP v
    _ = ((π v)⁻¹ + (m : ℝ) - 2) / baseGap P π := by rw [one_div]; ring

end OMA.S_arxiv_2609_27836

/-! ## T4: the deterministic affine bridge, Lemma 4.1 (toolbox lane oM33)
Indexing: `a 0 = b₋`, `a 1, …, a r` are the bridge values `a₀,…,a_{r-1}` of the paper, `a (r+1) = b₊`;
the increments are `a (t+1) - a t`, `t = 0..r` (the paper's `d_{-1},…,d_{r-1}`).
Proof: `(a_t−c)² ≤ (a_t−a₀)² + (a_t−a_{r+1})² + (a₀−c)² + (a_{r+1}−c)²` and two telescoping
Cauchy–Schwarz bounds; this even gives `r(r+1)` in place of `2(r+1)²` (see `affine_bridge_sharp`). -/

namespace OMA.S_arxiv_2609_27836.TB

theorem telescope_sq_le (a : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) (hk : s.card ≤ k)
    (D : ℝ) (hD : ∑ j ∈ s, (a (j + 1) - a j) ^ 2 ≤ D) :
    (∑ j ∈ s, (a (j + 1) - a j)) ^ 2 ≤ (k : ℝ) * D := by
  have hD0 : 0 ≤ ∑ j ∈ s, (a (j + 1) - a j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ j ∈ s, (a (j + 1) - a j)) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (a (j + 1) - a j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (k : ℝ) * D := by
        apply mul_le_mul (by exact_mod_cast hk) hD hD0 (by positivity)

/-- Lemma 4.1 with the sharper constant `r (r+1)`. -/
theorem affine_bridge_sharp (a : ℕ → ℝ) (c : ℝ) (r : ℕ) :
    ∑ t ∈ Finset.Icc 1 r, (a t - c) ^ 2 ≤
      (r : ℝ) * ((r : ℝ) + 1) * ∑ t ∈ Finset.range (r + 1), (a (t + 1) - a t) ^ 2 +
        r * ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
  set D := ∑ t ∈ Finset.range (r + 1), (a (t + 1) - a t) ^ 2 with hDdef
  have key : ∀ t ∈ Finset.Icc 1 r, (a t - c) ^ 2 ≤
      ((t : ℝ) * D + ((r : ℝ) + 1 - t) * D) + ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
    intro t ht
    obtain ⟨-, htr⟩ := Finset.mem_Icc.1 ht
    have hleft : (a t - a 0) ^ 2 ≤ (t : ℝ) * D := by
      rw [← Finset.sum_range_sub a t]
      refine telescope_sq_le a _ t (by simp) D ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => sq_nonneg _)
    have hright : (a t - a (r + 1)) ^ 2 ≤ ((r : ℝ) + 1 - t) * D := by
      have e : a (r + 1) - a t = ∑ j ∈ Finset.Ico t (r + 1), (a (j + 1) - a j) := by
        rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_sub, Finset.sum_range_sub]
        ring
      have hsq : (a t - a (r + 1)) ^ 2 = (a (r + 1) - a t) ^ 2 := by ring
      rw [hsq, e]
      have hcast : ((r : ℝ) + 1 - t) = ((r + 1 - t : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      refine telescope_sq_le a _ (r + 1 - t) (by simp) D ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega)
        (fun _ _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (a t - 2 * a 0 + c), sq_nonneg (a t - 2 * a (r + 1) + c)]
  calc ∑ t ∈ Finset.Icc 1 r, (a t - c) ^ 2
      ≤ ∑ t ∈ Finset.Icc 1 r, (((t : ℝ) * D + ((r : ℝ) + 1 - t) * D) +
          ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2)) := Finset.sum_le_sum key
    _ = ∑ t ∈ Finset.Icc 1 r, (((r : ℝ) + 1) * D + ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = (r : ℝ) * ((r : ℝ) + 1) * D + r * ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

/-- **Lemma 4.1 (deterministic affine bridge)**, exactly with the paper's constant `2(r+1)²`. -/
theorem affine_bridge (a : ℕ → ℝ) (c : ℝ) (r : ℕ) :
    ∑ t ∈ Finset.Icc 1 r, (a t - c) ^ 2 ≤
      2 * ((r : ℝ) + 1) ^ 2 * ∑ t ∈ Finset.range (r + 1), (a (t + 1) - a t) ^ 2 +
        r * ((a 0 - c) ^ 2 + (a (r + 1) - c) ^ 2) := by
  have h := affine_bridge_sharp a c r
  have hD : 0 ≤ ∑ t ∈ Finset.range (r + 1), (a (t + 1) - a t) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ r := by positivity
    nlinarith
  nlinarith

end OMA.S_arxiv_2609_27836.TB

/-! ## T5: Efron–Stein for a finite product law (toolbox lane oM33)
Coordinates `ω : Fin n → α`, independent with laws `p i : α → ℝ` (nonnegative, summing to one),
product weight `∏ i, p i (ω i)`. For any `Z i` that does not depend on coordinate `i`,
`Var Y ≤ Σ_i E (Y − Z_i)²`. Lemma 7.1 of the paper is the case `Z_i = Y^(−i)` (common deletion value),
with the paper's extra factor 2 not needed. Proof: induction on `n`, splitting off coordinate 0
(law of total variance), Jensen for the averaged comparison functions. Uses `variance_eq_sub`,
`variance_nonneg'`, `variance_le_sum_sq_sub` from T1. -/

namespace OMA.S_arxiv_2609_27836.TB

section EfronStein

theorem sum_fin_succ_pi {α : Type*} [Fintype α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ ω, F ω = ∑ a, ∑ ω' : Fin n → α, F (Fin.cons a ω') := by
  have h := (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp F
  rw [← h, Fintype.sum_prod_type]
  rfl

theorem prod_fin_cons {α : Type*} {n : ℕ} (p : Fin (n + 1) → α → ℝ) (a : α) (ω' : Fin n → α) :
    ∏ i, p i ((Fin.cons a ω' : Fin (n + 1) → α) i) = p 0 a * ∏ j, p j.succ (ω' j) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Splitting the product law at coordinate 0. -/
theorem sum_prodW_split {α : Type*} [Fintype α] {n : ℕ} (p : Fin (n + 1) → α → ℝ) (F : (Fin (n + 1) → α) → ℝ) :
    ∑ ω, (∏ i, p i (ω i)) * F ω =
      ∑ ω' : Fin n → α, (∏ j, p j.succ (ω' j)) * ∑ a, p 0 a * F (Fin.cons a ω') := by
  rw [sum_fin_succ_pi]
  simp only [prod_fin_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_prodW_eq_one {α : Type*} [Fintype α] {n : ℕ} (p : Fin n → α → ℝ) (hp1 : ∀ i, ∑ a, p i a = 1) :
    ∑ ω : Fin n → α, ∏ i, p i (ω i) = 1 := by
  rw [← Fintype.prod_sum (fun i a => p i a)]
  simp [hp1]

/-- Jensen: `(Σ p x)² ≤ Σ p x²` for a probability vector. -/
theorem sq_avg_le_avg_sq {β : Type*} [Fintype β] {p : β → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (x : β → ℝ) : (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * x i ^ 2 := by
  have h1 := variance_nonneg' hp x
  rw [variance_eq_sub hp1] at h1
  linarith

/-- **Efron–Stein** (T5), comparison-function form. -/
theorem efron_stein {α : Type*} [Fintype α] : ∀ (n : ℕ) (p : Fin n → α → ℝ), (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) →
    ∀ (Y : (Fin n → α) → ℝ) (Z : Fin n → (Fin n → α) → ℝ),
    (∀ i ω a, Z i (Function.update ω i a) = Z i ω) →
    variance (fun ω => ∏ i, p i (ω i)) Y ≤ ∑ i, ∑ ω, (∏ j, p j (ω j)) * (Y ω - Z i ω) ^ 2
  | 0, p, _, _, Y, Z, _ => by
      have h0 : variance (fun ω : Fin 0 → α => ∏ i, p i (ω i)) Y = 0 := by
        simp [variance]
      rw [h0]
      simp
  | n + 1, p, hp, hp1, Y, Z, hZ => by
      classical
      have hne : Nonempty α := by
        by_contra h
        rw [not_nonempty_iff] at h
        have := hp1 0
        simp at this
      obtain ⟨a0⟩ := hne
      set q : (Fin n → α) → ℝ := fun ω' => ∏ j, p j.succ (ω' j) with hq
      set m0 : (Fin n → α) → ℝ := fun ω' => ∑ a, p 0 a * Y (Fin.cons a ω') with hm0
      set Z' : Fin n → (Fin n → α) → ℝ :=
        fun j ω' => ∑ a, p 0 a * Z j.succ (Fin.cons a ω') with hZ'def
      have hq0 : ∀ ω', 0 ≤ q ω' := fun ω' => Finset.prod_nonneg fun j _ => hp _ _
      have hq1 : ∑ ω', q ω' = 1 := sum_prodW_eq_one (fun j => p j.succ) (fun j => hp1 _)
      have hw1 : ∑ ω : Fin (n + 1) → α, ∏ i, p i (ω i) = 1 := sum_prodW_eq_one p hp1
      have hZ' : ∀ j ω' b, Z' j (Function.update ω' j b) = Z' j ω' := by
        intro j ω' b
        simp only [hZ'def]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.cons_update, hZ]
      have IH := efron_stein n (fun j => p j.succ) (fun j a => hp _ a) (fun j => hp1 _) m0 Z' hZ'
      -- law of total variance
      have htot : variance (fun ω => ∏ i, p i (ω i)) Y =
          ∑ ω', q ω' * variance (p 0) (fun a => Y (Fin.cons a ω')) + variance q m0 := by
        rw [variance_eq_sub hw1, variance_eq_sub hq1]
        simp only [variance_eq_sub (hp1 0)]
        rw [sum_prodW_split p (fun ω => Y ω ^ 2), sum_prodW_split p Y]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      -- coordinate 0
      have h0 : ∀ ω', variance (p 0) (fun a => Y (Fin.cons a ω')) ≤
          ∑ a, p 0 a * (Y (Fin.cons a ω') - Z 0 (Fin.cons a ω')) ^ 2 := by
        intro ω'
        have hc : ∀ a, Z 0 (Fin.cons a ω') = Z 0 (Fin.cons a0 ω') := by
          intro a
          rw [← hZ 0 (Fin.cons a0 ω') a, Fin.update_cons_zero]
        simp only [hc]
        exact variance_le_sum_sq_sub (hp1 0) _ _
      -- the other coordinates
      have hj : ∀ j ω', (m0 ω' - Z' j ω') ^ 2 ≤
          ∑ a, p 0 a * (Y (Fin.cons a ω') - Z j.succ (Fin.cons a ω')) ^ 2 := by
        intro j ω'
        have e : m0 ω' - Z' j ω' =
            ∑ a, p 0 a * (Y (Fin.cons a ω') - Z j.succ (Fin.cons a ω')) := by
          simp only [hm0, hZ'def, ← Finset.sum_sub_distrib, mul_sub]
        rw [e]
        exact sq_avg_le_avg_sq (hp 0) (hp1 0) _
      rw [htot, Fin.sum_univ_succ]
      have hA : ∑ ω', q ω' * variance (p 0) (fun a => Y (Fin.cons a ω')) ≤
          ∑ ω, (∏ j, p j (ω j)) * (Y ω - Z 0 ω) ^ 2 := by
        rw [sum_prodW_split p (fun ω => (Y ω - Z 0 ω) ^ 2)]
        exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h0 ω') (hq0 ω')
      have hB : variance q m0 ≤ ∑ j : Fin n, ∑ ω, (∏ i, p i (ω i)) * (Y ω - Z j.succ ω) ^ 2 := by
        refine IH.trans (Finset.sum_le_sum fun j _ => ?_)
        rw [sum_prodW_split p (fun ω => (Y ω - Z j.succ ω) ^ 2)]
        exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hj j ω') (hq0 ω')
      linarith

/-- The paper's form of Lemma 7.1 (common deletion value, factor 2). -/
theorem efron_stein_two {α : Type*} [Fintype α] (n : ℕ) (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (Y : (Fin n → α) → ℝ) (Z : Fin n → (Fin n → α) → ℝ)
    (hZ : ∀ i ω a, Z i (Function.update ω i a) = Z i ω) :
    variance (fun ω => ∏ i, p i (ω i)) Y ≤ 2 * ∑ i, ∑ ω, (∏ j, p j (ω j)) * (Y ω - Z i ω) ^ 2 := by
  have h := efron_stein n p hp hp1 Y Z hZ
  have h0 : 0 ≤ ∑ i, ∑ ω, (∏ j, p j (ω j)) * (Y ω - Z i ω) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hp _ _) (sq_nonneg _)
  linarith

end EfronStein

end OMA.S_arxiv_2609_27836.TB

namespace OMA.S_arxiv_2609_27836

/-- Main-lane REQUEST 17:12 (common deletion form used in §7.1); the factor 2 is not needed
(see `TB.efron_stein`), it is kept to match the request. -/
theorem common_deletion_variance {β : Type*} [Fintype β] (k : ℕ)
    (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) (hp₁ : ∑ b, p b = 1)
    (F : (Fin k → β) → ℝ) (del : Fin k → (Fin k → β) → ℝ)
    (hdel : ∀ i x y, (∀ j, j ≠ i → x j = y j) → del i x = del i y) :
    variance (fun x => ∏ i, p (x i)) F ≤
      2 * ∑ i, ∑ x : Fin k → β, (∏ j, p (x j)) * (F x - del i x)^2 :=
  TB.efron_stein_two k (fun _ => p) (fun _ => hp) (fun _ => hp₁) F del
    (fun i ω a => hdel i _ _ (fun _ hj => Function.update_of_ne hj a ω))

end OMA.S_arxiv_2609_27836

/-! ## T6: finite stopped Hardy inequality (Lemmas 7.3–7.4), toolbox lane oM33
Finite space `Ω` with weights `μ ≥ 0`; the filtration is given by observation maps `obs k : Ω → β k`
(`F_k` = functions constant on the fibres of `obs k`), refining in `k`. Conditional expectations are
fibre averages `cexp`. Part a: conditional expectation, running maximum and Doob's L² inequality. -/

namespace OMA.S_arxiv_2609_27836.TB

section HardyA

/-- Conditional expectation given `F_k`: average of `g` over the `obs k`-fibre (0 on null fibres). -/
noncomputable def cexp {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (obs : (k : ℕ) → Ω → β k) (k : ℕ) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω', if obs k ω' = obs k ω then μ ω' * g ω' else 0) /
    (∑ ω', if obs k ω' = obs k ω then μ ω' else 0)

theorem cexp_congr {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (obs : (k : ℕ) → Ω → β k) (k : ℕ) (g : Ω → ℝ) {ω ω' : Ω}
    (h : obs k ω = obs k ω') : cexp μ obs k g ω = cexp μ obs k g ω' := by
  unfold cexp; rw [h]

/-- Defining property of the fibre average. -/
theorem ce_prop {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k) (k : ℕ) (g X : Ω → ℝ)
    (hX : ∀ ω ω', obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω, μ ω * X ω * cexp μ obs k g ω = ∑ ω, μ ω * X ω * g ω := by
  set mass : Ω → ℝ := fun ω => ∑ ω', if obs k ω' = obs k ω then μ ω' else 0 with hmass
  have hm : ∀ ω ω', obs k ω = obs k ω' → mass ω = mass ω' := by
    intro ω ω' h; simp only [hmass, h]
  unfold cexp
  calc ∑ ω, μ ω * X ω * ((∑ ω', if obs k ω' = obs k ω then μ ω' * g ω' else 0) / mass ω)
      = ∑ ω, ∑ ω', (if obs k ω' = obs k ω then μ ω' * g ω' * (μ ω * X ω / mass ω) else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        split_ifs <;> ring
    _ = ∑ ω', ∑ ω, (if obs k ω = obs k ω' then μ ω' * g ω' * (μ ω * X ω' / mass ω') else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : obs k ω' = obs k ω
        · rw [if_pos h, if_pos h.symm, hX ω ω' h.symm, hm ω ω' h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    _ = ∑ ω', μ ω' * g ω' * X ω' * (mass ω' / mass ω') := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have : ∀ ω, (if obs k ω = obs k ω' then μ ω' * g ω' * (μ ω * X ω' / mass ω') else 0) =
            μ ω' * g ω' * X ω' / mass ω' * (if obs k ω = obs k ω' then μ ω else 0) := by
          intro ω; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun ω _ => this ω, ← Finset.mul_sum]
        simp only [hmass]
        ring
    _ = ∑ ω, μ ω * X ω * g ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h0 : mass ω = 0
        · have hle : μ ω ≤ mass ω := by
            simp only [hmass]
            have := Finset.single_le_sum (f := fun ω' => if obs k ω' = obs k ω then μ ω' else 0)
              (fun ω' _ => by split_ifs <;> simp [hμ ω']) (Finset.mem_univ ω)
            simpa using this
          have : μ ω = 0 := le_antisymm (h0 ▸ hle) (hμ ω)
          simp [this]
        · rw [div_self h0]; ring

/-- `|E[g|F_k]|` is dominated by `E[|E[g|F_K]| | F_k]` in integrated form. -/
theorem ce_abs_le {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (k K : ℕ) (hkK : k ≤ K) (g X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hX : ∀ ω ω', obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω, μ ω * X ω * |cexp μ obs k g ω| ≤ ∑ ω, μ ω * X ω * |cexp μ obs K g ω| := by
  set s : Ω → ℝ := fun ω => if 0 ≤ cexp μ obs k g ω then 1 else -1 with hs
  have hsabs : ∀ ω, |cexp μ obs k g ω| = s ω * cexp μ obs k g ω := by
    intro ω; simp only [hs]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hXs : ∀ ω ω', obs k ω = obs k ω' → X ω * s ω = X ω' * s ω' := by
    intro ω ω' h; simp only [hs, hX ω ω' h, cexp_congr μ obs k g h]
  have hXsK : ∀ ω ω', obs K ω = obs K ω' → X ω * s ω = X ω' * s ω' :=
    fun ω ω' h => hXs ω ω' (hobs k K hkK ω ω' h)
  calc ∑ ω, μ ω * X ω * |cexp μ obs k g ω|
      = ∑ ω, μ ω * (X ω * s ω) * cexp μ obs k g ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_; rw [hsabs]; ring
    _ = ∑ ω, μ ω * (X ω * s ω) * g ω := ce_prop μ hμ obs k g _ hXs
    _ = ∑ ω, μ ω * (X ω * s ω) * cexp μ obs K g ω := (ce_prop μ hμ obs K g _ hXsK).symm
    _ ≤ ∑ ω, μ ω * X ω * |cexp μ obs K g ω| := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have h1 : s ω * cexp μ obs K g ω ≤ |cexp μ obs K g ω| := by
          simp only [hs]; split_ifs
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h2 : 0 ≤ μ ω * X ω := mul_nonneg (hμ ω) (hX0 ω)
        nlinarith

theorem ce_sq_le {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k) (K : ℕ) (g : Ω → ℝ) :
    ∑ ω, μ ω * cexp μ obs K g ω ^ 2 ≤ ∑ ω, μ ω * g ω ^ 2 := by
  have h := ce_prop μ hμ obs K g (cexp μ obs K g) (fun ω ω' h => cexp_congr μ obs K g h)
  have h2 : ∑ ω, μ ω * cexp μ obs K g ω * g ω ≤
      ∑ ω, μ ω * (cexp μ obs K g ω ^ 2 / 2 + g ω ^ 2 / 2) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    have := mul_nonneg (hμ ω) (sq_nonneg (cexp μ obs K g ω - g ω))
    nlinarith
  have e1 : ∑ ω, μ ω * cexp μ obs K g ω ^ 2 =
      ∑ ω, μ ω * cexp μ obs K g ω * cexp μ obs K g ω :=
    Finset.sum_congr rfl fun ω _ => by ring
  have e2 : ∑ ω, μ ω * (cexp μ obs K g ω ^ 2 / 2 + g ω ^ 2 / 2) =
      (∑ ω, μ ω * cexp μ obs K g ω ^ 2) / 2 + (∑ ω, μ ω * g ω ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  linarith

/-- Running maximum of `|M j|`, `j ≤ k`. -/
def rmax {Ω : Type*} (M : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => |M 0 ω|
  | k + 1 => fun ω => max (rmax M k ω) |M (k + 1) ω|

/-- Increments of the running maximum (`rinc 0 = rmax 0`). -/
def rinc {Ω : Type*} (M : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => rmax M 0 ω
  | k + 1 => fun ω => rmax M (k + 1) ω - rmax M k ω

theorem rmax_nonneg {Ω : Type*} (M : ℕ → Ω → ℝ) : ∀ k ω, 0 ≤ rmax M k ω
  | 0, ω => abs_nonneg _
  | k + 1, ω => le_trans (rmax_nonneg M k ω) (le_max_left _ _)

theorem rmax_le_succ {Ω : Type*} (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    rmax M k ω ≤ rmax M (k + 1) ω := le_max_left _ _

theorem abs_le_rmax {Ω : Type*} (M : ℕ → Ω → ℝ) : ∀ k ω, |M k ω| ≤ rmax M k ω
  | 0, _ => le_refl _
  | _ + 1, _ => le_max_right _ _

theorem rinc_nonneg {Ω : Type*} (M : ℕ → Ω → ℝ) : ∀ k ω, 0 ≤ rinc M k ω
  | 0, ω => rmax_nonneg M 0 ω
  | k + 1, ω => sub_nonneg.2 (rmax_le_succ M k ω)

theorem sum_rinc {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) :
    ∀ K, ∑ j ∈ Finset.range (K + 1), rinc M j ω = rmax M K ω
  | 0 => by simp [rinc]
  | K + 1 => by
      rw [Finset.sum_range_succ, sum_rinc M ω K]
      simp [rinc]

/-- Pathwise Doob estimate: `B_K² ≤ 2 Σ_j |M_j| (B_j − B_{j−1})`. -/
theorem rmax_sq_le {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) :
    ∀ K, rmax M K ω ^ 2 ≤ 2 * ∑ j ∈ Finset.range (K + 1), |M j ω| * rinc M j ω
  | 0 => by
      simp only [zero_add, Finset.sum_range_one]
      show |M 0 ω| ^ 2 ≤ 2 * (|M 0 ω| * |M 0 ω|)
      nlinarith [abs_nonneg (M 0 ω)]
  | K + 1 => by
      have ih := rmax_sq_le M ω K
      rw [Finset.sum_range_succ]
      have hB := rmax_nonneg M K ω
      have hmono := rmax_le_succ M K ω
      have key : rmax M (K + 1) ω ^ 2 - rmax M K ω ^ 2 ≤
          2 * (|M (K + 1) ω| * rinc M (K + 1) ω) := by
        simp only [rinc]
        rcases (hmono).lt_or_eq with hlt | heq
        · have hEq : rmax M (K + 1) ω = |M (K + 1) ω| := by
            simp only [rmax] at hlt ⊢
            rcases le_total (rmax M K ω) |M (K + 1) ω| with h | h
            · exact max_eq_right h
            · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
          rw [← hEq]
          nlinarith
        · rw [← heq]; simp
      linarith

/-- Measurability of the running maximum. -/
theorem rmax_meas {Ω : Type*} {β : ℕ → Type*} (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (M : ℕ → Ω → ℝ) (hM : ∀ k ω ω', obs k ω = obs k ω' → M k ω = M k ω') :
    ∀ k ω ω', obs k ω = obs k ω' → rmax M k ω = rmax M k ω'
  | 0, ω, ω', h => by simp only [rmax, hM 0 ω ω' h]
  | k + 1, ω, ω', h => by
      simp only [rmax]
      rw [rmax_meas obs hobs M hM k ω ω' (hobs k (k + 1) (by omega) ω ω' h),
        hM (k + 1) ω ω' h]

theorem rinc_meas {Ω : Type*} {β : ℕ → Type*} (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (M : ℕ → Ω → ℝ) (hM : ∀ k ω ω', obs k ω = obs k ω' → M k ω = M k ω') :
    ∀ k ω ω', obs k ω = obs k ω' → rinc M k ω = rinc M k ω'
  | 0, ω, ω', h => by simp only [rinc]; exact rmax_meas obs hobs M hM 0 ω ω' h
  | k + 1, ω, ω', h => by
      simp only [rinc]
      rw [rmax_meas obs hobs M hM (k + 1) ω ω' h,
        rmax_meas obs hobs M hM k ω ω' (hobs k (k + 1) (by omega) ω ω' h)]

/-- **Doob's L² maximal inequality** for the fibre-average martingale `M_k = E[g|F_k]`. -/
theorem doob_L2 {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (g : Ω → ℝ) (K : ℕ) :
    ∑ ω, μ ω * rmax (fun k => cexp μ obs k g) K ω ^ 2 ≤
      4 * ∑ ω, μ ω * cexp μ obs K g ω ^ 2 := by
  set M : ℕ → Ω → ℝ := fun k => cexp μ obs k g with hMdef
  have hM : ∀ k ω ω', obs k ω = obs k ω' → M k ω = M k ω' :=
    fun k ω ω' h => cexp_congr μ obs k g h
  -- step 1: pathwise
  have h1 : ∑ ω, μ ω * rmax M K ω ^ 2 ≤
      2 * ∑ j ∈ Finset.range (K + 1), ∑ ω, μ ω * rinc M j ω * |M j ω| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have := rmax_sq_le M ω K
    have e : ∑ j ∈ Finset.range (K + 1), μ ω * rinc M j ω * |M j ω| =
        μ ω * ∑ j ∈ Finset.range (K + 1), |M j ω| * rinc M j ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    nlinarith [hμ ω]
  -- step 2: replace |M_j| by |M_K|
  have h2 : ∀ j ∈ Finset.range (K + 1), ∑ ω, μ ω * rinc M j ω * |M j ω| ≤
      ∑ ω, μ ω * rinc M j ω * |M K ω| := by
    intro j hj
    exact ce_abs_le μ hμ obs hobs j K (by simpa [Nat.lt_succ_iff] using hj) g (rinc M j)
      (rinc_nonneg M j) (rinc_meas obs hobs M hM j)
  have h3 : ∑ j ∈ Finset.range (K + 1), ∑ ω, μ ω * rinc M j ω * |M K ω| =
      ∑ ω, μ ω * rmax M K ω * |M K ω| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← sum_rinc M ω K, Finset.mul_sum, Finset.sum_mul]
  have h4 : 2 * ∑ ω, μ ω * rmax M K ω * |M K ω| ≤
      2 * ∑ ω, μ ω * M K ω ^ 2 + (∑ ω, μ ω * rmax M K ω ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hsq : |M K ω| ^ 2 = M K ω ^ 2 := sq_abs _
    have h0 := mul_nonneg (hμ ω) (sq_nonneg (2 * |M K ω| - rmax M K ω))
    have e : μ ω * (2 * |M K ω| - rmax M K ω) ^ 2 = 4 * (μ ω * M K ω ^ 2) -
        4 * (μ ω * rmax M K ω * |M K ω|) + μ ω * rmax M K ω ^ 2 := by
      rw [show (2 * |M K ω| - rmax M K ω) ^ 2 =
        4 * |M K ω| ^ 2 - 4 * |M K ω| * rmax M K ω + rmax M K ω ^ 2 by ring, hsq]
      ring
    linarith
  have hsum := Finset.sum_le_sum h2
  linarith

end HardyA

end OMA.S_arxiv_2609_27836.TB

/-! ## T6 part b: residual-life bound, summation by parts, Lemmas 7.3 and 7.4 -/

namespace OMA.S_arxiv_2609_27836.TB

section HardyB

theorem sum_range_ite_lt (f : ℕ → ℝ) {n K : ℕ} (h : n ≤ K) :
    ∑ k ∈ Finset.range K, (if k < n then f k else 0) = ∑ k ∈ Finset.range n, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Atoms of `F_k` do not split `{T ≤ j}` for `j ≤ k`. -/
theorem stop_atom {Ω : Type*} {β : ℕ → Type*} (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    {j k : ℕ} (hjk : j ≤ k) {ω ω' : Ω} (h : obs k ω = obs k ω') : (T ω ≤ j ↔ T ω' ≤ j) :=
  hTstop j ω ω' (hobs j k hjk ω ω' h)

theorem stop_atom_ge {Ω : Type*} {β : ℕ → Type*} (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    {k : ℕ} (hk : 1 ≤ k) {ω ω' : Ω} (h : obs k ω = obs k ω') : (k ≤ T ω ↔ k ≤ T ω') := by
  have e := stop_atom obs hobs T hTstop (Nat.sub_le k 1) h
  constructor
  · intro h1; by_contra h2; have := e.2 (by omega); omega
  · intro h1; by_contra h2; have := e.1 (by omega); omega

/-- Integrated form of the residual-life hypothesis (7.16). -/
theorem residual_int {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (H : ℝ) (hH : 0 ≤ H)
    (hres : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0))
    (k : ℕ) (hk : 1 ≤ k) (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hX : ∀ ω ω', obs k ω = obs k ω' → X ω = X ω') :
    ∑ ω, μ ω * X ω * (if k ≤ T ω then (T ω : ℝ) - k else 0) ≤
      H * ∑ ω, μ ω * X ω * (if k ≤ T ω then 1 else 0) := by
  set φ : Ω → ℝ := fun ω => if k ≤ T ω then (T ω : ℝ) - k else 0 with hφ
  have hce := ce_prop μ hμ obs k φ X hX
  rw [← hce, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hμX : 0 ≤ μ ω * X ω := mul_nonneg (hμ ω) (hX0 ω)
  have hc : cexp μ obs k φ ω ≤ H * (if k ≤ T ω then 1 else 0) := by
    have hatom : ∀ ω', obs k ω' = obs k ω → (k ≤ T ω' ↔ k ≤ T ω) :=
      fun ω' h => stop_atom_ge obs hobs T hTstop hk h
    have hmass : 0 ≤ ∑ ω', (if obs k ω' = obs k ω then μ ω' else 0) :=
      Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ ω']
    unfold cexp
    by_cases hkT : k ≤ T ω
    · rw [if_pos hkT, mul_one]
      have hnum : (∑ ω', if obs k ω' = obs k ω then μ ω' * φ ω' else 0) =
          ∑ ω', if obs k ω' = obs k ω then μ ω' * ((T ω' : ℝ) - k) else 0 := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h : obs k ω' = obs k ω
        · rw [if_pos h, if_pos h]; simp only [hφ, if_pos ((hatom ω' h).2 hkT)]
        · rw [if_neg h, if_neg h]
      rw [hnum]
      have hr := hres k hk ω hkT
      rcases hmass.lt_or_eq with hpos | hzero
      · rw [div_le_iff₀ hpos]; linarith
      · rw [← hzero, div_zero]; exact hH
    · rw [if_neg hkT, mul_zero]
      have hnum : (∑ ω', if obs k ω' = obs k ω then μ ω' * φ ω' else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω' _ => ?_
        by_cases h : obs k ω' = obs k ω
        · rw [if_pos h]
          simp only [hφ, if_neg (fun h' => hkT ((hatom ω' h).1 h')), mul_zero]
        · rw [if_neg h]
      rw [hnum, zero_div]
  calc μ ω * X ω * cexp μ obs k φ ω ≤ μ ω * X ω * (H * (if k ≤ T ω then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hc hμX
    _ = H * (μ ω * X ω * (if k ≤ T ω then 1 else 0)) := by ring

/-- Summation by parts against the survival indicators. -/
theorem sbp_bound {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hT1 : ∀ ω, 1 ≤ T ω)
    (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (H : ℝ) (hH : 0 ≤ H)
    (hres : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0))
    (M : ℕ → Ω → ℝ) (hM : ∀ k ω ω', obs k ω = obs k ω' → M k ω = M k ω')
    (K : ℕ) (hTK : ∀ ω, T ω ≤ K) :
    ∑ ω, μ ω * ∑ k ∈ Finset.range K, (if k < T ω then rmax M (k + 1) ω ^ 2 else 0) ≤
      (H + 1) * ∑ ω, μ ω * rmax M K ω ^ 2 := by
  set δ : ℕ → Ω → ℝ := fun j ω =>
    rmax M j ω ^ 2 - (if j = 0 then 0 else rmax M (j - 1) ω ^ 2) with hδ
  have hδ0 : ∀ j ω, 0 ≤ δ j ω := by
    intro j ω
    simp only [hδ]
    split_ifs with hj
    · simp only [sub_zero]; positivity
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 := rmax_le_succ M i ω
      have h2 := rmax_nonneg M i ω
      nlinarith
  have hδmeas : ∀ j ω ω', obs j ω = obs j ω' → δ j ω = δ j ω' := by
    intro j ω ω' h
    simp only [hδ]
    rw [rmax_meas obs hobs M hM j ω ω' h]
    split_ifs with hj
    · rfl
    · rw [rmax_meas obs hobs M hM (j - 1) ω ω' (hobs (j - 1) j (by omega) ω ω' h)]
  have htel : ∀ n ω, rmax M n ω ^ 2 = ∑ j ∈ Finset.range (n + 1), δ j ω := by
    intro n ω
    induction n with
    | zero => simp [hδ]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [hδ]
  have hid : ∀ ω, ∑ k ∈ Finset.range K, (if k < T ω then rmax M (k + 1) ω ^ 2 else 0) =
      ∑ j ∈ Finset.range (K + 1), δ j ω *
        ∑ k ∈ Finset.range K, (if k < T ω ∧ j < k + 1 + 1 then (1 : ℝ) else 0) := by
    intro ω
    calc ∑ k ∈ Finset.range K, (if k < T ω then rmax M (k + 1) ω ^ 2 else 0)
        = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (K + 1),
            (if k < T ω ∧ j < k + 1 + 1 then δ j ω else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkK : k < K := Finset.mem_range.1 hk
          by_cases hkT : k < T ω
          · rw [if_pos hkT, htel (k + 1) ω,
              ← sum_range_ite_lt (fun j => δ j ω) (show k + 1 + 1 ≤ K + 1 by omega)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hkT, true_and]
          · rw [if_neg hkT]
            symm
            exact Finset.sum_eq_zero fun j _ => by simp [hkT]
      _ = ∑ j ∈ Finset.range (K + 1), ∑ k ∈ Finset.range K,
            (if k < T ω ∧ j < k + 1 + 1 then δ j ω else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
  have hcnt : ∀ j ω, ∑ k ∈ Finset.range K, (if k < T ω ∧ j < k + 1 + 1 then (1 : ℝ) else 0) ≤
      (if max j 1 ≤ T ω then (T ω : ℝ) - ((max j 1 : ℕ) : ℝ) else 0) +
        (if max j 1 ≤ T ω then 1 else 0) := by
    intro j ω
    rw [Finset.sum_boole]
    have hsub : (Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1) ⊆
        Finset.Ico (max j 1 - 1) (T ω) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    by_cases hℓ : max j 1 ≤ T ω
    · rw [if_pos hℓ, if_pos hℓ]
      have e : T ω - (max j 1 - 1) = T ω - max j 1 + 1 := by omega
      rw [e] at hcard
      have hc' : (((Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1)).card : ℝ) ≤
          ((T ω - max j 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_add, Nat.cast_sub hℓ, Nat.cast_one] at hc'
      linarith
    · rw [if_neg hℓ, if_neg hℓ]
      have e : T ω - (max j 1 - 1) = 0 := by omega
      rw [e] at hcard
      have : ((Finset.range K).filter (fun k => k < T ω ∧ j < k + 1 + 1)).card = 0 := by omega
      rw [this]; simp
  have hj : ∀ j, ∑ ω, μ ω * (δ j ω *
      ∑ k ∈ Finset.range K, (if k < T ω ∧ j < k + 1 + 1 then (1 : ℝ) else 0)) ≤
      (H + 1) * ∑ ω, μ ω * δ j ω := by
    intro j
    set ℓ := max j 1 with hℓdef
    have hℓ1 : 1 ≤ ℓ := le_max_right _ _
    have hjℓ : j ≤ ℓ := le_max_left _ _
    have hres' := residual_int μ hμ obs hobs T hTstop H hH hres ℓ hℓ1 (δ j) (hδ0 j)
      (fun ω ω' h => hδmeas j ω ω' (hobs j ℓ hjℓ ω ω' h))
    have h1 : ∑ ω, μ ω * (δ j ω *
        ∑ k ∈ Finset.range K, (if k < T ω ∧ j < k + 1 + 1 then (1 : ℝ) else 0)) ≤
        ∑ ω, μ ω * δ j ω * (if ℓ ≤ T ω then (T ω : ℝ) - ℓ else 0) +
          ∑ ω, μ ω * δ j ω * (if ℓ ≤ T ω then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := mul_le_mul_of_nonneg_left (hcnt j ω) (mul_nonneg (hμ ω) (hδ0 j ω))
      nlinarith
    have h2 : ∑ ω, μ ω * δ j ω * (if ℓ ≤ T ω then (1 : ℝ) else 0) ≤ ∑ ω, μ ω * δ j ω := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have := mul_nonneg (hμ ω) (hδ0 j ω)
      split_ifs <;> nlinarith
    have h3 : 0 ≤ ∑ ω, μ ω * δ j ω * (if ℓ ≤ T ω then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun ω _ => by
        have := mul_nonneg (hμ ω) (hδ0 j ω); split_ifs <;> nlinarith
    nlinarith
  calc ∑ ω, μ ω * ∑ k ∈ Finset.range K, (if k < T ω then rmax M (k + 1) ω ^ 2 else 0)
      = ∑ j ∈ Finset.range (K + 1), ∑ ω, μ ω * (δ j ω *
          ∑ k ∈ Finset.range K, (if k < T ω ∧ j < k + 1 + 1 then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hid ω, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (K + 1), (H + 1) * ∑ ω, μ ω * δ j ω :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (H + 1) * ∑ ω, μ ω * rmax M K ω ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [htel K ω, Finset.mul_sum]

/-- **Lemma 7.3 (initially known random cutoff)**, finite form. -/
theorem hardy_cutoff {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hT1 : ∀ ω, 1 ≤ T ω)
    (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V : ℕ → Ω → ℝ) (hV : ∀ k ω ω', obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (N : Ω → ℕ) (hN : ∀ ω ω', obs 0 ω = obs 0 ω' → N ω = N ω')
    (H : ℝ) (hH : 0 ≤ H)
    (hres : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0)) :
    ∑ ω, μ ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω, μ ω *
        ∑ k ∈ Finset.range (min (T ω) (N ω)), (V (k + 1) ω - V k ω) ^ 2 := by
  set K := Finset.univ.sup T with hK
  have hTK : ∀ ω, T ω ≤ K := fun ω => Finset.le_sup (Finset.mem_univ ω)
  set g : Ω → ℝ := fun ω => if T ω ≤ N ω then V (T ω) ω - V 0 ω else 0 with hg
  set M : ℕ → Ω → ℝ := fun k => cexp μ obs k g with hMdef
  set X : ℕ → Ω → ℝ := fun k ω => if k < T ω then V (k + 1) ω - V k ω else 0 with hXdef
  set c : ℝ := 4 * (H + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcne : c ≠ 0 := hc0.ne'
  have hM : ∀ k ω ω', obs k ω = obs k ω' → M k ω = M k ω' :=
    fun k ω ω' h => cexp_congr μ obs k g h
  have hLHS : ∑ ω, μ ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) =
      ∑ ω, μ ω * g ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hg]; split_ifs <;> ring
  rw [hLHS]
  -- measurability of the increments
  have hXmeas : ∀ k ω ω', obs (k + 1) ω = obs (k + 1) ω' → X k ω = X k ω' := by
    intro k ω ω' h
    have hiff := stop_atom obs hobs T hTstop (Nat.le_succ k) h
    simp only [hXdef]
    by_cases hkT : k < T ω
    · have hkT' : k < T ω' := by by_contra h'; exact absurd (hiff.2 (by omega)) (by omega)
      rw [if_pos hkT, if_pos hkT', hV (k + 1) ω ω' h (by omega),
        hV k ω ω' (hobs k (k + 1) (Nat.le_succ k) ω ω' h) (by omega)]
    · have hkT' : ¬ k < T ω' := by intro h'; exact absurd (hiff.1 (by omega)) (by omega)
      rw [if_neg hkT, if_neg hkT']
  -- cutoff: the conditional mean vanishes after the cutoff
  have hcut : ∀ k ω, k < T ω → N ω ≤ k → M (k + 1) ω = 0 := by
    intro k ω hkT hNk
    simp only [hMdef, cexp]
    have hnum : (∑ ω', if obs (k + 1) ω' = obs (k + 1) ω then μ ω' * g ω' else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases h : obs (k + 1) ω' = obs (k + 1) ω
      · rw [if_pos h]
        have hiff := stop_atom obs hobs T hTstop (Nat.le_succ k) h
        have hT' : k < T ω' := by by_contra h'; exact absurd (hiff.1 (by omega)) (by omega)
        have hN' : N ω' = N ω := hN ω' ω (hobs 0 (k + 1) (Nat.zero_le _) ω' ω h)
        have : ¬ T ω' ≤ N ω' := by omega
        simp only [hg, if_neg this, mul_zero]
      · rw [if_neg h]
    rw [hnum, zero_div]
  -- pathwise telescoping
  have hpath : ∀ ω, g ω ^ 2 = ∑ k ∈ Finset.range K, X k ω * g ω := by
    intro ω
    by_cases hTN : T ω ≤ N ω
    · have hgω : g ω = ∑ k ∈ Finset.range (T ω), (V (k + 1) ω - V k ω) := by
        simp only [hg, if_pos hTN]
        exact (Finset.sum_range_sub (fun k => V k ω) (T ω)).symm
      have e : ∑ k ∈ Finset.range K, X k ω * g ω =
          (∑ k ∈ Finset.range (T ω), (V (k + 1) ω - V k ω)) * g ω := by
        rw [Finset.sum_mul, ← sum_range_ite_lt _ (hTK ω)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hXdef]; split_ifs <;> simp
      rw [e, ← hgω]; ring
    · have h0 : g ω = 0 := by simp only [hg, if_neg hTN]
      simp [h0]
  -- duality
  have hS : ∑ ω, μ ω * g ω ^ 2 = ∑ k ∈ Finset.range K, ∑ ω, μ ω * X k ω * M (k + 1) ω := by
    calc ∑ ω, μ ω * g ω ^ 2 = ∑ ω, ∑ k ∈ Finset.range K, μ ω * X k ω * g ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hpath ω, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range K, ∑ ω, μ ω * X k ω * g ω := Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ ω, μ ω * X k ω * M (k + 1) ω :=
          Finset.sum_congr rfl fun k _ => (ce_prop μ hμ obs (k + 1) g (X k) (hXmeas k)).symm
  -- pointwise AM–GM with the cutoff
  have hpt : ∀ k ω, μ ω * X k ω * M (k + 1) ω ≤
      μ ω * ((c / 2) * (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
        (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0)) := by
    intro k ω
    have hR0 : 0 ≤ (c / 2) * (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
        (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0) := by
      have h1 : 0 ≤ (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if k < T ω then M (k + 1) ω ^ 2 else 0) := by split_ifs <;> positivity
      positivity
    by_cases hkT : k < T ω
    · by_cases hkN : k < N ω
      · have hmin : k < min (T ω) (N ω) := lt_min hkT hkN
        simp only [hXdef, if_pos hkT, if_pos hmin]
        have key : (V (k + 1) ω - V k ω) * M (k + 1) ω ≤
            (c / 2) * (V (k + 1) ω - V k ω) ^ 2 + (1 / (2 * c)) * M (k + 1) ω ^ 2 := by
          have h := div_nonneg (sq_nonneg (c * (V (k + 1) ω - V k ω) - M (k + 1) ω))
            (le_of_lt (by positivity : (0 : ℝ) < 2 * c))
          have e : (c * (V (k + 1) ω - V k ω) - M (k + 1) ω) ^ 2 / (2 * c) =
              (c / 2) * (V (k + 1) ω - V k ω) ^ 2 - (V (k + 1) ω - V k ω) * M (k + 1) ω +
                (1 / (2 * c)) * M (k + 1) ω ^ 2 := by
            field_simp; ring
          linarith
        calc μ ω * (V (k + 1) ω - V k ω) * M (k + 1) ω =
              μ ω * ((V (k + 1) ω - V k ω) * M (k + 1) ω) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left key (hμ ω)
      · have h0 := hcut k ω hkT (by omega)
        calc μ ω * X k ω * M (k + 1) ω = 0 := by rw [h0, mul_zero]
          _ ≤ _ := mul_nonneg (hμ ω) hR0
    · have hX0 : X k ω = 0 := by simp only [hXdef, if_neg hkT]
      calc μ ω * X k ω * M (k + 1) ω = 0 := by rw [hX0, mul_zero, zero_mul]
        _ ≤ _ := mul_nonneg (hμ ω) hR0
  set A := ∑ ω, μ ω * ∑ k ∈ Finset.range (min (T ω) (N ω)), (V (k + 1) ω - V k ω) ^ 2 with hA
  set C := ∑ ω, μ ω * ∑ k ∈ Finset.range K, (if k < T ω then M (k + 1) ω ^ 2 else 0) with hC
  have hS2 : ∑ ω, μ ω * g ω ^ 2 ≤ (c / 2) * A + (1 / (2 * c)) * C := by
    rw [hS]
    calc ∑ k ∈ Finset.range K, ∑ ω, μ ω * X k ω * M (k + 1) ω
        ≤ ∑ k ∈ Finset.range K, ∑ ω, μ ω * ((c / 2) *
            (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0) +
            (1 / (2 * c)) * (if k < T ω then M (k + 1) ω ^ 2 else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ω _ => hpt k ω
      _ = ∑ ω, ((c / 2) * (μ ω * ∑ k ∈ Finset.range K,
            (if k < min (T ω) (N ω) then (V (k + 1) ω - V k ω) ^ 2 else 0)) +
            (1 / (2 * c)) * (μ ω * ∑ k ∈ Finset.range K,
              (if k < T ω then M (k + 1) ω ^ 2 else 0))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = (c / 2) * A + (1 / (2 * c)) * C := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [sum_range_ite_lt (fun k => (V (k + 1) ω - V k ω) ^ 2)
            (le_trans (min_le_left _ _) (hTK ω))]
  -- the survival-weighted square function
  have hCb : C ≤ c * ∑ ω, μ ω * g ω ^ 2 := by
    have h1 : C ≤ ∑ ω, μ ω * ∑ k ∈ Finset.range K,
        (if k < T ω then rmax M (k + 1) ω ^ 2 else 0) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => ?_) (hμ ω)
      split_ifs
      · have h := abs_le_rmax M (k + 1) ω
        have : M (k + 1) ω ^ 2 = |M (k + 1) ω| ^ 2 := (sq_abs _).symm
        rw [this]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      · exact le_refl _
    have h2 := sbp_bound μ hμ obs hobs T hT1 hTstop H hH hres M hM K hTK
    have h3 : ∑ ω, μ ω * rmax M K ω ^ 2 ≤ 4 * ∑ ω, μ ω * M K ω ^ 2 :=
      doob_L2 μ hμ obs hobs g K
    have h4 : ∑ ω, μ ω * M K ω ^ 2 ≤ ∑ ω, μ ω * g ω ^ 2 := ce_sq_le μ hμ obs K g
    have hH1 : 0 ≤ H + 1 := by linarith
    calc C ≤ (H + 1) * ∑ ω, μ ω * rmax M K ω ^ 2 := h1.trans h2
      _ ≤ (H + 1) * (4 * ∑ ω, μ ω * g ω ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hH1; linarith
      _ = c * ∑ ω, μ ω * g ω ^ 2 := by rw [hc]; ring
  have hhalf : (1 / (2 * c)) * C ≤ (∑ ω, μ ω * g ω ^ 2) / 2 := by
    calc (1 / (2 * c)) * C ≤ (1 / (2 * c)) * (c * ∑ ω, μ ω * g ω ^ 2) :=
          mul_le_mul_of_nonneg_left hCb (by positivity)
      _ = (∑ ω, μ ω * g ω ^ 2) / 2 := by field_simp
  have : ∑ ω, μ ω * g ω ^ 2 ≤ c * A := by linarith
  rw [hc] at this
  exact this

end HardyB

end OMA.S_arxiv_2609_27836.TB

/-! ## T6 part c: weighted cutoff and Lemma 7.4 (decreasing initially known weights) -/

namespace OMA.S_arxiv_2609_27836.TB

section HardyC

/-- Lemma 7.3 with an initially known nonnegative weight `w`. -/
theorem hardy_cutoff_weighted {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hT1 : ∀ ω, 1 ≤ T ω)
    (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V : ℕ → Ω → ℝ) (hV : ∀ k ω ω', obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (N : Ω → ℕ) (hN : ∀ ω ω', obs 0 ω = obs 0 ω' → N ω = N ω')
    (H : ℝ) (hH : 0 ≤ H)
    (hres : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∀ ω ω', obs 0 ω = obs 0 ω' → w ω = w ω') :
    ∑ ω, μ ω * w ω * (if T ω ≤ N ω then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω, μ ω * w ω *
        ∑ k ∈ Finset.range (min (T ω) (N ω)), (V (k + 1) ω - V k ω) ^ 2 := by
  have hres' : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then (μ ω * w ω) * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω * w ω else 0) := by
    intro k hk ω₀ hkT
    have e1 : ∑ ω, (if obs k ω = obs k ω₀ then (μ ω * w ω) * ((T ω : ℝ) - k) else 0) =
        w ω₀ * ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [hw ω ω₀ (hobs 0 k (Nat.zero_le k) ω ω₀ h)]; ring
      · ring
    have e2 : ∑ ω, (if obs k ω = obs k ω₀ then μ ω * w ω else 0) =
        w ω₀ * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [hw ω ω₀ (hobs 0 k (Nat.zero_le k) ω ω₀ h)]; ring
      · ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left (hres k hk ω₀ hkT) (hw0 ω₀)
    linarith
  have h := hardy_cutoff (fun ω => μ ω * w ω) (fun ω => mul_nonneg (hμ ω) (hw0 ω)) obs hobs T hT1
    hTstop V hV N hN H hH hres'
  exact h

/-- **Lemma 7.4 (decreasing initially known weights)**, finite form, real weights. -/
theorem hardy_weights {Ω : Type*} [Fintype Ω] {β : ℕ → Type*} [∀ k, DecidableEq (β k)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (obs : (k : ℕ) → Ω → β k)
    (hobs : ∀ j k, j ≤ k → ∀ ω ω', obs k ω = obs k ω' → obs j ω = obs j ω')
    (T : Ω → ℕ) (hT1 : ∀ ω, 1 ≤ T ω)
    (hTstop : ∀ k ω ω', obs k ω = obs k ω' → (T ω ≤ k ↔ T ω' ≤ k))
    (V : ℕ → Ω → ℝ) (hV : ∀ k ω ω', obs k ω = obs k ω' → k ≤ T ω → V k ω = V k ω')
    (H : ℝ) (hH : 0 ≤ H)
    (hres : ∀ k, 1 ≤ k → ∀ ω₀, k ≤ T ω₀ →
      ∑ ω, (if obs k ω = obs k ω₀ then μ ω * ((T ω : ℝ) - k) else 0) ≤
        H * ∑ ω, (if obs k ω = obs k ω₀ then μ ω else 0))
    (a : ℕ → Ω → ℝ) (ha0 : ∀ k ω, 0 ≤ a k ω) (hmono : ∀ k ω, a (k + 1) ω ≤ a k ω)
    (K0 : ℕ) (haK : ∀ k ω, K0 ≤ k → a k ω = 0)
    (ha : ∀ k ω ω', obs 0 ω = obs 0 ω' → a k ω = a k ω') :
    ∑ ω, μ ω * (a (T ω) ω * (V (T ω) ω - V 0 ω) ^ 2) ≤
      4 * (H + 1) * ∑ ω, μ ω *
        ∑ k ∈ Finset.range (T ω), a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
  set R := max K0 (Finset.univ.sup T) with hR
  have hTR : ∀ ω, T ω ≤ R := fun ω =>
    le_trans (Finset.le_sup (f := T) (Finset.mem_univ ω)) (le_max_right _ _)
  have haR : ∀ ω, a R ω = 0 := fun ω => haK R ω (le_max_left _ _)
  set cr : ℕ → Ω → ℝ := fun r ω => a r ω - a (r + 1) ω with hcr
  have hcr0 : ∀ r ω, 0 ≤ cr r ω := fun r ω => sub_nonneg.2 (hmono r ω)
  have htel : ∀ ω n, ∑ r ∈ Finset.range n, cr r ω = a 0 ω - a n ω := by
    intro ω n
    exact Finset.sum_range_sub' (fun r => a r ω) n
  -- layer decomposition of the weight
  have hlayer : ∀ ω, a (T ω) ω = ∑ r ∈ Finset.range R, (if T ω ≤ r then cr r ω else 0) := by
    intro ω
    have e : ∑ r ∈ Finset.range R, (if T ω ≤ r then cr r ω else 0) =
        ∑ r ∈ Finset.range R, cr r ω - ∑ r ∈ Finset.range R, (if r < T ω then cr r ω else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : T ω ≤ r
      · rw [if_pos h, if_neg (by omega)]; ring
      · rw [if_neg h, if_pos (by omega)]; ring
    rw [e, sum_range_ite_lt (fun r => cr r ω) (hTR ω), htel, htel, haR]
    ring
  -- inner sums
  have hinner : ∀ ω, ∑ r ∈ Finset.range R, cr r ω *
      ∑ k ∈ Finset.range (min (T ω) r), (V (k + 1) ω - V k ω) ^ 2 =
      ∑ k ∈ Finset.range (T ω), a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
    intro ω
    have hmin : ∀ r, ∑ k ∈ Finset.range (min (T ω) r), (V (k + 1) ω - V k ω) ^ 2 =
        ∑ k ∈ Finset.range (T ω), (if k < r then (V (k + 1) ω - V k ω) ^ 2 else 0) := by
      intro r
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hcol : ∀ k, k < T ω → ∑ r ∈ Finset.range R, (if k < r then cr r ω else 0) =
        a (k + 1) ω := by
      intro k hk
      have e : ∑ r ∈ Finset.range R, (if k < r then cr r ω else 0) =
          ∑ r ∈ Finset.range R, cr r ω -
            ∑ r ∈ Finset.range R, (if r < k + 1 then cr r ω else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : k < r
        · rw [if_pos h, if_neg (by omega)]; ring
        · rw [if_neg h, if_pos (by omega)]; ring
      rw [e, sum_range_ite_lt (fun r => cr r ω) (show k + 1 ≤ R by have := hTR ω; omega),
        htel, htel, haR]
      ring
    calc ∑ r ∈ Finset.range R, cr r ω *
          ∑ k ∈ Finset.range (min (T ω) r), (V (k + 1) ω - V k ω) ^ 2
        = ∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (T ω),
            (if k < r then cr r ω else 0) * (V (k + 1) ω - V k ω) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hmin r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
      _ = ∑ k ∈ Finset.range (T ω), ∑ r ∈ Finset.range R,
            (if k < r then cr r ω else 0) * (V (k + 1) ω - V k ω) ^ 2 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range (T ω), a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_mul, hcol k (Finset.mem_range.1 hk)]
  -- apply the weighted cutoff layer by layer
  have hlay : ∀ r, ∑ ω, μ ω * cr r ω * (if T ω ≤ r then (V (T ω) ω - V 0 ω) ^ 2 else 0) ≤
      4 * (H + 1) * ∑ ω, μ ω * cr r ω *
        ∑ k ∈ Finset.range (min (T ω) r), (V (k + 1) ω - V k ω) ^ 2 := by
    intro r
    exact hardy_cutoff_weighted μ hμ obs hobs T hT1 hTstop V hV (fun _ => r) (fun _ _ _ => rfl)
      H hH hres (cr r) (hcr0 r) (fun ω ω' h => by simp only [hcr, ha r ω ω' h, ha (r + 1) ω ω' h])
  calc ∑ ω, μ ω * (a (T ω) ω * (V (T ω) ω - V 0 ω) ^ 2)
      = ∑ r ∈ Finset.range R, ∑ ω, μ ω * cr r ω *
          (if T ω ≤ r then (V (T ω) ω - V 0 ω) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hlayer ω, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ r ∈ Finset.range R, 4 * (H + 1) * ∑ ω, μ ω * cr r ω *
          ∑ k ∈ Finset.range (min (T ω) r), (V (k + 1) ω - V k ω) ^ 2 :=
        Finset.sum_le_sum fun r _ => hlay r
    _ = 4 * (H + 1) * ∑ ω, μ ω *
          ∑ k ∈ Finset.range (T ω), a (k + 1) ω * (V (k + 1) ω - V k ω) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← hinner ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring

end HardyC

end OMA.S_arxiv_2609_27836.TB

namespace OMA.S_arxiv_2609_27836.UniformLower

def transitionWeight {m n : ℕ} (P : StateKernel m) (w : Path m n) : ℝ :=
  ∏ i : Fin n, P (w i.castSucc) (w i.succ)

def rootMass {m : ℕ} (x : Fin m) (i : Fin m) : ℝ :=
  if i = x then 1 else 0

def wordExpect {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P ρ w * g w

def wordSlice {m N : ℕ} (w : Fin N → Fin m) (t k : ℕ) (h : t + k ≤ N) :
    Fin k → Fin m :=
  fun i => w ⟨t + i.val, by have := i.isLt; omega⟩

def revWord {m N : ℕ} (w : Fin N → Fin m) : Fin N → Fin m :=
  w ∘ Fin.rev

theorem transitionWeight_nonneg {m n : ℕ} {P : StateKernel m}
    (hP : ∀ x y, 0 ≤ P x y) (w : Path m n) : 0 ≤ transitionWeight P w :=
  Finset.prod_nonneg fun _ _ => hP _ _

theorem pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {ρ : Fin m → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hρ : ∀ x, 0 ≤ ρ x) (w : Path m n) :
    0 ≤ pathWeight P ρ w :=
  mul_nonneg (hρ _) (transitionWeight_nonneg hP w)

theorem transitionWeight_snoc {m n : ℕ} (P : StateKernel m) (w : Path m n) (y : Fin m) :
    transitionWeight P (Fin.snoc w y) = transitionWeight P w * P (w (Fin.last n)) y := by
  unfold transitionWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc by rfl, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, show (Fin.last n).succ = Fin.last (n + 1) by rfl, Fin.snoc_last]

theorem transitionWeight_cons {m n : ℕ} (P : StateKernel m) (w : Path m n) (x : Fin m) :
    transitionWeight P (Fin.cons x w) = P x (w 0) * transitionWeight P w := by
  unfold transitionWeight
  rw [Fin.prod_univ_succ]
  rfl

theorem pathWeight_snoc {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (w : Path m n) (y : Fin m) :
    pathWeight P ρ (Fin.snoc w y) = pathWeight P ρ w * P (w (Fin.last n)) y := by
  change ρ (Fin.snoc (α := fun _ => Fin m) w y 0) * transitionWeight P (Fin.snoc w y) =
    ρ (w 0) * transitionWeight P w * P (w (Fin.last n)) y
  rw [Fin.snoc_apply_zero, transitionWeight_snoc, mul_assoc]

theorem pathWeight_cons {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (w : Path m n) (x : Fin m) :
    pathWeight P ρ (Fin.cons x w) = ρ x * P x (w 0) * transitionWeight P w := by
  change ρ (Fin.cons (α := fun _ => Fin m) x w 0) * transitionWeight P (Fin.cons x w) = _
  rw [Fin.cons_zero, transitionWeight_cons, mul_assoc]

theorem stationary_of_reversible {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (y : Fin m) : ∑ x, π x * P x y = π y := by
  calc
    (∑ x, π x * P x y) = ∑ x, π y * P y x := Finset.sum_congr rfl fun x _ => hP.2.2.2.2.1 x y
    _ = π y := by rw [← Finset.mul_sum, hP.2.2.2.1, mul_one]

theorem sum_cons_word {m N : ℕ} (f : (Fin (N + 1) → Fin m) → ℝ) :
    (∑ w, f w) = ∑ x : Fin m, ∑ u : Fin N → Fin m, f (Fin.cons x u) := by
  let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin m)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_snoc_word {m N : ℕ} (f : (Fin (N + 1) → Fin m) → ℝ) :
    (∑ w, f w) = ∑ u : Fin N → Fin m, ∑ y : Fin m, f (Fin.snoc u y) := by
  let e := Fin.snocEquiv (fun _ : Fin (N + 1) => Fin m)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem wordExpect_init {m n : ℕ} {P : StateKernel m} (hP : ∀ x, ∑ y, P x y = 1)
    (ρ : Fin m → ℝ) (g : Path m n → ℝ) :
    wordExpect P ρ (fun w : Path m (n + 1) => g (Fin.init w)) = wordExpect P ρ g := by
  unfold wordExpect
  rw [sum_snoc_word]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight_snoc, Fin.init_snoc, mul_right_comm (pathWeight P ρ w)]
  rw [← Finset.mul_sum, hP, mul_one]

theorem wordExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hπ : ∀ y, ∑ x, π x * P x y = π y) (g : Path m n → ℝ) :
    wordExpect P π (fun w : Path m (n + 1) => g (Fin.tail w)) = wordExpect P π g := by
  unfold wordExpect
  rw [sum_cons_word, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    (∑ x, pathWeight P π (Fin.cons x w) * g (Fin.tail (α := fun _ => Fin m) (Fin.cons x w))) =
        (∑ x, π x * P x (w 0)) * (transitionWeight P w * g w) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [pathWeight_cons, Fin.tail_cons, mul_assoc]
    _ = pathWeight P π w * g w := by
      rw [hπ]
      exact (mul_assoc _ _ _).symm

theorem wordExpect_length_zero {m : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m 0 → ℝ) :
    wordExpect P ρ g = ∑ x : Fin m, ρ x * g (fun _ => x) := by
  let e : Path m 0 ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)
  unfold wordExpect
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change pathWeight P ρ (fun _ => x) * g (fun _ => x) = _
  simp [pathWeight]

theorem wordExpect_one {m n : ℕ} {P : StateKernel m} (hP : ∀ x, ∑ y, P x y = 1)
    (ρ : Fin m → ℝ) :
    wordExpect P ρ (fun _ : Path m n => 1) = ∑ x, ρ x := by
  induction n with
  | zero => simp [wordExpect_length_zero]
  | succ n ih =>
    exact (wordExpect_init hP ρ (fun _ : Path m n => 1)).trans ih

theorem wordExpect_root_disintegrate {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m n → ℝ) :
    wordExpect P ρ g = ∑ x, ρ x * wordExpect P (rootMass x) g := by
  unfold wordExpect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [pathWeight, rootMass, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

theorem pathWeight_reverse {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ∀ x y, π x * P x y = π y * P y x) (w : Path m n) :
    pathWeight P π (revWord w) = pathWeight P π w := by
  induction n with
  | zero =>
    have h : revWord w = w := by
      funext i
      apply congrArg w
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    rw [h]
  | succ n ih =>
    induction w using Fin.consCases with
    | cons x w =>
      rw [revWord, Fin.cons_comp_rev]
      change pathWeight P π (Fin.snoc (revWord w) x) = pathWeight P π (Fin.cons x w)
      rw [pathWeight_snoc, ih, pathWeight_cons]
      have hlast : revWord w (Fin.last n) = w 0 := by
        apply congrArg w
        apply Fin.ext
        simp
      rw [hlast]
      change (π (w 0) * transitionWeight P w) * P (w 0) x = _
      rw [mul_right_comm, hP]

theorem transitionWeight_reverse_loop {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : Path m n) (hloop : w 0 = w (Fin.last n)) :
    transitionWeight P (revWord w) = transitionWeight P w := by
  have h := pathWeight_reverse hP.2.2.2.2.1 w
  change π (revWord w 0) * transitionWeight P (revWord w) = π (w 0) * transitionWeight P w at h
  have hhead : revWord w 0 = w (Fin.last n) := by simp [revWord]
  rw [hhead, ← hloop] at h
  exact mul_left_cancel₀ (hP.1 _).ne' h

theorem wordExpect_reverse {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ∀ x y, π x * P x y = π y * P y x) (g : Path m n → ℝ) :
    wordExpect P π (fun w => g (revWord w)) = wordExpect P π g := by
  let e : Path m n ≃ Path m n :=
    { toFun := revWord
      invFun := revWord
      left_inv := fun w => by funext i; simp [revWord]
      right_inv := fun w => by funext i; simp [revWord] }
  unfold wordExpect
  calc
    (∑ w, pathWeight P π w * g (revWord w)) =
        ∑ w, pathWeight P π (revWord w) * g (revWord w) :=
      Finset.sum_congr rfl fun w _ => by rw [pathWeight_reverse hP]
    _ = ∑ w, pathWeight P π w * g w :=
      e.sum_comp (fun w => pathWeight P π w * g w)

theorem occupation_reverse {m n : ℕ} (w : Fin n → Fin m) :
    occupation (revWord w) = occupation w := by
  funext x
  unfold occupation
  simp only [Finset.card_filter]
  exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => if w i = x then 1 else 0)

theorem wordSlice_zero_self {m N : ℕ} (w : Fin N → Fin m) :
    wordSlice w 0 N (by omega) = w := by
  funext i
  exact congrArg w (Fin.ext (Nat.zero_add i.val))

theorem wordExpect_prefix {m r N : ℕ} {P : StateKernel m} (hP : ∀ x, ∑ y, P x y = 1)
    (ρ : Fin m → ℝ) (g : Path m r → ℝ) (hr : r ≤ N) :
    wordExpect P ρ (fun w : Path m N => g (wordSlice w 0 (r + 1) (by omega))) =
      wordExpect P ρ g := by
  induction N with
  | zero =>
    have h : r = 0 := by omega
    subst r
    simp only [wordSlice_zero_self]
  | succ N ih =>
    by_cases h : r ≤ N
    · rw [← ih h]
      rw [← wordExpect_init hP ρ (fun w : Path m N => g (wordSlice w 0 (r + 1) (by omega)))]
      rfl
    · have hrn : r = N + 1 := by omega
      subst r
      simp only [wordSlice_zero_self]

theorem wordExpect_slice {m t r N : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Path m r → ℝ) (h : t + r ≤ N) :
    wordExpect P π (fun w : Path m N => g (wordSlice w t (r + 1) (by omega))) =
      wordExpect P π g := by
  induction t generalizing N with
  | zero => exact wordExpect_prefix hP.2.2.2.1 π g (by omega)
  | succ t ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [← ih (N := N) (by omega)]
      rw [← wordExpect_tail (stationary_of_reversible hP)
        (fun w : Path m N => g (wordSlice w t (r + 1) (by omega)))]
      congr 1
      funext w
      congr 1
      funext i
      apply congrArg w
      apply Fin.ext
      change (t + 1) + i.val = (t + i.val) + 1
      omega

theorem windowEnergy_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Counts m → ℝ) : 0 ≤ windowEnergy n P π f := by
  have hmass (w : Path m n) : 0 ≤ pathWeight P π w :=
    mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun i _ => hP.2.2.1 _ _)
  unfold windowEnergy
  exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hmass w) (sq_nonneg _))
    (by norm_num)

theorem short_comparison {m n : ℕ} {γ V D₁ Dₙ : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hγ : 0 ≤ γ) (hshort : (n : ℝ) * γ ≤ m) (hV : 0 ≤ V)
    (hblocks : min 1 ((n : ℝ) * γ) * V / 4 ≤ Dₙ)
    (htelescope : Dₙ ≤ (n : ℝ)^2 * D₁) :
    γ * V ≤ 4 * (m : ℝ) * (n : ℝ) * D₁ := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmin : (n : ℝ) * γ ≤ m * min 1 ((n : ℝ) * γ) := by
    by_cases h : (n : ℝ) * γ ≤ 1
    · rw [min_eq_right h]
      exact le_mul_of_one_le_left (mul_nonneg hn₀.le hγ) hm₁
    · rwa [min_eq_left (le_of_not_ge h), mul_one]
  apply (le_of_mul_le_mul_left ?_ hn₀)
  calc
    (n : ℝ) * (γ * V) = ((n : ℝ) * γ) * V := by ring
    _ ≤ ((m : ℝ) * min 1 ((n : ℝ) * γ)) * V :=
      mul_le_mul_of_nonneg_right hmin hV
    _ = (4 * (m : ℝ)) * (min 1 ((n : ℝ) * γ) * V / 4) := by ring
    _ ≤ (4 * (m : ℝ)) * ((n : ℝ)^2 * D₁) :=
      mul_le_mul_of_nonneg_left (hblocks.trans htelescope)
        (mul_nonneg (by norm_num) (zero_le_one.trans hm₁))
    _ = (n : ℝ) * (4 * (m : ℝ) * (n : ℝ) * D₁) := by ring

theorem long_comparison {m n : ℕ} {γ V D : ℝ}
    (hm : 2 ≤ m) (hγ : 0 < γ) (hγ₂ : γ ≤ 2)
    (hlong : (m : ℝ) ≤ (n : ℝ) * γ) (hD : 0 ≤ D)
    (hwindow : V ≤
      (64 * (3 * (m : ℝ) / γ)^2 + 136 * (n : ℝ) * (3 * (m : ℝ) / γ) +
        96 * (n : ℝ)) * D) :
    γ * V ≤ 1080 * (m : ℝ) * (n : ℝ) * D := by
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr₁ : 1 ≤ (m : ℝ) / γ := (le_div_iff₀ hγ).2 (by simpa using hγ₂.trans hm₂)
  have hrₙ : (m : ℝ) / γ ≤ n := (div_le_iff₀ hγ).2 hlong
  let r := (m : ℝ) / γ
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hsq : r^2 ≤ (n : ℝ) * r := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hrₙ hr₀
  have hnᵣ : (n : ℝ) ≤ (n : ℝ) * r := le_mul_of_one_le_right hn₀ hr₁
  have hcoeff : 64 * (3 * r)^2 + 136 * (n : ℝ) * (3 * r) + 96 * (n : ℝ) ≤
      1080 * (n : ℝ) * r := by
    nlinarith only [hsq, hnᵣ]
  have hs : 3 * (m : ℝ) / γ = 3 * r := by rw [mul_div_assoc]
  rw [hs] at hwindow
  have hrγ : γ * r = (m : ℝ) := by
    dsimp [r]
    exact mul_div_cancel₀ _ hγ.ne'
  calc
    γ * V ≤ γ * ((1080 * (n : ℝ) * r) * D) :=
      mul_le_mul_of_nonneg_left (hwindow.trans (mul_le_mul_of_nonneg_right hcoeff hD)) hγ.le
    _ = 1080 * (m : ℝ) * (n : ℝ) * D := by
      calc
        _ = 1080 * (γ * r) * (n : ℝ) * D := by ring
        _ = _ := by rw [hrγ]

theorem ratio_of_window_comparison {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ}
    (hγ : 0 < baseGap P π) (hγ₂ : baseGap P π ≤ 2)
    (hwindow : ∀ f : Counts m → ℝ,
      baseGap P π * windowVariance n P π f ≤ 1080 * (m : ℝ) * (n : ℝ) * windowEnergy n P π f) :
    1 / (1080 * (m : ℝ)) ≤ (n : ℝ) * projectedGap n P π / baseGap P π := by
  classical
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm₂
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn₂
  have hc : 0 < 1080 * (m : ℝ) := mul_pos (by norm_num) hm₀
  have hden : 0 < 1080 * (m : ℝ) * (n : ℝ) := mul_pos hc hn₀
  have hgap : baseGap P π / (1080 * (m : ℝ) * (n : ℝ)) ≤ projectedGap n P π := by
    unfold projectedGap
    split
    · rename_i hvar
      obtain ⟨f, hf⟩ := hvar
      have hne : {a : ℝ | ∃ g : Counts m → ℝ, 0 < windowVariance n P π g ∧
          a = windowEnergy n P π g / windowVariance n P π g}.Nonempty :=
        ⟨windowEnergy n P π f / windowVariance n P π f, f, hf, rfl⟩
      refine le_csInf hne ?_
      rintro a ⟨g, hg, rfl⟩
      apply (le_div_iff₀ hg).2
      rw [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm (windowEnergy n P π g)]
      exact hwindow g
    · apply (div_le_iff₀ hden).2
      rw [one_mul]
      calc
        baseGap P π ≤ 2 := hγ₂
        _ ≤ (n : ℝ) := hn₂
        _ ≤ 1080 * (m : ℝ) * (n : ℝ) := le_mul_of_one_le_left hn₀.le (by nlinarith only [hm₂])
  apply (le_div_iff₀ hγ).2
  calc
    (1 / (1080 * (m : ℝ))) * baseGap P π =
        (n : ℝ) * (baseGap P π / (1080 * (m : ℝ) * (n : ℝ))) := by
      field_simp
    _ ≤ (n : ℝ) * projectedGap n P π := mul_le_mul_of_nonneg_left hgap hn₀.le

theorem normalizedRatios_lower_of_window_comparison
    (hγ : ∀ {m : ℕ}, 2 ≤ m → ∀ {P : StateKernel m} {π : Fin m → ℝ},
      ReversibleKernel P π → 0 < baseGap P π ∧ baseGap P π ≤ 2)
    (hwindow : ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n → ∀ {P : StateKernel m} {π : Fin m → ℝ},
      ReversibleKernel P π → ∀ f : Counts m → ℝ,
        baseGap P π * windowVariance n P π f ≤
          1080 * (m : ℝ) * (n : ℝ) * windowEnergy n P π f) :
    ∀ m : ℕ, 2 ≤ m → ∀ a ∈ normalizedRatios m, 1 / (1080 * (m : ℝ)) ≤ a := by
  intro m hm a ha
  obtain ⟨n, P, π, hn, hP, rfl⟩ := ha
  obtain ⟨hpos, htwo⟩ := hγ hm hP
  exact ratio_of_window_comparison hm hn hpos htwo (hwindow hm hn hP)

def pathPrefix {m : ℕ} (a b : ℕ) (w : Path m (a + b)) : Path m a :=
  wordSlice w 0 (a + 1) (by omega)

def pathSuffix {m : ℕ} (a b : ℕ) (w : Path m (a + b)) : Path m b :=
  wordSlice w a (b + 1) (by omega)

def pathJoinEquiv (m a b : ℕ) : (Path m a × (Fin b → Fin m)) ≃ Path m (a + b) :=
  (Fin.appendEquiv (α := Fin m) (a + 1) b).trans
    (Equiv.arrowCongr (finCongr (Nat.succ_add a b)) (Equiv.refl (Fin m)))

theorem pathPrefix_join {m a b : ℕ} (u : Path m a) (z : Fin b → Fin m) :
    pathPrefix a b (pathJoinEquiv m a b (u, z)) = u := by
  funext i
  change Fin.append u z ⟨0 + i.val, _⟩ = u i
  rw [show (⟨0 + i.val, _⟩ : Fin (a + 1 + b)) = Fin.castAdd b i from
    Fin.ext (Nat.zero_add i.val), Fin.append_left]

theorem pathSuffix_join {m a b : ℕ} (u : Path m a) (z : Fin b → Fin m) :
    pathSuffix a b (pathJoinEquiv m a b (u, z)) = Fin.cons (u (Fin.last a)) z := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change Fin.append u z ⟨a + 0, _⟩ = _
    rw [show (⟨a + 0, _⟩ : Fin (a + 1 + b)) = Fin.castAdd b (Fin.last a) from rfl,
      Fin.append_left, Fin.cons_zero]
  | succ i =>
    change Fin.append u z ⟨a + (i.val + 1), _⟩ = _
    rw [show (⟨a + (i.val + 1), _⟩ : Fin (a + 1 + b)) = Fin.natAdd (a + 1) i from
      Fin.ext (by change a + (i.val + 1) = a + 1 + i.val; omega),
      Fin.append_right, Fin.cons_succ]

theorem transitionWeight_split {m a b : ℕ} (P : StateKernel m) (w : Path m (a + b)) :
    transitionWeight P w =
      transitionWeight P (pathPrefix a b w) * transitionWeight P (pathSuffix a b w) := by
  unfold transitionWeight
  rw [Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    apply congrArg₂ (fun x y => P x y) <;> apply congrArg w <;> apply Fin.ext <;>
      exact (Nat.zero_add _).symm
  · rfl

theorem pathWeight_split {m a b : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (w : Path m (a + b)) :
    pathWeight P ρ w = pathWeight P ρ (pathPrefix a b w) *
      transitionWeight P (pathSuffix a b w) := by
  change ρ (w 0) * transitionWeight P w =
    (ρ (w 0) * transitionWeight P (pathPrefix a b w)) * transitionWeight P (pathSuffix a b w)
  rw [transitionWeight_split P w, mul_assoc]

theorem wordExpect_root_head {m n : ℕ} (P : StateKernel m) (x : Fin m) (g : Path m n → ℝ) :
    wordExpect P (rootMass x) g =
      ∑ z : Fin n → Fin m, transitionWeight P (Fin.cons x z) * g (Fin.cons x z) := by
  unfold wordExpect
  rw [sum_cons_word, Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro z _
    change (rootMass x (Fin.cons (α := fun _ => Fin m) x z 0) *
      transitionWeight P (Fin.cons x z)) * g (Fin.cons x z) = _
    rw [Fin.cons_zero]
    simp [rootMass]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    change (rootMass x (Fin.cons (α := fun _ => Fin m) y z 0) *
      transitionWeight P (Fin.cons y z)) * g (Fin.cons y z) = 0
    rw [Fin.cons_zero]
    simp [rootMass, hy]
  · simp

theorem wordExpect_root_mul_head {m n : ℕ} (P : StateKernel m) (x : Fin m)
    (g : Path m n → ℝ) (k : Fin m → ℝ) :
    wordExpect P (rootMass x) (fun w => g w * k (w 0)) =
      wordExpect P (rootMass x) g * k x := by
  rw [wordExpect_root_head, wordExpect_root_head, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fin.cons_zero, mul_assoc]

theorem wordExpect_split {m a b : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m a → ℝ) (h : Path m b → ℝ) :
    wordExpect P ρ (fun w => g (pathPrefix a b w) * h (pathSuffix a b w)) =
      wordExpect P ρ (fun u => g u * wordExpect P (rootMass (u (Fin.last a))) h) := by
  let e := pathJoinEquiv m a b
  calc
    _ = ∑ uz : Path m a × (Fin b → Fin m),
        pathWeight P ρ (e uz) * (g (pathPrefix a b (e uz)) * h (pathSuffix a b (e uz))) := by
      exact (Equiv.sum_comp e _).symm
    _ = ∑ u : Path m a, ∑ z : Fin b → Fin m,
        (pathWeight P ρ u * g u) *
          (transitionWeight P (Fin.cons (u (Fin.last a)) z) * h (Fin.cons (u (Fin.last a)) z)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro z _
      change pathWeight P ρ (pathJoinEquiv m a b (u, z)) * _ = _
      rw [pathWeight_split P ρ (pathJoinEquiv m a b (u, z))]
      change (pathWeight P ρ (pathPrefix a b (pathJoinEquiv m a b (u, z))) *
        transitionWeight P (pathSuffix a b (pathJoinEquiv m a b (u, z)))) *
        (g (pathPrefix a b (pathJoinEquiv m a b (u, z))) *
          h (pathSuffix a b (pathJoinEquiv m a b (u, z)))) = _
      rw [pathPrefix_join, pathSuffix_join]
      ring
    _ = _ := by
      change _ = ∑ u, pathWeight P ρ u * (g u * wordExpect P (rootMass (u (Fin.last a))) h)
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, ← wordExpect_root_head, mul_assoc]

theorem wordExpect_split_reverse {m a b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Path m a → ℝ) (h : Path m b → ℝ) :
    wordExpect P π (fun w => g (revWord (pathPrefix a b w)) * h (pathSuffix a b w)) =
      ∑ x, π x * (wordExpect P (rootMass x) g * wordExpect P (rootMass x) h) := by
  rw [wordExpect_split P π (fun u => g (revWord u)) h]
  have hr : ∀ w : Path m a, revWord w 0 = w (Fin.last a) := by
    intro w
    simp [revWord]
  change wordExpect P π (fun w =>
      g (revWord w) * wordExpect P (rootMass (w (Fin.last a))) h) = _
  have hrev := wordExpect_reverse hP.2.2.2.2.1
    (fun (w : Path m a) => g w * wordExpect P (rootMass (w 0)) h)
  simp only [hr] at hrev
  rw [hrev, wordExpect_root_disintegrate]
  apply Finset.sum_congr rfl
  intro x _
  rw [wordExpect_root_mul_head P x g (fun y => wordExpect P (rootMass y) h)]

theorem wordSlice_slice {m N : ℕ} (w : Fin N → Fin m) {t k u l : ℕ}
    (ht : t + k ≤ N) (hu : u + l ≤ k) :
    wordSlice (wordSlice w t k ht) u l hu = wordSlice w (t + u) l (by omega) := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact (Nat.add_assoc t u i.val).symm

theorem wordExpect_mono {m n : ℕ} {P : StateKernel m} {ρ : Fin m → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hρ : ∀ x, 0 ≤ ρ x) {g h : Path m n → ℝ}
    (hgh : ∀ w, g w ≤ h w) : wordExpect P ρ g ≤ wordExpect P ρ h :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hgh w) (pathWeight_nonneg hP hρ w)

theorem wordExpect_sum {ι : Type*} [Fintype ι] {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : ι → Path m n → ℝ) :
    wordExpect P ρ (fun w => ∑ i, g i w) = ∑ i, wordExpect P ρ (g i) := by
  unfold wordExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem wordExpect_at_head {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (v : Fin m) (g : Path m n → ℝ) :
    wordExpect P ρ (fun w => if w 0 = v then g w else 0) =
      ρ v * wordExpect P (rootMass v) g := by
  rw [wordExpect_root_disintegrate]
  rw [Finset.sum_eq_single v]
  · congr 1
    calc
      _ = wordExpect P (rootMass v) (fun w => g w * rootMass v (w 0)) := by
        apply congrArg (wordExpect P (rootMass v))
        funext w
        simp only [rootMass, mul_ite, mul_one, mul_zero]
      _ = _ := by rw [wordExpect_root_mul_head, rootMass, if_pos rfl, mul_one]
  · intro x _ hx
    have hzero : wordExpect P (rootMass x) (fun w : Path m n =>
        if w 0 = v then g w else 0) = 0 := by
      rw [wordExpect_root_head]
      apply Finset.sum_eq_zero
      intro z _
      rw [Fin.cons_zero, if_neg hx, mul_zero]
    rw [hzero, mul_zero]
  · simp

theorem sum_last_event {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → Prop) [DecidablePred p] (z : ℝ) :
    (∑ j, if p j ∧ (∀ i, j < i → ¬ p i) then z else 0) = if ∃ j, p j then z else 0 := by
  classical
  by_cases hp : ∃ j, p j
  · rw [if_pos hp]
    let s := Finset.univ.filter p
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let j := s.max' hs
    have hj : p j := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hmax : ∀ i, p i → i ≤ j := fun i hi =>
      Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Finset.sum_eq_single j]
    · exact if_pos ⟨hj, fun i hji hpi => (not_lt_of_ge (hmax i hpi)) hji⟩
    · intro i _ hi
      apply if_neg
      exact fun h => h.2 j (lt_of_le_of_ne (hmax i h.1) hi) hj
    · simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg fun h => hp ⟨j, h.1⟩

noncomputable def phaseExpect {m r : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Path m r → ℝ) (t : ℕ) : ℝ := by
  classical
  exact wordExpect P (rootMass v) (fun w : Path m (t + r) =>
    if ∀ i : Fin t, wordSlice w 1 t (by omega) i ≠ v
    then g (pathSuffix t r w)
    else 0)

theorem last_event_in_slice {m K N : ℕ} (w : Fin N → Fin m) (v : Fin m) (hK : K + 1 ≤ N)
    (j : Fin (K + 1)) :
    (∀ i : Fin (K + 1), j < i → wordSlice w 0 (K + 1) (by omega) i ≠ v) ↔
      (∀ i : Fin (K - j.val), wordSlice w (j.val + 1) (K - j.val) (by omega) i ≠ v) := by
  have hj := j.isLt
  constructor
  · intro h i
    let k : Fin (K + 1) := ⟨j.val + 1 + i.val, by have := i.isLt; omega⟩
    have hi : j < k := by
      change j.val < j.val + 1 + i.val
      omega
    have he : wordSlice w 0 (K + 1) (by omega) k =
        wordSlice w (j.val + 1) (K - j.val) (by omega) i := by
      apply congrArg w
      apply Fin.ext
      exact Nat.zero_add _
    exact he ▸ h k hi
  · intro h k hkj
    have hk := k.isLt
    have hkj' : j.val < k.val := hkj
    let i : Fin (K - j.val) := ⟨k.val - (j.val + 1), by omega⟩
    have hi : wordSlice w (j.val + 1) (K - j.val) (by omega) i =
        wordSlice w 0 (K + 1) (by omega) k := by
      apply congrArg w
      apply Fin.ext
      change j.val + 1 + (k.val - (j.val + 1)) = 0 + k.val
      omega
    exact hi ▸ h i

theorem wordExpect_last_visit {m K r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Path m r → ℝ) (j : Fin (K + 1)) :
    wordExpect P π (fun w : Path m (K + r) =>
      if wordSlice w 0 (K + 1) (by omega) j = v ∧
        (∀ i : Fin (K + 1), j < i → wordSlice w 0 (K + 1) (by omega) i ≠ v)
      then g (pathSuffix K r w)
      else 0) = π v * phaseExpect P v g (K - j.val) := by
  classical
  let t := K - j.val
  have hj := j.isLt
  have hjt : j.val + t = K := by dsimp [t]; omega
  have htr : j.val + (t + r) ≤ K + r := by omega
  let localObservable : Path m (t + r) → ℝ := fun u =>
    if u 0 = v then
      if ∀ i : Fin t, wordSlice u 1 t (by omega) i ≠ v then g (pathSuffix t r u) else 0
    else 0
  calc
    _ = wordExpect P π (fun w : Path m (K + r) =>
        localObservable (wordSlice w j.val (t + r + 1) (by omega))) := by
      apply congrArg (wordExpect P π)
      funext w
      have hhead : wordSlice w 0 (K + 1) (by omega) j =
          wordSlice w j.val (t + r + 1) (by omega) 0 := by
        apply congrArg w
        apply Fin.ext
        exact Nat.zero_add _
      have havoid : wordSlice (wordSlice w j.val (t + r + 1) (by omega)) 1 t (by omega) =
          wordSlice w (j.val + 1) t (by omega) :=
        wordSlice_slice w (by omega) (by omega)
      have hsuffix : pathSuffix t r (wordSlice w j.val (t + r + 1) (by omega)) =
          pathSuffix K r w := by
        funext i
        apply congrArg w
        apply Fin.ext
        change j.val + (t + i.val) = K + i.val
        omega
      dsimp only [localObservable]
      have hcond : (∀ i : Fin (K + 1), j < i → wordSlice w 0 (K + 1) (by omega) i ≠ v) ↔
          (∀ i : Fin t, wordSlice (wordSlice w j.val (t + r + 1) (by omega))
            1 t (by omega) i ≠ v) := by
        simp only [havoid]
        exact last_event_in_slice w v (by omega) j
      by_cases hx : wordSlice w 0 (K + 1) (by omega) j = v
      · have hy : wordSlice w j.val (t + r + 1) (by omega) 0 = v := hhead ▸ hx
        by_cases ha : ∀ i : Fin (K + 1), j < i → wordSlice w 0 (K + 1) (by omega) i ≠ v
        · rw [if_pos (And.intro hx ha), if_pos hy, if_pos (hcond.mp ha), hsuffix]
        · simp [hx, hy, ha, mt hcond.mpr ha]
      · have hy : wordSlice w j.val (t + r + 1) (by omega) 0 ≠ v := hhead ▸ hx
        simp [hx, hy]
    _ = wordExpect P π localObservable := wordExpect_slice hP localObservable htr
    _ = _ := wordExpect_at_head P π v _

theorem finitePalm {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Path m r → ℝ) (K : ℕ) :
    π v * (∑ t : Fin (K + 1), phaseExpect P v g t.val) =
      wordExpect P π (fun w : Path m (K + r) =>
        if ∃ j : Fin (K + 1), wordSlice w 0 (K + 1) (by omega) j = v
        then g (pathSuffix K r w)
        else 0) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ j : Fin (K + 1), π v * phaseExpect P v g (K - j.val) := by
      have hrev (j : Fin (K + 1)) : j.rev.val = K - j.val := by
        rw [Fin.val_rev]
        omega
      simpa only [Fin.revPerm_apply, hrev] using
        (Equiv.sum_comp Fin.revPerm (fun j : Fin (K + 1) =>
          π v * phaseExpect P v g j.val)).symm
    _ = _ := by
      simp_rw [← wordExpect_last_visit hP v g]
      rw [← wordExpect_sum]
      apply congrArg (wordExpect P π)
      funext w
      have hsum := sum_last_event
        (fun j : Fin (K + 1) => wordSlice w 0 (K + 1) (by omega) j = v)
        (g (pathSuffix K r w))
      convert hsum using 1 <;> first
        | (apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp_all)
        | (split_ifs <;> simp_all)

theorem finitePalm_le {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m r → ℝ} (hg : ∀ w, 0 ≤ g w) (K : ℕ) :
    π v * (∑ t : Fin (K + 1), phaseExpect P v g t.val) ≤ wordExpect P π g := by
  rw [finitePalm hP v g]
  calc
    _ ≤ wordExpect P π (fun w : Path m (K + r) => g (pathSuffix K r w)) :=
      wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le) (fun w => by split <;> first | rfl | exact hg _)
    _ = wordExpect P π g := wordExpect_slice hP g le_rfl

theorem wordExpect_sum_over {ι : Type*} {m N : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (S : Finset ι) (g : ι → Path m N → ℝ) :
    wordExpect P ρ (fun w => ∑ j ∈ S, g j w) = ∑ j ∈ S, wordExpect P ρ (g j) := by
  unfold wordExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem rootMass_nonneg {m : ℕ} (x y : Fin m) : 0 ≤ rootMass x y := by
  unfold rootMass
  split <;> norm_num

theorem wordExpect_add {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g h : Path m n → ℝ) :
    wordExpect P ρ (fun w => g w + h w) = wordExpect P ρ g + wordExpect P ρ h := by
  simp only [wordExpect, mul_add, Finset.sum_add_distrib]

theorem wordExpect_mul_const {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m n → ℝ) (a : ℝ) :
    wordExpect P ρ (fun w => g w * a) = wordExpect P ρ g * a := by
  simp only [wordExpect, Finset.sum_mul, mul_assoc]

theorem wordExpect_root_one {m n : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1) (x : Fin m) :
    wordExpect P (rootMass x) (fun _ : Path m n => 1) = 1 := by
  rw [wordExpect_one hrow]
  simp [rootMass]

theorem wordExpect_first_step {m n : ℕ} (P : StateKernel m) (x : Fin m) (g : Path m n → ℝ) :
    wordExpect P (rootMass x) (fun w : Path m (n + 1) => g (Fin.tail w)) =
      ∑ y, P x y * wordExpect P (rootMass y) g := by
  rw [wordExpect_root_head, ← wordExpect_root_disintegrate]
  unfold wordExpect
  apply Finset.sum_congr rfl
  intro z _
  rw [Fin.tail_cons, transitionWeight_cons]
  rfl

theorem root_endpoint_probability {m : ℕ} (P : StateKernel m) (x y : Fin m) (n : ℕ) :
    wordExpect P (rootMass x) (fun w : Path m n => if w (Fin.last n) = y then 1 else 0) =
      (P ^ n) x y := by
  induction n generalizing x with
  | zero =>
    rw [wordExpect_length_zero, pow_zero, Matrix.one_apply]
    simp [rootMass, mul_ite, eq_comm]
  | succ n ih =>
    let obs : Path m n → ℝ := fun w => if w (Fin.last n) = y then 1 else 0
    change wordExpect P (rootMass x) (fun w : Path m (n + 1) => obs (Fin.tail w)) = _
    rw [wordExpect_first_step, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => congrArg (P x z * ·) (ih z)

noncomputable def avoidScore {m N : ℕ} (v : Fin m) (w : Fin N → Fin m) : ℝ := by
  classical
  exact if ∀ i, w i ≠ v then 1 else 0

noncomputable def tailMass {m : ℕ} (P : StateKernel m) (v x : Fin m) (n : ℕ) : ℝ :=
  wordExpect P (rootMass x) (fun w : Path m n => avoidScore v w)

theorem avoidScore_nonneg {m N : ℕ} (v : Fin m) (w : Fin N → Fin m) : 0 ≤ avoidScore v w := by
  unfold avoidScore
  split <;> norm_num

theorem avoidScore_le_one {m N : ℕ} (v : Fin m) (w : Fin N → Fin m) : avoidScore v w ≤ 1 := by
  unfold avoidScore
  split <;> norm_num

theorem tailMass_nonneg {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v x : Fin m) (n : ℕ) : 0 ≤ tailMass P v x n :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (pathWeight_nonneg hP (rootMass_nonneg x) w) (avoidScore_nonneg v w)

theorem tailMass_le_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v x : Fin m) (n : ℕ) : tailMass P v x n ≤ 1 := by
  calc
    _ ≤ wordExpect P (rootMass x) (fun _ : Path m n => 1) :=
      wordExpect_mono hP.2.2.1 (rootMass_nonneg x) (avoidScore_le_one v)
    _ = 1 := wordExpect_root_one hP.2.2.2.1 x

theorem avoidScore_split {m a b : ℕ} (v : Fin m) (w : Path m (a + b)) :
    avoidScore v w = avoidScore v (pathPrefix a b w) * avoidScore v (pathSuffix a b w) := by
  classical
  have h : (∀ i, w i ≠ v) ↔ (∀ i, pathPrefix a b w i ≠ v) ∧ (∀ i, pathSuffix a b w i ≠ v) := by
    constructor
    · intro h
      exact ⟨fun i => h ⟨0 + i.val, by have := i.isLt; omega⟩,
        fun i => h ⟨a + i.val, by have := i.isLt; omega⟩⟩
    · rintro ⟨hp, hs⟩ i
      have hi := i.isLt
      by_cases hia : i.val ≤ a
      · let j : Fin (a + 1) := ⟨i.val, by omega⟩
        have he : pathPrefix a b w j = w i := congrArg w (Fin.ext (Nat.zero_add _))
        exact he ▸ hp j
      · let j : Fin (b + 1) := ⟨i.val - a, by omega⟩
        have he : pathSuffix a b w j = w i := congrArg w (Fin.ext (by dsimp [j]; omega))
        exact he ▸ hs j
  unfold avoidScore
  simp only [h]
  split_ifs <;> simp_all

theorem tailMass_add {m : ℕ} (P : StateKernel m) (v x : Fin m) (a b : ℕ) :
    tailMass P v x (a + b) = wordExpect P (rootMass x)
      (fun w : Path m a => avoidScore v w * tailMass P v (w (Fin.last a)) b) := by
  calc
    _ = wordExpect P (rootMass x)
        (fun w => avoidScore v (pathPrefix a b w) * avoidScore v (pathSuffix a b w)) :=
      congrArg (wordExpect P (rootMass x)) (funext (avoidScore_split v))
    _ = _ := wordExpect_split P (rootMass x) (avoidScore v) (avoidScore v)

theorem tailMass_add_le {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v x : Fin m) (a b : ℕ) {c : ℝ} (hc : ∀ y, tailMass P v y b ≤ c) :
    tailMass P v x (a + b) ≤ tailMass P v x a * c := by
  rw [tailMass_add]
  calc
    _ ≤ wordExpect P (rootMass x) (fun w : Path m a => avoidScore v w * c) :=
      wordExpect_mono hP (rootMass_nonneg x) fun w =>
        mul_le_mul_of_nonneg_left (hc (w (Fin.last a))) (avoidScore_nonneg v w)
    _ = _ := wordExpect_mul_const P (rootMass x) (avoidScore v) c

theorem tailMass_antitone {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v x : Fin m) : Antitone (tailMass P v x) := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [mul_one] using tailMass_add_le hP.2.2.1 v x a k (fun y => tailMass_le_one hP v y k)

theorem tailMass_add_endpoint_le_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (n : ℕ) :
    tailMass P v x n + (P ^ n) x v ≤ 1 := by
  rw [← root_endpoint_probability, tailMass, ← wordExpect_add]
  calc
    _ ≤ wordExpect P (rootMass x) (fun _ : Path m n => 1) := by
      apply wordExpect_mono hP.2.2.1 (rootMass_nonneg x)
      intro w
      by_cases hv : w (Fin.last n) = v
      · have ha : ¬ ∀ i, w i ≠ v := fun h => h (Fin.last n) hv
        simp [avoidScore, hv, ha]
      · simpa only [if_neg hv, add_zero] using avoidScore_le_one v w
    _ = 1 := wordExpect_root_one hP.2.2.2.1 x

theorem tailMass_mul_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (B : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : ∀ x, tailMass P v x B ≤ c)
    (x : Fin m) (k : ℕ) : tailMass P v x (k * B) ≤ c^k := by
  induction k with
  | zero => simpa only [zero_mul, pow_zero] using tailMass_le_one hP v x 0
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (tailMass_add_le hP.2.2.1 v x (k * B) B hc).trans (mul_le_mul_of_nonneg_right ih hc₀)

theorem tailMass_geometric {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    ∃ (B : ℕ) (c : ℝ), 0 < B ∧ 0 ≤ c ∧ c < 1 ∧
      ∀ x k, tailMass P v x (k * B) ≤ c^k := by
  classical
  choose k hk using fun x => hP.2.2.2.2.2 x v
  let B := Finset.univ.sup k + 1
  have hB x : k x ≤ B := by
    exact (Finset.le_sup (f := k) (Finset.mem_univ x)).trans (Nat.le_succ _)
  have hB₀ : 0 < B := Nat.succ_pos _
  have ht x : tailMass P v x B < 1 :=
    (tailMass_antitone hP v x (hB x)).trans_lt
      (lt_of_lt_of_le (lt_add_of_pos_right _ (hk x)) (tailMass_add_endpoint_le_one hP v x (k x)))
  let c := Finset.univ.sup' ⟨v, Finset.mem_univ _⟩ (fun x => tailMass P v x B)
  have hc x : tailMass P v x B ≤ c := Finset.le_sup' (fun y => tailMass P v y B) (Finset.mem_univ x)
  have hc₀ : 0 ≤ c := (tailMass_nonneg hP.2.2.1 v v B).trans (hc v)
  have hc₁ : c < 1 := (Finset.sup'_lt_iff ⟨v, Finset.mem_univ _⟩).2 (fun x _ => ht x)
  exact ⟨B, c, hB₀, hc₀, hc₁, tailMass_mul_bound hP v B hc₀ hc⟩

theorem avoidScore_succ {m N : ℕ} (v : Fin m) (w : Fin (N + 1) → Fin m) :
    avoidScore v w = if w 0 = v then 0 else avoidScore v (Fin.tail w) := by
  classical
  unfold avoidScore
  by_cases hx : w 0 = v
  · have ha : ¬ ∀ i, w i ≠ v := fun h => h 0 hx
    rw [if_neg ha, if_pos hx]
  · rw [if_neg hx]
    have hc : (∀ i, w i ≠ v) ↔ ∀ i : Fin N, Fin.tail w i ≠ v :=
      ⟨fun h i => h i.succ, fun h i => Fin.cases hx h i⟩
    by_cases ha : ∀ i : Fin N, Fin.tail w i ≠ v
    · rw [if_pos (hc.mpr ha), if_pos ha]
    · rw [if_neg (mt hc.mp ha), if_neg ha]

theorem tailMass_at_anchor {m : ℕ} (P : StateKernel m) (v : Fin m) (n : ℕ) :
    tailMass P v v n = 0 := by
  rw [tailMass, wordExpect_root_head]
  apply Finset.sum_eq_zero
  intro z _
  simp [avoidScore_succ]

theorem tailMass_zero {m : ℕ} (P : StateKernel m) (v x : Fin m) :
    tailMass P v x 0 = if x = v then 0 else 1 := by
  rw [tailMass, wordExpect_length_zero]
  rw [Finset.sum_eq_single x]
  · simp [rootMass, avoidScore]
  · intro y _ hy
    simp [rootMass, hy]
  · simp

theorem tailMass_succ {m : ℕ} (P : StateKernel m) (v x : Fin m) (n : ℕ) (hx : x ≠ v) :
    tailMass P v x (n + 1) = ∑ y, P x y * tailMass P v y n := by
  unfold tailMass
  rw [← wordExpect_first_step P x (avoidScore v), wordExpect_root_head, wordExpect_root_head]
  apply Finset.sum_congr rfl
  intro z _
  rw [avoidScore_succ, Fin.cons_zero, if_neg hx]

theorem summable_geometric_blocks {B : ℕ} (hB : 0 < B) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    Summable fun n : ℕ => c ^ (n / B) := by
  let : NeZero B := ⟨hB.ne'⟩
  let g : ℕ × Fin B → ℝ := fun p => c ^ p.1
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun p => pow_nonneg hc₀ p.1)).2
    constructor
    · intro i
      exact (hasSum_fintype _).summable
    · simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (summable_geometric_of_lt_one hc₀ hc₁).mul_left (B : ℝ)
  exact (Nat.divModEquiv B).summable_iff.mpr hg

theorem tailMass_summable {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) : Summable (tailMass P v x) := by
  obtain ⟨B, c, hB, hc₀, hc₁, htail⟩ := tailMass_geometric hP v
  apply (summable_geometric_blocks hB hc₀ hc₁).of_nonneg_of_le (tailMass_nonneg hP.2.2.1 v x)
  intro n
  exact (tailMass_antitone hP v x (Nat.div_mul_le_self n B)).trans (htail x (n / B))

abbrev AwayState {m : ℕ} (v : Fin m) := {x : Fin m // x ≠ v}

def killedKernel {m : ℕ} (P : StateKernel m) (v : Fin m) :
    Matrix (AwayState v) (AwayState v) ℝ :=
  fun x y => P x.val y.val

theorem killedKernel_power_nonneg {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v : Fin m) (n : ℕ) (x y : AwayState v) : 0 ≤ ((killedKernel P v)^n) x y := by
  induction n generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP x.val z.val) (ih z y)

theorem killedKernel_row_sum {m : ℕ} (P : StateKernel m) (v : Fin m)
    (n : ℕ) (x : AwayState v) :
    (∑ y, ((killedKernel P v)^n) x y) = tailMass P v x.val n := by
  classical
  induction n generalizing x with
  | zero =>
    simp [tailMass_zero P v x.val, x.property, Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm, tailMass_succ P v x.val n x.property]
    simp only [← Finset.mul_sum, ih, killedKernel]
    have h := Fintype.sum_subtype_add_sum_subtype (fun y : Fin m => y ≠ v)
      (fun y => P x.val y * tailMass P v y n)
    have hzero : (∑ y : {y : Fin m // ¬ y ≠ v}, P x.val y.val * tailMass P v y.val n) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      rw [not_not.mp y.property, tailMass_at_anchor, mul_zero]
    rw [hzero, add_zero] at h
    exact h

noncomputable def hitMean {m : ℕ} (P : StateKernel m) (v x : Fin m) : ℝ :=
  ∑' n : ℕ, tailMass P v x n

noncomputable def maxHitMean {m : ℕ} (P : StateKernel m) (v : Fin m) : ℝ :=
  Finset.univ.sup' ⟨v, Finset.mem_univ _⟩ (hitMean P v)

noncomputable def truncatedHitMean {m : ℕ} (P : StateKernel m) (v x : Fin m) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, tailMass P v x n

noncomputable def truncatedHitSecond {m : ℕ} (P : StateKernel m) (v x : Fin m) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, (2 * (n : ℝ) + 1) * tailMass P v x n

theorem hitMean_le_max {m : ℕ} (P : StateKernel m) (v x : Fin m) :
    hitMean P v x ≤ maxHitMean P v :=
  Finset.le_sup' (hitMean P v) (Finset.mem_univ x)

theorem truncatedHitMean_le_hitMean {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (K : ℕ) :
    truncatedHitMean P v x K ≤ hitMean P v x :=
  (tailMass_summable hP v x).sum_le_tsum _ fun n _ => tailMass_nonneg hP.2.2.1 v x n

theorem hitMean_recurrence {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (hx : x ≠ v) :
    hitMean P v x = 1 + ∑ y, P x y * hitMean P v y := by
  rw [hitMean, (tailMass_summable hP v x).tsum_eq_zero_add, tailMass_zero, if_neg hx]
  congr 1
  simp_rw [tailMass_succ P v x _ hx, Summable.tsum_finsetSum (fun y _ =>
    (tailMass_summable hP v y).mul_left (P x y))]
  exact Finset.sum_congr rfl fun y _ => tsum_mul_left

theorem truncatedHitMean_recurrence {m : ℕ} (P : StateKernel m) (v x : Fin m)
    (K : ℕ) (hx : x ≠ v) :
    truncatedHitMean P v x (K + 1) = 1 + ∑ y, P x y * truncatedHitMean P v y K := by
  unfold truncatedHitMean
  rw [Finset.sum_range_succ', tailMass_zero, if_neg hx, add_comm]
  congr 1
  simp_rw [tailMass_succ P v x _ hx, Finset.mul_sum]
  exact Finset.sum_comm

theorem truncatedHitSecond_recurrence {m : ℕ} (P : StateKernel m) (v x : Fin m)
    (K : ℕ) (hx : x ≠ v) :
    truncatedHitSecond P v x (K + 1) =
      1 + ∑ y, P x y * (truncatedHitSecond P v y K + 2 * truncatedHitMean P v y K) := by
  unfold truncatedHitSecond truncatedHitMean
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, tailMass_zero, if_neg hx]
  rw [add_comm]
  congr 1
  simp_rw [tailMass_succ P v x _ hx, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_succ]
  ring

theorem truncatedHitSecond_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH : ∀ x, hitMean P v x ≤ H)
    (x : Fin m) (K : ℕ) :
    truncatedHitSecond P v x K ≤ (2 * H - 1) * truncatedHitMean P v x K := by
  induction K generalizing x with
  | zero => simp [truncatedHitSecond, truncatedHitMean]
  | succ K ih =>
    by_cases hx : x = v
    · subst x
      simp [truncatedHitSecond, truncatedHitMean, tailMass_at_anchor]
    · rw [truncatedHitMean_recurrence P v x K hx, truncatedHitSecond_recurrence P v x K hx]
      let A := ∑ y, P x y * truncatedHitMean P v y K
      have hA : 1 + A ≤ H := by
        have hHx := hH x
        rw [hitMean_recurrence hP v x hx] at hHx
        exact (add_le_add le_rfl (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (truncatedHitMean_le_hitMean hP v y K) (hP.2.2.1 _ _))).trans
          hHx
      have hsecond :
          (∑ y, P x y * (truncatedHitSecond P v y K + 2 * truncatedHitMean P v y K)) ≤
            (2 * H + 1) * A := by
        dsimp only [A]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        have hi := ih y
        calc
          _ ≤ P x y * ((2 * H - 1) * truncatedHitMean P v y K + 2 * truncatedHitMean P v y K) :=
            mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (hP.2.2.1 _ _)
          _ = _ := by ring
      refine (add_le_add le_rfl hsecond).trans ?_
      change 1 + (2 * H + 1) * A ≤ (2 * H - 1) * (1 + A)
      nlinarith only [hA]

theorem truncatedHitSecond_le_two_sq {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (x : Fin m) (K : ℕ) :
    truncatedHitSecond P v x K ≤ 2 * H^2 := by
  calc
    _ ≤ (2 * H - 1) * truncatedHitMean P v x K := truncatedHitSecond_le hP v hH x K
    _ ≤ (2 * H - 1) * H := mul_le_mul_of_nonneg_left
      ((truncatedHitMean_le_hitMean hP v x K).trans (hH x)) (by linarith only [hH₁])
    _ ≤ 2 * H^2 := by nlinarith only [hH₁]

theorem hitSecond_summable_and_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (x : Fin m) :
    Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * tailMass P v x n) ∧
      (∑' n : ℕ, (2 * (n : ℝ) + 1) * tailMass P v x n) ≤ 2 * H^2 := by
  have h₀ : ∀ n : ℕ, 0 ≤ (2 * (n : ℝ) + 1) * tailMass P v x n :=
    fun n => mul_nonneg (by positivity) (tailMass_nonneg hP.2.2.1 v x n)
  have hu := truncatedHitSecond_le_two_sq hP v hH₁ hH x
  exact ⟨summable_of_sum_range_le h₀ hu, Real.tsum_le_of_sum_range_le h₀ hu⟩

def windowValue {m N : ℕ} (F : Counts m → ℝ) (w : Fin N → Fin m)
    (t n : ℕ) (h : t + n ≤ N) : ℝ :=
  F (occupation (wordSlice w t n h))

noncomputable def shiftEnergy {m : ℕ} (k d : ℕ) (P : StateKernel m) (π : Fin m → ℝ)
    (F : Counts m → ℝ) : ℝ :=
  wordExpect P π (fun w : Path m (k + d) =>
    (windowValue F w d (k + 1) (by omega) - windowValue F w 0 (k + 1) (by omega))^2) / 2

theorem windowEnergy_eq_shiftEnergy {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : Counts m → ℝ) :
    windowEnergy (k + 1) P π F = shiftEnergy k 1 P π F := by
  unfold windowEnergy shiftEnergy wordExpect
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  have h₀ : wordSlice w 0 (k + 1) (by omega) = Fin.init w := by
    funext i
    exact congrArg w (Fin.ext (Nat.zero_add _))
  have h₁ : wordSlice w 1 (k + 1) (by omega) = Fin.tail w := by
    funext i
    exact congrArg w (Fin.ext (Nat.add_comm _ _))
  dsimp only [windowValue]
  rw [h₀, h₁]
  congr 1
  change (F (occupation (Fin.init w)) - F (occupation (Fin.tail w)))^2 =
    (F (occupation (Fin.tail w)) - F (occupation (Fin.init w)))^2
  ring

theorem wordExpect_stationary_one {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : wordExpect P π (fun _ : Path m n => 1) = 1 :=
  (wordExpect_one hP.2.2.2.1 π).trans hP.2.1

theorem wordExpect_const {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ) (a : ℝ) :
    wordExpect P ρ (fun _ : Path m n => a) = wordExpect P ρ (fun _ : Path m n => 1) * a := by
  rw [← wordExpect_mul_const]
  simp only [one_mul]

theorem wordExpect_sub {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g h : Path m n → ℝ) :
    wordExpect P ρ (fun w => g w - h w) = wordExpect P ρ g - wordExpect P ρ h := by
  simp only [wordExpect, mul_sub, Finset.sum_sub_distrib]

theorem wordExpect_single_shift {m k r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Counts m → ℝ) (t : ℕ) (ht : t < r) :
    wordExpect P π (fun w : Path m (k + r) =>
      (windowValue F w (t + 1) (k + 1) (by omega) -
        windowValue F w t (k + 1) (by omega))^2) = 2 * shiftEnergy k 1 P π F := by
  let g : Path m (k + 1) → ℝ := fun w =>
    (windowValue F w 1 (k + 1) (by omega) - windowValue F w 0 (k + 1) (by omega))^2
  have hs := wordExpect_slice hP g (t := t) (N := k + r) (by omega)
  have he : (fun w : Path m (k + r) => g (wordSlice w t (k + 1 + 1) (by omega))) =
      fun w : Path m (k + r) =>
        (windowValue F w (t + 1) (k + 1) (by omega) -
          windowValue F w t (k + 1) (by omega))^2 := by
    funext w
    dsimp only [g, windowValue]
    rw [wordSlice_slice, wordSlice_slice]
    simp only [Nat.add_zero]
  rw [he] at hs
  rw [hs, shiftEnergy]
  change wordExpect P π g = 2 * (wordExpect P π g / 2)
  ring

theorem shiftEnergy_le_square {m k r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Counts m → ℝ) :
    shiftEnergy k r P π F ≤ (r : ℝ)^2 * shiftEnergy k 1 P π F := by
  let H (w : Path m (k + r)) (t : ℕ) : ℝ :=
    if ht : t ≤ r then windowValue F w t (k + 1) (by omega) else 0
  let Δ (t : Fin r) (w : Path m (k + r)) : ℝ := H w (t.val + 1) - H w t.val
  have hs (w : Path m (k + r)) : (∑ t : Fin r, Δ t w) = H w r - H w 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_range_sub (H w) r)
    rw [dif_pos (Finset.mem_range.mp hi)]
  have hc (w : Path m (k + r)) :
      (H w r - H w 0)^2 ≤ (r : ℝ) * ∑ t : Fin r, (Δ t w)^2 := by
    rw [← hs w]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t : Fin r => Δ t w))
  have he (t : Fin r) : wordExpect P π (fun w => (Δ t w)^2) = 2 * shiftEnergy k 1 P π F := by
    have ht := t.isLt
    simpa only [Δ, H, dif_pos (show t.val + 1 ≤ r by omega), dif_pos ht.le] using
      wordExpect_single_shift hP F t.val ht
  change wordExpect P π (fun w : Path m (k + r) =>
    (windowValue F w r (k + 1) (by omega) - windowValue F w 0 (k + 1) (by omega))^2) / 2 ≤
      (r : ℝ)^2 * shiftEnergy k 1 P π F
  apply div_le_iff₀ (show (0 : ℝ) < 2 by norm_num) |>.mpr
  calc
    _ = wordExpect P π (fun w : Path m (k + r) => (H w r - H w 0)^2) := by
      simp only [H, dif_pos le_rfl, dif_pos (Nat.zero_le r)]
    _ ≤ wordExpect P π (fun w : Path m (k + r) => (r : ℝ) * ∑ t : Fin r, (Δ t w)^2) :=
      wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le) hc
    _ = _ := by
      simp_rw [mul_comm (r : ℝ), wordExpect_mul_const, wordExpect_sum, he, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem wordExpect_start_mul {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (g : Path m k → ℝ) (h : Fin m → ℝ) :
    wordExpect P π (fun w => g w * h (w 0)) =
      ∑ x, π x * (wordExpect P (rootMass x) g * h x) := by
  rw [wordExpect_root_disintegrate]
  exact Finset.sum_congr rfl fun x _ => congrArg (π x * ·) (wordExpect_root_mul_head P x g h)

theorem wordExpect_end_mul {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Path m k → ℝ) (h : Fin m → ℝ)
    (hg : ∀ w, g (revWord w) = g w) :
    wordExpect P π (fun w => g w * h (w (Fin.last k))) =
      ∑ x, π x * (wordExpect P (rootMass x) g * h x) := by
  have hr := wordExpect_reverse hP.2.2.2.2.1 (fun w : Path m k => g w * h (w 0))
  have hhead (w : Path m k) : revWord w 0 = w (Fin.last k) := by simp [revWord]
  simp only [hg, hhead] at hr
  rw [hr, wordExpect_start_mul]

theorem wordExpect_endpoint_function {m k : ℕ} (P : StateKernel m) (x : Fin m) (g : Fin m → ℝ) :
    wordExpect P (rootMass x) (fun w : Path m k => g (w (Fin.last k))) =
      ∑ y, (P ^ k) x y * g y := by
  have he : (fun w : Path m k => g (w (Fin.last k))) =
      fun w => ∑ y, (if w (Fin.last k) = y then 1 else 0 : ℝ) * g y := by
    funext w
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [he, wordExpect_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [wordExpect_mul_const, root_endpoint_probability]

theorem wordExpect_endpoint_pair {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f g : Fin m → ℝ) :
    wordExpect P π (fun w : Path m k => f (w 0) * g (w (Fin.last k))) =
      ∑ x, π x * (f x * ∑ y, (P ^ k) x y * g y) := by
  rw [show (fun w : Path m k => f (w 0) * g (w (Fin.last k))) =
    (fun w => g (w (Fin.last k)) * f (w 0)) from funext fun _ => mul_comm _ _,
    wordExpect_start_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [wordExpect_endpoint_function, mul_comm (f x)]

theorem wordExpect_adjacent_blocks {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Path m k → ℝ) (hg : ∀ w, g (revWord w) = g w) :
    wordExpect P π (fun w : Path m (k + (k + 1)) =>
        g (pathPrefix k (k + 1) w) * g (Fin.tail (pathSuffix k (k + 1) w))) =
      ∑ x, π x * (wordExpect P (rootMass x) g *
        ∑ y, P x y * wordExpect P (rootMass y) g) := by
  rw [wordExpect_split P π g (fun u : Path m (k + 1) => g (Fin.tail u))]
  simp_rw [wordExpect_first_step]
  exact wordExpect_end_mul hP g (fun x => ∑ y, P x y * wordExpect P (rootMass y) g) hg

def centeredBlock {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (F : Counts m → ℝ)
    (w : Path m k) : ℝ :=
  F (occupation w) - wordExpect P π (fun u : Path m k => F (occupation u))

theorem centeredBlock_reverse {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (F : Counts m → ℝ)
    (w : Path m k) : centeredBlock P π F (revWord w) = centeredBlock P π F w := by
  unfold centeredBlock
  rw [occupation_reverse]

theorem centeredBlock_mean_zero {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Counts m → ℝ) :
    wordExpect P π (fun w : Path m k => centeredBlock P π F w) = 0 := by
  unfold centeredBlock
  rw [wordExpect_sub, wordExpect_const, wordExpect_stationary_one hP, one_mul, sub_self]

theorem windowVariance_eq_centeredBlock {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Counts m → ℝ) :
    windowVariance (k + 1) P π F =
      wordExpect P π (fun w : Path m k => centeredBlock P π F w ^ 2) := by
  change wordExpect P π (fun w : Path m (k + 1) =>
    (F (occupation (Fin.init w)) -
      wordExpect P π (fun u : Path m (k + 1) => F (occupation (Fin.init u))))^2) = _
  rw [wordExpect_init hP.2.2.2.1 π (fun u : Path m k => F (occupation u))]
  exact wordExpect_init hP.2.2.2.1 π (fun u : Path m k => centeredBlock P π F u ^ 2)

theorem tail_pathSuffix {m k : ℕ} (w : Path m (k + (k + 1))) :
    Fin.tail (pathSuffix k (k + 1) w) = wordSlice w (k + 1) (k + 1) (by omega) := by
  funext i
  apply congrArg w
  apply Fin.ext
  change k + (i.val + 1) = k + 1 + i.val
  omega

theorem adjacentBlock_energy_covariance {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : Counts m → ℝ) :
    let h : Fin m → ℝ := fun x => wordExpect P (rootMass x) (centeredBlock (k := k) P π F)
    shiftEnergy k (k + 1) P π F =
      windowVariance (k + 1) P π F - ∑ x, π x * (h x * ∑ y, P x y * h y) := by
  dsimp only
  let A (w : Path m (k + (k + 1))) := centeredBlock P π F (pathPrefix k (k + 1) w)
  let B (w : Path m (k + (k + 1))) := centeredBlock P π F (Fin.tail (pathSuffix k (k + 1) w))
  have hA : wordExpect P π (fun w => A w ^ 2) = windowVariance (k + 1) P π F := by
    rw [windowVariance_eq_centeredBlock hP F]
    exact wordExpect_prefix hP.2.2.2.1 π (fun u => centeredBlock P π F u ^ 2) (by omega)
  have hB : wordExpect P π (fun w => B w ^ 2) = windowVariance (k + 1) P π F := by
    rw [windowVariance_eq_centeredBlock hP F]
    simp only [B, tail_pathSuffix]
    exact wordExpect_slice hP (fun u => centeredBlock P π F u ^ 2) (by omega)
  have hAB := wordExpect_adjacent_blocks hP (centeredBlock (k := k) P π F)
    (centeredBlock_reverse P π F)
  change wordExpect P π (fun w => A w * B w) = _ at hAB
  calc
    shiftEnergy k (k + 1) P π F = wordExpect P π (fun w => (B w - A w)^2) / 2 := by
      unfold shiftEnergy
      congr 1
      apply congrArg (wordExpect P π)
      funext w
      simp only [A, B, centeredBlock, pathPrefix, tail_pathSuffix, windowValue]
      ring
    _ = (wordExpect P π (fun w => A w ^ 2) + wordExpect P π (fun w => B w ^ 2) -
        2 * wordExpect P π (fun w => A w * B w)) / 2 := by
      have he : (fun w => (B w - A w)^2) =
          fun w => (A w ^ 2 + B w ^ 2) - (A w * B w) * 2 := by
        funext w
        ring
      rw [he, wordExpect_sub, wordExpect_add, wordExpect_mul_const, mul_comm 2]
    _ = _ := by
      rw [hA, hB, hAB]
      ring

open Filter Topology

theorem phaseExpect_nonneg {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m r → ℝ} (hg : ∀ w, 0 ≤ g w) (t : ℕ) :
    0 ≤ phaseExpect P v g t := by
  unfold phaseExpect wordExpect
  apply Finset.sum_nonneg
  intro w _
  apply mul_nonneg (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) w)
  dsimp only
  split <;> first | exact hg _ | exact le_rfl

theorem finitePalm_error_le {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m r → ℝ} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ w, g w ≤ M) (K : ℕ) :
    wordExpect P π g - π v * (∑ t : Fin (K + 1), phaseExpect P v g t.val) ≤
      (∑ x, π x * tailMass P v x K) * M := by
  classical
  rw [finitePalm hP v g]
  have hs : wordExpect P π (fun w : Path m (K + r) => g (pathSuffix K r w)) =
      wordExpect P π g := wordExpect_slice hP g le_rfl
  rw [← hs, ← wordExpect_sub]
  calc
    _ ≤ wordExpect P π
      (fun w : Path m (K + r) => avoidScore v (pathPrefix K r w) * M) := by
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      by_cases hv : ∃ j : Fin (K + 1), wordSlice w 0 (K + 1) (by omega) j = v
      · rw [if_pos hv, sub_self]
        exact mul_nonneg (avoidScore_nonneg v _) hM₀
      · have ha : ∀ j, pathPrefix K r w j ≠ v := fun j hj => hv ⟨j, hj⟩
        simpa only [if_neg hv, sub_zero, avoidScore, if_pos ha, one_mul] using
          hM (pathSuffix K r w)
    _ = wordExpect P π (fun w : Path m K => avoidScore v w * M) :=
      wordExpect_prefix hP.2.2.2.1 π (fun w : Path m K => avoidScore v w * M) (by omega)
    _ = _ := by
      rw [wordExpect_mul_const, wordExpect_root_disintegrate]
      rfl

theorem phaseExpect_summable {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m r → ℝ} (hg : ∀ w, 0 ≤ g w) :
    Summable (phaseExpect P v g) := by
  apply summable_of_sum_range_le (phaseExpect_nonneg hP v hg) (c := wordExpect P π g / π v)
  intro K
  apply (le_div_iff₀ (hP.1 v)).2
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, wordExpect]
    exact Finset.sum_nonneg fun w _ => mul_nonneg
      (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  | succ K =>
    rw [mul_comm, ← Fin.sum_univ_eq_sum_range]
    exact finitePalm_le hP v hg K

theorem palmInversion {m r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m r → ℝ} (hg : ∀ w, 0 ≤ g w) :
    π v * (∑' t : ℕ, phaseExpect P v g t) = wordExpect P π g := by
  let M := ∑ w : Path m r, g w
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun w _ => hg w
  have hM (w : Path m r) : g w ≤ M :=
    Finset.single_le_sum (fun w _ => hg w) (Finset.mem_univ w)
  let A (K : ℕ) := π v * (∑ t : Fin (K + 1), phaseExpect P v g t.val)
  have hA : Tendsto A atTop (𝓝 (π v * ∑' t : ℕ, phaseExpect P v g t)) := by
    simp only [A, Fin.sum_univ_eq_sum_range]
    exact ((phaseExpect_summable hP v hg).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
  have htail : Tendsto (fun K : ℕ => (∑ x, π x * tailMass P v x K) * M) atTop (𝓝 0) := by
    have h : Tendsto (fun K : ℕ => ∑ x, π x * tailMass P v x K) atTop
        (𝓝 (∑ x : Fin m, π x * 0)) :=
      tendsto_finsetSum _ fun x _ => (tailMass_summable hP v x).tendsto_atTop_zero.const_mul _
    simpa only [mul_zero, Finset.sum_const_zero, zero_mul] using h.mul_const M
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' hA tendsto_const_nhds (finitePalm_le hP v hg)
  · have hh := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hA) htail
        (finitePalm_error_le hP v hM₀ hM)
    exact sub_nonpos.mp hh

noncomputable def returnTail {m : ℕ} (P : StateKernel m) (v : Fin m) (k : ℕ) : ℝ :=
  phaseExpect P v (fun _ : Path m 0 => 1) k

noncomputable def returnMean {m : ℕ} (P : StateKernel m) (v : Fin m) : ℝ :=
  ∑' k : ℕ, returnTail P v k

theorem kac_returnMean {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    returnMean P v = (π v)⁻¹ := by
  have h := palmInversion hP v (g := fun _ : Path m 0 => 1) (fun _ => zero_le_one)
  rw [wordExpect_stationary_one hP] at h
  change π v * returnMean P v = 1 at h
  apply mul_left_cancel₀ (hP.1 v).ne'
  rw [h, mul_inv_cancel₀ (hP.1 v).ne']

theorem returnTail_succ {m : ℕ} (P : StateKernel m) (v : Fin m) (k : ℕ) :
    returnTail P v (k + 1) = ∑ y, P v y * tailMass P v y k := by
  unfold returnTail phaseExpect tailMass
  rw [← wordExpect_first_step P v (avoidScore v)]
  apply congrArg (wordExpect P (rootMass v))
  funext w
  have he : wordSlice w 1 (k + 1) (by omega) = Fin.tail w := by
    funext i
    exact congrArg w (Fin.ext (Nat.add_comm 1 i.val))
  simp only [he, avoidScore]

noncomputable def greenKernel {m : ℕ} (P : StateKernel m) (v : Fin m) :
    Matrix (AwayState v) (AwayState v) ℝ :=
  fun x y => ∑' n : ℕ, (killedKernel P v ^ n) x y

theorem killedKernel_power_le_tailMass {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v : Fin m) (n : ℕ) (x y : AwayState v) :
    (killedKernel P v ^ n) x y ≤ tailMass P v x.val n := by
  rw [← killedKernel_row_sum P v n x]
  exact Finset.single_le_sum (fun z _ => killedKernel_power_nonneg hP v n x z) (Finset.mem_univ y)

theorem killedKernel_power_summable {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (x y : AwayState v) :
    Summable (fun n : ℕ => (killedKernel P v ^ n) x y) :=
  (tailMass_summable hP v x.val).of_nonneg_of_le
    (fun n => killedKernel_power_nonneg hP.2.2.1 v n x y)
    (fun n => killedKernel_power_le_tailMass hP.2.2.1 v n x y)

theorem greenKernel_nonneg {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v : Fin m) (x y : AwayState v) : 0 ≤ greenKernel P v x y :=
  tsum_nonneg fun n => killedKernel_power_nonneg hP v n x y

theorem greenKernel_recurrence {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (x y : AwayState v) :
    greenKernel P v x y = (1 : Matrix (AwayState v) (AwayState v) ℝ) x y +
      ∑ z, killedKernel P v x z * greenKernel P v z y := by
  change (∑' n : ℕ, (killedKernel P v ^ n) x y) = _
  rw [(killedKernel_power_summable hP v x y).tsum_eq_zero_add, pow_zero]
  congr 1
  simp_rw [pow_succ', Matrix.mul_apply]
  rw [Summable.tsum_finsetSum (fun z _ =>
    (killedKernel_power_summable hP v z y).mul_left (killedKernel P v x z))]
  exact Finset.sum_congr rfl fun z _ => tsum_mul_left

theorem greenKernel_left_inverse {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    (1 - killedKernel P v) * greenKernel P v = 1 := by
  rw [sub_mul, one_mul]
  ext x y
  rw [Matrix.sub_apply, Matrix.mul_apply, greenKernel_recurrence hP v x y, add_sub_cancel_right]

theorem greenKernel_eq_inv {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    greenKernel P v = (1 - killedKernel P v)⁻¹ :=
  (Matrix.inv_eq_right_inv (greenKernel_left_inverse hP v)).symm

theorem hitMean_eq_greenKernel_row {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (x : AwayState v) :
    hitMean P v x.val = ∑ y, greenKernel P v x y := by
  unfold hitMean greenKernel
  simp_rw [← killedKernel_row_sum P v _ x]
  exact Summable.tsum_finsetSum (fun y _ => killedKernel_power_summable hP v x y)

theorem greenKernel_le_diagonal {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (x y : AwayState v) :
    greenKernel P v x y ≤ greenKernel P v y y := by
  let G := greenKernel P v
  let M : ℝ := ∑ z, G z y
  have hG : ∀ z, 0 ≤ G z y := fun z => greenKernel_nonneg hP.2.2.1 v z y
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun z _ => hG z
  have hbound (n : ℕ) (z : AwayState v) :
      G z y ≤ G y y + M * tailMass P v z.val n := by
    induction n generalizing z with
    | zero =>
      have hM : G z y ≤ M := Finset.single_le_sum (fun q _ => hG q) (Finset.mem_univ z)
      rw [tailMass_zero, if_neg z.property, mul_one]
      exact hM.trans (le_add_of_nonneg_left (hG y))
    | succ n ih =>
      by_cases hzy : z = y
      · subst z
        exact le_add_of_nonneg_right (mul_nonneg hM₀ (tailMass_nonneg hP.2.2.1 v y.val _))
      · have hrow : ∑ q, killedKernel P v z q ≤ 1 := by
          have hs := killedKernel_row_sum P v 1 z
          rw [pow_one] at hs
          rw [hs]
          exact tailMass_le_one hP v z.val 1
        have he : ∑ q, killedKernel P v z q * tailMass P v q.val n =
            tailMass P v z.val (n + 1) := by
          simp_rw [← killedKernel_row_sum P v n]
          rw [← killedKernel_row_sum P v (n + 1), pow_succ']
          simp only [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
        calc
          G z y = ∑ q, killedKernel P v z q * G q y := by
            change greenKernel P v z y = _
            rw [greenKernel_recurrence hP v z y, Matrix.one_apply, if_neg hzy, zero_add]
          _ ≤ ∑ q, killedKernel P v z q * (G y y + M * tailMass P v q.val n) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih q) (hP.2.2.1 _ _)
          _ = (∑ q, killedKernel P v z q) * G y y + M * tailMass P v z.val (n + 1) := by
            simp only [mul_add, Finset.sum_add_distrib]
            rw [Finset.sum_mul, ← he, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun q _ => mul_left_comm _ M _
          _ ≤ _ := add_le_add
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrow (hG y)) le_rfl
  have ht : Tendsto (fun n => G y y + M * tailMass P v x.val n) atTop (𝓝 (G y y)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tailMass_summable hP v x.val).tendsto_atTop_zero.const_mul M)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => hbound n x

theorem hitMean_le_green_trace {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) :
    hitMean P v x ≤ Matrix.trace (greenKernel P v) := by
  by_cases hx : x = v
  · subst x
    simp only [hitMean, tailMass_at_anchor, tsum_zero, Matrix.trace]
    exact Finset.sum_nonneg fun y _ => greenKernel_nonneg hP.2.2.1 v y y
  · rw [hitMean_eq_greenKernel_row hP v ⟨x, hx⟩]
    exact Finset.sum_le_sum fun y _ => greenKernel_le_diagonal hP v ⟨x, hx⟩ y

theorem maxHitMean_le_green_trace {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    maxHitMean P v ≤ Matrix.trace (greenKernel P v) :=
  Finset.sup'_le _ _ (fun x _ => hitMean_le_green_trace hP v x)

noncomputable def heavyAnchors {m : ℕ} (π : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun v => 1 ≤ 2 * (m : ℝ) * π v)

noncomputable def heavyMass {m : ℕ} (π : Fin m → ℝ) : ℝ :=
  ∑ v ∈ heavyAnchors π, π v

noncomputable def anchorMass {m : ℕ} (π : Fin m → ℝ) (v : Fin m) : ℝ :=
  π v / heavyMass π

theorem mem_heavyAnchors {m : ℕ} (π : Fin m → ℝ) (v : Fin m) :
    v ∈ heavyAnchors π ↔ 1 ≤ 2 * (m : ℝ) * π v := by
  classical
  simp [heavyAnchors]

theorem half_lt_heavyMass {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : 1 / 2 < heavyMass π := by
  classical
  let B := Finset.univ.filter (fun v : Fin m => ¬ 1 ≤ 2 * (m : ℝ) * π v)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hden : 0 < 2 * (m : ℝ) := mul_pos (by norm_num) hm₀
  have hsplit : heavyMass π + ∑ v ∈ B, π v = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 1 ≤ 2 * (m : ℝ) * π v) π
    simpa only [heavyMass, heavyAnchors, B, hP.2.1] using h
  have hlight : ∑ v ∈ B, π v < 1 / 2 := by
    by_cases hB : B.Nonempty
    · calc
        (∑ v ∈ B, π v) < ∑ _v ∈ B, 1 / (2 * (m : ℝ)) := by
          apply Finset.sum_lt_sum_of_nonempty hB
          intro v hv
          have hv' : 2 * (m : ℝ) * π v < 1 :=
            lt_of_not_ge (Finset.mem_filter.mp hv).2
          apply (lt_div_iff₀ hden).2
          simpa only [mul_comm (π v)] using hv'
        _ = (B.card : ℝ) * (1 / (2 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg zero_le_one hden.le)
          exact_mod_cast (B.card_le_univ.trans_eq (Fintype.card_fin m))
        _ = 1 / 2 := by field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
      norm_num
  linarith only [hsplit, hlight]

theorem anchorMass_nonneg {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) : 0 ≤ anchorMass π v :=
  div_nonneg (hP.1 v).le ((by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_heavyMass hm hP)).le

theorem sum_anchorMass {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : (∑ v ∈ heavyAnchors π, anchorMass π v) = 1 := by
  unfold anchorMass
  rw [← Finset.sum_div]
  change heavyMass π / heavyMass π = 1
  exact div_self ((by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_heavyMass hm hP)).ne'

theorem one_le_maxHitMean {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) : 1 ≤ maxHitMean P v := by
  let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨x, hx⟩ := exists_ne v
  have h := (truncatedHitMean_le_hitMean hP v x 1).trans (hitMean_le_max P v x)
  simpa [truncatedHitMean, tailMass_zero, hx] using h

theorem heavy_hitMean_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {v : Fin m} (hv : v ∈ heavyAnchors π)
    (hγ : 0 < baseGap P π)
    (htrace : Matrix.trace ((1 - killedKernel P v)⁻¹) ≤
      ((π v)⁻¹ + (m : ℝ) - 2) / baseGap P π) :
    maxHitMean P v ≤ 3 * (m : ℝ) / baseGap P π := by
  have hπ' : (π v)⁻¹ ≤ 2 * (m : ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ (hP.1 v)).2 ((mem_heavyAnchors π v).mp hv)
  calc
    _ ≤ Matrix.trace (greenKernel P v) := maxHitMean_le_green_trace hP v
    _ ≤ ((π v)⁻¹ + (m : ℝ) - 2) / baseGap P π := by simpa only [greenKernel_eq_inv hP v] using htrace
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hπ']) hγ.le

noncomputable def firstHitScore {m n : ℕ} (v : Fin m) (w : Path m n) : ℝ := by
  classical
  exact if (∀ i : Fin n, Fin.init w i ≠ v) ∧ w (Fin.last n) = v then 1 else 0

noncomputable def hitMass {m : ℕ} (P : StateKernel m) (v x : Fin m) (n : ℕ) : ℝ :=
  wordExpect P (rootMass x) (fun w : Path m n => firstHitScore v w)

theorem firstHitScore_nonneg {m n : ℕ} (v : Fin m) (w : Path m n) : 0 ≤ firstHitScore v w := by
  unfold firstHitScore
  split <;> norm_num

theorem hitMass_nonneg {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v x : Fin m) (n : ℕ) : 0 ≤ hitMass P v x n :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (pathWeight_nonneg hP (rootMass_nonneg x) w) (firstHitScore_nonneg v w)

theorem avoidScore_init_decompose {m n : ℕ} (v : Fin m) (w : Path m n) :
    avoidScore v (Fin.init w) = firstHitScore v w + avoidScore v w := by
  classical
  have hs : (∀ i, w i ≠ v) ↔ (∀ i : Fin n, Fin.init w i ≠ v) ∧ w (Fin.last n) ≠ v :=
    Fin.forall_fin_succ'
  unfold avoidScore firstHitScore
  by_cases h : ∀ i : Fin n, Fin.init w i ≠ v
  · by_cases hlast : w (Fin.last n) = v
    · rw [if_pos h, if_pos ⟨h, hlast⟩, if_neg (mt hs.mp fun ht => ht.2 hlast), add_zero]
    · rw [if_pos h, if_neg (fun ht => hlast ht.2), if_pos (hs.mpr ⟨h, hlast⟩), zero_add]
  · rw [if_neg h, if_neg (fun ht => h ht.1), if_neg (mt hs.mp fun ht => h ht.1), zero_add]

theorem hitMass_zero {m : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1) (v x : Fin m) :
    hitMass P v x 0 = 1 - tailMass P v x 0 := by
  apply eq_sub_of_add_eq
  rw [hitMass, tailMass, ← wordExpect_add]
  have h (w : Path m 0) : 1 = firstHitScore v w + avoidScore v w := by
    have ha : avoidScore v (Fin.init w) = 1 := by simp [avoidScore]
    exact ha ▸ avoidScore_init_decompose v w
  simp only [← h, wordExpect_root_one hrow x]

theorem hitMass_succ {m : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1)
    (v x : Fin m) (n : ℕ) :
    hitMass P v x (n + 1) = tailMass P v x n - tailMass P v x (n + 1) := by
  apply eq_sub_of_add_eq
  change wordExpect P (rootMass x) (firstHitScore (n := n + 1) v) +
    wordExpect P (rootMass x) (avoidScore (N := n + 1 + 1) v) = tailMass P v x n
  rw [← wordExpect_add]
  simp only [← avoidScore_init_decompose]
  exact wordExpect_init hrow (rootMass x) (avoidScore v)

theorem hitMass_sum_succ {m : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1)
    (v x : Fin m) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), hitMass P v x k) = 1 - tailMass P v x n := by
  induction n with
  | zero => simpa using hitMass_zero hrow v x
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hitMass_succ hrow]
    ring

theorem hitMass_hasSum {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) : HasSum (hitMass P v x) 1 := by
  have hs : Summable (hitMass P v x) := by
    apply summable_of_sum_range_le (hitMass_nonneg hP.2.2.1 v x) (c := 1)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [hitMass_sum_succ hP.2.2.2.1]
      exact sub_le_self _ (tailMass_nonneg hP.2.2.1 v x n)
  have ht : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), hitMass P v x k) atTop (𝓝 1) := by
    simp_rw [hitMass_sum_succ hP.2.2.2.1]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tailMass_summable hP v x).tendsto_atTop_zero
  have he := tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ht
  exact he ▸ hs.hasSum

theorem truncatedHitMean_eq_hitMass {m : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v x : Fin m) (K : ℕ) :
    truncatedHitMean P v x K =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) * hitMass P v x k) + (K : ℝ) * tailMass P v x K := by
  induction K with
  | zero => simp [truncatedHitMean]
  | succ K ih =>
    unfold truncatedHitMean at ⊢
    rw [Finset.sum_range_succ]
    change truncatedHitMean P v x K + tailMass P v x K = _
    rw [ih, Finset.sum_range_succ (fun k => (k : ℝ) * hitMass P v x k) (K + 1),
      hitMass_succ hrow, Nat.cast_succ]
    ring

theorem truncatedHitSecond_eq_hitMass {m : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v x : Fin m) (K : ℕ) :
    truncatedHitSecond P v x K =
      (∑ k ∈ Finset.range (K + 1), (k : ℝ)^2 * hitMass P v x k) + (K : ℝ)^2 * tailMass P v x K := by
  induction K with
  | zero => simp [truncatedHitSecond]
  | succ K ih =>
    unfold truncatedHitSecond at ⊢
    rw [Finset.sum_range_succ]
    change truncatedHitSecond P v x K + (2 * (K : ℝ) + 1) * tailMass P v x K = _
    rw [ih, Finset.sum_range_succ (fun k => (k : ℝ)^2 * hitMass P v x k) (K + 1),
      hitMass_succ hrow, Nat.cast_succ]
    ring

theorem hitMass_second_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (x : Fin m) :
    Summable (fun k : ℕ => (k : ℝ)^2 * hitMass P v x k) ∧
      (∑' k : ℕ, (k : ℝ)^2 * hitMass P v x k) ≤ 2 * H^2 := by
  have hnonneg (k : ℕ) : 0 ≤ (k : ℝ)^2 * hitMass P v x k :=
    mul_nonneg (sq_nonneg _) (hitMass_nonneg hP.2.2.1 v x k)
  have hbound (K : ℕ) : (∑ k ∈ Finset.range K, (k : ℝ)^2 * hitMass P v x k) ≤ 2 * H^2 := by
    cases K with
    | zero => simp [sq_nonneg]
    | succ K =>
      have h := truncatedHitSecond_le_two_sq hP v hH₁ hH x K
      rw [truncatedHitSecond_eq_hitMass hP.2.2.2.1] at h
      exact (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg (K : ℝ)) (tailMass_nonneg hP.2.2.1 v x K))).trans h
  exact ⟨summable_of_sum_range_le hnonneg hbound, Real.tsum_le_of_sum_range_le hnonneg hbound⟩

theorem hitMass_first_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) :
    Summable (fun k : ℕ => (k : ℝ) * hitMass P v x k) ∧
      (∑' k : ℕ, (k : ℝ) * hitMass P v x k) ≤ hitMean P v x := by
  have hnonneg (k : ℕ) : 0 ≤ (k : ℝ) * hitMass P v x k :=
    mul_nonneg (Nat.cast_nonneg k) (hitMass_nonneg hP.2.2.1 v x k)
  have hbound (K : ℕ) : (∑ k ∈ Finset.range K, (k : ℝ) * hitMass P v x k) ≤ hitMean P v x := by
    cases K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact tsum_nonneg fun n => tailMass_nonneg hP.2.2.1 v x n
    | succ K =>
      have h := truncatedHitMean_le_hitMean hP v x K
      rw [truncatedHitMean_eq_hitMass hP.2.2.2.1] at h
      exact (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg K) (tailMass_nonneg hP.2.2.1 v x K))).trans h
  exact ⟨summable_of_sum_range_le hnonneg hbound, Real.tsum_le_of_sum_range_le hnonneg hbound⟩

noncomputable def returnMass {m : ℕ} (P : StateKernel m) (v : Fin m) : ℕ → ℝ
  | 0 => 0
  | n + 1 => wordExpect P (rootMass v) (fun w : Path m (n + 1) =>
    firstHitScore v (Fin.tail w))

theorem returnMass_succ {m : ℕ} (P : StateKernel m) (v : Fin m) (n : ℕ) :
    returnMass P v (n + 1) = ∑ y, P v y * hitMass P v y n :=
  wordExpect_first_step P v (firstHitScore v)

theorem returnMass_hasSum {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) : HasSum (returnMass P v) 1 := by
  have hs : HasSum (fun n : ℕ => returnMass P v (n + 1)) (∑ y, P v y * 1) := by
    simp_rw [returnMass_succ]
    exact hasSum_sum fun y _ => (hitMass_hasSum hP v y).mul_left (P v y)
  simp only [mul_one, hP.2.2.2.1] at hs
  have h := hs.sum_range_add (f := returnMass P v) (k := 1)
  simpa [returnMass] using h

theorem wordSlice_offset_eq {m N : ℕ} (w : Fin N → Fin m) {a b k : ℕ}
    (hab : a = b) (ha : a + k ≤ N) (hb : b + k ≤ N) :
    wordSlice w a k ha = wordSlice w b k hb := by
  subst b
  rfl

theorem wordExpect_split_at_firstHit {m a b : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (v : Fin m) (g : Path m a → ℝ) (h : Path m b → ℝ) :
    wordExpect P ρ (fun w => (firstHitScore v (pathPrefix a b w) * g (pathPrefix a b w)) *
      h (pathSuffix a b w)) =
    wordExpect P ρ (fun u => firstHitScore v u * g u) * wordExpect P (rootMass v) h := by
  rw [wordExpect_split P ρ (fun u => firstHitScore v u * g u) h, ← wordExpect_mul_const]
  apply congrArg (wordExpect P ρ)
  funext u
  unfold firstHitScore
  split
  · rename_i hu
    rw [hu.2]
  · rw [zero_mul, zero_mul, zero_mul]

theorem sum_window_firstHitScore {m n : ℕ} (v : Fin m) (w : Fin n → Fin m) :
    (∑ t : Fin n, firstHitScore v (wordSlice w 0 (t.val + 1) (by have := t.isLt; omega))) =
      1 - avoidScore v w := by
  induction n with
  | zero => simp [avoidScore]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ t : Fin n, firstHitScore v
        (wordSlice (Fin.init w) 0 (t.val + 1) (by have := t.isLt; omega))) +
      firstHitScore v (wordSlice w 0 (n + 1) (by omega)) = _
    rw [ih, wordSlice_zero_self]
    linarith only [avoidScore_init_decompose v w]

theorem wordExpect_split_firstHit_value {m a b : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (v : Fin m) (h : Path m b → ℝ) :
    wordExpect P ρ (fun w => firstHitScore v (pathPrefix a b w) * h (pathSuffix a b w)) =
      wordExpect P ρ (firstHitScore (n := a) v) * wordExpect P (rootMass v) h := by
  simpa only [mul_one] using wordExpect_split_at_firstHit P ρ v (fun _ : Path m a => 1) h

def rootedCountMean {m : ℕ} (P : StateKernel m) (v : Fin m) (k : ℕ) (F : Counts m → ℝ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m k => F (occupation w))

def rootedCountVariance {m : ℕ} (P : StateKernel m) (v : Fin m) (k : ℕ) (F : Counts m → ℝ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m k => (F (occupation w) - rootedCountMean P v k F)^2)

theorem rootedCountVariance_nonneg {m : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y)
    (v : Fin m) (k : ℕ) (F : Counts m → ℝ) : 0 ≤ rootedCountVariance P v k F :=
  Finset.sum_nonneg fun w _ => mul_nonneg
    (pathWeight_nonneg hP (rootMass_nonneg v) w) (sq_nonneg _)

theorem first_hit_rooted_count_law {m t k N : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (ht : t + k ≤ N) (v : Fin m) (F : Counts m → ℝ) (φ : ℝ → ℝ) :
    wordExpect P π (fun w : Path m N =>
      firstHitScore v (wordSlice w 0 (t + 1) (by omega)) *
        φ (windowValue F w t (k + 1) (by omega))) =
      wordExpect P π (fun u : Path m t => firstHitScore v u) *
        wordExpect P (rootMass v) (fun u : Path m k => φ (F (occupation u))) := by
  let g : Path m (t + k) → ℝ := fun u =>
    firstHitScore v (pathPrefix t k u) *
      φ (windowValue F u t (k + 1) (by omega))
  calc
    _ = wordExpect P π (fun w : Path m N => g (wordSlice w 0 (t + k + 1) (by omega))) := by
      apply congrArg (wordExpect P π)
      funext w
      simp only [g, pathPrefix, windowValue, wordSlice_slice]
      rw [wordSlice_offset_eq w (Nat.zero_add 0) (by omega) (by omega),
        wordSlice_offset_eq w (Nat.zero_add t) (by omega) (by omega)]
    _ = wordExpect P π g := wordExpect_prefix hP.2.2.2.1 π g ht
    _ = _ := wordExpect_split_firstHit_value P π v (fun u => φ (F (occupation u)))

theorem first_hit_transport_multiplicity {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (K q : ℕ) :
    (∑ s ∈ Finset.range K, ((s : ℝ) + q) * tailMass P v x s) ≤ (q : ℝ) * H + H^2 := by
  have hmean := (truncatedHitMean_le_hitMean hP v x K).trans (hH x)
  have hsecond := truncatedHitSecond_le_two_sq hP v hH₁ hH x K
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hmeanq := mul_le_mul_of_nonneg_left hmean hq
  have hweighted : (∑ s ∈ Finset.range K, ((s : ℝ) + q) * tailMass P v x s) ≤
      (q : ℝ) * truncatedHitMean P v x K + truncatedHitSecond P v x K / 2 := by
    unfold truncatedHitMean truncatedHitSecond
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    have hs := tailMass_nonneg hP.2.2.1 v x s
    linarith only [hs]
  linarith only [hweighted, hmeanq, hsecond]

theorem sum_time_shift_triangle (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range n, ∑ s ∈ Finset.range t, f t s) =
      ∑ q ∈ Finset.Ico 1 n, ∑ s ∈ Finset.range (n - q), f (s + q) s := by
  classical
  rw [Finset.sum_sigma' (Finset.range n) (fun t => Finset.range t) f,
    Finset.sum_sigma' (Finset.Ico 1 n) (fun q => Finset.range (n - q)) (fun q s => f (s + q) s)]
  refine Finset.sum_bij (fun ⟨t, s⟩ _ => ⟨t - s, s⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t, s⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hs ⊢
    omega
  · rintro ⟨t, s⟩ hs ⟨t', s'⟩ hs' he
    simp only [Finset.mem_sigma, Finset.mem_range] at hs hs'
    have ht := congrArg Sigma.fst he
    have hst := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.2) he
    change t - s = t' - s' at ht
    change s = s' at hst
    congr; omega
  · rintro ⟨q, s⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hs
    refine ⟨⟨s + q, s⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · have he : s + q - s = q := by omega
      exact congrArg (fun a : ℕ => (⟨a, s⟩ : Sigma (fun _ : ℕ => ℕ))) he
  · rintro ⟨t, s⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    change f t s = f (s + (t - s)) s
    congr 1
    omega

theorem wordSlice_append {m N : ℕ} (w : Fin N → Fin m) (t a b : ℕ)
    (h : t + a + b ≤ N) :
    Fin.append (wordSlice w t a (by omega)) (wordSlice w (t + a) b h) =
      wordSlice w t (a + b) (by omega) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    exact congrArg w (Fin.ext (Nat.add_assoc _ _ _))

theorem occupation_append {m a b : ℕ} (u : Fin a → Fin m) (z : Fin b → Fin m) :
    occupation (Fin.append u z) = occupation u + occupation z := by
  funext v
  simp only [occupation, Pi.add_apply, Finset.card_filter, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

theorem occupation_eq_count_ofFn {m N : ℕ} (w : Fin N → Fin m) (v : Fin m) :
    occupation w v = (List.ofFn w).count v := by
  induction N with
  | zero => simp [occupation]
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons]
    simp only [occupation, Finset.card_filter, Fin.sum_univ_succ]
    have he := ih (Fin.tail w)
    simp only [occupation, Finset.card_filter] at he
    change _ = (List.ofFn (Fin.tail w)).count v + _
    rw [← he]
    simp only [beq_iff_eq]
    exact add_comm _ _

theorem firstHitScore_append {m s q : ℕ} (v : Fin m) (u : Fin s → Fin m) (z : Path m q) :
    firstHitScore (n := s + q) v (Fin.append (m := s) (n := q + 1) u z) = avoidScore v u * firstHitScore v z := by
  have hl : (Fin.append (m := s) (n := q + 1) u z) (Fin.last (s + q)) = z (Fin.last q) :=
    Fin.append_right u z (Fin.last q)
  have hi : Fin.init (n := s + q) (Fin.append (m := s) (n := q + 1) u z) = Fin.append u (Fin.init z) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      change Fin.append (m := s) (n := q + 1) u z ((Fin.castAdd q j).castSucc) = u j
      change Fin.append (m := s) (n := q + 1) u z (Fin.castAdd (q + 1) j) = u j
      exact Fin.append_left u z j
    · rw [Fin.append_right]
      change Fin.append (m := s) (n := q + 1) u z ((Fin.natAdd s j).castSucc) = z j.castSucc
      change Fin.append (m := s) (n := q + 1) u z (Fin.natAdd s j.castSucc) = z j.castSucc
      exact Fin.append_right u z j.castSucc
  have hfull : (∀ i, Fin.init (n := s + q) (Fin.append (m := s) (n := q + 1) u z) i ≠ v) ↔
      (∀ i, u i ≠ v) ∧ (∀ i, Fin.init z i ≠ v) := by
    rw [hi, Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
  unfold firstHitScore avoidScore
  simp only [hfull, hl, and_assoc]
  by_cases ha : ∀ i, u i ≠ v <;> simp [ha]

theorem avoidScore_reverse {m N : ℕ} (v : Fin m) (w : Fin N → Fin m) :
    avoidScore v (revWord w) = avoidScore v w := by
  have h : (∀ i, revWord w i ≠ v) ↔ (∀ i, w i ≠ v) := by
    constructor
    · intro h i
      simpa only [revWord, Function.comp_apply, Fin.rev_rev] using h i.rev
    · intro h i
      exact h i.rev
  simp only [avoidScore, h]

theorem init_revWord {m s : ℕ} (w : Path m s) :
    Fin.init (revWord w) = revWord (Fin.tail w) := by
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  have := i.isLt
  omega

theorem root_avoid_tail_eq_tailMass {m s : ℕ} (P : StateKernel m) (v x : Fin m) (hx : x ≠ v) :
    wordExpect P (rootMass x) (fun w : Path m s => avoidScore v (Fin.tail w)) =
      tailMass P v x s := by
  unfold tailMass
  rw [wordExpect_root_head, wordExpect_root_head]
  apply Finset.sum_congr rfl
  intro w _
  rw [avoidScore_succ v (Fin.cons x w), Fin.cons_zero, if_neg hx]

theorem wordExpect_root_firstHit_zero {m q n : ℕ} (P : StateKernel m) (v : Fin m)
    (hq : 0 < q) (hqn : q ≤ n) (g : Path m n → ℝ) :
    wordExpect P (rootMass v) (fun w : Path m n =>
      firstHitScore v (wordSlice w 0 (q + 1) (by omega)) * g w) = 0 := by
  rw [wordExpect_root_head]
  apply Finset.sum_eq_zero
  intro w _
  have havoid : ¬ ∀ i : Fin q, Fin.init (wordSlice (Fin.cons v w) 0 (q + 1) (by omega)) i ≠ v := by
    intro h
    let i : Fin q := ⟨0, hq⟩
    exact h i rfl
  have hf : firstHitScore v (wordSlice (Fin.cons v w) 0 (q + 1) (by omega)) = 0 := by
    unfold firstHitScore
    exact if_neg (fun h => havoid h.1)
  rw [hf, zero_mul, mul_zero]

theorem tail_revWord {m s : ℕ} (w : Path m s) :
    Fin.tail (revWord w) = revWord (Fin.init w) := by
  funext i
  apply congrArg w
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  have := i.isLt
  omega

theorem firstHitScore_prefix_split {m s q n : ℕ} (hqn : q ≤ n)
    (v : Fin m) (w : Path m (s + n)) :
    firstHitScore v (wordSlice w 0 (s + q + 1) (by omega)) =
      avoidScore v (Fin.init (pathPrefix s n w)) *
        firstHitScore v (wordSlice (pathSuffix s n w) 0 (q + 1) (by omega)) := by
  have hpre : Fin.init (pathPrefix s n w) = wordSlice w 0 s (by omega) := rfl
  have hpost : wordSlice (pathSuffix s n w) 0 (q + 1) (by omega) =
      wordSlice w s (q + 1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    change s + (0 + i.val) = s + i.val
    omega
  have hcat : Fin.append (wordSlice w 0 s (by omega)) (wordSlice w s (q + 1) (by omega)) =
      wordSlice w 0 (s + q + 1) (by omega) := by
    have h := wordSlice_append w 0 s (q + 1) (by omega)
    rw [wordSlice_offset_eq w (Nat.zero_add s) (by omega) (by omega)] at h
    exact h
  rw [hpre, hpost, ← hcat, firstHitScore_append]

theorem marked_firstHit_law {m s q n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hq : 0 < q) (hqn : q ≤ n)
    (v : Fin m) (g : Path m n → ℝ) :
    wordExpect P π (fun w : Path m (s + n) =>
      firstHitScore v (wordSlice w 0 (s + q + 1) (by omega)) * g (pathSuffix s n w)) =
      ∑ x, π x * (tailMass P v x s * wordExpect P (rootMass x)
        (fun w : Path m n => firstHitScore v (wordSlice w 0 (q + 1) (by omega)) * g w)) := by
  let localObservable : Path m n → ℝ := fun w =>
    firstHitScore v (wordSlice w 0 (q + 1) (by omega)) * g w
  calc
    _ = wordExpect P π (fun w : Path m (s + n) =>
        avoidScore v (Fin.tail (revWord (pathPrefix s n w))) * localObservable (pathSuffix s n w)) := by
      apply congrArg (wordExpect P π)
      funext w
      rw [firstHitScore_prefix_split hqn, tail_revWord, avoidScore_reverse]
      unfold localObservable
      ring
    _ = ∑ x, π x * (wordExpect P (rootMass x) (fun w : Path m s => avoidScore v (Fin.tail w)) *
        wordExpect P (rootMass x) localObservable) :=
      wordExpect_split_reverse hP (fun w : Path m s => avoidScore v (Fin.tail w)) localObservable
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = v
      · subst x
        have hzero : wordExpect P (rootMass v) localObservable = 0 :=
          wordExpect_root_firstHit_zero P v hq hqn g
        simp only [hzero, mul_zero, localObservable]
      · rw [root_avoid_tail_eq_tailMass P v x hx]

theorem first_hit_scores_sum_le_one {m n : ℕ} (v : Fin m) (w : Path m n) :
    (∑ q : Fin (n + 1), firstHitScore v
      (wordSlice w 0 (q.val + 1) (by have := q.isLt; omega))) ≤ 1 := by
  rw [sum_window_firstHitScore]
  exact sub_le_self _ (avoidScore_nonneg v w)

noncomputable def firstHitReward {m n : ℕ} (P : StateKernel m) (v x : Fin m) (g : Path m n → ℝ)
    (q : Fin (n + 1)) : ℝ :=
  wordExpect P (rootMass x) (fun w : Path m n =>
    firstHitScore v (wordSlice w 0 (q.val + 1) (by have := q.isLt; omega)) * g w)

theorem firstHitReward_nonneg {m n : ℕ} {P : StateKernel m}
    (hP : ∀ x y, 0 ≤ P x y) (v x : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w)
    (q : Fin (n + 1)) : 0 ≤ firstHitReward P v x g q :=
  Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP (rootMass_nonneg x) w)
    (mul_nonneg (firstHitScore_nonneg v _) (hg w))

theorem firstHitReward_sum_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    (∑ q : Fin (n + 1), ∑ x, π x * firstHitReward P v x g q) ≤ wordExpect P π g := by
  unfold firstHitReward
  simp_rw [← wordExpect_root_disintegrate]
  rw [← wordExpect_sum]
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  rw [← Finset.sum_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (first_hit_scores_sum_le_one v w) (hg w)

theorem firstHitReward_weighted_sum_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) (K : Fin (n + 1) → ℕ) :
    (∑ q : Fin (n + 1), ∑ s ∈ Finset.range (K q), ((s : ℝ) + q.val) *
      ∑ x, π x * (tailMass P v x s * firstHitReward P v x g q)) ≤
      ((n : ℝ) * H + H^2) * wordExpect P π g := by
  let C := (n : ℝ) * H + H^2
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hC₀ : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg n) hH₀) (sq_nonneg H)
  have hq (q : Fin (n + 1)) : (∑ s ∈ Finset.range (K q), ((s : ℝ) + q.val) *
      ∑ x, π x * (tailMass P v x s * firstHitReward P v x g q)) ≤
      C * (∑ x, π x * firstHitReward P v x g q) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    let A := π x * firstHitReward P v x g q
    have hA : 0 ≤ A := mul_nonneg (hP.1 x).le (firstHitReward_nonneg hP.2.2.1 v x hg q)
    have hsum : (∑ s ∈ Finset.range (K q), ((s : ℝ) + q.val) * tailMass P v x s) ≤ C := by
      have hq' : (q.val : ℝ) ≤ n :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ q.isLt)
      exact (first_hit_transport_multiplicity hP v x hH₁ hH (K q) q.val).trans
        (add_le_add (mul_le_mul_of_nonneg_right hq' hH₀) le_rfl)
    calc
      _ = (∑ s ∈ Finset.range (K q), ((s : ℝ) + q.val) * tailMass P v x s) * A := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [A]
        ring
      _ ≤ C * A := mul_le_mul_of_nonneg_right hsum hA
  calc
    _ ≤ ∑ q : Fin (n + 1), C * (∑ x, π x * firstHitReward P v x g q) :=
      Finset.sum_le_sum fun q _ => hq q
    _ = C * (∑ q : Fin (n + 1), ∑ x, π x * firstHitReward P v x g q) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstHitReward_sum_le hP v hg) hC₀

theorem wordExpect_split_general {m a b : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : Path m a → Path m b → ℝ) :
    wordExpect P ρ (fun w => g (pathPrefix a b w) (pathSuffix a b w)) =
      wordExpect P ρ (fun u => wordExpect P (rootMass (u (Fin.last a))) (g u)) := by
  let e := pathJoinEquiv m a b
  calc
    _ = ∑ uz : Path m a × (Fin b → Fin m),
      pathWeight P ρ (e uz) * g (pathPrefix a b (e uz)) (pathSuffix a b (e uz)) :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      change _ = ∑ u, pathWeight P ρ u * wordExpect P (rootMass (u (Fin.last a))) (g u)
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [wordExpect_root_head, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change pathWeight P ρ (pathJoinEquiv m a b (u, z)) *
        g (pathPrefix a b (pathJoinEquiv m a b (u, z)))
          (pathSuffix a b (pathJoinEquiv m a b (u, z))) = _
      rw [pathWeight_split P ρ (pathJoinEquiv m a b (u, z))]
      rw [pathPrefix_join, pathSuffix_join, mul_assoc]

theorem wordExpect_root_congr {m n : ℕ} (P : StateKernel m) (x : Fin m)
    {g h : Path m n → ℝ} (hgh : ∀ w, w 0 = x → g w = h w) :
    wordExpect P (rootMass x) g = wordExpect P (rootMass x) h := by
  rw [wordExpect_root_head, wordExpect_root_head]
  apply Finset.sum_congr rfl
  intro z _
  rw [hgh (Fin.cons x z) (by rfl)]

theorem wordExpect_split_reverse_general {m a b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Path m a → Path m b → ℝ) :
    wordExpect P π (fun w => f (revWord (pathPrefix a b w)) (pathSuffix a b w)) =
      ∑ x, π x * wordExpect P (rootMass x) (fun u =>
        wordExpect P (rootMass x) (f u)) := by
  rw [wordExpect_split_general P π (fun u z => f (revWord u) z)]
  have hrev := wordExpect_reverse hP.2.2.2.2.1
    (fun (u : Path m a) => wordExpect P (rootMass (u 0)) (f u))
  have hhead (w : Path m a) : revWord w 0 = w (Fin.last a) := by simp [revWord]
  simp only [hhead] at hrev
  rw [hrev, wordExpect_root_disintegrate]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply wordExpect_root_congr
  intro u hu
  rw [hu]

theorem wordExpect_condition_square_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m) (a : ℝ) (g : Path m n → ℝ) :
    (a - wordExpect P (rootMass x) g)^2 ≤
      wordExpect P (rootMass x) (fun w => (a - g w)^2) := by
  let μ := wordExpect P (rootMass x) g
  have hcenter : wordExpect P (rootMass x) (fun w => g w - μ) = 0 := by
    rw [wordExpect_sub, wordExpect_const, wordExpect_root_one hP.2.2.2.1 x, one_mul]
    exact sub_self _
  have hnonneg : 0 ≤ wordExpect P (rootMass x) (fun w => (g w - μ)^2) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg x) w)
      (sq_nonneg _)
  have he : (fun w => (a - g w)^2) = (fun w =>
      ((a - μ)^2 + (g w - μ)^2) - (g w - μ) * (2 * (a - μ))) := by
    funext w
    ring
  rw [he, wordExpect_sub, wordExpect_add, wordExpect_const, wordExpect_root_one hP.2.2.2.1 x,
    one_mul, wordExpect_mul_const, hcenter, zero_mul, sub_zero]
  exact le_add_of_nonneg_right hnonneg

theorem squared_displacement_le {a : ℕ → ℝ} (t : ℕ) :
    (a t - a 0)^2 ≤ (t : ℝ) * ∑ s ∈ Finset.range t, (a (s + 1) - a s)^2 := by
  rw [← Finset.sum_range_sub a t]
  simpa only [Finset.card_range] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun s => a (s+1) - a s))

theorem windowValue_slice {m N : ℕ} (F : Counts m → ℝ) (w : Fin N → Fin m)
    {a l t n : ℕ} (ha : a + l ≤ N) (ht : t + n ≤ l) :
    windowValue F (wordSlice w a l ha) t n ht = windowValue F w (a + t) n (by omega) := by
  unfold windowValue
  rw [wordSlice_slice]

theorem firstAnchor_transport {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) {H : ℝ}
    (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) :
    (∑ t : Fin (k + 1), wordExpect P π (fun w : Path m (k + (k + 1)) =>
      firstHitScore v (wordSlice w 0 (t.val + 1) (by have := t.isLt; omega)) *
        (windowValue F w t.val (k + 1) (by have := t.isLt; omega) -
          windowValue F w 0 (k + 1) (by omega))^2)) ≤
      2 * (((k + 1 : ℕ) : ℝ) * H + H^2) * shiftEnergy k 1 P π F := by
  let n := k + 1
  let W (w : Path m (k + n)) (t : ℕ) : ℝ :=
    if ht : t ≤ n then windowValue F w t n (by dsimp [n] at *; omega) else 0
  let I (w : Path m (k + n)) (t : ℕ) : ℝ :=
    if ht : t < n then firstHitScore v (wordSlice w 0 (t + 1) (by omega)) else 0
  let R (t s : ℕ) : ℝ :=
    wordExpect P π (fun w : Path m (k + n) => I w t * (W w (s+1) - W w s)^2)
  let g : Path m n → ℝ := fun u =>
    (windowValue F u 1 n (by omega) - windowValue F u 0 n (by omega))^2
  have hg (w : Path m n) : 0 ≤ g w := sq_nonneg _
  have hR (q : Fin (n + 1)) (hq : 0 < q.val) (s : ℕ) (hs : s + q.val < n) :
      R (s + q.val) s = ∑ x, π x * (tailMass P v x s * firstHitReward P v x g q) := by
    have hqn : q.val ≤ n := Nat.le_of_lt_succ q.isLt
    have hs₀ : s ≤ n := by omega
    have hs₁ : s+1 ≤ n := by omega
    have hprefix : s+n ≤ k+n := by dsimp [n] at hs ⊢; omega
    let obs (u : Path m (s + n)) := firstHitScore v
      (wordSlice u 0 (s + q.val + 1) (by omega)) * g (pathSuffix s n u)
    calc
      _ = wordExpect P π (fun w : Path m (k + n) => obs (wordSlice w 0 (s+n+1) (by omega))) := by
        apply congrArg (wordExpect P π)
        funext w
        have hlocal : pathSuffix s n (wordSlice w 0 (s+n+1) (by omega)) =
            wordSlice w s (n + 1) (by omega) := by
          unfold pathSuffix
          rw [wordSlice_slice]
          exact wordSlice_offset_eq w (Nat.zero_add s) (by omega) (by omega)
        simp only [I, W, obs, dif_pos hs, dif_pos hs₁, dif_pos hs₀, hlocal, g,
          wordSlice_slice, windowValue_slice]
        rw [wordSlice_offset_eq w (Nat.zero_add 0) (by omega) (by omega)]
        rfl
      _ = wordExpect P π obs := wordExpect_prefix hP.2.2.2.1 π obs hprefix
      _ = _ := marked_firstHit_law hP hq hqn v g
  have hb (t : ℕ) (ht : t ∈ Finset.range n) :
      wordExpect P π (fun w : Path m (k + n) => I w t * (W w t - W w 0)^2) ≤
        ∑ s ∈ Finset.range t, (t : ℝ) * R t s := by
    have ht' := Finset.mem_range.mp ht
    calc
      _ ≤ wordExpect P π (fun w : Path m (k + n) =>
          I w t * ((∑ s ∈ Finset.range t, (W w (s+1) - W w s)^2) * (t : ℝ))) := by
        apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
        intro w
        rw [mul_comm _ (t : ℝ)]
        apply mul_le_mul_of_nonneg_left (squared_displacement_le t)
        simpa only [I, dif_pos ht'] using firstHitScore_nonneg v _
      _ = _ := by
        -- Interchange the finite expectation and the sum over marked edges.
        unfold R wordExpect
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro w _
        ring
  let B (q : Fin (n + 1)) := ∑ s ∈ Finset.range (n - q.val), ((s : ℝ) + q.val) *
    ∑ x, π x * (tailMass P v x s * firstHitReward P v x g q)
  have hB (q : Fin (n + 1)) : 0 ≤ B q := by
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x).le
      (mul_nonneg (tailMass_nonneg hP.2.2.1 v x _) (firstHitReward_nonneg hP.2.2.1 v x hg q))
  calc
    _ = ∑ t ∈ Finset.range n, wordExpect P π (fun w : Path m (k + n) =>
        I w t * (W w t - W w 0)^2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro t _
      have ht : t.val < n := t.isLt
      simp only [I, W, dif_pos ht, dif_pos ht.le, dif_pos (Nat.zero_le n)]
      rfl
    _ ≤ ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range t, (t : ℝ) * R t s :=
      Finset.sum_le_sum hb
    _ = ∑ q ∈ Finset.Ico 1 n, ∑ s ∈ Finset.range (n-q), ((s+q : ℕ) : ℝ) * R (s+q) s :=
      sum_time_shift_triangle n (fun t s => (t : ℝ) * R t s)
    _ = ∑ q ∈ Finset.Ico 1 n, if hq : q < n + 1 then B ⟨q, hq⟩ else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hq₁, hqn⟩ := Finset.mem_Ico.mp hq
      rw [dif_pos (show q < n + 1 by omega)]
      unfold B
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have hsq : s + q < n := by omega
      have hq' : q < n + 1 := by omega
      have he := hR ⟨q, hq'⟩ (show 0 < q by omega) s hsq
      rw [he, Nat.cast_add]
    _ ≤ ∑ q : Fin (n + 1), B q := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have hqn := (Finset.mem_Ico.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q hq _
        rw [dif_pos (Finset.mem_range.mp hq)]
        exact hB _
    _ ≤ ((n : ℝ) * H + H^2) * wordExpect P π g :=
      firstHitReward_weighted_sum_le hP v hg hH₁ hH (fun q => n - q.val)
    _ = _ := by
      change ((n : ℝ) * H + H^2) * wordExpect P π g =
        2 * ((n : ℝ) * H + H^2) * (wordExpect P π g / 2)
      ring

theorem sum_stationary_firstHitMass {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    (∑ t : Fin (k + 1), wordExpect P π (firstHitScore (n := t.val) v)) =
      wordExpect P π (fun w : Path m k => 1 - avoidScore v w) := by
  calc
    _ = ∑ t : Fin (k + 1), wordExpect P π (fun w : Path m k =>
        firstHitScore v (wordSlice w 0 (t.val + 1) (by have := t.isLt; omega))) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (wordExpect_prefix hP.2.2.2.1 π (firstHitScore v) (Nat.le_of_lt_succ t.isLt)).symm
    _ = _ := by rw [← wordExpect_sum]; simp only [sum_window_firstHitScore]

theorem firstAnchor_centered {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) {H : ℝ}
    (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) :
    wordExpect P π (fun w : Path m k =>
      (1 - avoidScore v w) * (F (occupation w) - rootedCountMean P v k F)^2) ≤
      4 * (((k + 1 : ℕ) : ℝ) * H + H^2) * shiftEnergy k 1 P π F +
        2 * wordExpect P π (fun w : Path m k => 1 - avoidScore v w) * rootedCountVariance P v k F := by
  let c := rootedCountMean P v k F
  let V := rootedCountVariance P v k F
  let A (t : Fin (k + 1)) (w : Path m (k + (k + 1))) :=
    firstHitScore v (wordSlice w 0 (t.val + 1) (by have := t.isLt; omega))
  let X (t : Fin (k + 1)) (w : Path m (k + (k + 1))) :=
    windowValue F w t.val (k + 1) (by have := t.isLt; omega)
  let Y (w : Path m (k + (k + 1))) := windowValue F w 0 (k + 1) (by omega)
  have hpart (w : Path m (k + (k + 1))) :
      (∑ t, A t w) = 1 - avoidScore v (wordSlice w 0 (k + 1) (by omega)) := by
    have h := sum_window_firstHitScore v (wordSlice w 0 (k + 1) (by omega))
    simp only [wordSlice_slice] at h
    rw [wordSlice_offset_eq w (Nat.zero_add 0) (by omega) (by omega)] at h
    exact h
  have hV (t : Fin (k + 1)) :
      wordExpect P π (fun w => A t w * (X t w - c)^2) =
      wordExpect P π (firstHitScore (n := t.val) v) * V :=
    first_hit_rooted_count_law hP (by have := t.isLt; omega) v F (fun a => (a - c)^2)
  calc
    _ = wordExpect P π (fun w : Path m (k + (k + 1)) =>
        (∑ t, A t w) * (Y w - c)^2) := by
      simp only [hpart, Y, windowValue]
      symm
      exact wordExpect_prefix hP.2.2.2.1 π
        (fun w : Path m k => (1 - avoidScore v w) * (F (occupation w) - c)^2) (by omega)
    _ = ∑ t, wordExpect P π (fun w => A t w * (Y w - c)^2) := by
      simp only [Finset.sum_mul, wordExpect_sum]
    _ ≤ ∑ t, (wordExpect P π (fun w => A t w * (X t w - Y w)^2) * 2 +
        wordExpect P π (fun w => A t w * (X t w - c)^2) * 2) := by
      apply Finset.sum_le_sum
      intro t _
      rw [← wordExpect_mul_const, ← wordExpect_mul_const, ← wordExpect_add]
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      calc
        _ ≤ A t w * (2 * (X t w - Y w)^2 + 2 * (X t w - c)^2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (2 * X t w - Y w - c)])
            (firstHitScore_nonneg v _)
        _ = _ := by ring
    _ = (∑ t, wordExpect P π (fun w => A t w * (X t w - Y w)^2)) * 2 +
        (wordExpect P π (fun w : Path m k => 1 - avoidScore v w) * V) * 2 := by
      simp only [hV, Finset.sum_add_distrib, ← Finset.sum_mul, sum_stationary_firstHitMass hP v]
    _ ≤ _ := by
      have h := firstAnchor_transport (k := k) hP v F hH₁ hH
      change (∑ t, wordExpect P π (fun w => A t w * (X t w - Y w)^2)) ≤ _ at h
      nlinarith only [h]

theorem anchor_present_mass_le_one {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    wordExpect P π (fun w : Path m k => 1 - avoidScore v w) ≤ 1 := by
  calc
    _ ≤ wordExpect P π (fun _ : Path m k => 1) :=
      wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le) fun w =>
        sub_le_self _ (avoidScore_nonneg v w)
    _ = 1 := wordExpect_stationary_one hP

theorem variance_of_anchor_estimates {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) (F : Counts m → ℝ)
    {H : ℝ} (hH₁ : 1 ≤ H)
    (hHit : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H)
    (hcenter : ∀ c : ℝ, windowVariance (k + 1) P π F ≤
      wordExpect P π (fun w : Path m k => (F (occupation w) - c)^2))
    (hNoAnchor : ∀ v ∈ heavyAnchors π,
      wordExpect P π (fun w : Path m k =>
        avoidScore v w * (F (occupation w) - rootedCountMean P v k F)^2) ≤
        (60 * H^2 + 4 * (k : ℝ) * H) * shiftEnergy k 1 P π F)
    (hEndpoint : (∑ v ∈ heavyAnchors π, anchorMass π v * rootedCountVariance P v k F) ≤
      (64 * (((k + 1 : ℕ) : ℝ)) * H + 48 * (((k + 1 : ℕ) : ℝ))) * shiftEnergy k 1 P π F) :
    windowVariance (k + 1) P π F ≤
      (64 * H^2 + 136 * (((k + 1 : ℕ) : ℝ)) * H + 96 * (((k + 1 : ℕ) : ℝ))) *
        shiftEnergy k 1 P π F := by
  let D := shiftEnergy k 1 P π F
  let n := ((k + 1 : ℕ) : ℝ)
  let A := heavyAnchors π
  let w := anchorMass π
  let C := (64 * H^2 + 8 * n * H) * D
  have hD : 0 ≤ D := by
    unfold D shiftEnergy
    exact div_nonneg (Finset.sum_nonneg fun u _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) u) (sq_nonneg _))
      (by norm_num)
  have hsingle (v : Fin m) (hv : v ∈ A) :
      windowVariance (k + 1) P π F ≤ C + 2 * rootedCountVariance P v k F := by
    let c := rootedCountMean P v k F
    let V := rootedCountVariance P v k F
    let p := wordExpect P π (fun u : Path m k => 1 - avoidScore v u)
    have hsplit : wordExpect P π (fun u : Path m k => (F (occupation u) - c)^2) =
        wordExpect P π (fun u : Path m k => avoidScore v u * (F (occupation u) - c)^2) +
          wordExpect P π (fun u : Path m k => (1 - avoidScore v u) * (F (occupation u) - c)^2) := by
      rw [← wordExpect_add]
      apply congrArg (wordExpect P π)
      funext u
      ring
    have hcentered := firstAnchor_centered (k := k) hP v F hH₁ (hHit v hv)
    have hcombine := (hcenter c).trans (le_of_eq hsplit)
    have h := hcombine.trans (add_le_add (hNoAnchor v hv) hcentered)
    change windowVariance (k + 1) P π F ≤
      (60 * H^2 + 4 * (k : ℝ) * H) * D + (4 * (n * H + H^2) * D + 2 * p * V) at h
    have hp := anchor_present_mass_le_one (k := k) hP v
    have hV := rootedCountVariance_nonneg hP.2.2.1 v k F
    have hpV : p * V ≤ V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hV
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_succ k)
    have hH₀ := zero_le_one.trans hH₁
    have hkD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn hH₀) hD
    change windowVariance (k + 1) P π F ≤ (64 * H^2 + 8 * n * H) * D + 2 * V
    nlinarith only [h, hpV, hkD]
  calc
    _ = ∑ v ∈ A, w v * windowVariance (k + 1) P π F := by
      rw [← Finset.sum_mul]
      change _ = (∑ v ∈ heavyAnchors π, anchorMass π v) * _
      rw [sum_anchorMass hm hP, one_mul]
    _ ≤ ∑ v ∈ A, w v * (C + 2 * rootedCountVariance P v k F) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hsingle v hv) (anchorMass_nonneg hm hP v)
    _ = C + 2 * (∑ v ∈ A, w v * rootedCountVariance P v k F) := by
      simp_rw [mul_add, mul_left_comm (w _) 2, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      change (∑ v ∈ heavyAnchors π, anchorMass π v) * C +
        2 * (∑ v ∈ A, w v * rootedCountVariance P v k F) = _
      rw [sum_anchorMass hm hP, one_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hEndpoint (show (0 : ℝ) ≤ 2 by norm_num)
      change C + 2 * (∑ v ∈ A, w v * rootedCountVariance P v k F) ≤
        (64 * H^2 + 136 * n * H + 96 * n) * D
      dsimp only [C]
      nlinarith only [h]

theorem wordExpect_const_mul {m n : ℕ} (P : StateKernel m) (ρ : Fin m → ℝ)
    (a : ℝ) (g : Path m n → ℝ) :
    wordExpect P ρ (fun w => a * g w) = a * wordExpect P ρ g := by
  unfold wordExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_left_comm (pathWeight P ρ w) a (g w)

noncomputable def exitMoment {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (v : Fin m)
    (k : ℕ) (F : Counts m → ℝ) (c : ℝ) : ℝ :=
  wordExpect P π (fun w : Path m (k + 1) =>
    firstHitScore v w * (windowValue F w 1 (k + 1) (by omega) - c)^2)

noncomputable def exitTransport {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (v : Fin m)
    (k : ℕ) (F : Counts m → ℝ) : ℝ :=
  wordExpect P π (fun w : Path m (k + 1 + k) =>
    firstHitScore v (pathPrefix (k + 1) k w) *
      (windowValue F (pathPrefix (k + 1) k w) 1 (k + 1) (by omega) -
        F (occupation (pathSuffix (k + 1) k w)))^2)

theorem exitMoment_le_exitTransport {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    exitMoment P π v k F (rootedCountMean P v k F) ≤ exitTransport P π v k F := by
  let G (u : Path m (k + 1)) (z : Path m k) :=
    firstHitScore v u * (windowValue F u 1 (k + 1) (by omega) - F (occupation z))^2
  unfold exitMoment exitTransport
  rw [wordExpect_split_general P π G]
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro u
  dsimp only [G]
  rw [wordExpect_const_mul]
  by_cases hu : u (Fin.last (k + 1)) = v
  · rw [hu]
    exact mul_le_mul_of_nonneg_left
      (wordExpect_condition_square_le hP v _ (fun z : Path m k => F (occupation z)))
      (firstHitScore_nonneg v u)
  · have hz : firstHitScore v u = 0 := by
      unfold firstHitScore
      exact if_neg fun h => hu h.2
    rw [hz, zero_mul, zero_mul]

theorem marked_firstHit_le_stationary {m s q n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hqn : q ≤ n)
    (v : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    wordExpect P π (fun w : Path m (s + n) =>
      firstHitScore v (wordSlice w 0 (s + q + 1) (by omega)) * g (pathSuffix s n w)) ≤
      wordExpect P π (fun w : Path m n =>
        firstHitScore v (wordSlice w 0 (q + 1) (by omega)) * g w) := by
  let obs (w : Path m n) := firstHitScore v (wordSlice w 0 (q + 1) (by omega)) * g w
  calc
    _ ≤ wordExpect P π (fun w : Path m (s + n) => obs (pathSuffix s n w)) := by
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      rw [firstHitScore_prefix_split hqn, mul_assoc]
      exact mul_le_of_le_one_left
        (mul_nonneg (firstHitScore_nonneg v _) (hg (pathSuffix s n w)))
        (avoidScore_le_one v _)
    _ = _ := wordExpect_slice hP obs le_rfl

theorem sum_Ico_reflect {n : ℕ} (f : ℕ → ℝ) :
    (∑ s ∈ Finset.Ico 1 n, f (n - s)) = ∑ q ∈ Finset.Ico 1 n, f q := by
  apply Finset.sum_bij (fun s _ => n - s)
  · intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨_, _⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro s hs t ht he
    have lest := (Finset.mem_Ico.mp hs).2
    have lett := (Finset.mem_Ico.mp ht).2
    omega
  · intro q hq
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ico.mp hq
    exact ⟨n-q, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    rfl

theorem firstHitScore_slice_length_congr {m N a b : ℕ} (v : Fin m) (w : Fin N → Fin m)
    (h : a = b) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    firstHitScore (n := a) v (wordSlice w 0 (a + 1) (by omega)) =
      firstHitScore (n := b) v (wordSlice w 0 (b + 1) (by omega)) := by
  subst b
  rfl

theorem marked_firstHit_le_at {m N s t n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (hst : s ≤ t) (ht : t ≤ s + n) (hN : s + n ≤ N)
    (v : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    wordExpect P π (fun w : Path m N =>
      firstHitScore v (wordSlice w 0 (t + 1) (by omega)) * g (wordSlice w s (n + 1) (by omega))) ≤
      wordExpect P π (fun w : Path m n =>
        firstHitScore v (wordSlice w 0 (t - s + 1) (by omega)) * g w) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hq : (s + q) - s = q := Nat.add_sub_cancel_left s q
  let obs (w : Path m (s + n)) :=
    firstHitScore v (wordSlice w 0 (s + q + 1) (by omega)) * g (pathSuffix s n w)
  have h : wordExpect P π (fun w : Path m N =>
        firstHitScore v (wordSlice w 0 (s + q + 1) (by omega)) * g (wordSlice w s (n + 1) (by omega))) =
      wordExpect P π obs := by
    rw [← wordExpect_prefix hP.2.2.2.1 π obs hN]
    apply congrArg (wordExpect P π)
    funext w
    simp only [obs, pathSuffix, wordSlice_slice]
    rw [wordSlice_offset_eq w (Nat.zero_add 0) (by omega) (by omega),
      wordSlice_offset_eq w (Nat.zero_add s) (by omega) (by omega)]
  rw [h]
  have hq' : q ≤ n := by omega
  refine (marked_firstHit_le_stationary (s := s) hP hq' v hg).trans_eq ?_
  apply congrArg (wordExpect P π)
  funext w
  exact congrArg (· * g w) (firstHitScore_slice_length_congr v w hq.symm (by omega) (by omega))

theorem exitTransport_le_shifts {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    exitTransport P π v k F ≤ 2 * (k : ℝ) * shiftEnergy k 1 P π F := by
  let n := k + 1
  let N := n + k
  let W (w : Path m N) (t : ℕ) :=
    if ht : t ≤ n then windowValue F w t n (by dsimp [n, N] at *; omega) else 0
  let I (w : Path m N) := firstHitScore v (pathPrefix n k w)
  let g : Path m n → ℝ := fun u =>
    (windowValue F u 1 n (by omega) - windowValue F u 0 n (by omega))^2
  have hg (u : Path m n) : 0 ≤ g u := sq_nonneg _
  let L (q : Fin (n + 1)) : ℝ := wordExpect P π (fun u : Path m n =>
    firstHitScore v (wordSlice u 0 (q.val + 1) (by have := q.isLt; omega)) * g u)
  have hL (q : Fin (n + 1)) : 0 ≤ L q :=
    Finset.sum_nonneg fun u _ => mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) u)
      (mul_nonneg (firstHitScore_nonneg v _) (hg u))
  have hmarked (j : Fin k) :
      wordExpect P π (fun w : Path m N => I w * (W w (j.val+2) - W w (j.val+1))^2) ≤
        L j.rev.succ.castSucc := by
    have hj := j.isLt
    have hs : j.val+1+n ≤ N := by dsimp [N]; omega
    have hn₁ : j.val+1 ≤ n := by dsimp [n]; omega
    have hn₂ : j.val+2 ≤ n := by dsimp [n]; omega
    have h := marked_firstHit_le_at (s := j.val+1) (t := n) (N := N)
      hP hn₁ (by omega) hs v hg
    have hl : (j.rev.succ.castSucc : Fin (n+1)).val = n - (j.val+1) := by
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
      dsimp [n]
      omega
    change _ ≤ wordExpect P π (fun u : Path m n =>
      firstHitScore v (wordSlice u 0 (j.rev.succ.castSucc.val + 1) (by
        have := j.rev.succ.castSucc.isLt
        omega)) * g u)
    have hr : wordExpect P π (fun u : Path m n =>
        firstHitScore v (wordSlice u 0 (j.rev.succ.castSucc.val + 1) (by
          have := j.rev.succ.castSucc.isLt
          omega)) * g u) =
      wordExpect P π (fun u : Path m n =>
        firstHitScore v (wordSlice u 0 (n - (j.val+1) + 1) (by omega)) * g u) := by
      apply congrArg (wordExpect P π)
      funext u
      exact congrArg (· * g u)
        (firstHitScore_slice_length_congr v u hl (by have := j.rev.succ.castSucc.isLt; omega) (by omega))
    rw [hr]
    refine le_trans (le_of_eq ?_) h
    apply congrArg (wordExpect P π)
    funext w
    simp only [I, pathPrefix, g, W, dif_pos hn₁, dif_pos hn₂, windowValue_slice]
  have hsum : (∑ j : Fin k, L j.rev.succ.castSucc) ≤ wordExpect P π g := by
    calc
      _ = ∑ j : Fin k, L j.succ.castSucc :=
        Equiv.sum_comp (Fin.revPerm (n := k)) (fun j => L j.succ.castSucc)
      _ ≤ ∑ q : Fin (n + 1), L q := by
        rw [Fin.sum_univ_castSucc (f := L), Fin.sum_univ_succ (f := fun j : Fin n => L j.castSucc)]
        exact (le_add_of_nonneg_left (hL _)).trans (le_add_of_nonneg_right (hL _))
      _ ≤ _ := by
        unfold L
        rw [← wordExpect_sum]
        apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
        intro u
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (first_hit_scores_sum_le_one v u) (hg u)
  calc
    _ = wordExpect P π (fun w : Path m N => I w * (W w n - W w 1)^2) := by
      apply congrArg (wordExpect P π)
      funext w
      have hn₁ : 1 ≤ n := Nat.succ_pos _
      simp only [I, W, dif_pos le_rfl, dif_pos hn₁, pathPrefix, pathSuffix, wordSlice_slice,
        windowValue]
      rw [wordSlice_offset_eq w (Nat.zero_add 1) (by omega) (by omega)]
      ring
    _ ≤ wordExpect P π (fun w : Path m N =>
        I w * ((k : ℝ) * ∑ j : Fin k, (W w (j.val+2) - W w (j.val+1))^2)) := by
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro w
      apply mul_le_mul_of_nonneg_left _ (firstHitScore_nonneg v _)
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (W w (i+2) - W w (i+1))^2)]
      exact squared_displacement_le (a := fun t => W w (t+1)) k
    _ = (k : ℝ) * ∑ j : Fin k, wordExpect P π (fun w : Path m N =>
        I w * (W w (j.val+2) - W w (j.val+1))^2) := by
      have he (w : Path m N) :
          I w * ((k : ℝ) * ∑ j : Fin k, (W w (j.val+2) - W w (j.val+1))^2) =
            (k : ℝ) * ∑ j : Fin k, I w * (W w (j.val+2) - W w (j.val+1))^2 := by
        rw [← Finset.mul_sum, mul_left_comm]
      simp only [he, wordExpect_const_mul, wordExpect_sum]
    _ ≤ (k : ℝ) * wordExpect P π g :=
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => hmarked j).trans hsum) (Nat.cast_nonneg k)
    _ = _ := by
      change (k : ℝ) * wordExpect P π g = 2 * (k : ℝ) * (wordExpect P π g / 2)
      ring

theorem exitMoment_centered_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    exitMoment P π v k F (rootedCountMean P v k F) ≤ 2 * (k : ℝ) * shiftEnergy k 1 P π F :=
  (exitMoment_le_exitTransport hP v F).trans (exitTransport_le_shifts hP v F)

theorem tailMass_mul_le_hitMean {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (j : ℕ) :
    ((j : ℝ) + 1) * tailMass P v x j ≤ hitMean P v x := by
  calc
    _ = ∑ i ∈ Finset.range (j+1), tailMass P v x j := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ truncatedHitMean P v x (j+1) :=
      Finset.sum_le_sum fun i hi => tailMass_antitone hP v x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := truncatedHitMean_le_hitMean hP v x (j+1)

theorem tailMass_le_geometric_ceil {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (x : Fin m) (j : ℕ) :
    tailMass P v x j ≤ (1 / 2 : ℝ) ^ (j / ⌈2 * H⌉₊) := by
  let B := ⌈2 * H⌉₊
  have hB : 2 * H ≤ (B : ℝ) := Nat.le_ceil _
  have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hstep (y : Fin m) : tailMass P v y B ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ hBpos
    calc
      _ ≤ H := (tailMass_mul_le_hitMean hP v y B).trans (hH y)
      _ ≤ _ := by linarith only [hB]
  exact (tailMass_antitone hP v x (Nat.div_mul_le_self j B)).trans
    (tailMass_mul_bound hP v B (by norm_num : (0 : ℝ) ≤ 1 / 2) hstep x (j / B))

theorem geometric_blocks_tsum {B : ℕ} (hB : 0 < B) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    (∑' j : ℕ, c ^ (j / B)) = (B : ℝ) * (1 - c)⁻¹ := by
  let : NeZero B := ⟨hB.ne'⟩
  let e := Nat.divModEquiv B
  let g : ℕ × Fin B → ℝ := fun p => c ^ p.1
  have hg : Summable g := e.summable_iff.mp (summable_geometric_blocks hB hc₀ hc₁)
  calc
    _ = ∑' p : ℕ × Fin B, g p := e.tsum_eq g
    _ = ∑' n : ℕ, ∑' i : Fin B, g (n, i) := hg.tsum_prod
    _ = _ := by
      simp only [g, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, tsum_mul_left, tsum_geometric_of_lt_one hc₀ hc₁]

theorem half_geometric_blocks_sum_le (K : ℕ) {H : ℝ} (hH₁ : 1 ≤ H) :
    (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j / ⌈2 * H⌉₊)) ≤ 4 * H + 2 := by
  let B := ⌈2 * H⌉₊
  have hH₀ : 0 ≤ 2 * H := by linarith only [hH₁]
  have hB₀ : 0 < B := Nat.ceil_pos.mpr (by linarith only [hH₁])
  have hB₁ : (B : ℝ) < 2 * H + 1 := Nat.ceil_lt_add_one hH₀
  have hc₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc₁ : (1 / 2 : ℝ) < 1 := by norm_num
  calc
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j / B) :=
      (summable_geometric_blocks hB₀ hc₀ hc₁).sum_le_tsum _ fun _ _ => pow_nonneg hc₀ _
    _ = 2 * (B : ℝ) := by rw [geometric_blocks_tsum hB₀ hc₀ hc₁]; norm_num; ring
    _ ≤ _ := by linarith only [hB₁]

def terminalMark {m n : ℕ} (v : Fin m) (w : Path m n) (j p : Fin (n + 1)) : Prop :=
  j ≤ p ∧ p.val < n ∧ w j = v ∧ w p = v ∧ ∀ i, p < i → w i ≠ v

noncomputable def terminalMarkScore {m n : ℕ} (v : Fin m) (w : Path m n) (j p : Fin (n + 1)) : ℝ := by
  classical
  exact if terminalMark v w j p then 1 else 0

theorem terminalMark_unique {m n : ℕ} (w : Path m n) (j : Fin (n + 1))
    {v v' : Fin m} {p p' : Fin (n + 1)} (h : terminalMark v w j p)
    (h' : terminalMark v' w j p') : v = v' ∧ p = p' := by
  obtain ⟨_, _, hj, hp, hmax⟩ := h
  obtain ⟨_, _, hj', hp', hmax'⟩ := h'
  have hv : v = v' := hj.symm.trans hj'
  rw [← hv] at hp' hmax'
  refine ⟨hv, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun hlt => hmax' p hlt hp
  · exact le_of_not_gt fun hlt => hmax p' hlt hp'

theorem terminalMarkScore_nonneg {m n : ℕ} (v : Fin m) (w : Path m n) (j p : Fin (n + 1)) :
    0 ≤ terminalMarkScore v w j p := by
  unfold terminalMarkScore
  split <;> norm_num

theorem sum_terminalMarkScore_le_one {m n : ℕ} (A : Finset (Fin m))
    (w : Path m n) (j : Fin (n + 1)) :
    (∑ v ∈ A, ∑ p : Fin (n + 1), terminalMarkScore v w j p) ≤ 1 := by
  classical
  by_cases h : ∃ v ∈ A, ∃ p, terminalMark v w j p
  · obtain ⟨v, hv, p, hp⟩ := h
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single p]
      · simp only [terminalMarkScore, if_pos hp, le_rfl]
      · intro p' _ hne
        exact if_neg fun hp' => hne (terminalMark_unique w j hp' hp).2
      · simp
    · intro v' _ hne
      apply Finset.sum_eq_zero
      intro p' _
      exact if_neg fun hp' => hne (terminalMark_unique w j hp' hp).1
    · exact fun h => (h hv).elim
  · have hnone v (hv : v ∈ A) (p : Fin (n+1)) : ¬ terminalMark v w j p :=
      fun hp => h ⟨v, hv, p, hp⟩
    have hz : (∑ v ∈ A, ∑ p : Fin (n+1), terminalMarkScore v w j p) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      intro p _
      unfold terminalMarkScore
      rw [if_neg (hnone v hv p)]
    rw [hz]
    exact zero_le_one

theorem terminalMark_endpoint_ne {m n : ℕ} {v : Fin m} {w : Path m n} {j p : Fin (n+1)}
    (h : terminalMark v w j p) : w (Fin.last n) ≠ v :=
  h.2.2.2.2 _ h.2.1

theorem terminal_marked_charge_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (A : Finset (Fin m)) {H : ℝ}
    (hH₁ : 1 ≤ H) (hHit : ∀ v ∈ A, ∀ x, hitMean P v x ≤ H)
    (j : Fin (n+1)) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    (∑ v ∈ A, ∑ p : Fin (n+1),
      wordExpect P π (fun w : Path m (n + j.val) =>
        (terminalMarkScore v (pathPrefix n j.val w) j p * g (pathPrefix n j.val w)) *
          avoidScore v (Fin.tail (pathSuffix n j.val w)))) ≤
      (1 / 2 : ℝ) ^ (j.val / ⌈2 * H⌉₊) * wordExpect P π g := by
  classical
  let c := (1 / 2 : ℝ) ^ (j.val / ⌈2 * H⌉₊)
  have hc : 0 ≤ c := pow_nonneg (by norm_num) _
  have hterm (v : Fin m) (hv : v ∈ A) (p : Fin (n+1)) :
      wordExpect P π (fun w : Path m (n + j.val) =>
        (terminalMarkScore v (pathPrefix n j.val w) j p * g (pathPrefix n j.val w)) *
          avoidScore v (Fin.tail (pathSuffix n j.val w))) ≤
        wordExpect P π (fun u : Path m n => (terminalMarkScore v u j p * g u) * c) := by
    rw [wordExpect_split P π (fun u => terminalMarkScore v u j p * g u)
      (fun z : Path m j.val => avoidScore v (Fin.tail z))]
    apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
    intro u
    by_cases h : terminalMark v u j p
    · rw [root_avoid_tail_eq_tailMass P v _ (terminalMark_endpoint_ne h)]
      exact mul_le_mul_of_nonneg_left (tailMass_le_geometric_ceil hP v hH₁ (hHit v hv) _ _)
        (mul_nonneg (terminalMarkScore_nonneg v u j p) (hg u))
    · simp only [terminalMarkScore, if_neg h, zero_mul, le_rfl]
  calc
    _ ≤ ∑ v ∈ A, ∑ p : Fin (n+1), wordExpect P π
        (fun u : Path m n => (terminalMarkScore v u j p * g u) * c) :=
      Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun p _ => hterm v hv p
    _ = wordExpect P π (fun u : Path m n =>
        (∑ v ∈ A, ∑ p : Fin (n+1), terminalMarkScore v u j p) * (g u * c)) := by
      simp_rw [← wordExpect_sum]
      rw [← wordExpect_sum_over]
      apply congrArg (wordExpect P π)
      funext u
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ wordExpect P π (fun u : Path m n => g u * c) := by
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro u
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (sum_terminalMarkScore_le_one A u j) (mul_nonneg (hg u) hc)
    _ = _ := by rw [wordExpect_mul_const, mul_comm]

theorem terminal_marked_charges_sum_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (A : Finset (Fin m)) {H : ℝ}
    (hH₁ : 1 ≤ H) (hHit : ∀ v ∈ A, ∀ x, hitMean P v x ≤ H)
    {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    (∑ j : Fin (n+1), ∑ v ∈ A, ∑ p : Fin (n+1),
      wordExpect P π (fun w : Path m (n+j.val) =>
        (terminalMarkScore v (pathPrefix n j.val w) j p * g (pathPrefix n j.val w)) *
          avoidScore v (Fin.tail (pathSuffix n j.val w)))) ≤
      (4*H+2) * wordExpect P π g := by
  let c (j : ℕ) := (1 / 2 : ℝ) ^ (j / ⌈2 * H⌉₊)
  have hc : (∑ j : Fin (n+1), c j.val) ≤ 4*H+2 := by
    rw [Fin.sum_univ_eq_sum_range c]
    exact half_geometric_blocks_sum_le _ hH₁
  have hp : 0 ≤ wordExpect P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  calc
    _ ≤ ∑ j : Fin (n+1), c j.val * wordExpect P π g :=
      Finset.sum_le_sum fun j _ => terminal_marked_charge_le hP A hH₁ hHit j hg
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hc hp

def futureAnchorVisits {m n : ℕ} (v : Fin m) (w : Path m n) : ℝ :=
  ∑ i : Fin n, if w i.succ = v then 1 else 0

theorem sum_futureAnchorVisits_le {m n : ℕ} (A : Finset (Fin m)) (w : Path m n) :
    (∑ v ∈ A, futureAnchorVisits v w) ≤ n := by
  unfold futureAnchorVisits
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_ite_eq]
      split <;> norm_num
    _ = _ := by simp

theorem sum_complete_palm_charges_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (A : Finset (Fin m)) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) :
    (∑ v ∈ A, wordExpect P π (fun w => futureAnchorVisits v w * g w)) ≤
      (n : ℝ) * wordExpect P π g := by
  rw [← wordExpect_sum_over, ← wordExpect_const_mul]
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_futureAnchorVisits_le A w) (hg w)

theorem sum_anchorMass_mul_eq {m : ℕ} (π C : Fin m → ℝ) :
    (∑ v ∈ heavyAnchors π, anchorMass π v * C v) =
      (∑ v ∈ heavyAnchors π, π v * C v) / heavyMass π := by
  unfold anchorMass
  simp only [div_mul_eq_mul_div, Finset.sum_div]

theorem div_heavyMass_le_two_mul {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {t : ℝ} (ht : 0 ≤ t) :
    t / heavyMass π ≤ 2 * t := by
  have hα := half_lt_heavyMass hm hP
  apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 1/2).trans hα)).2
  have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * heavyMass π by linarith only [hα]) ht
  calc
    t = 1 * t := (one_mul _).symm
    _ ≤ (2 * heavyMass π) * t := h
    _ = _ := by ring

theorem average_complete_of_palm_charge {m n : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {H : ℝ} (hH : 0 ≤ H)
    {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) (C : Fin m → ℝ)
    (hC : ∀ v ∈ heavyAnchors π, π v * C v ≤
      4 * (H+1) * wordExpect P π (fun w => futureAnchorVisits v w * g w)) :
    (∑ v ∈ heavyAnchors π, anchorMass π v * C v) ≤
      8 * (H+1) * (n : ℝ) * wordExpect P π g := by
  have hα := half_lt_heavyMass hm hP
  have hg₀ : 0 ≤ wordExpect P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  have h₁ : 0 ≤ 4 * (H+1) := mul_nonneg (by norm_num) (add_nonneg hH zero_le_one)
  rw [sum_anchorMass_mul_eq]
  calc
    _ ≤ (4 * (H+1) * ((n : ℝ) * wordExpect P π g)) / heavyMass π := by
      apply div_le_div_of_nonneg_right _ (by linarith only [hα])
      calc
        _ ≤ ∑ v ∈ heavyAnchors π, 4 * (H+1) *
          wordExpect P π (fun w => futureAnchorVisits v w * g w) := Finset.sum_le_sum hC
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_complete_palm_charges_le hP (heavyAnchors π) hg) h₁
    _ ≤ 2 * (4 * (H+1) * ((n : ℝ) * wordExpect P π g)) :=
      div_heavyMass_le_two_mul hm hP (mul_nonneg h₁ (mul_nonneg (Nat.cast_nonneg n) hg₀))
    _ = _ := by ring

theorem average_terminal_of_marked_charges {m n : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {H : ℝ} (hH₁ : 1 ≤ H)
    (hHit : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H)
    {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w) (T : Fin m → ℝ)
    (hT : ∀ v ∈ heavyAnchors π, π v * T v ≤
      (n : ℝ) * ∑ j : Fin (n+1), ∑ p : Fin (n+1),
        wordExpect P π (fun w : Path m (n+j.val) =>
          (terminalMarkScore v (pathPrefix n j.val w) j p * g (pathPrefix n j.val w)) *
            avoidScore v (Fin.tail (pathSuffix n j.val w)))) :
    (∑ v ∈ heavyAnchors π, anchorMass π v * T v) ≤ (8 * (n : ℝ) * H + 4 * (n : ℝ)) * wordExpect P π g := by
  have hα := half_lt_heavyMass hm hP
  have hg₀ : 0 ≤ wordExpect P π g :=
    Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) (hg w)
  rw [sum_anchorMass_mul_eq]
  calc
    _ ≤ ((n : ℝ) * ((4*H+2) * wordExpect P π g)) / heavyMass π := by
      apply div_le_div_of_nonneg_right _ (by linarith only [hα])
      refine (Finset.sum_le_sum hT).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm (s := heavyAnchors π)]
      exact mul_le_mul_of_nonneg_left (terminal_marked_charges_sum_le hP (heavyAnchors π) hH₁ hHit hg)
        (Nat.cast_nonneg n)
    _ ≤ 2 * ((n : ℝ) * ((4*H+2) * wordExpect P π g)) :=
      div_heavyMass_le_two_mul hm hP (mul_nonneg (Nat.cast_nonneg n)
        (mul_nonneg (by linarith only [hH₁]) hg₀))
    _ = _ := by ring

theorem average_endpoint_of_deletion_bounds {m k : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (F : Counts m → ℝ) (H : ℝ) (C T : Fin m → ℝ)
    (hDel : ∀ v ∈ heavyAnchors π, rootedCountVariance P v k F ≤ 2 * (C v + T v))
    (hC : (∑ v ∈ heavyAnchors π, anchorMass π v * C v) ≤
      16 * (k+1 : ℕ) * (H+1) * shiftEnergy k 1 P π F)
    (hT : (∑ v ∈ heavyAnchors π, anchorMass π v * T v) ≤
      (16 * (k+1 : ℕ) * H + 8 * (k+1 : ℕ)) * shiftEnergy k 1 P π F) :
    (∑ v ∈ heavyAnchors π, anchorMass π v * rootedCountVariance P v k F) ≤
      (64 * (k+1 : ℕ) * H + 48 * (k+1 : ℕ)) * shiftEnergy k 1 P π F := by
  calc
    _ ≤ ∑ v ∈ heavyAnchors π, anchorMass π v * (2 * (C v + T v)) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hDel v hv)
        (anchorMass_nonneg hm hP v)
    _ = 2 * ((∑ v ∈ heavyAnchors π, anchorMass π v * C v) +
        (∑ v ∈ heavyAnchors π, anchorMass π v * T v)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ _ := by linarith only [hC, hT]

theorem centered_noAnchor_of_affine {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hAffine : ∀ c : ℝ, wordExpect P π (fun u : Path m k =>
      avoidScore v u * (F (occupation u) - c)^2) ≤
      60 * H^2 * shiftEnergy k 1 P π F + 2 * H * exitMoment P π v k F c) :
    wordExpect P π (fun u : Path m k =>
      avoidScore v u * (F (occupation u) - rootedCountMean P v k F)^2) ≤
      (60 * H^2 + 4 * (k : ℝ) * H) * shiftEnergy k 1 P π F := by
  have h := hAffine (rootedCountMean P v k F)
  have hb := mul_le_mul_of_nonneg_left (exitMoment_centered_le (k := k) hP v F)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  nlinarith only [h, hb]

theorem variance_of_affine_endpoint_estimates {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) (F : Counts m → ℝ)
    {H : ℝ} (hH₁ : 1 ≤ H)
    (hHit : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H)
    (hcenter : ∀ c : ℝ, windowVariance (k + 1) P π F ≤
      wordExpect P π (fun w : Path m k => (F (occupation w) - c)^2))
    (hAffine : ∀ v ∈ heavyAnchors π, ∀ c : ℝ,
      wordExpect P π (fun u : Path m k => avoidScore v u * (F (occupation u) - c)^2) ≤
        60 * H^2 * shiftEnergy k 1 P π F + 2 * H * exitMoment P π v k F c)
    (hEndpoint : (∑ v ∈ heavyAnchors π, anchorMass π v * rootedCountVariance P v k F) ≤
      (64 * (((k + 1 : ℕ) : ℝ)) * H + 48 * (((k + 1 : ℕ) : ℝ))) * shiftEnergy k 1 P π F) :
    windowVariance (k + 1) P π F ≤
      (64 * H^2 + 136 * (((k + 1 : ℕ) : ℝ)) * H + 96 * (((k + 1 : ℕ) : ℝ))) *
        shiftEnergy k 1 P π F :=
  variance_of_anchor_estimates hm hP F hH₁ hHit hcenter
    (fun v hv => centered_noAnchor_of_affine hP v F (zero_le_one.trans hH₁) (hAffine v hv)) hEndpoint

theorem hitMass_sum_le_one {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) (S : Finset ℕ) :
    (∑ j ∈ S, hitMass P v x j) ≤ 1 := by
  have h := hitMass_hasSum hP v x
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S fun j _ => hitMass_nonneg hP.2.2.1 v x j

theorem hitMass_boundary_second_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (S : Finset ℕ) :
    (∑ j ∈ S, ((j : ℝ) + 1)^2 * hitMass P v x j) ≤ 6 * H^2 := by
  let f := hitMass P v x
  obtain ⟨hs₁, hb₁⟩ := hitMass_first_le hP v x
  obtain ⟨hs₂, hb₂⟩ := hitMass_second_le hP v hH₁ hH x
  have hp := hitMass_sum_le_one hP v x S
  have h₁ : (∑ j ∈ S, (j : ℝ) * f j) ≤ H :=
    (hs₁.sum_le_tsum S fun j _ => mul_nonneg (Nat.cast_nonneg j) (hitMass_nonneg hP.2.2.1 v x j)).trans
      (hb₁.trans (hH x))
  have h₂ : (∑ j ∈ S, (j : ℝ)^2 * f j) ≤ 2 * H^2 :=
    (hs₂.sum_le_tsum S fun j _ => mul_nonneg (sq_nonneg _) (hitMass_nonneg hP.2.2.1 v x j)).trans hb₂
  have hH₀ := zero_le_one.trans hH₁
  have hH₂ : H ≤ H^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hH₁ hH₀
  have hHsq : 1 ≤ H^2 := hH₁.trans hH₂
  calc
    _ = (∑ j ∈ S, (j : ℝ)^2 * f j) + 2 * (∑ j ∈ S, (j : ℝ) * f j) + ∑ j ∈ S, f j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      change (∑ j ∈ S, f j) ≤ 1 at hp
      nlinarith only [h₁, h₂, hp, hH₂, hHsq]

theorem hitMass_two_sided_second_le {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v x y : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (S T : Finset ℕ) :
    (∑ a ∈ S, ∑ b ∈ T, ((a : ℝ) + b + 1)^2 * hitMass P v x a * hitMass P v y b) ≤
      15 * H^2 := by
  let f := hitMass P v x
  let g := hitMass P v y
  have hf (a : ℕ) : 0 ≤ f a := hitMass_nonneg hP.2.2.1 v x a
  have hg (b : ℕ) : 0 ≤ g b := hitMass_nonneg hP.2.2.1 v y b
  have hx := hitMass_sum_le_one hP v x S
  have hy := hitMass_sum_le_one hP v y T
  obtain ⟨hsx, hbx⟩ := hitMass_second_le hP v hH₁ hH x
  obtain ⟨hsy, hby⟩ := hitMass_second_le hP v hH₁ hH y
  have hx₂ : (∑ a ∈ S, (a : ℝ)^2 * f a) ≤ 2 * H^2 :=
    (hsx.sum_le_tsum S fun a _ => mul_nonneg (sq_nonneg _) (hf a)).trans hbx
  have hy₂ : (∑ b ∈ T, (b : ℝ)^2 * g b) ≤ 2 * H^2 :=
    (hsy.sum_le_tsum T fun b _ => mul_nonneg (sq_nonneg _) (hg b)).trans hby
  have hx₀ : 0 ≤ ∑ a ∈ S, f a := Finset.sum_nonneg fun a _ => hf a
  have hy₀ : 0 ≤ ∑ b ∈ T, g b := Finset.sum_nonneg fun b _ => hg b
  have hsum (a : ℕ) : (∑ b ∈ T, ((a : ℝ) + b + 1)^2 * f a * g b) ≤
      3 * (((a : ℝ)^2 + 1) + 2 * H^2) * f a := by
    calc
      _ ≤ ∑ b ∈ T, (3 * (((a : ℝ)^2 + 1) + (b : ℝ)^2)) * f a * g b := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right _ (hg b)
        apply mul_le_mul_of_nonneg_right _ (hf a)
        nlinarith only [sq_nonneg ((a : ℝ)-b), sq_nonneg ((a : ℝ)-1), sq_nonneg ((b : ℝ)-1)]
      _ = 3 * ((((a : ℝ)^2 + 1) * ∑ b ∈ T, g b) + ∑ b ∈ T, (b : ℝ)^2 * g b) * f a := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hf a)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hy (add_nonneg (sq_nonneg _) zero_le_one))
          hy₂
  calc
    _ ≤ ∑ a ∈ S, 3 * (((a : ℝ)^2 + 1) + 2 * H^2) * f a := Finset.sum_le_sum fun a _ => hsum a
    _ = 3 * ((∑ a ∈ S, (a : ℝ)^2 * f a) + (1 + 2 * H^2) * ∑ a ∈ S, f a) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ 3 * (2 * H^2 + (1 + 2 * H^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add hx₂ (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1 + 2 * H^2))
    _ ≤ _ := by nlinarith only [hH₁, sq_nonneg (H - 1)]

def clippedReturnLength {m N : ℕ} (v : Fin m) (w : Path m N) : ℕ :=
  (List.ofFn (Fin.tail w)).findIdx (· == v) + 1

def clippedReturnBlock {m N : ℕ} (v : Fin m) (w : Path m N) : List (Fin m) :=
  (List.ofFn w).take (clippedReturnLength v w)

theorem clippedReturnLength_pos {m N : ℕ} (v : Fin m) (w : Path m N) :
    0 < clippedReturnLength v w := Nat.succ_pos _

theorem clippedReturnLength_le {m N : ℕ} (v : Fin m) (w : Path m N) :
    clippedReturnLength v w ≤ N + 1 := by
  unfold clippedReturnLength
  apply Nat.succ_le_succ
  exact List.findIdx_le_length.trans_eq List.length_ofFn

theorem clippedReturnBlock_length {m N : ℕ} (v : Fin m) (w : Path m N) :
    (clippedReturnBlock v w).length = clippedReturnLength v w := by
  unfold clippedReturnBlock
  rw [List.length_take, List.length_ofFn, min_eq_left (clippedReturnLength_le v w)]

theorem clippedReturnLength_eq_succ_iff {m N : ℕ} (v : Fin m) (w : Path m N) (j : Fin N) :
    clippedReturnLength v w = j.val + 1 ↔
      w j.succ = v ∧ ∀ i : Fin N, i < j → w i.succ ≠ v := by
  unfold clippedReturnLength
  rw [Nat.add_right_cancel_iff]
  have hj : j.val < (List.ofFn (Fin.tail w)).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.findIdx_eq hj]
  constructor
  · rintro ⟨hv, h⟩
    constructor
    · simpa only [List.getElem_ofFn, Fin.tail, beq_iff_eq] using hv
    · intro i hi
      have hh := h i.val hi
      simpa only [List.getElem_ofFn, Fin.tail, beq_eq_false_iff_ne] using hh
  · rintro ⟨hv, h⟩
    constructor
    · simpa only [List.getElem_ofFn, Fin.tail, beq_iff_eq] using hv
    · intro i hi
      have h' : i < N := hi.trans j.isLt
      simpa only [List.getElem_ofFn, Fin.tail, beq_eq_false_iff_ne] using h ⟨i, h'⟩ hi

def excursionConcatenation {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) : List (Fin m) :=
  (List.ofFn ω).flatMap (clippedReturnBlock v)

theorem excursionConcatenation_length {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) :
    K ≤ (excursionConcatenation v ω).length := by
  induction K with
  | zero => simp
  | succ K ih =>
    unfold excursionConcatenation
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, clippedReturnBlock_length]
    have ht := ih (Fin.tail ω)
    have h₀ := clippedReturnLength_pos v (ω 0)
    change K ≤ ((List.ofFn fun i : Fin K => ω i.succ).flatMap (clippedReturnBlock v)).length at ht
    omega

def listOccupation {m : ℕ} (l : List (Fin m)) : Counts m :=
  fun v => l.count v

theorem listOccupation_append {m : ℕ} (l r : List (Fin m)) :
    listOccupation (l ++ r) = listOccupation l + listOccupation r := by
  funext v
  exact List.count_append

theorem listOccupation_ofFn {m N : ℕ} (w : Fin N → Fin m) :
    listOccupation (List.ofFn w) = occupation w :=
  funext fun v => (occupation_eq_count_ofFn w v).symm

theorem complete_block_count_rotate {m : ℕ} (u e r : List (Fin m)) {n : ℕ}
    (h : u.length + e.length ≤ n) :
    listOccupation ((u ++ e ++ r).take n) = listOccupation ((e ++ u ++ r).take n) := by
  have h₁ : (u ++ e).length ≤ n := by simpa only [List.length_append] using h
  have h₂ : (e ++ u).length ≤ n := by simpa only [List.length_append, Nat.add_comm] using h
  rw [List.take_append (l₁ := u ++ e) (l₂ := r), List.take_append (l₁ := e ++ u) (l₂ := r),
    List.take_of_length_le h₁, List.take_of_length_le h₂]
  simp only [listOccupation_append, List.length_append]
  rw [Nat.add_comm e.length u.length, add_comm (listOccupation e)]

theorem complete_block_delete_drop {m : ℕ} (u e r : List (Fin m)) (n : ℕ) :
    ((e ++ u ++ r).drop e.length).take n = (u ++ r).take n := by
  rw [List.append_assoc, List.drop_append_length]

theorem listOccupation_move_head {m : ℕ} (v : Fin m) (u : List (Fin m)) :
    listOccupation (v :: u) = listOccupation (u ++ [v]) := by
  change listOccupation ([v] ++ u) = _
  rw [listOccupation_append, listOccupation_append, add_comm]

theorem product_word_expect_relabel {β : Type*} [Fintype β] {K : ℕ} (p : β → ℝ)
    (f : (Fin K → β) → ℝ) (σ : Equiv.Perm (Fin K)) :
    (∑ ω : Fin K → β, (∏ i, p (ω i)) * f (ω ∘ σ)) =
      ∑ ω : Fin K → β, (∏ i, p (ω i)) * f ω := by
  let e := Equiv.arrowCongr σ.symm (Equiv.refl β)
  calc
    _ = ∑ ω : Fin K → β, (∏ i, p ((e ω) i)) * f (e ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      change (∏ i, p (ω i)) * f (ω ∘ σ) = (∏ i, p (ω (σ i))) * f (ω ∘ σ)
      rw [Equiv.prod_comp σ (fun i => p (ω i))]
    _ = _ := Equiv.sum_comp e (fun ω => (∏ i, p (ω i)) * f ω)

theorem firstHitScore_reverse {m n : ℕ} (v : Fin m) (w : Path m n) :
    firstHitScore v (revWord w) = if w 0 = v then avoidScore v (Fin.tail w) else 0 := by
  have hl : revWord w (Fin.last n) = w 0 := by
    apply congrArg w
    apply Fin.ext
    simp
  have havoid : (∀ i, Fin.init (revWord w) i ≠ v) ↔ ∀ i, Fin.tail w i ≠ v := by
    rw [init_revWord]
    constructor
    · intro h i
      simpa only [revWord, Function.comp_apply, Fin.rev_rev] using h i.rev
    · intro h i
      exact h i.rev
  unfold firstHitScore avoidScore
  simp only [hl, havoid]
  by_cases hv : w 0 = v <;> simp [hv]

theorem exitMoment_eq_rootedBoundary {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ) :
    exitMoment P π v k F c =
      π v * wordExpect P (rootMass v) (fun w : Path m (k + 1) =>
        avoidScore v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2) := by
  let obs (w : Path m (k + 1)) := firstHitScore v w *
    (windowValue F w 1 (k + 1) (by omega) - c)^2
  let rootedObs (w : Path m (k + 1)) :=
    avoidScore v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2
  calc
    _ = wordExpect P π (fun w => obs (revWord w)) :=
      (wordExpect_reverse hP.2.2.2.2.1 obs).symm
    _ = wordExpect P π (fun w => if w 0 = v then rootedObs w else 0) := by
      apply congrArg (wordExpect P π)
      funext w
      have hw : wordSlice (revWord w) 1 (k + 1) (by omega) = Fin.tail (revWord w) := by
        funext i
        exact congrArg (revWord w) (Fin.ext (Nat.add_comm 1 i.val))
      simp only [obs, windowValue, hw, tail_revWord, occupation_reverse, firstHitScore_reverse, rootedObs]
      split <;> simp
    _ = _ := wordExpect_at_head P π v rootedObs

noncomputable def strictReturnScore {m n : ℕ} (v : Fin m) (w : Path m (n + 1)) : ℝ :=
  firstHitScore v (Fin.tail w)

theorem wordExpect_restart_strictReturn {m a b : ℕ} (P : StateKernel m)
    (v : Fin m) (g : Path m (a + 1) → Path m b → ℝ) :
    wordExpect P (rootMass v) (fun w : Path m (a + 1 + b) =>
      strictReturnScore v (pathPrefix (a + 1) b w) * g (pathPrefix (a + 1) b w) (pathSuffix (a + 1) b w)) =
    wordExpect P (rootMass v) (fun u : Path m (a + 1) =>
      strictReturnScore v u * wordExpect P (rootMass v) (g u)) := by
  rw [wordExpect_split_general P (rootMass v) (fun u z => strictReturnScore v u * g u z)]
  apply congrArg (wordExpect P (rootMass v))
  funext u
  rw [wordExpect_const_mul]
  by_cases hu : u (Fin.last (a + 1)) = v
  · rw [hu]
  · have hz : strictReturnScore v u = 0 := by
      unfold strictReturnScore firstHitScore
      apply if_neg
      exact fun h => hu h.2
    rw [hz, zero_mul, zero_mul]

theorem rootedBoundary_weighted_residual_mean_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ)
    {H : ℝ} (hH : ∀ x, hitMean P v x ≤ H) (S : Finset ℕ) :
    π v * wordExpect P (rootMass v) (fun w : Path m (k + 1) =>
      (avoidScore v (Fin.tail w) * (F (occupation (Fin.init w)) - c)^2) *
        ∑ r ∈ S, (r : ℝ) * hitMass P v (w (Fin.last (k + 1))) r) ≤
    H * exitMoment P π v k F c := by
  rw [exitMoment_eq_rootedBoundary hP v F c, mul_left_comm H (π v)]
  apply mul_le_mul_of_nonneg_left _ (hP.1 v).le
  rw [← wordExpect_const_mul]
  apply wordExpect_mono hP.2.2.1 (rootMass_nonneg v)
  intro w
  rw [mul_comm H]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (avoidScore_nonneg v _) (sq_nonneg _))
  let x := w (Fin.last (k + 1))
  obtain ⟨hs, hb⟩ := hitMass_first_le hP v x
  exact (hs.sum_le_tsum S (fun r _ => mul_nonneg (Nat.cast_nonneg r)
    (hitMass_nonneg hP.2.2.1 v x r))).trans (hb.trans (hH x))

theorem rootedBoundary_weighted_residual_second_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₁ : 1 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) {g : Path m (k + 1) → ℝ}
    (hg : ∀ w, 0 ≤ g w) (S : Finset ℕ) :
    wordExpect P (rootMass v) (fun w : Path m (k + 1) =>
      (avoidScore v (Fin.tail w) * g w) *
        ∑ r ∈ S, ((r : ℝ) + 1)^2 * hitMass P v (w (Fin.last (k + 1))) r) ≤
      wordExpect P (rootMass v) (fun w => avoidScore v (Fin.tail w) * g w) * (6 * H^2) := by
  rw [← wordExpect_mul_const]
  exact wordExpect_mono hP.2.2.1 (rootMass_nonneg v) fun w =>
    mul_le_mul_of_nonneg_left (hitMass_boundary_second_le hP v _ hH₁ hH S)
      (mul_nonneg (avoidScore_nonneg v _) (hg w))

def excursionWindow {m N K : ℕ} (v : Fin m) (n : ℕ) (ω : Fin K → Path m N) : Counts m :=
  listOccupation ((excursionConcatenation v ω).take n)

def excursionWindowDelete {m N K : ℕ} (v : Fin m) (n : ℕ)
    (i : Fin (K + 1)) (ω : Fin (K + 1) → Path m N) : Counts m :=
  excursionWindow v n (fun j : Fin K => ω (i.succAbove j))

theorem excursionWindowDelete_update {m N K : ℕ} (v : Fin m) (n : ℕ)
    (i : Fin (K + 1)) (ω : Fin (K + 1) → Path m N) (u : Path m N) :
    excursionWindowDelete v n i (Function.update ω i u) = excursionWindowDelete v n i ω := by
  unfold excursionWindowDelete
  apply congrArg (excursionWindow v n)
  funext j
  rw [Function.update_of_ne (Fin.succAbove_ne i j)]

theorem excursionWindow_nil {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) :
    excursionWindow v 0 ω = 0 := by
  funext x
  simp [excursionWindow, listOccupation]

theorem clippedReturnBlock_append_read {m N : ℕ} (v : Fin m) (w : Path m N)
    (r : List (Fin m)) {n : ℕ} (h : n ≤ clippedReturnLength v w) :
    (clippedReturnBlock v w ++ r).take n = (List.ofFn w).take n := by
  rw [List.take_append_of_le_length (by simpa only [clippedReturnBlock_length] using h)]
  unfold clippedReturnBlock
  rw [List.take_take, min_eq_left h]

theorem clippedReturnBlock_append_read_of_le {m N : ℕ} (v : Fin m) (w : Path m N)
    (r : List (Fin m)) {n : ℕ} (h : clippedReturnLength v w ≤ n) :
    (clippedReturnBlock v w ++ r).take n =
      clippedReturnBlock v w ++ r.take (n - clippedReturnLength v w) := by
  rw [List.take_append, clippedReturnBlock_length]
  rw [List.take_of_length_le (by simpa only [clippedReturnBlock_length] using h)]

theorem concat_prefix_read {m N K : ℕ} (v : Fin m) (ω : Fin (K + 1) → Path m N)
    (r : ℕ) :
    (excursionConcatenation v ω).take r =
      (clippedReturnBlock v (ω 0) ++ excursionConcatenation v (Fin.tail ω)).take r := by
  unfold excursionConcatenation
  rw [List.ofFn_succ, List.flatMap_cons]
  rfl

theorem list_ofFn_wordSlice {m N : ℕ} (w : Fin N → Fin m) (t k : ℕ) (h : t + k ≤ N) :
    List.ofFn (wordSlice w t k h) = ((List.ofFn w).drop t).take k := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    exact (min_eq_left (by omega)).symm
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rfl

theorem list_ofFn_pathPrefix_take {m a b : ℕ} (w : Path m (a + b)) :
    (List.ofFn (pathPrefix a b w)).take a = (List.ofFn w).take a := by
  unfold pathPrefix
  rw [list_ofFn_wordSlice, List.drop_zero, List.take_take, min_eq_left (Nat.le_succ a)]

theorem list_ofFn_pathSuffix {m a b : ℕ} (w : Path m (a + b)) :
    List.ofFn (pathSuffix a b w) = (List.ofFn w).drop a := by
  unfold pathSuffix
  rw [list_ofFn_wordSlice]
  apply List.take_of_length_le
  simp only [List.length_drop, List.length_ofFn]
  omega

theorem list_ofFn_split {m a b : ℕ} (w : Path m (a + b)) :
    ((List.ofFn (pathPrefix a b w)).take a) ++ List.ofFn (pathSuffix a b w) = List.ofFn w := by
  rw [list_ofFn_pathPrefix_take, list_ofFn_pathSuffix, List.take_append_drop]

theorem firstHitScore_prefix_ite {m N : ℕ} (v : Fin m) (w : Fin N → Fin m) (j : Fin N) :
    firstHitScore (n := j.val) v (wordSlice w 0 (j.val + 1) (by have := j.isLt; omega)) =
      (if w j = v ∧ (∀ i : Fin N, i < j → w i ≠ v) then 1 else 0) := by
  have hj := j.isLt
  have hl : wordSlice w 0 (j.val+1) (by omega) (Fin.last j.val) = w j :=
    congrArg w (Fin.ext (Nat.zero_add _))
  have ha :
      (∀ i : Fin j.val, Fin.init (wordSlice w 0 (j.val+1) (by omega)) i ≠ v) ↔
        (∀ i : Fin N, i < j → w i ≠ v) := by
    constructor
    · intro h i hij
      let i' : Fin j.val := ⟨i.val, hij⟩
      have he : Fin.init (wordSlice w 0 (j.val+1) (by omega)) i' = w i :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact he ▸ h i'
    · intro h i
      let i' : Fin N := ⟨i.val, by have := i.isLt; omega⟩
      have he : Fin.init (wordSlice w 0 (j.val+1) (by omega)) i = w i' :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact he ▸ h i' i.isLt
  unfold firstHitScore
  simp only [hl, ha, and_comm]

theorem strictReturnScore_prefix_ite {m N : ℕ} (v : Fin m) (w : Path m N) (j : Fin N) :
    strictReturnScore (n := j.val) v (wordSlice w 0 (j.val + 2) (by have := j.isLt; omega)) =
      (if clippedReturnLength v w = j.val + 1 then 1 else 0) := by
  have hj := j.isLt
  have htail : Fin.tail (wordSlice w 0 (j.val+2) (by omega)) =
      wordSlice (Fin.tail w) 0 (j.val+1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    change 0 + (i.val+1) = (0+i.val)+1
    omega
  unfold strictReturnScore
  rw [htail, firstHitScore_prefix_ite v (Fin.tail w) j]
  exact if_congr (clippedReturnLength_eq_succ_iff v w j).symm rfl rfl

theorem wordExpect_restart_return_list {m a b : ℕ} (P : StateKernel m) (v : Fin m)
    (f : List (Fin m) → ℝ) (r : ℕ) (hr : a+1 ≤ r) :
    wordExpect P (rootMass v) (fun w : Path m (a+1+b) =>
      strictReturnScore v (pathPrefix (a+1) b w) * f ((List.ofFn w).take r)) =
    wordExpect P (rootMass v) (fun u : Path m (a+1) =>
      strictReturnScore v u * wordExpect P (rootMass v) (fun z : Path m b =>
        f (((List.ofFn u).take (a+1)) ++ (List.ofFn z).take (r-(a+1))))) := by
  let g (u : Path m (a+1)) (z : Path m b) :=
    f (((List.ofFn u).take (a+1)) ++ (List.ofFn z).take (r-(a+1)))
  refine (congrArg (wordExpect P (rootMass v)) (funext fun w => ?_)).trans
    (wordExpect_restart_strictReturn P v g)
  have hl : ((List.ofFn (pathPrefix (a+1) b w)).take (a+1)).length = a+1 := by
    simp only [List.length_take, List.length_ofFn]
    exact min_eq_left (Nat.le_succ _)
  dsimp only [g]
  congr 2
  nth_rewrite 1 [← list_ofFn_split w]
  rw [List.take_append, hl, List.take_of_length_le (hl.trans_le hr)]

theorem wordExpect_take_list_prefix {m N a : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1)
    (ρ : Fin m → ℝ) (f : List (Fin m) → ℝ) (r : ℕ) (ha : a ≤ N) (hr : r ≤ a+1) :
    wordExpect P ρ (fun w : Path m N => f ((List.ofFn w).take r)) =
      wordExpect P ρ (fun w : Path m a => f ((List.ofFn w).take r)) := by
  rw [← wordExpect_prefix hrow ρ (fun w : Path m a => f ((List.ofFn w).take r)) ha]
  apply congrArg (wordExpect P ρ)
  funext w
  simp only [list_ofFn_wordSlice, List.drop_zero, List.take_take, min_eq_left hr]

theorem wordExpect_restart_clipped_return {m N t : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (f : List (Fin m) → ℝ)
    (r : ℕ) (ht : 0 < t) (htN : t ≤ N) (htr : t ≤ r) (hr : r ≤ N+1) :
    wordExpect P (rootMass v) (fun w : Path m N =>
      if clippedReturnLength v w = t then f ((List.ofFn w).take r) else 0) =
    wordExpect P (rootMass v) (fun w : Path m N =>
      if clippedReturnLength v w = t then
        wordExpect P (rootMass v) (fun z : Path m N =>
          f (clippedReturnBlock v w ++ (List.ofFn z).take (r-t)))
      else 0) := by
  cases t with
  | zero => omega
  | succ a =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le htN
    have hmark (w : Path m (a+1+b)) :
        strictReturnScore v (pathPrefix (a+1) b w) =
          if clippedReturnLength v w = a+1 then 1 else 0 :=
      strictReturnScore_prefix_ite v w ⟨a, by omega⟩
    let G (u : Path m (a+1)) : ℝ := strictReturnScore v u *
      wordExpect P (rootMass v) (fun z : Path m b =>
        f ((List.ofFn u).take (a+1) ++ (List.ofFn z).take (r-(a+1))))
    calc
      _ = wordExpect P (rootMass v) (fun w : Path m (a+1+b) =>
          strictReturnScore v (pathPrefix (a+1) b w) * f ((List.ofFn w).take r)) := by
        apply congrArg (wordExpect P (rootMass v))
        funext w
        rw [hmark]
        split <;> simp
      _ = wordExpect P (rootMass v) G := wordExpect_restart_return_list P v f r htr
      _ = wordExpect P (rootMass v) (fun w : Path m (a+1+b) => G (pathPrefix (a+1) b w)) := by
        exact (wordExpect_prefix hrow (rootMass v) G (Nat.le_add_right _ _)).symm
      _ = _ := by
        apply congrArg (wordExpect P (rootMass v))
        funext w
        dsimp only [G]
        rw [hmark]
        by_cases hw : clippedReturnLength v w = a+1
        · rw [if_pos hw, if_pos hw, one_mul, list_ofFn_pathPrefix_take]
          have hb : b ≤ a+1+b := by omega
          have ht' : r-(a+1) ≤ b+1 := by omega
          unfold clippedReturnBlock
          rw [hw]
          exact (wordExpect_take_list_prefix hrow (rootMass v) (fun l =>
            f ((List.ofFn w).take (a+1) ++ l)) _ hb ht').symm
        · rw [if_neg hw, if_neg hw, zero_mul]

theorem wordExpect_restart_if_clipped {m N : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (f : List (Fin m) → ℝ) (r : ℕ)
    (hr : r ≤ N+1) :
    wordExpect P (rootMass v) (fun w : Path m N => f ((List.ofFn w).take r)) =
    wordExpect P (rootMass v) (fun w : Path m N =>
      if clippedReturnLength v w < r then
        wordExpect P (rootMass v) (fun z : Path m N =>
          f (clippedReturnBlock v w ++ (List.ofFn z).take (r-clippedReturnLength v w)))
      else f ((List.ofFn w).take r)) := by
  let L := fun w : Path m N => clippedReturnLength v w
  let G := fun w : Path m N => f ((List.ofFn w).take r)
  let H (t : ℕ) := fun w : Path m N => wordExpect P (rootMass v) (fun z : Path m N =>
    f (clippedReturnBlock v w ++ (List.ofFn z).take (r-t)))
  have hpiece (t : ℕ) (ht : t ∈ Finset.range r) :
      wordExpect P (rootMass v) (fun w => if L w = t then G w else 0) =
        wordExpect P (rootMass v) (fun w => if L w = t then H t w else 0) := by
    have ht' := Finset.mem_range.mp ht
    by_cases ht₀ : t = 0
    · subst t
      have hz (w : Path m N) : L w ≠ 0 := (clippedReturnLength_pos v w).ne'
      simp only [if_neg (hz _)]
    · exact wordExpect_restart_clipped_return hrow v f r (Nat.pos_of_ne_zero ht₀)
        (by omega) ht'.le hr
  have hmarked :
      wordExpect P (rootMass v) (fun w => if L w < r then G w else 0) =
        wordExpect P (rootMass v) (fun w => if L w < r then H (L w) w else 0) := by
    have hG (w : Path m N) : (∑ t ∈ Finset.range r, if L w = t then G w else 0) =
        if L w < r then G w else 0 := by
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    have hH (w : Path m N) : (∑ t ∈ Finset.range r, if L w = t then H t w else 0) =
        if L w < r then H (L w) w else 0 := by
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    calc
      _ = ∑ t ∈ Finset.range r, wordExpect P (rootMass v) (fun w => if L w = t then G w else 0) := by
        rw [← wordExpect_sum_over]
        simp only [hG]
      _ = ∑ t ∈ Finset.range r, wordExpect P (rootMass v) (fun w => if L w = t then H t w else 0) :=
        Finset.sum_congr rfl hpiece
      _ = _ := by rw [← wordExpect_sum_over]; simp only [hH]
  have hG : G = (fun w => (if L w < r then G w else 0) + (if L w < r then 0 else G w)) := by
    funext w
    split <;> simp
  calc
    _ = wordExpect P (rootMass v) (fun w => if L w < r then G w else 0) +
        wordExpect P (rootMass v) (fun w => if L w < r then 0 else G w) := by
      rw [← wordExpect_add]
      exact congrArg (wordExpect P (rootMass v)) hG
    _ = _ := by
      rw [hmarked, ← wordExpect_add]
      apply congrArg (wordExpect P (rootMass v))
      funext w
      change (if L w < r then H (L w) w else 0) + (if L w < r then 0 else G w) =
        if L w < r then H (L w) w else G w
      split <;> simp

def productExpect {β : Type*} [Fintype β] {K : ℕ} (p : β → ℝ)
    (f : (Fin K → β) → ℝ) : ℝ :=
  ∑ ω, (∏ i, p (ω i)) * f ω

theorem productExpect_succ {β : Type*} [Fintype β] {K : ℕ} (p : β → ℝ)
    (f : (Fin (K+1) → β) → ℝ) :
    productExpect p f = ∑ u, p u * productExpect p (fun ω => f (Fin.cons u ω)) := by
  let e := Fin.consEquiv (fun _ : Fin (K+1) => β)
  unfold productExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  change (∏ i, p (Fin.cons (α := fun _ => β) u ω i)) * f (Fin.cons u ω) = _
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mul_assoc]

theorem productExpect_const {β : Type*} [Fintype β] {K : ℕ} (p : β → ℝ)
    (hp : ∑ u, p u = 1) (c : ℝ) : productExpect p (fun _ : Fin K → β => c) = c := by
  induction K with
  | zero => simp [productExpect]
  | succ K ih =>
    rw [productExpect_succ]
    simp only [ih, ← Finset.sum_mul, hp, one_mul]

theorem excursionProduct_prefix_law {m N K : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (r : ℕ) (hrK : r ≤ K) (hrN : r ≤ N+1)
    (f : List (Fin m) → ℝ) :
    productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
      (fun ω : Fin K → Path m N => f ((excursionConcatenation v ω).take r)) =
    wordExpect P (rootMass v) (fun w : Path m N => f ((List.ofFn w).take r)) := by
  let p := fun u : Path m N => pathWeight P (rootMass v) u
  have hp : ∑ u, p u = 1 := by
    simpa only [p, wordExpect, mul_one] using wordExpect_root_one (n := N) hrow v
  induction K generalizing r f with
  | zero =>
    have hr : r = 0 := by omega
    subst r
    simp only [List.take_zero]
    rw [wordExpect_const, wordExpect_root_one hrow v, one_mul]
    exact productExpect_const p hp _
  | succ K ih =>
    rw [productExpect_succ]
    rw [wordExpect_restart_if_clipped hrow v f r hrN]
    change (∑ u, p u * _) = ∑ u : Path m N, p u * _
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    let ℓ := clippedReturnLength v u
    let block := clippedReturnBlock v u
    have hℓ₀ : 0 < ℓ := clippedReturnLength_pos v u
    by_cases hℓ : ℓ < r
    · rw [if_pos hℓ]
      have hr' : r-ℓ ≤ K := by omega
      have hrN' : r-ℓ ≤ N+1 := by omega
      calc
        _ = productExpect p (fun ω : Fin K → Path m N =>
            f (block ++ (excursionConcatenation v ω).take (r-ℓ))) := by
          apply congrArg (productExpect p)
          funext ω
          rw [concat_prefix_read, Fin.cons_zero, Fin.tail_cons]
          rw [clippedReturnBlock_append_read_of_le v u _ hℓ.le]
        _ = _ := ih (r-ℓ) hr' hrN' (fun l => f (block ++ l))
    · rw [if_neg hℓ]
      have hℓ' : r ≤ ℓ := Nat.le_of_not_gt hℓ
      calc
        _ = productExpect p (fun _ : Fin K → Path m N => f ((List.ofFn u).take r)) := by
          apply congrArg (productExpect p)
          funext ω
          rw [concat_prefix_read, Fin.cons_zero, Fin.tail_cons]
          rw [clippedReturnBlock_append_read v u _ hℓ']
        _ = _ := productExpect_const p hp _

theorem excursionProduct_count_law {m N K k : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (hK : k+1 ≤ K) (hN : k ≤ N)
    (f : Counts m → ℝ) :
    productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
      (fun ω : Fin K → Path m N => f (excursionWindow v (k+1) ω)) =
    wordExpect P (rootMass v) (fun w : Path m k => f (occupation w)) := by
  let g (l : List (Fin m)) := f (listOccupation l)
  calc
    _ = wordExpect P (rootMass v) (fun w : Path m N => g ((List.ofFn w).take (k+1))) :=
      excursionProduct_prefix_law hrow v (k+1) hK (Nat.succ_le_succ hN) g
    _ = wordExpect P (rootMass v) (fun w : Path m k => g ((List.ofFn w).take (k+1))) :=
      wordExpect_take_list_prefix hrow (rootMass v) g _ hN le_rfl
    _ = _ := by
      apply congrArg (wordExpect P (rootMass v))
      funext w
      dsimp only [g]
      rw [List.take_of_length_le (by rw [List.length_ofFn]), listOccupation_ofFn]

theorem excursionProduct_rootedVariance {m N K k : ℕ} {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (hK : k+1 ≤ K) (hN : k ≤ N)
    (F : Counts m → ℝ) :
    variance (fun ω : Fin K → Path m N => ∏ i, pathWeight P (rootMass v) (ω i))
        (fun ω => F (excursionWindow v (k+1) ω)) = rootedCountVariance P v k F := by
  let p := fun u : Path m N => pathWeight P (rootMass v) u
  change productExpect p (fun ω : Fin K → Path m N => (F (excursionWindow v (k+1) ω) -
    productExpect p (fun η : Fin K → Path m N => F (excursionWindow v (k+1) η)))^2) = _
  rw [excursionProduct_count_law hrow v hK hN F]
  exact excursionProduct_count_law hrow v hK hN (fun x => (F x - rootedCountMean P v k F)^2)

noncomputable def moveExcursionFront {K : ℕ} (i : Fin (K+1)) : Equiv.Perm (Fin (K+1)) :=
  Equiv.ofBijective (Fin.cons (α := fun _ => Fin (K+1)) i i.succAbove) (by
    constructor
    · intro j k h
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rw [Fin.cons_zero, Fin.cons_succ] at h
        exact (Fin.succAbove_ne _ _ h.symm).elim
      · rw [Fin.cons_succ, Fin.cons_zero] at h
        exact (Fin.succAbove_ne _ _ h).elim
      · rw [Fin.cons_succ, Fin.cons_succ] at h
        exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · exact ⟨0, by rfl⟩
      · exact ⟨k.succ, by rfl⟩)

theorem list_ofFn_moveExcursionFront {β : Type*} {K : ℕ} (ω : Fin (K+1) → β)
    (i : Fin (K+1)) :
    List.ofFn (ω ∘ moveExcursionFront i) = ω i :: List.ofFn (fun j : Fin K => ω (i.succAbove j)) := by
  rw [List.ofFn_succ]
  rfl

theorem list_ofFn_deleteCoord {β : Type*} {K : ℕ} (ω : Fin (K+1) → β) (i : Fin (K+1)) :
    List.ofFn (fun j : Fin K => ω (i.succAbove j)) = (List.ofFn ω).eraseIdx i.val := by
  have hi := i.isLt
  apply List.ext_getElem
  · simp [List.length_ofFn, List.length_eraseIdx, hi]
  · intro j hj₁ hj₂
    rw [List.getElem_ofFn]
    have hj : j < K := by simpa only [List.length_ofFn] using hj₁
    let j' : Fin K := ⟨j, hj⟩
    change ω (i.succAbove j') = _
    by_cases hji : j < i.val
    · rw [Fin.succAbove_of_castSucc_lt i j' hji, List.getElem_eraseIdx_of_lt hj₂ hji]
      simp only [List.getElem_ofFn]
      rfl
    · have hij : i.val ≤ j := Nat.le_of_not_gt hji
      rw [Fin.succAbove_of_le_castSucc i j' hij, List.getElem_eraseIdx_of_ge hj₂ hij]
      simp only [List.getElem_ofFn]
      rfl

theorem excursionWindowDelete_eq_rotated_drop {m N K : ℕ} (v : Fin m) (n : ℕ)
    (ω : Fin (K + 1) → Path m N) (i : Fin (K + 1)) :
    excursionWindowDelete v n i ω =
      listOccupation (((excursionConcatenation v (ω ∘ moveExcursionFront i)).drop
        (clippedReturnLength v (ω i))).take n) := by
  unfold excursionWindowDelete excursionWindow excursionConcatenation
  rw [list_ofFn_moveExcursionFront, List.flatMap_cons, ← clippedReturnBlock_length v (ω i),
    List.drop_append_length]

theorem excursionWindow_rotate_complete {m N K : ℕ} (v : Fin m) (n : ℕ)
    (ω : Fin (K + 1) → Path m N) (i : Fin (K + 1))
    (hi : (((List.ofFn ω).take (i.val + 1)).flatMap (clippedReturnBlock v)).length ≤ n) :
    excursionWindow v n ω = excursionWindow v n (ω ∘ moveExcursionFront i) := by
  let pre := (List.ofFn ω).take i.val
  let post := (List.ofFn ω).drop (i.val + 1)
  have hi' : i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  have hpre : ((List.ofFn ω).take (i.val + 1)) = pre ++ [ω i] := by
    rw [← List.take_append_getElem hi', List.getElem_ofFn]
  have hsplit : List.ofFn ω = pre ++ [ω i] ++ post := by
    rw [← hpre]
    exact (List.take_append_drop _ _).symm
  have hrot : List.ofFn (ω ∘ moveExcursionFront i) = [ω i] ++ pre ++ post := by
    rw [list_ofFn_moveExcursionFront, list_ofFn_deleteCoord, List.eraseIdx_eq_take_drop_succ]
    rfl
  have hlength : (pre.flatMap (clippedReturnBlock v)).length + (clippedReturnBlock v (ω i)).length ≤ n := by
    rw [hpre, List.flatMap_append, List.length_append] at hi
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hi
  unfold excursionWindow excursionConcatenation
  rw [hrot, hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact complete_block_count_rotate _ _ _ hlength

def excursionPrefixLength {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) (i : ℕ) : ℕ :=
  (((List.ofFn ω).take i).flatMap (clippedReturnBlock v)).length

theorem excursionPrefixLength_moveFront {m N K : ℕ} (v : Fin m)
    (ω : Fin (K+1) → Path m N) (i : Fin (K+1)) :
    excursionPrefixLength v (ω ∘ moveExcursionFront i) (i.val+1) =
      excursionPrefixLength v ω (i.val+1) := by
  let pre := (List.ofFn ω).take i.val
  let post := (List.ofFn ω).drop (i.val+1)
  have hi : i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  have hlen : pre.length = i.val := by
    dsimp only [pre]
    rw [List.length_take, min_eq_left hi.le]
  have hpre : (List.ofFn ω).take (i.val+1) = pre ++ [ω i] := by
    rw [← List.take_append_getElem hi, List.getElem_ofFn]
  have hrot : (List.ofFn (ω ∘ moveExcursionFront i)).take (i.val+1) = ω i :: pre := by
    rw [list_ofFn_moveExcursionFront, list_ofFn_deleteCoord, List.eraseIdx_eq_take_drop_succ,
      List.take_succ_cons]
    change ω i :: (pre ++ post).take i.val = ω i :: pre
    rw [← hlen, List.take_append_length]
  unfold excursionPrefixLength
  rw [hpre, hrot]
  simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil,
    List.length_append, add_comm]

def excursionShiftedWindow {m N K : ℕ} (v : Fin m) (n : ℕ)
    (ω : Fin (K+1) → Path m N) : Counts m :=
  listOccupation (((excursionConcatenation v ω).drop (clippedReturnLength v (ω 0))).take n)

noncomputable def completeDeletionCost {m N K : ℕ} (P : StateKernel m)
    (v : Fin m) (n : ℕ) (F : Counts m → ℝ) (i : Fin (K+1)) : ℝ :=
  productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
    (fun ω => if excursionPrefixLength v ω (i.val+1) ≤ n then
      (F (excursionWindow v n ω) - F (excursionWindowDelete v n i ω))^2 else 0)

theorem completeDeletionCost_eq_shift {m N K : ℕ} (P : StateKernel m)
    (v : Fin m) (n : ℕ) (F : Counts m → ℝ) (i : Fin (K+1)) :
    completeDeletionCost (N := N) P v n F i =
      productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
        (fun ω : Fin (K+1) → Path m N => if excursionPrefixLength v ω (i.val+1) ≤ n then
          (F (excursionWindow v n ω) - F (excursionShiftedWindow v n ω))^2 else 0) := by
  let G (ω : Fin (K+1) → Path m N) :=
    if excursionPrefixLength v ω (i.val+1) ≤ n then
      (F (excursionWindow v n ω) - F (excursionShiftedWindow v n ω))^2 else 0
  calc
    _ = productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
        (fun ω : Fin (K+1) → Path m N => G (ω ∘ moveExcursionFront i)) := by
      apply congrArg (productExpect (fun u : Path m N => pathWeight P (rootMass v) u))
      funext ω
      dsimp only [G]
      rw [excursionPrefixLength_moveFront]
      by_cases hi : excursionPrefixLength v ω (i.val+1) ≤ n
      · rw [if_pos hi, if_pos hi, excursionWindow_rotate_complete v n ω i hi,
          excursionWindowDelete_eq_rotated_drop]
        rfl
      · rw [if_neg hi, if_neg hi]
    _ = _ := product_word_expect_relabel _ G (moveExcursionFront i)

theorem productExpect_sum {ι β : Type*} [Fintype ι] [Fintype β] {K : ℕ}
    (p : β → ℝ) (g : ι → (Fin K → β) → ℝ) :
    productExpect p (fun ω => ∑ i, g i ω) = ∑ i, productExpect p (g i) := by
  unfold productExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem completeDeletionCost_sum_eq_multiplicity {m N K : ℕ} (P : StateKernel m)
    (v : Fin m) (n : ℕ) (F : Counts m → ℝ) :
    (∑ i : Fin (K+1), completeDeletionCost (N := N) P v n F i) =
    productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
      (fun ω : Fin (K+1) → Path m N =>
        (∑ i : Fin (K+1), if excursionPrefixLength v ω (i.val+1) ≤ n then (1 : ℝ) else 0) *
        (F (excursionWindow v n ω) - F (excursionShiftedWindow v n ω))^2) := by
  simp_rw [completeDeletionCost_eq_shift]
  rw [← productExpect_sum]
  apply congrArg (productExpect (fun u : Path m N => pathWeight P (rootMass v) u))
  funext ω
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem wordExpect_three_segments {m a n b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (left : Path m a → ℝ) (middle : Path m n → ℝ)
    (right : Path m b → ℝ) :
    wordExpect P π (fun w : Path m (a+(n+b)) =>
      left (revWord (pathPrefix a (n+b) w)) *
        (middle (pathPrefix n b (pathSuffix a (n+b) w)) *
          right (pathSuffix n b (pathSuffix a (n+b) w)))) =
      wordExpect P π (fun u : Path m n =>
        wordExpect P (rootMass (u 0)) left *
          (middle u * wordExpect P (rootMass (u (Fin.last n))) right)) := by
  let next (z : Path m (n+b)) := middle (pathPrefix n b z) * right (pathSuffix n b z)
  rw [wordExpect_split_reverse hP left next]
  have hs (x : Fin m) :
      wordExpect P (rootMass x) next =
        wordExpect P (rootMass x) (fun u => middle u * wordExpect P (rootMass (u (Fin.last n))) right) :=
    wordExpect_split P (rootMass x) middle right
  simp only [hs]
  let mid (u : Path m n) := middle u * wordExpect P (rootMass (u (Fin.last n))) right
  have hr := wordExpect_start_mul P π mid (fun x => wordExpect P (rootMass x) left)
  calc
    _ = ∑ x, π x * (wordExpect P (rootMass x) mid * wordExpect P (rootMass x) left) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm (wordExpect P (rootMass x) mid)]
    _ = wordExpect P π (fun u : Path m n => mid u * wordExpect P (rootMass (u 0)) left) := hr.symm
    _ = _ := by
      apply congrArg (wordExpect P π)
      funext u
      exact mul_comm _ _

theorem marked_bridge_word_factor {m a n b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Path m n → ℝ) :
    wordExpect P π (fun w : Path m (a+(n+b)) =>
      firstHitScore v (revWord (pathPrefix a (n+b) w)) *
        ((avoidScore v (pathPrefix n b (pathSuffix a (n+b) w)) *
          g (pathPrefix n b (pathSuffix a (n+b) w))) *
          firstHitScore v (pathSuffix n b (pathSuffix a (n+b) w)))) =
      wordExpect P π (fun u : Path m n =>
        hitMass P v (u 0) a * ((avoidScore v u * g u) * hitMass P v (u (Fin.last n)) b)) :=
  wordExpect_three_segments hP (firstHitScore v) (fun u => avoidScore v u * g u) (firstHitScore v)

noncomputable def returnCycleScore {m N : ℕ} (v : Fin m) (w : Path m N) : ℝ := by
  classical
  exact if w (Fin.last N) = v ∧ (∀ i : Fin N, 0 < i.val → w i.castSucc ≠ v) then 1 else 0

theorem bridge_avoidance_iff {m a n b : ℕ} (ha : 0 < a) (hb : 0 < b) (v : Fin m)
    (w : Path m (a+(n+b))) :
    ((∀ i : Fin a, Fin.tail (pathPrefix a (n+b) w) i ≠ v) ∧
      (∀ i : Fin (n+1), pathPrefix n b (pathSuffix a (n+b) w) i ≠ v) ∧
      (∀ i : Fin b, Fin.init (pathSuffix n b (pathSuffix a (n+b) w)) i ≠ v)) ↔
        (∀ i : Fin (a+(n+b)), 0 < i.val → w i.castSucc ≠ v) := by
  constructor
  · rintro ⟨hleft, hmid, hright⟩ i hi
    have hiN := i.isLt
    by_cases hil : i.val ≤ a
    · let j : Fin a := ⟨i.val-1, by omega⟩
      have he : Fin.tail (pathPrefix a (n+b) w) j = w i.castSucc := by
        apply congrArg w
        apply Fin.ext
        change 0 + (i.val-1+1) = i.val
        omega
      exact he ▸ hleft j
    · by_cases him : i.val ≤ a+n
      · let j : Fin (n+1) := ⟨i.val-a, by omega⟩
        have he : pathPrefix n b (pathSuffix a (n+b) w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change a + (0 + (i.val-a)) = i.val
          omega
        exact he ▸ hmid j
      · let j : Fin b := ⟨i.val-(a+n), by omega⟩
        have he : Fin.init (pathSuffix n b (pathSuffix a (n+b) w)) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change a + (n + (i.val-(a+n))) = i.val
          omega
        exact he ▸ hright j
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj := j.isLt
      let i : Fin (a+(n+b)) := ⟨j.val+1, by omega⟩
      have he : w i.castSucc = Fin.tail (pathPrefix a (n+b) w) j :=
        congrArg w (Fin.ext (Nat.zero_add _).symm)
      exact he ▸ h i (Nat.succ_pos _)
    · intro j
      have hj := j.isLt
      let i : Fin (a+(n+b)) := ⟨a+j.val, by omega⟩
      have he : w i.castSucc = pathPrefix n b (pathSuffix a (n+b) w) j := by
        apply congrArg w
        apply Fin.ext
        change a + j.val = a + (0 + j.val)
        rw [Nat.zero_add]
      exact he ▸ h i (Nat.add_pos_left ha _)
    · intro j
      have hj := j.isLt
      let i : Fin (a+(n+b)) := ⟨a+(n+j.val), by omega⟩
      exact h i (Nat.add_pos_left ha _)

theorem marked_bridge_rooted_factor {m a n b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (ha : 0 < a) (hb : 0 < b)
    (v : Fin m) (g : Path m n → ℝ) :
    π v * wordExpect P (rootMass v) (fun w : Path m (a+(n+b)) =>
      returnCycleScore v w * g (pathPrefix n b (pathSuffix a (n+b) w))) =
      wordExpect P π (fun u : Path m n =>
        hitMass P v (u 0) a * ((avoidScore v u * g u) * hitMass P v (u (Fin.last n)) b)) := by
  rw [← wordExpect_at_head]
  rw [← marked_bridge_word_factor hP v g]
  apply congrArg (wordExpect P π)
  funext w
  have hhead : pathPrefix a (n+b) w 0 = w 0 := rfl
  have hlast : pathSuffix n b (pathSuffix a (n+b) w) (Fin.last b) = w (Fin.last (a+(n+b))) := rfl
  rw [firstHitScore_reverse, hhead]
  by_cases hv : w 0 = v
  · rw [if_pos hv, if_pos hv]
    have ha' := bridge_avoidance_iff ha hb v w
    unfold returnCycleScore avoidScore firstHitScore
    simp only [← ha', hlast]
    split_ifs <;> simp_all
  · simp only [if_neg hv, zero_mul]

def clippedEntranceTime {m N : ℕ} (v : Fin m) (w : Path m N) : ℕ :=
  (List.ofFn w).findIdx (· == v)

theorem clippedEntranceTime_le {m N : ℕ} (v : Fin m) (w : Path m N) :
    clippedEntranceTime v w ≤ N + 1 :=
  List.findIdx_le_length.trans_eq List.length_ofFn

theorem avoidScore_prefix_eq_survival {m N : ℕ} (v : Fin m) (w : Path m N) (j : Fin (N+1)) :
    avoidScore v (wordSlice w 0 (j.val+1) (by have := j.isLt; omega)) =
      if j.val < clippedEntranceTime v w then 1 else 0 := by
  have hj := j.isLt
  have htest : (∀ i : Fin (j.val+1), wordSlice w 0 (j.val+1) (by omega) i ≠ v) ↔
      j.val < clippedEntranceTime v w := by
    unfold clippedEntranceTime
    rw [List.lt_findIdx_iff]
    constructor
    · intro h
      refine ⟨by simpa only [List.length_ofFn] using hj, ?_⟩
      intro i hi
      have hh := h (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j.val+1))
      simpa only [wordSlice, Nat.zero_add, List.getElem_ofFn, beq_eq_false_iff_ne] using hh
    · rintro ⟨hj', h⟩ i
      have hi : i.val ≤ j.val := Nat.le_of_lt_succ i.isLt
      have hh := h i.val hi
      simpa only [wordSlice, Nat.zero_add, List.getElem_ofFn, beq_eq_false_iff_ne] using hh
  unfold avoidScore
  exact if_congr htest rfl rfl

theorem clippedEntranceTime_eq_sum {m N : ℕ} (v : Fin m) (w : Path m N) :
    (clippedEntranceTime v w : ℝ) = ∑ j : Fin (N+1),
      avoidScore v (wordSlice w 0 (j.val+1) (by have := j.isLt; omega)) := by
  simp only [avoidScore_prefix_eq_survival]
  let T := clippedEntranceTime v w
  have hT : T ≤ N+1 := clippedEntranceTime_le v w
  change (T : ℝ) = ∑ j : Fin (N+1), if j.val < T then (1 : ℝ) else 0
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < T then (1 : ℝ) else 0), ← Finset.sum_filter]
  have hfilter : (Finset.range (N+1)).filter (fun j => j < T) = Finset.range T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  simp

theorem wordExpect_clippedEntranceTime {m N : ℕ} {P : StateKernel m} (hrow : ∀ x, ∑ y, P x y = 1)
    (v x : Fin m) :
    wordExpect P (rootMass x) (fun w : Path m N => (clippedEntranceTime v w : ℝ)) =
      truncatedHitMean P v x (N+1) := by
  simp only [clippedEntranceTime_eq_sum, wordExpect_sum, truncatedHitMean,
    ← Fin.sum_univ_eq_sum_range (tailMass P v x)]
  apply Finset.sum_congr rfl
  intro j _
  exact wordExpect_prefix hrow (rootMass x) (avoidScore v) (Nat.le_of_lt_succ j.isLt)

theorem clippedReturnLength_residual_eq {m k b : ℕ} (v : Fin m) (w : Path m (k+b))
    (hk : 0 < k) (hT : k ≤ clippedReturnLength v w) :
    clippedReturnLength v w - k = clippedEntranceTime v (pathSuffix k b w) := by
  let l := List.ofFn (Fin.tail w)
  let p : Fin m → Bool := (· == v)
  let pre := l.take (k-1)
  let post := l.drop (k-1)
  have hl : l = pre ++ post := (List.take_append_drop _ _).symm
  have hpre : pre.length = k-1 := by
    dsimp only [pre, l]
    rw [List.length_take, List.length_ofFn, min_eq_left (by omega)]
  have hT' : k ≤ l.findIdx p + 1 := hT
  have hnone : ¬ pre.findIdx p < pre.length := by
    intro h
    rw [hl, List.findIdx_append, if_pos h] at hT'
    omega
  have hfind : l.findIdx p = post.findIdx p + (k-1) := by
    rw [hl, List.findIdx_append, if_neg hnone, hpre]
  have hpost : post = List.ofFn (pathSuffix k b w) := by
    have ht : l = (List.ofFn w).drop 1 := by
      unfold l
      rw [List.ofFn_succ]
      rfl
    unfold post
    rw [ht, List.drop_drop, list_ofFn_pathSuffix]
    have hkk : 1 + (k-1) = k := by omega
    rw [hkk]
  change l.findIdx p + 1 - k = _
  rw [hfind, hpost]
  change _ = (List.ofFn (pathSuffix k b w)).findIdx p
  omega

theorem wordExpect_prefix_atom {m k b : ℕ} {P : StateKernel m} (ρ : Fin m → ℝ)
    (u : Path m k) (f : Path m b → ℝ) :
    wordExpect P ρ (fun w : Path m (k+b) =>
      if pathPrefix k b w = u then f (pathSuffix k b w) else 0) =
      pathWeight P ρ u * wordExpect P (rootMass (u (Fin.last k))) f := by
  classical
  let g : Path m k → ℝ := fun z => if z = u then 1 else 0
  have h : (fun w : Path m (k+b) =>
      if pathPrefix k b w = u then f (pathSuffix k b w) else 0) =
    (fun w : Path m (k+b) => g (pathPrefix k b w) * f (pathSuffix k b w)) := by
    funext w
    simp only [g, ite_mul, one_mul, zero_mul]
  rw [h, wordExpect_split P ρ g f, wordExpect]
  simp only [g, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem clippedReturn_residual_prefix_atom_le {m k b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (u : Path m k) (hk : 0 < k)
    (hStop : ∀ w : Path m (k+b), pathPrefix k b w = u → k ≤ clippedReturnLength v w)
    {H : ℝ} (hH : ∀ x, hitMean P v x ≤ H) :
    wordExpect P (rootMass v) (fun w : Path m (k+b) =>
      if pathPrefix k b w = u then (clippedReturnLength v w : ℝ) - k else 0) ≤
      H * wordExpect P (rootMass v) (fun w : Path m (k+b) =>
        if pathPrefix k b w = u then 1 else 0) := by
  classical
  let f (z : Path m b) : ℝ := clippedEntranceTime v z
  have he : wordExpect P (rootMass v) (fun w : Path m (k+b) =>
      if pathPrefix k b w = u then (clippedReturnLength v w : ℝ) - k else 0) =
    wordExpect P (rootMass v) (fun w : Path m (k+b) =>
      if pathPrefix k b w = u then f (pathSuffix k b w) else 0) := by
    apply congrArg (wordExpect P (rootMass v))
    funext w
    by_cases hu : pathPrefix k b w = u
    · have ht := hStop w hu
      rw [if_pos hu, if_pos hu, ← Nat.cast_sub ht, clippedReturnLength_residual_eq v w hk ht]
    · rw [if_neg hu, if_neg hu]
  rw [he, wordExpect_prefix_atom (rootMass v) u f,
    wordExpect_prefix_atom (rootMass v) u (fun _ : Path m b => 1),
    wordExpect_root_one hP.2.2.2.1, mul_one, mul_comm H]
  apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) u)
  change wordExpect P (rootMass (u (Fin.last k))) (fun z : Path m b => (clippedEntranceTime v z : ℝ)) ≤ H
  rw [wordExpect_clippedEntranceTime hP.2.2.2.1]
  exact (truncatedHitMean_le_hitMean hP v _ _).trans (hH _)

def returnPrefixObservation {m N : ℕ} (k : ℕ) (w : Path m N) : Path m (min k N) :=
  wordSlice w 0 (min k N+1) (by have := min_le_right k N; omega)

theorem returnPrefixObservation_refines {m N j k : ℕ} (hjk : j ≤ k) {u w : Path m N}
    (h : returnPrefixObservation k u = returnPrefixObservation k w) :
    returnPrefixObservation j u = returnPrefixObservation j w := by
  funext i
  let i' : Fin (min k N + 1) := ⟨i.val,
    i.isLt.trans_le (Nat.succ_le_succ (min_le_min hjk le_rfl))⟩
  exact congrFun h i'

theorem clippedReturnLength_le_iff_visit {m N k : ℕ} (v : Fin m) (w : Path m N) (hk : k ≤ N) :
    clippedReturnLength v w ≤ k ↔ ∃ i : Fin N, i.val < k ∧ w i.succ = v := by
  let tail := List.ofFn (Fin.tail w)
  let p : Fin m → Bool := (· == v)
  have hlen : tail.length = N := List.length_ofFn
  constructor
  · intro h
    have h' : tail.findIdx p + 1 ≤ k := h
    have hidx : tail.findIdx p < tail.length := by omega
    let i : Fin N := ⟨tail.findIdx p, by omega⟩
    refine ⟨i, by change tail.findIdx p < k; omega, ?_⟩
    have hm := @List.findIdx_getElem (Fin m) p tail hidx
    simpa only [tail, p, List.getElem_ofFn, Fin.tail, beq_iff_eq, i] using hm
  · rintro ⟨i, hik, hi⟩
    by_contra! h
    have hi' : i.val < tail.findIdx p := by
      change k < tail.findIdx p + 1 at h
      omega
    have hn := List.not_of_lt_findIdx hi'
    have hn' : w i.succ ≠ v := by
      simpa only [tail, p, List.getElem_ofFn, Fin.tail, beq_eq_false_iff_ne] using hn
    exact hn' hi

theorem clippedReturnLength_stopping {m N k : ℕ} (v : Fin m) {u w : Path m N}
    (h : returnPrefixObservation k u = returnPrefixObservation k w) :
    (clippedReturnLength v u ≤ k ↔ clippedReturnLength v w ≤ k) := by
  by_cases hk : k ≤ N
  · simp only [clippedReturnLength_le_iff_visit v _ hk]
    have hpoint (i : Fin N) (hi : i.val < k) : u i.succ = w i.succ := by
      let j : Fin (min k N + 1) := ⟨i.val+1, by rw [min_eq_left hk]; omega⟩
      have hu : returnPrefixObservation k u j = u i.succ :=
        congrArg u (Fin.ext (Nat.zero_add _))
      have hw : returnPrefixObservation k w j = w i.succ :=
        congrArg w (Fin.ext (Nat.zero_add _))
      exact hu.symm.trans ((congrFun h j).trans hw)
    constructor <;> rintro ⟨i, hi, hiv⟩
    · exact ⟨i, hi, (hpoint i hi).symm.trans hiv⟩
    · exact ⟨i, hi, (hpoint i hi).trans hiv⟩
  · have hn : N+1 ≤ k := by omega
    exact iff_of_true ((clippedReturnLength_le v u).trans hn) ((clippedReturnLength_le v w).trans hn)

def reversedExcursionValue {m N M : ℕ} (F : Counts m → ℝ) (n k : ℕ)
    (w : Path m N) (Z : Path m M) : ℝ :=
  F (listOccupation (((List.ofFn (returnPrefixObservation k w)).reverse ++
    (List.ofFn Z).drop 1).take n))

def futureRenewalWeight {m n : ℕ} (v : Fin m) (Z : Path m n) (k : ℕ) : ℝ :=
  ∑ j : Fin (n+1), if k + j.val ≤ n ∧ Z j = v then 1 else 0

theorem futureRenewalWeight_nonneg {m n : ℕ} (v : Fin m) (Z : Path m n) (k : ℕ) :
    0 ≤ futureRenewalWeight v Z k :=
  Finset.sum_nonneg fun j _ => by split <;> norm_num

theorem futureRenewalWeight_decreasing {m n : ℕ} (v : Fin m) (Z : Path m n) (k : ℕ) :
    futureRenewalWeight v Z (k+1) ≤ futureRenewalWeight v Z k := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hleft hright
  · norm_num
  · exfalso
    exact hright ⟨by have := hleft.1; omega, hleft.2⟩
  · norm_num
  · norm_num

theorem futureRenewalWeight_cutoff {m n : ℕ} (v : Fin m) (Z : Path m n) (k : ℕ) (hk : n < k) :
    futureRenewalWeight v Z k = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  intro h
  have hj := h.1
  omega

theorem returnPrefixObservation_eq_prefix_iff {m k b : ℕ} {w u : Path m (k+b)} :
    returnPrefixObservation k w = returnPrefixObservation k u ↔
      pathPrefix k b w = pathPrefix k b u := by
  have hk : min k (k+b) = k := min_eq_left (Nat.le_add_right _ _)
  constructor
  · intro h
    funext i
    let j : Fin (min k (k+b)+1) := ⟨i.val, by rw [hk]; exact i.isLt⟩
    exact congrFun h j
  · intro h
    funext j
    let i : Fin (k+1) := ⟨j.val, by have := j.isLt; omega⟩
    exact congrFun h i

def hardyReadObservation {m n : ℕ} (k : ℕ) (w : Path m n × Path m n) :
    Path m (min k n) × Path m n :=
  (returnPrefixObservation k w.1, w.2)

def hardyWordWeight {m n : ℕ} (P : StateKernel m) (v : Fin m)
    (w : Path m n × Path m n) : ℝ :=
  pathWeight P (rootMass v) w.1 * pathWeight P (rootMass v) w.2

theorem hardyWordWeight_nonneg {m n : ℕ} {P : StateKernel m} (hP : ∀ x y, 0 ≤ P x y) (v : Fin m)
    (w : Path m n × Path m n) : 0 ≤ hardyWordWeight P v w :=
  mul_nonneg (pathWeight_nonneg hP (rootMass_nonneg v) _) (pathWeight_nonneg hP (rootMass_nonneg v) _)

theorem sum_fixed_second_coordinate {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (r : β → ℝ) (y : β) (q : α → Prop) [DecidablePred q] (f : α → ℝ) :
    (∑ w : α × β, if q w.1 ∧ w.2 = y then p w.1 * r w.2 * f w.1 else 0) =
      r y * ∑ x, if q x then p x * f x else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : q x
    · simp only [h, true_and, if_true]
      ring
    · simp [h]
  · intro z _ hz
    simp [hz]
  · simp

theorem hardyWords_atom_residual {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {H : ℝ} (hH₀ : 0 ≤ H)
    (hH : ∀ x, hitMean P v x ≤ H) (k : ℕ) (hk : 1 ≤ k)
    (w₀ : Path m n × Path m n) (hT : k ≤ clippedReturnLength v w₀.1) :
    (∑ w : Path m n × Path m n, if hardyReadObservation k w = hardyReadObservation k w₀ then
      hardyWordWeight P v w * ((clippedReturnLength v w.1 : ℝ) - k) else 0) ≤
        H * ∑ w : Path m n × Path m n,
          if hardyReadObservation k w = hardyReadObservation k w₀ then hardyWordWeight P v w else 0 := by
  classical
  by_cases hkn : k ≤ n
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkn
    let u := pathPrefix k b w₀.1
    let p := pathWeight P (rootMass v) (n := k+b)
    have hStop (w : Path m (k+b)) (hw : pathPrefix k b w = u) :
        k ≤ clippedReturnLength v w := by
      have hp : returnPrefixObservation k w = returnPrefixObservation k w₀.1 :=
        returnPrefixObservation_eq_prefix_iff.mpr hw
      have hprev := returnPrefixObservation_refines (Nat.sub_le k 1) hp
      by_contra! h
      have h' : clippedReturnLength v w ≤ k-1 := by omega
      have ha := (clippedReturnLength_stopping v hprev).mp h'
      omega
    have hr := clippedReturn_residual_prefix_atom_le hP v u hk hStop hH
    have hp₀ : 0 ≤ p w₀.2 := pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) _
    have hobs (w : Path m (k+b) × Path m (k+b)) :
        hardyReadObservation k w = hardyReadObservation k w₀ ↔
          pathPrefix k b w.1 = u ∧ w.2 = w₀.2 := by
      simp only [hardyReadObservation, Prod.mk.injEq, returnPrefixObservation_eq_prefix_iff, u]
    simp only [hobs, hardyWordWeight]
    rw [sum_fixed_second_coordinate p p w₀.2 (fun w => pathPrefix k b w = u)
      (fun w => (clippedReturnLength v w : ℝ) - k)]
    have hrhs :
        (∑ w : Path m (k+b) × Path m (k+b),
          if pathPrefix k b w.1 = u ∧ w.2 = w₀.2 then p w.1 * p w.2 else 0) =
        p w₀.2 * ∑ w : Path m (k+b), if pathPrefix k b w = u then p w else 0 := by
      simpa only [mul_one] using
        sum_fixed_second_coordinate p p w₀.2 (fun w => pathPrefix k b w = u) (fun _ => 1)
    rw [hrhs, mul_left_comm H (p w₀.2)]
    apply mul_le_mul_of_nonneg_left _ hp₀
    simpa only [wordExpect, mul_ite, mul_zero, mul_one, p] using hr
  · have h₁ : (∑ w : Path m n × Path m n,
        if hardyReadObservation k w = hardyReadObservation k w₀ then
          hardyWordWeight P v w * ((clippedReturnLength v w.1 : ℝ) - k) else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      split
      · apply mul_nonpos_of_nonneg_of_nonpos (hardyWordWeight_nonneg hP.2.2.1 v w)
        apply sub_nonpos.mpr
        exact_mod_cast (clippedReturnLength_le v w.1).trans (by omega : n+1 ≤ k)
      · exact le_rfl
    exact h₁.trans (mul_nonneg hH₀ (Finset.sum_nonneg fun w _ => by
      split
      · exact hardyWordWeight_nonneg hP.2.2.1 v w
      · exact le_rfl))

theorem marked_interior_bridge_sum_le {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m n → ℝ} (hg : ∀ w, 0 ≤ g w)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H)
    (S T : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) (hT : ∀ b ∈ T, 0 < b) :
    π v * (∑ a ∈ S, ∑ b ∈ T, ((a : ℝ) + b + 1)^2 *
        wordExpect P (rootMass v) (fun w : Path m (a+(n+b)) =>
          returnCycleScore v w * g (pathPrefix n b (pathSuffix a (n+b) w)))) ≤
      15 * H^2 * wordExpect P π (fun u => avoidScore v u * g u) := by
  let M (a b : ℕ) (u : Path m n) :=
    ((a : ℝ) + b + 1)^2 * hitMass P v (u 0) a * hitMass P v (u (Fin.last n)) b
  calc
    _ = ∑ a ∈ S, ∑ b ∈ T, wordExpect P π (fun u => M a b u * (avoidScore v u * g u)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [mul_left_comm, marked_bridge_rooted_factor hP (hS a ha) (hT b hb) v g,
        ← wordExpect_const_mul]
      apply congrArg (wordExpect P π)
      funext u
      dsimp only [M]
      ring
    _ = wordExpect P π (fun u => (∑ a ∈ S, ∑ b ∈ T, M a b u) * (avoidScore v u * g u)) := by
      simp_rw [← wordExpect_sum_over]
      apply congrArg (wordExpect P π)
      funext u
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [← wordExpect_const_mul]
      apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
      intro u
      exact mul_le_mul_of_nonneg_right (hitMass_two_sided_second_le hP v (u 0) (u (Fin.last n)) hH₁ hH S T)
        (mul_nonneg (avoidScore_nonneg v _) (hg u))

theorem returnCycleScore_split {m n r : ℕ} (hn : 0 < n) (hr : 0 < r) (v : Fin m) (w : Path m (n+r)) :
    returnCycleScore v w =
      avoidScore v (Fin.tail (pathPrefix n r w)) * firstHitScore v (pathSuffix n r w) := by
  have hlast : pathSuffix n r w (Fin.last r) = w (Fin.last (n+r)) := rfl
  have hcond :
      ((∀ i : Fin n, Fin.tail (pathPrefix n r w) i ≠ v) ∧
        (∀ i : Fin r, Fin.init (pathSuffix n r w) i ≠ v)) ↔
      (∀ i : Fin (n+r), 0 < i.val → w i.castSucc ≠ v) := by
    constructor
    · rintro ⟨hp, hs⟩ i hi
      have hiN := i.isLt
      by_cases hi' : i.val ≤ n
      · let j : Fin n := ⟨i.val-1, by omega⟩
        have he : Fin.tail (pathPrefix n r w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change 0 + (i.val-1+1) = i.val
          omega
        exact he ▸ hp j
      · let j : Fin r := ⟨i.val-n, by omega⟩
        have he : Fin.init (pathSuffix n r w) j = w i.castSucc := by
          apply congrArg w
          apply Fin.ext
          change n + (i.val-n) = i.val
          omega
        exact he ▸ hs j
    · intro h
      constructor
      · intro j
        have hj := j.isLt
        let i : Fin (n+r) := ⟨j.val+1, by omega⟩
        have he : w i.castSucc = Fin.tail (pathPrefix n r w) j :=
          congrArg w (Fin.ext (Nat.zero_add _).symm)
        exact he ▸ h i (Nat.succ_pos _)
      · intro j
        let i : Fin (n+r) := ⟨n+j.val, by have := j.isLt; omega⟩
        exact h i (Nat.add_pos_left hn _)
  unfold returnCycleScore avoidScore firstHitScore
  simp only [← hcond, hlast]
  split_ifs <;> simp_all

theorem sum_returnCycle_prefix_moment {m n : ℕ} (P : StateKernel m) (v : Fin m)
    (hn : 0 < n) (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r) (c : ℕ → ℝ) (g : Path m n → ℝ) :
    (∑ r ∈ S, c r * wordExpect P (rootMass v) (fun w : Path m (n+r) =>
      returnCycleScore v w * g (pathPrefix n r w))) =
      wordExpect P (rootMass v) (fun u : Path m n =>
        (avoidScore v (Fin.tail u) * g u) * ∑ r ∈ S, c r * hitMass P v (u (Fin.last n)) r) := by
  calc
    _ = ∑ r ∈ S, c r * wordExpect P (rootMass v) (fun w : Path m (n+r) =>
        (avoidScore v (Fin.tail (pathPrefix n r w)) * g (pathPrefix n r w)) *
          firstHitScore v (pathSuffix n r w)) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply congrArg (c r * ·)
      apply congrArg (wordExpect P (rootMass v))
      funext w
      rw [returnCycleScore_split hn (hS r hr)]
      ring
    _ = ∑ r ∈ S, wordExpect P (rootMass v) (fun u : Path m n =>
        (avoidScore v (Fin.tail u) * g u) * (c r * hitMass P v (u (Fin.last n)) r)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [wordExpect_split P (rootMass v) (fun u => avoidScore v (Fin.tail u) * g u)
        (firstHitScore v), ← wordExpect_const_mul]
      apply congrArg (wordExpect P (rootMass v))
      funext u
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [← wordExpect_sum_over]
      apply congrArg (wordExpect P (rootMass v))
      funext u
      rw [Finset.mul_sum]

theorem returnCycle_interior_reverse_iff {m N : ℕ} (v : Fin m) (w : Path m N) :
    (∀ i : Fin N, 0 < i.val → revWord w i.castSucc ≠ v) ↔
      (∀ i : Fin N, 0 < i.val → w i.castSucc ≠ v) := by
  constructor
  · intro h i hi
    have hiN := i.isLt
    let j : Fin N := ⟨N-i.val, by omega⟩
    have he : revWord w j.castSucc = w i.castSucc := by
      apply congrArg w
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc]
      dsimp only [j]
      omega
    exact he ▸ h j (by change 0 < N-i.val; omega)
  · intro h i hi
    have hiN := i.isLt
    let j : Fin N := ⟨N-i.val, by omega⟩
    have he : revWord w i.castSucc = w j.castSucc := by
      apply congrArg w
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc]
      dsimp only [j]
      omega
    exact he.symm ▸ h j (by change 0 < N-i.val; omega)

theorem wordExpect_returnCycle_reverse {m N : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Path m N → ℝ) :
    wordExpect P (rootMass v) (fun w => returnCycleScore v w * g (revWord w)) =
      wordExpect P (rootMass v) (fun w => returnCycleScore v w * g w) := by
  apply mul_left_cancel₀ (hP.1 v).ne'
  rw [← wordExpect_at_head, ← wordExpect_at_head]
  let f (w : Path m N) := if w 0 = v then returnCycleScore v w * g w else 0
  calc
    _ = wordExpect P π (fun w => f (revWord w)) := by
      apply congrArg (wordExpect P π)
      funext w
      have hh : revWord w 0 = w (Fin.last N) := by simp [revWord]
      have hl : revWord w (Fin.last N) = w 0 := by
        apply congrArg w
        apply Fin.ext
        simp
      simp only [f, hh, returnCycleScore, hl, returnCycle_interior_reverse_iff]
      split_ifs <;> simp_all
    _ = _ := wordExpect_reverse hP.2.2.2.2.1 f

theorem windowValue_reverse {m N : ℕ} (F : Counts m → ℝ) (w : Fin N → Fin m)
    (t k : ℕ) (ht : t+k ≤ N) :
    windowValue F (revWord w) t k ht =
      windowValue F w (N-(t+k)) k (by omega) := by
  have hslice : wordSlice (revWord w) t k ht = revWord (wordSlice w (N-(t+k)) k (by omega)) := by
    funext i
    have hi := i.isLt
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  unfold windowValue
  rw [hslice, occupation_reverse]

theorem noAnchor_phase_avoidance {m t k : ℕ} (ht : 0 < t) (v : Fin m) (w : Path m (t+k)) :
    ((∀ i : Fin t, wordSlice w 1 t (by omega) i ≠ v) ∧
      (∀ i : Fin (k+1), pathSuffix t k w i ≠ v)) ↔
      (∀ i : Fin (t+k), Fin.tail w i ≠ v) := by
  constructor
  · rintro ⟨h₁, h₂⟩ i
    have hi := i.isLt
    by_cases hit : i.val < t
    · let j : Fin t := ⟨i.val, hit⟩
      have he : wordSlice w 1 t (by omega) j = Fin.tail w i :=
        congrArg w (Fin.ext (Nat.add_comm _ _))
      exact he ▸ h₁ j
    · let j : Fin (k+1) := ⟨i.val+1-t, by omega⟩
      have he : pathSuffix t k w j = Fin.tail w i := by
        apply congrArg w
        apply Fin.ext
        change t + (i.val+1-t) = i.val+1
        omega
      exact he ▸ h₂ j
  · intro h
    constructor
    · intro j
      have hj := j.isLt
      let i : Fin (t+k) := ⟨j.val, by omega⟩
      have he : Fin.tail w i = wordSlice w 1 t (by omega) j :=
        congrArg w (Fin.ext (Nat.add_comm _ _))
      exact he ▸ h i
    · intro j
      have hj := j.isLt
      let i : Fin (t+k) := ⟨t+j.val-1, by omega⟩
      have he : Fin.tail w i = pathSuffix t k w j := by
        apply congrArg w
        apply Fin.ext
        change t + j.val - 1 + 1 = t + j.val
        omega
      exact he ▸ h i

theorem noAnchor_phase_eq {m t k : ℕ} (ht : 0 < t) (P : StateKernel m) (v : Fin m)
    (g : Path m k → ℝ) :
    phaseExpect P v (fun w => avoidScore v w * g w) t =
      wordExpect P (rootMass v) (fun w : Path m (t+k) =>
        avoidScore v (Fin.tail w) * g (pathSuffix t k w)) := by
  unfold phaseExpect
  apply congrArg (wordExpect P (rootMass v))
  funext w
  have h := noAnchor_phase_avoidance ht v w
  unfold avoidScore
  simp only [← h]
  split_ifs <;> simp_all

theorem noAnchor_phase_zero {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Path m k → ℝ) :
    phaseExpect P v (fun w => avoidScore v w * g w) 0 = 0 := by
  unfold phaseExpect
  rw [wordExpect_root_head]
  apply Finset.sum_eq_zero
  intro z _
  let u : Path m k := pathSuffix 0 k (Fin.cons v z)
  have hu : u 0 = v := rfl
  have hz : avoidScore v u = 0 := by
    unfold avoidScore
    exact if_neg fun h => h 0 hu
  change transitionWeight P (Fin.cons v z) *
    (if ∀ i : Fin 0, wordSlice (Fin.cons v z) 1 0 (by omega) i ≠ v then avoidScore v u * g u else 0) = 0
  simp only [hz, zero_mul, ite_self, mul_zero]

theorem avoid_tail_mul_initial_hitMass_zero {m j : ℕ} (hj : 0 < j) {P : StateKernel m}
    (hrow : ∀ x, ∑ y, P x y = 1) (v : Fin m) (w : Path m j) :
    avoidScore v (Fin.tail w) * hitMass P v (w (Fin.last j)) 0 = 0 := by
  by_cases hv : w (Fin.last j) = v
  · have ha : ¬ ∀ i : Fin j, Fin.tail w i ≠ v := by
      intro h
      let i : Fin j := ⟨j-1, by omega⟩
      have he : Fin.tail w i = w (Fin.last j) := by
        apply congrArg w
        apply Fin.ext
        change j-1+1 = j
        omega
      exact h i (he.trans hv)
    simp only [avoidScore, if_neg ha, zero_mul]
  · rw [hitMass_zero hrow, tailMass_zero, if_neg hv, sub_self, mul_zero]

theorem wordExpect_hitMass_future_sum_of_avoid {m j : ℕ} (hj : 0 < j)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (v : Fin m)
    (g : Path m j → ℝ) :
    HasSum (fun r : ℕ => if 0 < r then
      wordExpect P (rootMass v) (fun w : Path m (j+r) =>
        returnCycleScore v w * g (pathPrefix j r w)) else 0)
      (wordExpect P (rootMass v) (fun w : Path m j => avoidScore v (Fin.tail w) * g w)) := by
  have hf (r : ℕ) :
      (if 0 < r then wordExpect P (rootMass v) (fun w : Path m (j+r) =>
        returnCycleScore v w * g (pathPrefix j r w)) else 0) =
        wordExpect P (rootMass v) (fun w : Path m j =>
          (avoidScore v (Fin.tail w) * g w) * hitMass P v (w (Fin.last j)) r) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      calc
        _ = wordExpect P (rootMass v) (fun w : Path m (j+r) =>
            (avoidScore v (Fin.tail (pathPrefix j r w)) * g (pathPrefix j r w)) *
              firstHitScore v (pathSuffix j r w)) := by
          apply congrArg (wordExpect P (rootMass v))
          funext w
          rw [returnCycleScore_split hj hr]
          ring
        _ = _ := wordExpect_split P (rootMass v)
          (fun u : Path m j => avoidScore v (Fin.tail u) * g u) (firstHitScore v)
    · have hr₀ : r = 0 := by omega
      subst r
      rw [if_neg hr]
      symm
      unfold wordExpect
      apply Finset.sum_eq_zero
      intro w _
      dsimp only
      rw [mul_right_comm (avoidScore v (Fin.tail w)) (g w),
        avoid_tail_mul_initial_hitMass_zero hj hP.2.2.2.1, zero_mul, mul_zero]
  simp_rw [hf, wordExpect]
  have hsum (w : Path m j) : HasSum
      (fun r : ℕ => pathWeight P (rootMass v) w *
        ((avoidScore v (Fin.tail w) * g w) * hitMass P v (w (Fin.last j)) r))
      (pathWeight P (rootMass v) w * (avoidScore v (Fin.tail w) * g w)) := by
    simpa only [mul_assoc, mul_one] using
      ((hitMass_hasSum hP v (w (Fin.last j))).mul_left (avoidScore v (Fin.tail w) * g w)).mul_left
        (pathWeight P (rootMass v) w)
  exact hasSum_sum fun w _ => hsum w

theorem hasSum_succ_of_zero {f : ℕ → ℝ} {s : ℝ} (h₀ : f 0 = 0) (hs : HasSum f s) :
    HasSum (fun i : ℕ => f (i+1)) s := by
  have h := hs.summable.tsum_eq_zero_add
  rw [hs.tsum_eq, h₀, zero_add] at h
  rw [h]
  exact ((summable_nat_add_iff 1).2 hs.summable).hasSum

noncomputable def noAnchorMarkedCharge {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Path m k → ℝ) (a b : ℕ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m ((a+1)+k+(b+1)) =>
    returnCycleScore v w * g (pathSuffix (a+1) k (pathPrefix ((a+1)+k) (b+1) w)))

theorem noAnchorMarkedCharge_hasSum {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (g : Path m k → ℝ) (a : ℕ) :
    HasSum (noAnchorMarkedCharge P v g a) (phaseExpect P v (fun w => avoidScore v w * g w) (a+1)) := by
  let G (u : Path m ((a+1)+k)) := g (pathSuffix (a+1) k u)
  have h := wordExpect_hitMass_future_sum_of_avoid (by omega : 0 < (a+1)+k) hP v G
  have hs := hasSum_succ_of_zero (by simp) h
  rw [noAnchor_phase_eq (Nat.succ_pos a) P v g]
  exact hs

theorem noAnchor_palm_as_return_pairs {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m k → ℝ} (hg : ∀ w, 0 ≤ g w) :
    Summable (fun z : ℕ × ℕ => noAnchorMarkedCharge P v g z.1 z.2) ∧
      π v * (∑' z : ℕ × ℕ, noAnchorMarkedCharge P v g z.1 z.2) =
        wordExpect P π (fun w => avoidScore v w * g w) := by
  let G (w : Path m k) := avoidScore v w * g w
  have hG (w : Path m k) : 0 ≤ G w := mul_nonneg (avoidScore_nonneg v w) (hg w)
  have hn (a : ℕ) := noAnchorMarkedCharge_hasSum hP v g a
  have hs := phaseExpect_summable hP v hG
  have hz : (fun z : ℕ × ℕ => 0) ≤ (fun z => noAnchorMarkedCharge P v g z.1 z.2) := by
    intro z
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) w)
        (mul_nonneg (by unfold returnCycleScore; split <;> norm_num) (hg _))
  have hprod : Summable (fun z : ℕ × ℕ => noAnchorMarkedCharge P v g z.1 z.2) := by
    apply (summable_prod_of_nonneg hz).2
    refine ⟨fun a => (hn a).summable, ?_⟩
    simp_rw [(hn _).tsum_eq]
    exact (summable_nat_add_iff 1).2 hs
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod]
  simp_rw [(hn _).tsum_eq]
  have hpalm := palmInversion hP v hG
  rw [hs.tsum_eq_zero_add, noAnchor_phase_zero P v g, zero_add] at hpalm
  exact hpalm

theorem tsum_prod_nat_antidiagonal {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' z : ℕ × ℕ, f z) = ∑' q : ℕ, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal q, f z := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h : Summable (fun u : Σ q : ℕ, Finset.HasAntidiagonal.antidiagonal q => f (e u)) :=
    e.summable_iff.mpr hf
  calc
    _ = ∑' u : Σ q : ℕ, Finset.HasAntidiagonal.antidiagonal q, f (e u) := (e.tsum_eq f).symm
    _ = ∑' q : ℕ, ∑' u : Finset.HasAntidiagonal.antidiagonal q, f u.val :=
      h.tsum_sigma' fun q => (hasSum_fintype _).summable
    _ = _ := by simp only [tsum_fintype, Finset.sum_coe_sort]

theorem noAnchorMarkedCharge_eq_slice {m k L : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Path m k → ℝ) (a b : ℕ) (hL : (a+1)+k+(b+1) = L) :
    noAnchorMarkedCharge P v g a b =
      wordExpect P (rootMass v) (fun w : Path m L =>
        returnCycleScore v w * g (wordSlice w (a+1) (k+1) (by omega))) := by
  subst L
  unfold noAnchorMarkedCharge
  apply congrArg (wordExpect P (rootMass v))
  funext w
  simp only [pathPrefix, pathSuffix, wordSlice_slice]
  rw [wordSlice_offset_eq w (Nat.zero_add (a+1)) (by omega) (by omega)]

theorem noAnchor_palm_by_return_length {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g : Path m k → ℝ} (hg : ∀ w, 0 ≤ g w) :
    π v * (∑' q : ℕ, wordExpect P (rootMass v) (fun w : Path m (q+k+2) =>
      returnCycleScore v w * ∑ a : Fin (q+1),
        g (wordSlice w (a.val+1) (k+1) (by have := a.isLt; omega)))) =
      wordExpect P π (fun w => avoidScore v w * g w) := by
  obtain ⟨hs, hpalm⟩ := noAnchor_palm_as_return_pairs hP v hg
  rw [← hpalm, tsum_prod_nat_antidiagonal hs]
  apply congrArg (π v * ·)
  apply tsum_congr
  intro q
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => noAnchorMarkedCharge P v g a b)]
  rw [← Fin.sum_univ_eq_sum_range (fun a : ℕ => noAnchorMarkedCharge P v g a (q-a))]
  rw [show wordExpect P (rootMass v) (fun w : Path m (q+k+2) =>
      returnCycleScore v w * (∑ a : Fin (q+1),
        g (wordSlice w (a.val+1) (k+1) (by have := a.isLt; omega)))) =
    ∑ a : Fin (q+1), wordExpect P (rootMass v) (fun w : Path m (q+k+2) =>
      returnCycleScore v w * g (wordSlice w (a.val+1) (k+1) (by have := a.isLt; omega))) by
    simp only [Finset.mul_sum, wordExpect_sum]]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  exact (noAnchorMarkedCharge_eq_slice (L := q+k+2) P v g a.val (q-a.val) (by omega)).symm

def bridgeWindow {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L) (t : ℕ) : ℝ :=
  if h : t+k ≤ L then windowValue F w t (k+1) (by omega) else 0

def bridgeCharge {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L) (t : ℕ) : ℝ :=
  (bridgeWindow (k := k) F w (t+1) - bridgeWindow (k := k) F w t)^2

theorem bridgeWindow_inside {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L) {t : ℕ}
    (ht : t+k ≤ L) :
    bridgeWindow (k := k) F w t = windowValue F w t (k+1) (by omega) := dif_pos ht

theorem bridgeWindow_reverse {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L) {t : ℕ}
    (ht : t+k ≤ L) :
    bridgeWindow (k := k) F (revWord w) t = bridgeWindow (k := k) F w (L-(t+k)) := by
  rw [bridgeWindow_inside F _ ht, bridgeWindow_inside F w (show L-(t+k)+k ≤ L by omega),
    windowValue_reverse]
  congr 1
  omega

theorem bridgeCharge_reverse_end {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L)
    (h : k+1 ≤ L) :
    bridgeCharge (k := k) F (revWord w) (L-(k+1)) = bridgeCharge (k := k) F w 0 := by
  unfold bridgeCharge
  rw [bridgeWindow_reverse F w (by omega), bridgeWindow_reverse F w (by omega)]
  rw [show L-(L-(k+1)+1+k) = 0 by omega, show L-(L-(k+1)+k) = 1 by omega]
  ring

theorem bridgeCharge_slice {m L k : ℕ} (F : Counts m → ℝ) (w : Path m L)
    (t : ℕ) (ht : t+(k+1) ≤ L) :
    bridgeCharge (k := k) F w t =
      bridgeCharge (k := k) F (wordSlice w t (k+2) (by omega)) 0 := by
  unfold bridgeCharge
  rw [bridgeWindow_inside F w (by omega), bridgeWindow_inside F w (by omega),
    bridgeWindow_inside F _ (by omega), bridgeWindow_inside F _ (by omega)]
  unfold windowValue
  rw [wordSlice_slice, wordSlice_slice]
  simp only [Nat.add_zero]

theorem bridgeWindow_prefix_zero {m k r : ℕ} (F : Counts m → ℝ) (w : Path m (k+1+r)) :
    bridgeWindow (k := k) F w 0 = F (occupation (Fin.init (pathPrefix (k+1) r w))) := by
  rw [bridgeWindow_inside F w (by omega)]
  unfold windowValue
  congr 1

theorem wordExpect_bridgeCharge {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : Counts m → ℝ) :
    wordExpect P π (fun w : Path m (k+1) => bridgeCharge (k := k) F w 0) =
      2 * shiftEnergy k 1 P π F := by
  unfold shiftEnergy
  rw [show 2 * (wordExpect P π _ / 2) = wordExpect P π _ by ring]
  apply congrArg (wordExpect P π)
  funext w
  unfold bridgeCharge
  rw [bridgeWindow_inside F w (by omega), bridgeWindow_inside F w (by omega)]

theorem bridgeCharge_prefix_zero {m k r : ℕ} (F : Counts m → ℝ) (w : Path m (k+1+r)) :
    bridgeCharge (k := k) F w 0 =
      bridgeCharge (k := k) F (pathPrefix (k+1) r w) 0 :=
  bridgeCharge_slice F w 0 (by omega)

theorem range_succ_image_sum {f : ℕ → ℝ} (Q : ℕ) :
    (∑ q ∈ Finset.range Q, f (q+1)) = ∑ r ∈ (Finset.range Q).image (·+1), f r :=
  (Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)).symm

theorem bridge_boundary_charge_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r) :
    π v * (∑ r ∈ S, ((r : ℝ) + 1)^2 *
      wordExpect P (rootMass v) (fun w : Path m (k+1+r) =>
        returnCycleScore v w * bridgeCharge (k := k) F w 0)) ≤
      6 * H^2 * (2 * shiftEnergy k 1 P π F) := by
  let g := fun w : Path m (k+1) => bridgeCharge (k := k) F w 0
  simp_rw [bridgeCharge_prefix_zero F]
  rw [sum_returnCycle_prefix_moment P v (by omega : 0 < k+1) S hS _ g]
  have h := rootedBoundary_weighted_residual_second_le hP v hH₁ hH (g := g)
    (fun _ => sq_nonneg _) S
  refine (mul_le_mul_of_nonneg_left h (hP.1 v).le).trans ?_
  calc
    _ = 6 * H^2 * (π v * wordExpect P (rootMass v) (fun w => avoidScore v (Fin.tail w) * g w)) := by ring
    _ ≤ _ := ?_
  rw [← wordExpect_at_head, ← wordExpect_bridgeCharge P π F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  change (if w 0 = v then avoidScore v (Fin.tail w) * g w else 0) ≤ g w
  unfold avoidScore
  split_ifs <;> simp only [one_mul, zero_mul, le_refl, g, bridgeCharge, sq_nonneg]

theorem bridge_boundary_square_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ)
    {H : ℝ} (hH : ∀ x, hitMean P v x ≤ H) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r) :
    π v * (∑ r ∈ S, (r : ℝ) *
      wordExpect P (rootMass v) (fun w : Path m (k+1+r) =>
        returnCycleScore v w * (bridgeWindow (k := k) F w 0 - c)^2)) ≤
      H * exitMoment P π v k F c := by
  simp_rw [bridgeWindow_prefix_zero F]
  rw [sum_returnCycle_prefix_moment P v (by omega : 0 < k+1) S hS (fun r => r)
    (fun u : Path m (k+1) => (F (occupation (Fin.init u)) - c)^2)]
  exact rootedBoundary_weighted_residual_mean_le hP v F c hH S

theorem bridge_range_antidiagonal_le (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) (Q : ℕ) :
    (∑ q ∈ Finset.range Q, ∑ a ∈ Finset.Icc 1 q, f a (q+1-a)) ≤
      ∑ a ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.Icc 1 Q, f a b := by
  let S := Finset.Icc 1 Q
  let T := (Finset.range Q).sigma (Finset.Icc 1)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1+1-x.2)
  rw [Finset.sum_sigma' (Finset.range Q) (Finset.Icc 1) (fun q a => f a (q+1-a)),
    ← Finset.sum_product (f := fun x : ℕ × ℕ => f x.1 x.2)]
  change ∑ x ∈ T, f (e x).1 (e x).2 ≤ ∑ y ∈ S.product S, f y.1 y.2
  have hinj : Set.InjOn e ↑T := by
    intro a ha b hb he
    have ha' := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (show a ∈ T from ha)).2).2
    have hb' := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (show b ∈ T from hb)).2).2
    have h₂ := congrArg Prod.fst he
    have h₁ := congrArg Prod.snd he
    change a.2 = b.2 at h₂
    change a.1+1-a.2 = b.1+1-b.2 at h₁
    exact Sigma.ext (by omega) (heq_of_eq h₂)
  rw [← Finset.sum_image (f := fun y : ℕ × ℕ => f y.1 y.2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x.1 x.2)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_sigma.mp hy
  have hq := Finset.mem_range.mp hy₁
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp hy₂
  apply Finset.mem_product.mpr
  dsimp only [e]
  exact ⟨Finset.mem_Icc.mpr ⟨ha₁, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem bridge_interior_eq_marked {m k L a b : ℕ}
    (P : StateKernel m) (v : Fin m) (F : Counts m → ℝ) (hL : a+(k+1+b) = L) :
    wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * bridgeCharge (k := k) F w a) =
    wordExpect P (rootMass v) (fun w : Path m (a+(k+1+b)) =>
      returnCycleScore v w * bridgeCharge (k := k) F
        (pathPrefix (k+1) b (pathSuffix a (k+1+b) w)) 0) := by
  subst L
  apply congrArg (wordExpect P (rootMass v))
  funext w
  apply congrArg (returnCycleScore v w * ·)
  simp only [pathPrefix, pathSuffix, wordSlice_slice, Nat.add_zero]
  exact bridgeCharge_slice F w a (by omega)

theorem wordExpect_returnCycle_mono {m L : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) {g h : Path m L → ℝ} (hle : ∀ w, g w ≤ h w) :
    wordExpect P (rootMass v) (fun w => returnCycleScore v w * g w) ≤
      wordExpect P (rootMass v) (fun w => returnCycleScore v w * h w) := by
  apply wordExpect_mono hP.2.2.1 (rootMass_nonneg v)
  intro w
  apply mul_le_mul_of_nonneg_left (hle w)
  unfold returnCycleScore
  split <;> norm_num

theorem bridge_return_reversal {m L k r : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ)
    (hL : k+1+r = L) :
    (wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * bridgeCharge (k := k) F w r) =
        wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * bridgeCharge (k := k) F w 0)) ∧
    (wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * (bridgeWindow (k := k) F w (r+1) - c)^2) =
        wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * (bridgeWindow (k := k) F w 0 - c)^2)) := by
  constructor
  · rw [← wordExpect_returnCycle_reverse hP v (fun w => bridgeCharge (k := k) F w r)]
    apply congrArg (wordExpect P (rootMass v))
    funext w
    rw [show r = L-(k+1) by omega, bridgeCharge_reverse_end F w (by omega)]
  · rw [← wordExpect_returnCycle_reverse hP v (fun w => (bridgeWindow (k := k) F w (r+1) - c)^2)]
    apply congrArg (wordExpect P (rootMass v))
    funext w
    rw [bridgeWindow_reverse F w (by omega), show L-(r+1+k) = 0 by omega]

noncomputable def bridgeStartCost {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Counts m → ℝ) (r : ℕ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m (k+1+r) =>
    returnCycleScore v w * bridgeCharge (k := k) F w 0)

noncomputable def bridgeBoundaryCost {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Counts m → ℝ) (c : ℝ) (r : ℕ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m (k+1+r) =>
    returnCycleScore v w * (bridgeWindow (k := k) F w 0 - c)^2)

noncomputable def bridgeInteriorCost {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Counts m → ℝ) (a b : ℕ) : ℝ :=
  ((a : ℝ) + b + 1)^2 * wordExpect P (rootMass v) (fun w : Path m (a+(k+1+b)) =>
    returnCycleScore v w * bridgeCharge (k := k) F
      (pathPrefix (k+1) b (pathSuffix a (k+1+b) w)) 0)

theorem bridge_interior_cost_nonneg {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (a b : ℕ) :
    0 ≤ bridgeInteriorCost (k := k) P v F a b := by
  apply mul_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) w)
      (mul_nonneg (by unfold returnCycleScore; split <;> norm_num) (sq_nonneg _))

noncomputable def bridgeNoAnchorCost {m k : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Counts m → ℝ) (c : ℝ) (q : ℕ) : ℝ :=
  wordExpect P (rootMass v) (fun w : Path m (k+1+(q+1)) => returnCycleScore v w *
    ∑ t ∈ Finset.Icc 1 (q+1), (bridgeWindow (k := k) F w t - c)^2)

theorem bridgeNoAnchorCost_le {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ) (q : ℕ) :
    bridgeNoAnchorCost (k := k) P v F c q ≤
      2 * (((q+1 : ℕ) : ℝ) + 1)^2 * bridgeStartCost (k := k) P v F (q+1) +
      (∑ a ∈ Finset.Icc 1 q, bridgeInteriorCost (k := k) P v F a (q+1-a)) +
      2 * (q+1 : ℕ) * bridgeBoundaryCost (k := k) P v F c (q+1) := by
  let r := q+1
  let e := ((r : ℝ) + 1)^2
  let L := k+1+r
  let a (w : Path m L) := bridgeWindow (k := k) F w
  let p := wordExpect (n := L) P (rootMass v)
  let σ := returnCycleScore (N := L) v
  let A (t : ℕ) := p (fun w => σ w * bridgeCharge (k := k) F w t)
  let B (t : ℕ) := p (fun w => σ w * (a w t - c)^2)
  have hrev := bridge_return_reversal (k := k) (r := r) hP v F c (rfl : k+1+r = L)
  have hA : A r = A 0 := hrev.1
  have hB : B (r+1) = B 0 := hrev.2
  calc
    _ ≤ p (fun w => σ w * (e * (∑ t ∈ Finset.range (r+1), bridgeCharge (k := k) F w t) +
        (r : ℝ) * ((a w 0 - c)^2 + (a w (r+1) - c)^2))) := by
      apply wordExpect_returnCycle_mono hP v
      intro w
      apply (TB.affine_bridge_sharp (a w) c r).trans
      gcongr
      · dsimp only [e]
        have h : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith only [h]
      · exact le_rfl
    _ = e * (∑ t ∈ Finset.range (r+1), A t) + r * (B 0 + B (r+1)) := by
      change wordExpect P (rootMass v) _ = _
      simp only [mul_add, mul_left_comm (σ _), wordExpect_add, wordExpect_const_mul,
        Finset.mul_sum, wordExpect_sum_over, A, B, p]
    _ = 2 * e * A 0 + (∑ t ∈ Finset.Icc 1 q, e * A t) + 2 * r * B 0 := by
      rw [hB, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega), hA,
        show Finset.Ico 1 r = Finset.Icc 1 q by
          ext t
          simp only [r, Finset.mem_Ico, Finset.mem_Icc]
          omega, ← Finset.mul_sum]
      ring
    _ = _ := by
      change 2 * e * _ + _ + 2 * (r : ℝ) * _ = 2 * e * _ + _ + 2 * (r : ℝ) * _
      congr 2
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
      simp only [A, p, σ, bridgeInteriorCost]
      rw [bridge_interior_eq_marked P v F (a := t) (b := q+1-t) (show t+(k+1+(q+1-t)) = L by
        dsimp only [L, r]
        omega)]
      congr 1
      dsimp only [e, r]
      rw [← Nat.cast_add, show t+(q+1-t) = q+1 by omega]

theorem bridgeNoAnchorCost_palm {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ) :
    π v * (∑' q : ℕ, bridgeNoAnchorCost (k := k) P v F c q) =
      wordExpect P π (fun w : Path m k => avoidScore v w * (F (occupation w) - c)^2) := by
  rw [← noAnchor_palm_by_return_length hP v (g := fun w : Path m k => (F (occupation w) - c)^2)
    (fun _ => sq_nonneg _)]
  apply congrArg (π v * ·)
  apply tsum_congr
  intro q
  unfold bridgeNoAnchorCost
  have he : k+1+(q+1) = q+k+2 := by omega
  rw [show (wordExpect P (rootMass v) (fun w : Path m (k+1+(q+1)) =>
      returnCycleScore v w * ∑ t ∈ Finset.Icc 1 (q+1), (bridgeWindow (k := k) F w t - c)^2)) =
    (fun L : ℕ => wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * ∑ t ∈ Finset.Icc 1 (q+1), (bridgeWindow (k := k) F w t - c)^2)) (q+k+2) by
    exact congrArg (fun L : ℕ => wordExpect P (rootMass v) (fun w : Path m L =>
      returnCycleScore v w * ∑ t ∈ Finset.Icc 1 (q+1), (bridgeWindow (k := k) F w t - c)^2)) he]
  apply congrArg (wordExpect P (rootMass v))
  funext w
  apply congrArg (returnCycleScore v w * ·)
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' _ 0 (q+1) 1, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [bridgeWindow_inside F w (by have := a.isLt; omega)]
  rfl

theorem noAnchor_affine_estimate {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (c : ℝ)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) :
    wordExpect P π (fun w : Path m k => avoidScore v w * (F (occupation w) - c)^2) ≤
      60 * H^2 * shiftEnergy k 1 P π F + 2 * H * exitMoment P π v k F c := by
  let E := 2 * shiftEnergy k 1 P π F
  let J := exitMoment P π v k F c
  let g := fun w : Path m (k+1) => bridgeCharge (k := k) F w 0
  have hE : 0 ≤ E := by
    change 0 ≤ 2 * shiftEnergy k 1 P π F
    rw [← wordExpect_bridgeCharge]
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) (sq_nonneg _)
  have h₀ (q : ℕ) : 0 ≤ π v * bridgeNoAnchorCost (k := k) P v F c q := by
    apply mul_nonneg (hP.1 v).le
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) w)
        (mul_nonneg (by unfold returnCycleScore; split <;> norm_num)
          (Finset.sum_nonneg fun t _ => sq_nonneg _))
  rw [← bridgeNoAnchorCost_palm hP v F c, ← tsum_mul_left]
  apply Real.tsum_le_of_sum_range_le h₀
  intro Q
  let S := (Finset.range Q).image (·+1)
  let T := Finset.Icc 1 Q
  have hS : ∀ r ∈ S, 0 < r := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    omega
  have hT : ∀ a ∈ T, 0 < a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hstart := bridge_boundary_charge_le (k := k) hP v F hH₁ hH S hS
  have hboundary := bridge_boundary_square_le (k := k) hP v F c hH S hS
  have hinterior := marked_interior_bridge_sum_le hP v (g := g) (fun _ => sq_nonneg _) hH₁ hH T T hT hT
  have hav : wordExpect P π (fun w => avoidScore v w * g w) ≤ E := by
    change _ ≤ 2 * shiftEnergy k 1 P π F
    rw [← wordExpect_bridgeCharge]
    apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
    intro w
    unfold avoidScore
    split <;> simp [g, bridgeCharge, sq_nonneg]
  have hinterior' : π v * (∑ a ∈ T, ∑ b ∈ T, bridgeInteriorCost (k := k) P v F a b) ≤
      15 * H^2 * E :=
    hinterior.trans (mul_le_mul_of_nonneg_left hav (by positivity))
  have hrect := bridge_range_antidiagonal_le (bridgeInteriorCost (k := k) P v F)
    (bridge_interior_cost_nonneg (k := k) hP v F) Q
  calc
    _ ≤ π v * (∑ q ∈ Finset.range Q,
        (2 * (((q+1 : ℕ) : ℝ) + 1)^2 * bridgeStartCost (k := k) P v F (q+1) +
        (∑ a ∈ Finset.Icc 1 q, bridgeInteriorCost (k := k) P v F a (q+1-a)) +
        2 * (q+1 : ℕ) * bridgeBoundaryCost (k := k) P v F c (q+1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (bridgeNoAnchorCost_le (k := k) hP v F c q) (hP.1 v).le
    _ = 2 * (π v * ∑ r ∈ S, ((r : ℝ) + 1)^2 * bridgeStartCost (k := k) P v F r) +
        π v * (∑ q ∈ Finset.range Q, ∑ a ∈ Finset.Icc 1 q, bridgeInteriorCost (k := k) P v F a (q+1-a)) +
        2 * (π v * ∑ r ∈ S, (r : ℝ) * bridgeBoundaryCost (k := k) P v F c r) := by
      simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_add, mul_left_comm (π v) 2]
      rw [range_succ_image_sum (f := fun r => ((r : ℝ) + 1)^2 * bridgeStartCost (k := k) P v F r),
        range_succ_image_sum (f := fun r => (r : ℝ) * bridgeBoundaryCost (k := k) P v F c r)]
    _ ≤ 2 * (6 * H^2 * E) + 15 * H^2 * E + 2 * (H * J) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hstart (by norm_num))
        ((mul_le_mul_of_nonneg_left hrect (hP.1 v).le).trans hinterior'))
        (mul_le_mul_of_nonneg_left hboundary (by norm_num))
    _ ≤ _ := by
      have h : 0 ≤ H^2 * E := mul_nonneg (sq_nonneg _) hE
      dsimp only [E, J] at h ⊢
      nlinarith only [h]

theorem clippedReturnBlock_take_count {m N : ℕ} (v : Fin m) (w : Path m N)
    (hw : w 0 = v) (r : ℕ) :
    ((clippedReturnBlock v w).take r).count v = if 0 < r then 1 else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    let l := List.ofFn (Fin.tail w)
    have hnone : v ∉ l.take (min r (l.findIdx (· == v))) := by
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hil : i < l.length := by rw [List.length_take] at hi; omega
      have hi' : i < l.findIdx (· == v) := by rw [List.length_take] at hi; omega
      have he : l[i] = v := by simpa only [List.getElem_take] using hget
      exact (beq_eq_false_iff_ne.mp (List.not_of_lt_findIdx hi')) he
    have hlist : List.ofFn w = v :: l := by rw [List.ofFn_succ, hw]; rfl
    rw [clippedReturnBlock, clippedReturnLength, hlist]
    change (((v :: l).take (l.findIdx (· == v) + 1)).take (r+1)).count v = _
    rw [List.take_succ_cons, List.take_succ_cons, List.take_take,
      List.count_cons_self, List.count_eq_zero_of_not_mem hnone]
    simp

theorem excursionPrefixLength_zero {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) :
    excursionPrefixLength v ω 0 = 0 := by simp [excursionPrefixLength]

theorem excursionPrefixLength_succ {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N) (i : ℕ) :
    excursionPrefixLength v ω (i+1) =
      clippedReturnLength v (ω 0) + excursionPrefixLength v (Fin.tail ω) i := by
  unfold excursionPrefixLength
  rw [List.ofFn_succ, List.take_succ_cons, List.flatMap_cons, List.length_append, clippedReturnBlock_length]
  rfl

theorem excursionPrefixLength_self {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) :
    excursionPrefixLength v ω K = (excursionConcatenation v ω).length := by
  unfold excursionPrefixLength excursionConcatenation
  rw [List.take_of_length_le (show (List.ofFn ω).length ≤ K by simp)]

theorem excursionCount_before {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N)
    (hω : ∀ i, ω i 0 = v) (r : ℕ) :
    ((excursionConcatenation v ω).take r).count v =
      ∑ i : Fin K, if excursionPrefixLength v ω i.val < r then 1 else 0 := by
  induction K generalizing r with
  | zero => simp [excursionConcatenation]
  | succ K ih =>
    let ω' := Fin.tail ω
    let d := clippedReturnLength v (ω 0)
    have hconcat : excursionConcatenation v ω =
        clippedReturnBlock v (ω 0) ++ excursionConcatenation v ω' := by
      simp only [excursionConcatenation, List.ofFn_succ, List.flatMap_cons]
      rfl
    rw [hconcat, List.take_append, List.count_append, clippedReturnBlock_length,
      clippedReturnBlock_take_count v _ (hω 0), ih ω' (fun i => hω i.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, excursionPrefixLength_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, excursionPrefixLength_succ]
    apply if_congr _ rfl rfl
    change (excursionPrefixLength v ω' i.val < r-d ↔ d+excursionPrefixLength v ω' i.val < r)
    omega

theorem excursionCount_complete {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (hω : ∀ i, ω i 0 = v) (n : ℕ) (hn : n < K+1) :
    ((excursionConcatenation v ω).take (n+1)).count v =
      1 + ∑ i : Fin (K+1), if excursionPrefixLength v ω (i.val+1) ≤ n then 1 else 0 := by
  rw [excursionCount_before v ω hω, Fin.sum_univ_succ]
  simp only [Fin.val_zero, excursionPrefixLength_zero, if_pos (Nat.succ_pos _)]
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ excursionPrefixLength v ω ((Fin.last K).val+1) ≤ n := by
    rw [Fin.val_last, excursionPrefixLength_self]
    exact fun h => (not_le_of_gt hn) ((excursionConcatenation_length v ω).trans h)
  rw [if_neg hlast, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]

theorem wordExpect_root_ignore_nonroot {m N : ℕ} (P : StateKernel m) (v : Fin m)
    {f g : Path m N → ℝ} (hfg : ∀ w, w 0 = v → f w = g w) :
    wordExpect P (rootMass v) f = wordExpect P (rootMass v) g := by
  simp only [wordExpect_root_head]
  exact Finset.sum_congr rfl fun z _ => congrArg (transitionWeight P (Fin.cons v z) * ·)
    (hfg (Fin.cons v z) rfl)

theorem productExpect_root_ignore_nonroot {m N K : ℕ} (P : StateKernel m) (v : Fin m)
    {f g : (Fin K → Path m N) → ℝ}
    (hfg : ∀ ω, (∀ i, ω i 0 = v) → f ω = g ω) :
    productExpect (fun w => pathWeight P (rootMass v) w) f =
      productExpect (fun w => pathWeight P (rootMass v) w) g := by
  unfold productExpect
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ∀ i, ω i 0 = v
  · rw [hfg ω hω]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    have hz : (∏ i, pathWeight P (rootMass v) (ω i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pathWeight, rootMass, hi])
    rw [hz, zero_mul, zero_mul]

def listStrictReturn {m : ℕ} (v : Fin m) (l : List (Fin m)) : ℕ :=
  l.tail.findIdx (· == v) + 1

theorem clippedReturnLength_list {m N : ℕ} (v : Fin m) (w : Path m N) :
    listStrictReturn v (List.ofFn w) = clippedReturnLength v w := by
  rw [listStrictReturn, List.ofFn_succ]
  rfl

theorem listStrictReturn_take {m : ℕ} (v : Fin m) (l : List (Fin m)) (n : ℕ) :
    listStrictReturn v (l.take (n+1)) = min n (listStrictReturn v l - 1) + 1 := by
  cases l with
  | nil => simp [listStrictReturn]
  | cons x l => simp [listStrictReturn, List.take_succ_cons]

theorem excursionConcatenation_succ {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N) :
    excursionConcatenation v ω =
      clippedReturnBlock v (ω 0) ++ excursionConcatenation v (Fin.tail ω) := by
  rw [excursionConcatenation, List.ofFn_succ, List.flatMap_cons]
  rfl

theorem clippedReturnBlock_cons {m N : ℕ} (v : Fin m) (w : Path m N) :
    clippedReturnBlock v w = w 0 ::
      (List.ofFn (Fin.tail w)).take ((List.ofFn (Fin.tail w)).findIdx (· == v)) := by
  unfold clippedReturnBlock clippedReturnLength
  rw [List.ofFn_succ, List.take_succ_cons]
  rfl

theorem excursionConcatenation_starts_at_anchor {m N K : ℕ}
    (v : Fin m) (ω : Fin (K+1) → Path m N) (hw : ω 0 0 = v) :
    ∃ u, excursionConcatenation v ω = v :: u := by
  rw [excursionConcatenation_succ, clippedReturnBlock_cons, hw, List.cons_append]
  exact ⟨_, rfl⟩

theorem excursionConcatenation_strictReturn {m N K : ℕ}
    (v : Fin m) (ω : Fin (K+1+1) → Path m N) (hw : ∀ i, ω i 0 = v) :
    listStrictReturn v (excursionConcatenation v ω) = clippedReturnLength v (ω 0) := by
  obtain ⟨u, hu⟩ := excursionConcatenation_starts_at_anchor v (Fin.tail ω) (hw (Fin.succ 0))
  rw [excursionConcatenation_succ, clippedReturnBlock_cons, List.cons_append, hu]
  unfold listStrictReturn clippedReturnLength
  simp only [List.tail_cons, List.findIdx_append, List.findIdx_take,
    List.length_take, List.findIdx_cons, beq_self_eq_true, cond_true]
  rw [min_self, min_eq_left List.findIdx_le_length, if_neg (lt_irrefl _), Nat.zero_add]

noncomputable def completeListCost {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (l : List (Fin m)) : ℝ :=
  let d := listStrictReturn v (l.take (n+1))
  if d ≤ n then
    ((l.take (n+1)).count v - 1 : ℕ) *
      (F (listOccupation (l.take n)) - F (listOccupation ((l.drop d).take n)))^2
  else 0

theorem completeListCost_take {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (hn : 1 ≤ n) (l : List (Fin m)) :
    completeListCost v n F (l.take (2*n)) = completeListCost v n F l := by
  unfold completeListCost
  simp only [List.take_take, min_eq_left (show n+1 ≤ 2*n by omega), min_eq_left (show n ≤ 2*n by omega)]
  split_ifs with hd
  · rw [List.drop_take, List.take_take, min_eq_left (show n ≤ 2*n-listStrictReturn v (l.take (n+1)) by omega)]
  · rfl

theorem completeListCost_full {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ) (l : List (Fin m)) :
    completeListCost v n F l =
      if listStrictReturn v l ≤ n then
        ((l.take (n+1)).count v - 1 : ℕ) *
          (F (listOccupation (l.take n)) - F (listOccupation ((l.drop (listStrictReturn v l)).take n)))^2
      else 0 := by
  unfold completeListCost
  rw [listStrictReturn_take]
  have hd : 0 < listStrictReturn v l := Nat.succ_pos _
  by_cases h : listStrictReturn v l ≤ n
  · rw [if_pos h, min_eq_right (by omega), Nat.sub_add_cancel (by omega), if_pos h]
  · rw [if_neg h, min_eq_left (by omega)]
    exact if_neg (by omega)

theorem completeDeletionCost_sum_eq_word {m N K : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (hn : 1 ≤ n) (hK : 2*n ≤ K+1+1) (hN : 2*n ≤ N+1) :
    (∑ i : Fin (K+1+1), completeDeletionCost (N := N) P v n F i) =
      wordExpect P (rootMass v) (fun w : Path m N => completeListCost v n F (List.ofFn w)) := by
  rw [completeDeletionCost_sum_eq_multiplicity]
  calc
    _ = productExpect (fun w : Path m N => pathWeight P (rootMass v) w)
        (fun ω : Fin (K+1+1) → Path m N => completeListCost v n F (excursionConcatenation v ω)) := by
      apply productExpect_root_ignore_nonroot P v
      intro ω hw
      have hnK : n < K+1+1 := by omega
      have hcount := excursionCount_complete v ω hw n hnK
      rw [completeListCost_full, excursionConcatenation_strictReturn v ω hw]
      unfold excursionShiftedWindow excursionWindow
      let s : ℕ := ∑ i : Fin (K+1+1), if excursionPrefixLength v ω (i.val+1) ≤ n then 1 else 0
      have hcast : (s : ℝ) = ∑ i : Fin (K+1+1),
          if excursionPrefixLength v ω (i.val+1) ≤ n then (1 : ℝ) else 0 := by
        simp only [s, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp
      rw [hcount]
      change _ = if clippedReturnLength v (ω 0) ≤ n then ((1+s-1 : ℕ) : ℝ) * _ else 0
      rw [show 1+s-1 = s by omega, hcast]
      split_ifs with hd
      · rfl
      · have hzero (i : Fin (K+1+1)) : ¬ excursionPrefixLength v ω (i.val+1) ≤ n := by
          rw [excursionPrefixLength_succ]
          omega
        simp only [if_neg (hzero _), Finset.sum_const_zero, zero_mul]
    _ = productExpect (fun w : Path m N => pathWeight P (rootMass v) w)
        (fun ω : Fin (K+1+1) → Path m N =>
          completeListCost v n F ((excursionConcatenation v ω).take (2*n))) := by
      simp only [completeListCost_take v n F hn]
    _ = wordExpect P (rootMass v) (fun w : Path m N => completeListCost v n F ((List.ofFn w).take (2*n))) :=
      excursionProduct_prefix_law hP.2.2.2.1 v (2*n) hK hN (completeListCost v n F)
    _ = _ := by simp only [completeListCost_take v n F hn]

theorem listStrictReturn_after_block {m N : ℕ} (v : Fin m) (w : Path m N) (z : List (Fin m)) :
    listStrictReturn v (clippedReturnBlock v w ++ v :: z) = clippedReturnLength v w := by
  rw [clippedReturnBlock_cons, List.cons_append]
  unfold listStrictReturn clippedReturnLength
  simp only [List.tail_cons, List.findIdx_append, List.findIdx_take,
    List.length_take, List.findIdx_cons, beq_self_eq_true, cond_true]
  rw [min_self, min_eq_left List.findIdx_le_length, if_neg (lt_irrefl _), Nat.zero_add]

theorem completeListCost_after_block {m N : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (w : Path m N) (hw : w 0 = v)
    (u : List (Fin m)) (h : clippedReturnLength v w ≤ n) :
    completeListCost v n F (clippedReturnBlock v w ++ v :: u) =
      (((v :: u).take (n+1-clippedReturnLength v w)).count v : ℝ) *
        (F (listOccupation ((clippedReturnBlock v w ++ v :: u).take n)) -
        F (listOccupation ((v :: u).take n)))^2 := by
  rw [completeListCost_full, listStrictReturn_after_block, if_pos h, List.take_append,
    clippedReturnBlock_length, List.take_of_length_le (by rw [clippedReturnBlock_length]; omega),
    List.count_append]
  have hc : (clippedReturnBlock v w).count v = 1 := by
    have hp : 0 < (clippedReturnBlock v w).length := by
      rw [clippedReturnBlock_length]
      exact clippedReturnLength_pos v w
    simpa only [List.take_of_length_le le_rfl, if_pos hp] using
      clippedReturnBlock_take_count v w hw (clippedReturnBlock v w).length
  rw [hc, show ∀ x : ℕ, 1+x-1 = x from fun x => by omega,
    ← clippedReturnBlock_length v w, List.drop_append_length]

theorem futureRenewalWeight_eq_count {m n : ℕ} (v : Fin m) (z : Path m n) {d : ℕ} (hd : d ≤ n) :
    futureRenewalWeight v z d = ((List.ofFn z).take (n+1-d)).count v := by
  let u := wordSlice z 0 (n+1-d) (by omega)
  let e : Fin (n+1-d) ↪ Fin (n+1) :=
    ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+1) => i.val) h)⟩
  have hu : List.ofFn u = (List.ofFn z).take (n+1-d) := by
    rw [show u = wordSlice z 0 (n+1-d) (by omega) from rfl, list_ofFn_wordSlice, List.drop_zero]
  rw [← hu, ← occupation_eq_count_ofFn]
  simp only [occupation, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    futureRenewalWeight]
  let f (i : Fin (n+1)) : ℝ := if d+i.val ≤ n ∧ z i = v then 1 else 0
  calc
    (∑ i, f i) = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply if_neg
      intro hp
      apply hi
      have h : i.val < n+1-d := by have := hp.1; omega
      exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      have h : d + (e i).val ≤ n := by
        change d+i.val ≤ n
        have := i.isLt
        omega
      have hz : z (e i) = u i := congrArg z (Fin.ext (Nat.zero_add _).symm)
      simp only [f, h, true_and, hz]

theorem completeListCost_append_take {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (u z : List (Fin m)) (r : ℕ) (hr : n+1 ≤ r)
    (hd : listStrictReturn v ((u ++ z).take (n+1)) ≤ u.length) :
    completeListCost v n F (u ++ z.take r) = completeListCost v n F (u ++ z) := by
  have ht (t : ℕ) (ht : t ≤ u.length+r) :
      (u ++ z.take r).take t = (u ++ z).take t := by
    simp only [List.take_append, List.take_take]
    rw [min_eq_left (by omega : t-u.length ≤ r)]
  unfold completeListCost
  rw [ht (n+1) (by omega), ht n (by omega)]
  dsimp only
  split_ifs with hdn
  · let d := listStrictReturn v ((u ++ z).take (n+1))
    have hdrop : ((u ++ z.take r).drop d).take n = ((u ++ z).drop d).take n := by
      have hd' : d ≤ u.length := hd
      have h := congrArg (List.drop d) (ht (n+d) (by omega))
      rw [List.drop_take, List.drop_take, Nat.add_sub_cancel] at h
      exact h
    rw [hdrop]
  · rfl

theorem completeListCost_root_pair {m n N : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    (hn : 1 ≤ n) (hN : 2*n ≤ N+1) :
    wordExpect P (rootMass v) (fun w : Path m N => completeListCost v n F (List.ofFn w)) =
      wordExpect P (rootMass v) (fun w : Path m n =>
        if clippedReturnLength v w ≤ n then
          wordExpect P (rootMass v) (fun z : Path m n =>
            futureRenewalWeight v z (clippedReturnLength v w) *
              (F (listOccupation ((clippedReturnBlock v w ++ List.ofFn z).take n)) -
                F (listOccupation ((List.ofFn z).take n)))^2)
        else 0) := by
  let f := completeListCost v n F
  let B (l q : List (Fin m)) :=
    let d := listStrictReturn v l
    if d ≤ n then f (l.take d ++ q) else 0
  have hP' := hP.2.2.2.1
  have hnN : n ≤ N := by omega
  have hout (w : Path m N) (hw : ¬ clippedReturnLength v w ≤ n) :
      f ((List.ofFn w).take (2*n)) = 0 := by
    rw [show f ((List.ofFn w).take (2*n)) = f (List.ofFn w) from completeListCost_take v n F hn _]
    unfold f
    rw [completeListCost_full, clippedReturnLength_list, if_neg hw]
  calc
    _ = wordExpect P (rootMass v) (fun w : Path m N => f ((List.ofFn w).take (2*n))) := by
      simp only [f, completeListCost_take v n F hn]
    _ = wordExpect P (rootMass v) (fun w : Path m N => wordExpect P (rootMass v)
        (fun z : Path m N => B (List.ofFn w) (List.ofFn z))) := by
      rw [wordExpect_restart_if_clipped hP' v f (2*n) hN]
      apply congrArg (wordExpect P (rootMass v))
      funext w
      change _ = wordExpect P (rootMass v) (fun z : Path m N =>
        if listStrictReturn v (List.ofFn w) ≤ n then f ((List.ofFn w).take
          (listStrictReturn v (List.ofFn w)) ++ List.ofFn z) else 0)
      rw [clippedReturnLength_list]
      let d := clippedReturnLength v w
      by_cases hd : d ≤ n
      · have hd₀ : 0 < d := clippedReturnLength_pos v w
        have hd' : d < 2*n := by omega
        rw [if_pos (show clippedReturnLength v w < 2*n from hd')]
        simp only [if_pos (show clippedReturnLength v w ≤ n from hd)]
        apply congrArg (wordExpect P (rootMass v))
        funext z
        have htake : (clippedReturnBlock v w ++ (List.ofFn z).take (2*n-d)).take (2*n) =
            (clippedReturnBlock v w ++ List.ofFn z).take (2*n) := by
          rw [List.take_append, List.take_append (l₂ := List.ofFn z), clippedReturnBlock_length,
            List.take_take, min_self]
        exact (completeListCost_take v n F hn _).symm.trans
          ((congrArg f htake).trans (completeListCost_take v n F hn _))
      · simp only [if_neg (show ¬ clippedReturnLength v w ≤ n from hd)]
        by_cases hd' : d < 2*n
        · rw [if_pos hd']
          apply congrArg (wordExpect P (rootMass v))
          funext z
          have hn' : n+1 ≤ (clippedReturnBlock v w).length := by
            rw [clippedReturnBlock_length]
            omega
          unfold f completeListCost
          rw [List.take_append_of_le_length hn', clippedReturnBlock, List.take_take,
            min_eq_left (by omega : n+1 ≤ clippedReturnLength v w), listStrictReturn_take,
            clippedReturnLength_list, min_eq_left (by omega : n ≤ clippedReturnLength v w-1),
            if_neg (Nat.not_succ_le_self n)]
        · rw [if_neg hd', hout w hd, wordExpect_const, mul_zero]
    _ = wordExpect P (rootMass v) (fun w : Path m N => wordExpect P (rootMass v)
        (fun z : Path m N => B ((List.ofFn w).take (n+1)) ((List.ofFn z).take (n+1)))) := by
      apply congrArg (wordExpect P (rootMass v))
      funext w
      apply wordExpect_root_ignore_nonroot P v
      intro z hz
      dsimp only [B]
      rw [listStrictReturn_take, clippedReturnLength_list]
      let d := clippedReturnLength v w
      by_cases hd : d ≤ n
      · have hpos : 0 < d := clippedReturnLength_pos v w
        rw [min_eq_right (by omega : d-1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ d),
          if_pos (show clippedReturnLength v w ≤ n from hd), List.take_take,
          min_eq_left (by omega : d ≤ n+1), if_pos hd]
        apply (completeListCost_append_take v n F (clippedReturnBlock v w) (List.ofFn z) (n+1) le_rfl ?_).symm
        rw [clippedReturnBlock_length, listStrictReturn_take,
          show List.ofFn z = v :: List.ofFn (Fin.tail z) by rw [List.ofFn_succ, hz]; rfl,
          listStrictReturn_after_block, min_eq_right (by omega : d-1 ≤ n),
          Nat.sub_add_cancel (by omega : 1 ≤ d)]
      · rw [if_neg (show ¬ clippedReturnLength v w ≤ n from hd),
          min_eq_left (by omega : n ≤ d-1), if_neg (Nat.not_succ_le_self n)]
    _ = wordExpect P (rootMass v) (fun w : Path m n => wordExpect P (rootMass v)
        (fun z : Path m n => B (List.ofFn w) (List.ofFn z))) := by
      have hp (b : List (Fin m)) := wordExpect_take_list_prefix hP' (rootMass v) (B b) (n+1) hnN le_rfl
      simp only [hp]
      rw [wordExpect_take_list_prefix hP' (rootMass v)
        (fun l => wordExpect P (rootMass v) (fun z : Path m n => B l ((List.ofFn z).take (n+1))))
        (n+1) hnN le_rfl]
      have hall (z : Path m n) : (List.ofFn z).take (n+1) = List.ofFn z :=
        List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
      simp only [hall]
    _ = _ := by
      apply wordExpect_root_ignore_nonroot P v
      intro w hw
      dsimp only [B]
      rw [clippedReturnLength_list]
      split_ifs with hd
      · apply wordExpect_root_ignore_nonroot P v
        intro z hz
        rw [futureRenewalWeight_eq_count v z hd]
        unfold f
        rw [show List.ofFn z = v :: List.ofFn (Fin.tail z) by rw [List.ofFn_succ, hz]; rfl]
        exact completeListCost_after_block v n F w hw _ hd
      · simp only [wordExpect, mul_zero, Finset.sum_const_zero]

theorem list_ofFn_revWord {m N : ℕ} (w : Fin N → Fin m) :
    List.ofFn (revWord w) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

theorem reversedPrefix_stationary_list {m n : ℕ} (w : Path m (n+n)) (t : ℕ) (ht : t ≤ n) :
    (List.ofFn (returnPrefixObservation t (revWord (pathPrefix n n w)))).reverse =
      ((List.ofFn w).drop (n-t)).take (t+1) := by
  have ht' : min t n = t := min_eq_left ht
  have h : (revWord (returnPrefixObservation t (revWord (pathPrefix n n w)))) =
      wordSlice w (n-t) (min t n+1) (by omega) := by
    funext i
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev, Nat.zero_add, ht']
    have hi : i.val < t+1 := by simpa only [ht'] using i.isLt
    omega
  rw [← list_ofFn_revWord, h, list_ofFn_wordSlice, ht']

theorem reversedExcursionValue_stationary {m k : ℕ} (F : Counts m → ℝ)
    (w : Path m (k+1+(k+1))) {t : ℕ} (ht : t ≤ k+1) :
    reversedExcursionValue F (k+1) t (revWord (pathPrefix (k+1) (k+1) w))
      (pathSuffix (k+1) (k+1) w) =
        bridgeWindow (k := k) F w (k+1-t) := by
  let n := k+1
  unfold reversedExcursionValue
  rw [reversedPrefix_stationary_list w t ht, list_ofFn_pathSuffix]
  have hdrop : ((List.ofFn w).drop (n-t)).drop (t+1) = ((List.ofFn w).drop n).drop 1 := by
    rw [List.drop_drop, List.drop_drop, show n-t+(t+1) = n+1 by omega]
  rw [← hdrop, List.take_append_drop, bridgeWindow_inside F w (by omega)]
  unfold windowValue
  rw [← listOccupation_ofFn, list_ofFn_wordSlice]

theorem wordExpect_reverse_at_center {m a b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (f : Path m a → Path m b → ℝ) :
    wordExpect P π (fun w => if pathSuffix a b w 0 = v then
        f (revWord (pathPrefix a b w)) (pathSuffix a b w) else 0) =
      π v * wordExpect P (rootMass v) (fun u => wordExpect P (rootMass v) (f u)) := by
  let g (u : Path m a) (z : Path m b) := if z 0 = v then f u z else 0
  change wordExpect P π (fun w => g (revWord (pathPrefix a b w)) (pathSuffix a b w)) = _
  rw [wordExpect_split_reverse_general hP g, Finset.sum_eq_single v]
  · congr 1
    apply congrArg (wordExpect P (rootMass v))
    funext u
    apply wordExpect_root_ignore_nonroot P v
    intro z hz
    exact if_pos hz
  · intro x _ hx
    have hz (u : Path m a) : wordExpect P (rootMass x) (g u) = 0 := by
      calc
        _ = wordExpect P (rootMass x) (fun _ => 0) := wordExpect_root_ignore_nonroot P x (fun z hz =>
          if_neg (fun hv => hx (hz.symm.trans hv)))
        _ = _ := by simp [wordExpect]
    simp only [hz]
    simp only [wordExpect, mul_zero, Finset.sum_const_zero]
  · simp

theorem hardyWord_expect_pair {m n : ℕ} (P : StateKernel m) (v : Fin m)
    (g : Path m n → Path m n → ℝ) :
    (∑ w : Path m n × Path m n, hardyWordWeight P v w * g w.1 w.2) =
      wordExpect P (rootMass v) (fun u => wordExpect P (rootMass v) (g u)) := by
  rw [Fintype.sum_prod_type]
  simp only [hardyWordWeight, wordExpect, Finset.mul_sum, mul_assoc]

theorem reversedExcursionValue_zero_rooted {m n : ℕ} (F : Counts m → ℝ)
    (u w : Path m n) (hroot : u 0 = w 0) :
    reversedExcursionValue F n 0 u w = F (listOccupation ((List.ofFn w).take n)) := by
  unfold reversedExcursionValue
  have hu : List.ofFn (returnPrefixObservation 0 u) = [u 0] := by
    rw [List.ofFn_succ]
    simp [returnPrefixObservation, wordSlice]
  rw [hu, hroot]
  have hlist : [w 0] ++ (List.ofFn w).drop 1 = List.ofFn w := by
    rw [List.ofFn_succ]
    rfl
  rw [List.reverse_singleton, hlist]

def completeFutureMark {m n : ℕ} (v : Fin m) (u : Path m n) (q : Fin (n+1)) : Prop :=
  0 < q.val ∧ u q = v ∧ ∀ i : Fin (n+1), 0 < i.val → i.val < q.val → u i ≠ v

noncomputable def completeFutureMarkScore {m n : ℕ} (v : Fin m) (u : Path m n) (q : Fin (n+1)) : ℝ := by
  classical
  exact if completeFutureMark v u q then 1 else 0

theorem completeFutureMark_unique {m n : ℕ} (v : Fin m) (u : Path m n)
    {q p : Fin (n+1)} (hq : completeFutureMark v u q) (hp : completeFutureMark v u p) :
    q = p := by
  apply Fin.ext
  by_contra hne
  obtain hlt | hlt := lt_or_gt_of_ne hne
  · exact hp.2.2 q hq.1 hlt hq.2.1
  · exact hq.2.2 p hp.1 hlt hp.2.1

theorem sum_completeFutureMarkScore_le_one {m n : ℕ} (v : Fin m) (u : Path m n) :
    (∑ q : Fin (n+1), completeFutureMarkScore v u q) ≤ 1 := by
  classical
  by_cases h : ∃ q, completeFutureMark v u q
  · obtain ⟨q, hq⟩ := h
    rw [Finset.sum_eq_single q]
    · simp [completeFutureMarkScore, hq]
    · intro p _ hp
      exact if_neg fun hm => hp (completeFutureMark_unique v u hm hq)
    · simp
  · have hz (q : Fin (n+1)) : completeFutureMarkScore v u q = 0 :=
      if_neg fun hq => h ⟨q, hq⟩
    simp only [hz, Finset.sum_const_zero, zero_le_one]

theorem clippedReturnLength_ge_iff_avoid {m n : ℕ} (v : Fin m) (w : Path m n)
    (q : Fin (n+1)) (hq : 0 < q.val) :
    q.val ≤ clippedReturnLength v w ↔ ∀ i : Fin n, i.val+1 < q.val → w i.succ ≠ v := by
  let p := q.val-1
  have hp : p ≤ n := by have := q.isLt; omega
  constructor
  · intro h i hi hv
    have hbad := (clippedReturnLength_le_iff_visit v w hp).2 ⟨i, by omega, hv⟩
    omega
  · intro h
    by_contra hn
    obtain ⟨i, hi, hv⟩ := (clippedReturnLength_le_iff_visit v w hp).1 (by omega)
    exact h i (by omega) hv

theorem completeFutureMark_stitch {m n : ℕ} (v : Fin m) (w : Path m (n+n))
    (q : Fin (n+1)) (hq : 0 < q.val) :
    let u := wordSlice w (n-q.val) (n+1) (by have := q.isLt; omega)
    ((pathSuffix n n w) 0 = v ∧ q.val ≤ clippedReturnLength v (revWord (pathPrefix n n w))) ↔
      completeFutureMark v u q := by
  have hqn : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  let u := wordSlice w (n-q.val) (n+1) (by omega)
  have hseam : pathSuffix n n w 0 = u q := by
    apply congrArg w
    apply Fin.ext
    change n+0 = n-q.val+q.val
    omega
  have hin (i : Fin n) (hi : i.val+1 < q.val) :
      revWord (pathPrefix n n w) i.succ = u ⟨q.val-(i.val+1), by omega⟩ := by
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_succ]
    change 0+(n+1-(i.val+1)-1) = n-q.val+(q.val-(i.val+1))
    omega
  have hout (j : Fin (n+1)) (hj : 0 < j.val) (hjq : j.val < q.val) :
      u j = revWord (pathPrefix n n w) (⟨q.val-j.val-1, by omega⟩ : Fin n).succ := by
    apply congrArg w
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_succ]
    change n-q.val+j.val = 0+(n+1-(q.val-j.val-1+1)-1)
    omega
  change _ ↔ completeFutureMark v u q
  constructor
  · rintro ⟨hhead, hstop⟩
    refine ⟨hq, hseam ▸ hhead, ?_⟩
    intro j hj hjq
    rw [hout j hj hjq]
    exact (clippedReturnLength_ge_iff_avoid v _ q hq).1 hstop _
      (by change q.val-j.val-1+1 < q.val; omega)
  · rintro ⟨_, hv, ha⟩
    exact ⟨hseam.symm ▸ hv, (clippedReturnLength_ge_iff_avoid v _ q hq).2 fun i hi => by
      rw [hin i hi]
      exact ha _ (by change 0 < q.val-(i.val+1); omega) (by change q.val-(i.val+1) < q.val; omega)⟩

theorem futureAnchorVisits_count {m n : ℕ} (v : Fin m) (u : Path m n) :
    futureAnchorVisits v u = (List.ofFn (Fin.tail u)).count v := by
  rw [← occupation_eq_count_ofFn]
  unfold futureAnchorVisits occupation
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if u i.succ = v then (1 : ℝ) else 0) = ((if u i.succ = v then 1 else 0 : ℕ) : ℝ)
  split <;> norm_num

theorem futureRenewalWeight_le_stitch_visits {m n : ℕ} (v : Fin m) (w : Path m (n+n))
    (q : Fin (n+1)) (hq : 0 < q.val) :
    futureRenewalWeight v (pathSuffix n n w) q.val ≤
      futureAnchorVisits v (wordSlice w (n-q.val) (n+1) (by have := q.isLt; omega)) := by
  have hqn : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  let u := wordSlice w (n-q.val) (n+1) (by omega)
  rw [futureRenewalWeight_eq_count v _ hqn, futureAnchorVisits_count]
  have he : (List.ofFn (pathSuffix n n w)).take (n+1-q.val) =
      (List.ofFn (Fin.tail u)).drop (q.val-1) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      rw [min_eq_left (Nat.sub_le _ _)]
      omega
    · intro i hi hj
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      apply congrArg w
      apply Fin.ext
      change n+i = n-q.val+(q.val-1+i+1)
      omega
  rw [he]
  exact_mod_cast List.Sublist.count_le v (List.drop_sublist _ _)

noncomputable def hardyStep {m n : ℕ} (v : Fin m) (F : Counts m → ℝ)
    (q : Fin (n+1)) (w z : Path m n) : ℝ :=
  if 0 < q.val ∧ q.val ≤ clippedReturnLength v w then
    futureRenewalWeight v z q.val *
      (reversedExcursionValue F n q.val w z - reversedExcursionValue F n (q.val-1) w z)^2
  else 0

theorem hardyStep_le_charge {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (q : Fin (k+1+1)) :
    π v * wordExpect P (rootMass v) (fun w => wordExpect P (rootMass v) (hardyStep v F q w)) ≤
    wordExpect P π (fun w => completeFutureMarkScore v w q * futureAnchorVisits v w *
      bridgeCharge (k := k) F w 0) := by
  let n := k+1
  let g (w : Path m n) := completeFutureMarkScore v w q * futureAnchorVisits v w *
      bridgeCharge (k := k) F w 0
  rw [← wordExpect_reverse_at_center hP v (hardyStep v F q)]
  have hqN : q.val ≤ n := Nat.lt_succ_iff.mp q.isLt
  rw [← wordExpect_slice hP g (t := n-q.val) (N := n+n) (by omega)]
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  let u := wordSlice w (n-q.val) (n+1) (by omega)
  change (if pathSuffix n n w 0 = v then
    hardyStep v F q (revWord (pathPrefix n n w)) (pathSuffix n n w) else 0) ≤ g u
  by_cases hq : 0 < q.val
  · have he := completeFutureMark_stitch v w q hq
    change (pathSuffix n n w 0 = v ∧ q.val ≤ clippedReturnLength v (revWord (pathPrefix n n w))) ↔
        completeFutureMark v u q at he
    by_cases hm : completeFutureMark v u q
    · obtain ⟨hroot, hstop⟩ := he.2 hm
      rw [if_pos hroot, hardyStep, if_pos ⟨hq, hstop⟩,
        reversedExcursionValue_stationary F w hqN,
        reversedExcursionValue_stationary F w (by omega : q.val-1 ≤ n)]
      have hg : (bridgeWindow (k := k) F w (n-q.val) -
          bridgeWindow (k := k) F w (n-(q.val-1)))^2 = bridgeCharge (k := k) F u 0 := by
        rw [show n-(q.val-1) = n-q.val+1 by omega, ← bridgeCharge_slice F w (n-q.val) (by omega)]
        unfold bridgeCharge
        ring
      rw [hg]
      unfold g completeFutureMarkScore
      rw [if_pos hm, one_mul]
      exact mul_le_mul_of_nonneg_right (futureRenewalWeight_le_stitch_visits v w q hq) (sq_nonneg _)
    · have hz : ¬ (pathSuffix n n w 0 = v ∧ q.val ≤ clippedReturnLength v (revWord (pathPrefix n n w))) :=
        fun h => hm (he.1 h)
      by_cases hroot : pathSuffix n n w 0 = v
      · have hnot : ¬ (0 < q.val ∧ q.val ≤ clippedReturnLength v (revWord (pathPrefix n n w))) :=
          fun h => hz ⟨hroot, h.2⟩
        simp only [hroot, if_pos, hardyStep, if_neg hnot, g, completeFutureMarkScore, if_neg hm, zero_mul, le_refl]
      · simp only [if_neg hroot, g, completeFutureMarkScore, if_neg hm, zero_mul, le_refl]
  · have hm : ¬ completeFutureMark v u q := fun h => hq h.1
    simp only [hardyStep, if_neg (fun h : 0 < q.val ∧ _ => hq h.1),
      ite_self, g, completeFutureMarkScore, if_neg hm, zero_mul, le_refl]

theorem hardyStepSum_eq_clipped {m n : ℕ} (v : Fin m) (F : Counts m → ℝ) (w z : Path m n) :
    (∑ j : Fin (n+1), hardyStep v F j w z) =
      ∑ t ∈ Finset.range (clippedReturnLength v w), futureRenewalWeight v z (t+1) *
        (reversedExcursionValue F n (t+1) w z - reversedExcursionValue F n t w z)^2 := by
  let L := clippedReturnLength v w
  let g (t : ℕ) := futureRenewalWeight v z (t+1) *
        (reversedExcursionValue F n (t+1) w z - reversedExcursionValue F n t w z)^2
  rw [Fin.sum_univ_succ]
  simp only [hardyStep, Fin.val_zero, Nat.lt_irrefl, false_and, ite_false, zero_add, Fin.val_succ,
    Nat.add_sub_cancel, Nat.succ_pos, true_and]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if t+1 ≤ L then g t else 0)]
  let S := Finset.range (min n L)
  have hleft : ∑ t ∈ Finset.range n, (if t+1 ≤ L then g t else 0) = ∑ t ∈ S, g t := by
    calc
      _ = ∑ t ∈ S, (if t+1 ≤ L then g t else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))
        intro t ht hs
        have ht' := Finset.mem_range.mp ht
        have hs' : ¬ t < min n L := fun hh => hs (Finset.mem_range.mpr hh)
        exact if_neg (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_range.mp ht
        exact if_pos (by omega)
  rw [hleft]
  apply Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _))
  intro t ht hs
  have ht' := Finset.mem_range.mp ht
  have hs' : ¬ t < min n L := fun hh => hs (Finset.mem_range.mpr hh)
  simp only [g, futureRenewalWeight_cutoff v z _ (by omega : n < t+1), zero_mul]

theorem hardy_complete_rhs_le_charge {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    π v * (∑ w : Path m (k+1) × Path m (k+1), hardyWordWeight P v w *
        ∑ t ∈ Finset.range (clippedReturnLength v w.1), futureRenewalWeight v w.2 (t+1) *
          (reversedExcursionValue F (k+1) (t+1) w.1 w.2 -
            reversedExcursionValue F (k+1) t w.1 w.2)^2) ≤
    wordExpect P π (fun w : Path m (k+1) =>
      futureAnchorVisits v w * bridgeCharge (k := k) F w 0) := by
  simp_rw [← hardyStepSum_eq_clipped]
  rw [show (∑ w : Path m (k+1) × Path m (k+1), hardyWordWeight P v w * ∑ j, hardyStep v F j w.1 w.2) =
      ∑ j, ∑ w : Path m (k+1) × Path m (k+1), hardyWordWeight P v w * hardyStep v F j w.1 w.2
    by simp only [Finset.mul_sum]; exact Finset.sum_comm]
  simp_rw [hardyWord_expect_pair]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun q _ => hardyStep_le_charge (k := k) hP v F q).trans ?_
  rw [← wordExpect_sum]
  apply wordExpect_mono hP.2.2.1 (fun x => (hP.1 x).le)
  intro w
  simp only [← Finset.sum_mul]
  have hn : 0 ≤ futureAnchorVisits v w := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (sum_completeFutureMarkScore_le_one v w) hn)
    (sq_nonneg _)

theorem returnCycleScore_eq_strictReturn {m r : ℕ} (v : Fin m) (u : Path m (r+1)) :
    returnCycleScore v u = strictReturnScore v u := by
  have hlast : Fin.tail u (Fin.last r) = u (Fin.last (r+1)) := rfl
  have havo : (∀ i : Fin (r+1), 0 < i.val → u i.castSucc ≠ v) ↔
      ∀ i : Fin r, Fin.init (Fin.tail u) i ≠ v := by
    constructor
    · intro h i
      exact h i.succ (Nat.succ_pos _)
    · intro h i hi
      let j : Fin r := ⟨i.val-1, by have := i.isLt; omega⟩
      have he : Fin.init (Fin.tail u) j = u i.castSucc := by
        apply congrArg u
        apply Fin.ext
        change i.val-1+1 = i.val
        omega
      exact he ▸ h j
  unfold returnCycleScore strictReturnScore firstHitScore
  simp only [havo, hlast, and_comm]

theorem wordExpect_clippedReturn_prefix {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (i : Fin n) (g : Path m (i.val+1) → ℝ) :
    wordExpect P (rootMass v) (fun w : Path m n =>
      if clippedReturnLength v w = i.val+1 then
        g (wordSlice w 0 (i.val+2) (by have := i.isLt; omega)) else 0) =
      wordExpect P (rootMass v) (fun u => returnCycleScore v u * g u) := by
  rw [← wordExpect_prefix hP.2.2.2.1 (rootMass v)
    (fun u : Path m (i.val+1) => returnCycleScore v u * g u) (by have := i.isLt; omega : i.val+1 ≤ n)]
  apply congrArg (wordExpect P (rootMass v))
  funext w
  rw [returnCycleScore_eq_strictReturn, strictReturnScore_prefix_ite v w i]
  split <;> simp_all

theorem sum_clippedReturn_parts {n L : ℕ} (hL : 0 < L) (g : ℕ → ℝ) :
    (∑ i : Fin n, if L = i.val+1 then g (i.val+1) else 0) =
      if L ≤ n then g L else 0 := by
  by_cases h : L ≤ n
  · let i : Fin n := ⟨L-1, by omega⟩
    have hi : L = i.val+1 := by change L = L-1+1; omega
    rw [if_pos h, Finset.sum_eq_single i, if_pos hi, ← hi]
    · intro j _ hj
      exact if_neg fun h' => hj (Fin.ext (by omega))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    exact if_neg (by omega)

theorem completeReverse_append {m n r : ℕ} (v : Fin m) (u : Path m r) (z : Path m n)
    (hu : u 0 = v) (hz : z 0 = v) :
    (List.ofFn (revWord u)).take r ++ List.ofFn z =
      (List.ofFn u).reverse ++ (List.ofFn z).drop 1 := by
  have hl : r < (List.ofFn (revWord u)).length := by simp
  have hlast : (List.ofFn (revWord u))[r] = v := by
    rw [List.getElem_ofFn]
    have he : revWord u ⟨r, by omega⟩ = u 0 := by
      apply congrArg u
      apply Fin.ext
      simp only [Fin.val_rev, Nat.sub_self, Fin.val_zero]
    exact he.trans hu
  have hr : (List.ofFn (revWord u)).take r ++ [v] = List.ofFn (revWord u) := by
    rw [← hlast, List.take_append_getElem hl, List.take_of_length_le (by rw [List.length_ofFn])]
  calc
    _ = (List.ofFn (revWord u)).take r ++ [v] ++ (List.ofFn z).drop 1 := by
      have hz' : List.ofFn z = v :: List.ofFn (Fin.tail z) := by
        rw [List.ofFn_succ, hz]
        rfl
      rw [List.append_assoc, hz']
      rfl
    _ = _ := by rw [hr, list_ofFn_revWord]

theorem completeLeft_pair_reversal {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    wordExpect P (rootMass v) (fun w : Path m n =>
      if clippedReturnLength v w ≤ n then
        wordExpect P (rootMass v) (fun z : Path m n =>
          futureRenewalWeight v z (clippedReturnLength v w) *
            (F (listOccupation ((clippedReturnBlock v w ++ List.ofFn z).take n)) -
              F (listOccupation ((List.ofFn z).take n)))^2)
      else 0) =
    (∑ w : Path m n × Path m n, hardyWordWeight P v w *
      (futureRenewalWeight v w.2 (clippedReturnLength v w.1) *
        (reversedExcursionValue F n (clippedReturnLength v w.1) w.1 w.2 -
          reversedExcursionValue F n 0 w.1 w.2)^2)) := by
  let G (q : ℕ) (u : Path m q) (z : Path m n) :=
    futureRenewalWeight v z q *
      (F (listOccupation (((List.ofFn u).take q ++ List.ofFn z).take n)) -
        F (listOccupation ((List.ofFn z).take n)))^2
  let J (q : ℕ) (u : Path m q) (z : Path m n) :=
    futureRenewalWeight v z q *
      (F (listOccupation (((List.ofFn u).reverse ++ (List.ofFn z).drop 1).take n)) -
        F (listOccupation ((List.ofFn z).take n)))^2
  let p (i : Fin n) (w : Path m n) := wordSlice w 0 (i.val+2) (by have := i.isLt; omega)
  have hpair (i : Fin n) :
      wordExpect P (rootMass v) (fun u : Path m (i.val+1) =>
        returnCycleScore v u * wordExpect P (rootMass v) (G (i.val+1) u)) =
      wordExpect P (rootMass v) (fun u : Path m (i.val+1) =>
        returnCycleScore v u * wordExpect P (rootMass v) (J (i.val+1) u)) := by
    rw [← wordExpect_returnCycle_reverse hP v (fun u => wordExpect P (rootMass v) (G (i.val+1) u))]
    apply wordExpect_root_ignore_nonroot P v
    intro u hu
    apply congrArg (returnCycleScore v u * ·)
    apply wordExpect_root_ignore_nonroot P v
    intro z hz
    simp only [G, J, completeReverse_append v u z hu hz]
  rw [hardyWord_expect_pair P v (fun w z : Path m n =>
    futureRenewalWeight v z (clippedReturnLength v w) *
      (reversedExcursionValue F n (clippedReturnLength v w) w z -
        reversedExcursionValue F n 0 w z)^2)]
  calc
    _ = ∑ i : Fin n, wordExpect P (rootMass v) (fun u : Path m (i.val+1) =>
        returnCycleScore v u * wordExpect P (rootMass v) (G (i.val+1) u)) := by
      simp_rw [← wordExpect_clippedReturn_prefix hP v]
      rw [← wordExpect_sum]
      apply congrArg (wordExpect P (rootMass v))
      funext w
      let g (q : ℕ) := wordExpect P (rootMass v) (fun z : Path m n =>
        futureRenewalWeight v z q *
          (F (listOccupation (((List.ofFn w).take q ++ List.ofFn z).take n)) -
            F (listOccupation ((List.ofFn z).take n)))^2)
      change (if clippedReturnLength v w ≤ n then g (clippedReturnLength v w) else 0) = _
      rw [← sum_clippedReturn_parts (clippedReturnLength_pos v w) g]
      apply Finset.sum_congr rfl
      intro i _
      simp only [G, g, list_ofFn_wordSlice, List.drop_zero, List.take_take, min_eq_left (Nat.le_succ _)]
    _ = ∑ i : Fin n, wordExpect P (rootMass v) (fun u : Path m (i.val+1) =>
        returnCycleScore v u * wordExpect P (rootMass v) (J (i.val+1) u)) :=
      Finset.sum_congr rfl fun i _ => hpair i
    _ = _ := by
      simp_rw [← wordExpect_clippedReturn_prefix hP v]
      rw [← wordExpect_sum]
      apply wordExpect_root_ignore_nonroot P v
      intro w hw
      let g (q : ℕ) := wordExpect P (rootMass v) (fun z : Path m n =>
        futureRenewalWeight v z q * (reversedExcursionValue F n q w z -
          reversedExcursionValue F n 0 w z)^2)
      calc
        _ = ∑ i : Fin n, if clippedReturnLength v w = i.val+1 then g (i.val+1) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          apply if_congr Iff.rfl _ rfl
          apply wordExpect_root_ignore_nonroot P v
          intro z hz
          have he : List.ofFn (returnPrefixObservation (i.val+1) w) = List.ofFn (p i w) := by
            dsimp only [p, returnPrefixObservation]
            rw [list_ofFn_wordSlice, list_ofFn_wordSlice, min_eq_left (show i.val+1 ≤ n by omega)]
          simp only [J, reversedExcursionValue_zero_rooted F w z (hw.trans hz.symm)]
          unfold reversedExcursionValue
          rw [he]
        _ = if clippedReturnLength v w ≤ n then g (clippedReturnLength v w) else 0 :=
          sum_clippedReturn_parts (clippedReturnLength_pos v w) g
        _ = _ := by
          split_ifs with hl
          · rfl
          · simp only [futureRenewalWeight_cutoff v _ _ (by omega : n < clippedReturnLength v w),
              zero_mul, wordExpect, mul_zero, Finset.sum_const_zero]

theorem hardy_weighted_complete_words {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    {H : ℝ} (hH₀ : 0 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) :
    (∑ w : Path m n × Path m n, hardyWordWeight P v w *
      (futureRenewalWeight v w.2 (clippedReturnLength v w.1) *
        (reversedExcursionValue F n (clippedReturnLength v w.1) w.1 w.2 -
          reversedExcursionValue F n 0 w.1 w.2)^2)) ≤
      4*(H+1) * ∑ w : Path m n × Path m n, hardyWordWeight P v w *
        ∑ k ∈ Finset.range (clippedReturnLength v w.1), futureRenewalWeight v w.2 (k+1) *
          (reversedExcursionValue F n (k+1) w.1 w.2 - reversedExcursionValue F n k w.1 w.2)^2 := by
  classical
  let obs (k : ℕ) := hardyReadObservation (m := m) (n := n) k
  have hrefine j k (hjk : j ≤ k) w w' (h : obs k w = obs k w') : obs j w = obs j w' := by
    have hz := congrArg (fun b : Path m (min k n) × Path m n => b.2) h
    exact Prod.ext (returnPrefixObservation_refines hjk (congrArg Prod.fst h)) hz
  have hstop (k : ℕ) (w w' : Path m n × Path m n) (h : obs k w = obs k w') :
      (clippedReturnLength v w.1 ≤ k ↔ clippedReturnLength v w'.1 ≤ k) :=
    clippedReturnLength_stopping v (congrArg Prod.fst h)
  have hV (k : ℕ) (w w' : Path m n × Path m n) (h : obs k w = obs k w')
      (_ : k ≤ clippedReturnLength v w.1) :
      reversedExcursionValue F n k w.1 w.2 = reversedExcursionValue F n k w'.1 w'.2 := by
    have hpre := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    change returnPrefixObservation k w.1 = returnPrefixObservation k w'.1 at hpre
    change w.2 = w'.2 at hz
    rw [reversedExcursionValue, reversedExcursionValue, hpre, hz]
  have hw (k : ℕ) (w w' : Path m n × Path m n) (h : obs 0 w = obs 0 w') :
      futureRenewalWeight v w.2 k = futureRenewalWeight v w'.2 k :=
    congrArg (fun Z : Path m n => futureRenewalWeight v Z k)
      (congrArg (fun b : Path m (min 0 n) × Path m n => b.2) h)
  exact TB.hardy_weights (hardyWordWeight P v) (hardyWordWeight_nonneg hP.2.2.1 v)
    obs hrefine (fun w => clippedReturnLength v w.1)
    (fun w => clippedReturnLength_pos v w.1) hstop
    (fun k w => reversedExcursionValue F n k w.1 w.2) hV
    H hH₀ (fun k hk w hT => hardyWords_atom_residual hP v hH₀ hH k hk w hT)
    (fun k w => futureRenewalWeight v w.2 k) (fun k w => futureRenewalWeight_nonneg v w.2 k)
    (fun k w => futureRenewalWeight_decreasing v w.2 k) (n+1)
    (fun k w hk => futureRenewalWeight_cutoff v w.2 k hk) hw

theorem completeDeletionCost_sum_charge_le {m k N K : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    (hK : 2*(k+1) ≤ K+1+1) (hN : 2*(k+1) ≤ N+1)
    {H : ℝ} (hH₀ : 0 ≤ H) (hH : ∀ x, hitMean P v x ≤ H) :
    π v * (∑ i : Fin (K+1+1), completeDeletionCost (N := N) P v (k+1) F i) ≤
      4 * (H+1) * wordExpect P π (fun w : Path m (k+1) =>
        futureAnchorVisits v w * bridgeCharge (k := k) F w 0) := by
  rw [completeDeletionCost_sum_eq_word hP v (k+1) F (by omega) hK hN,
    completeListCost_root_pair hP v F (by omega) hN,
    completeLeft_pair_reversal hP v F]
  have h := mul_le_mul_of_nonneg_left
    (hardy_weighted_complete_words (n := k+1) hP v F hH₀ hH) (hP.1 v).le
  refine h.trans ?_
  rw [mul_left_comm (π v)]
  exact mul_le_mul_of_nonneg_left (hardy_complete_rhs_le_charge hP v F)
    (mul_nonneg (by norm_num) (add_nonneg hH₀ zero_le_one))

theorem avg_completeDeletionCost_le {m k N K : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) (F : Counts m → ℝ)
    (hK : 2*(k+1) ≤ K+1+1) (hN : 2*(k+1) ≤ N+1)
    {H : ℝ} (hH₀ : 0 ≤ H) (hH : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H) :
    (∑ v ∈ heavyAnchors π, anchorMass π v *
      ∑ i : Fin (K+1+1), completeDeletionCost (N := N) P v (k+1) F i) ≤
      16 * (k+1 : ℕ) * (H+1) * shiftEnergy k 1 P π F := by
  have h := average_complete_of_palm_charge hm hP hH₀ (g := fun w : Path m (k+1) =>
      bridgeCharge (k := k) F w 0) (fun _ => sq_nonneg _)
    (fun v => ∑ i : Fin (K+1+1), completeDeletionCost (N := N) P v (k+1) F i)
    (fun v hv => completeDeletionCost_sum_charge_le (k := k) hP v F hK hN hH₀ (hH v hv))
  rw [wordExpect_bridgeCharge] at h
  exact h.trans_eq (by ring)

theorem excursionWindow_variance_deletion {m N K n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    variance (fun ω : Fin (K+1) → Path m N => ∏ i, pathWeight P (rootMass v) (ω i))
      (fun ω => F (excursionWindow v n ω)) ≤
      2 * ∑ i, ∑ ω : Fin (K+1) → Path m N,
        (∏ j, pathWeight P (rootMass v) (ω j)) *
          (F (excursionWindow v n ω) - F (excursionWindowDelete v n i ω))^2 := by
  have hp₀ (u : Path m N) : 0 ≤ pathWeight P (rootMass v) u :=
    pathWeight_nonneg hP.2.2.1 (rootMass_nonneg v) u
  have hp₁ : (∑ u : Path m N, pathWeight P (rootMass v) u) = 1 := by
    simpa only [wordExpect, mul_one] using wordExpect_root_one (n := N) hP.2.2.2.1 v
  exact TB.efron_stein_two (K+1) (fun _ u => pathWeight P (rootMass v) u)
    (fun _ => hp₀) (fun _ => hp₁) (fun ω => F (excursionWindow v n ω))
    (fun i ω => F (excursionWindowDelete v n i ω))
    (fun i ω u => congrArg F (excursionWindowDelete_update v n i ω u))

theorem excursionPrefixLength_step {m N K : ℕ} (v : Fin m)
    (ω : Fin (K+1) → Path m N) (i : Fin (K+1)) :
    excursionPrefixLength v ω (i.val+1) =
      excursionPrefixLength v ω i.val + clippedReturnLength v (ω i) := by
  have hi : i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  unfold excursionPrefixLength
  rw [← List.take_append_getElem hi, List.getElem_ofFn, List.flatMap_append, List.length_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, clippedReturnBlock_length]

theorem excursionWindowDelete_late {m N K : ℕ} (v : Fin m) (n : ℕ)
    (ω : Fin (K+1) → Path m N) (i : Fin (K+1)) (hi : n ≤ excursionPrefixLength v ω i.val) :
    excursionWindowDelete v n i ω = excursionWindow v n ω := by
  unfold excursionWindowDelete excursionWindow excursionConcatenation
  rw [list_ofFn_deleteCoord, List.eraseIdx_eq_take_drop_succ, List.flatMap_append]
  rw [List.take_append_of_le_length hi]
  have he : List.ofFn ω = (List.ofFn ω).take i.val ++ (List.ofFn ω).drop i.val :=
    (List.take_append_drop _ _).symm
  nth_rewrite 2 [he]
  rw [List.flatMap_append, List.take_append_of_le_length hi]

noncomputable def terminalDeletionCost {m N K : ℕ} (P : StateKernel m)
    (v : Fin m) (n : ℕ) (F : Counts m → ℝ) (i : Fin (K+1)) : ℝ :=
  productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
    (fun ω => if excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1) then
      (F (excursionWindow v n ω) - F (excursionWindowDelete v n i ω))^2 else 0)

theorem excursion_deletion_sum_sectors {m N K : ℕ} (P : StateKernel m)
    (v : Fin m) (n : ℕ) (F : Counts m → ℝ) (i : Fin (K+1)) :
    productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
      (fun ω => (F (excursionWindow v n ω) - F (excursionWindowDelete v n i ω))^2) =
      completeDeletionCost (N := N) P v n F i + terminalDeletionCost (N := N) P v n F i := by
  unfold completeDeletionCost terminalDeletionCost productExpect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← mul_add]
  congr 1
  by_cases hl : n ≤ excursionPrefixLength v ω i.val
  · have hnext := excursionPrefixLength_step v ω i
    have hp := clippedReturnLength_pos v (ω i)
    simp only [excursionWindowDelete_late v n ω i hl, sub_self, zero_pow (by decide : 2 ≠ 0),
      if_neg (show ¬ excursionPrefixLength v ω (i.val+1) ≤ n by omega),
      if_neg (show ¬ (excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1)) by omega),
      add_zero]
  · by_cases hc : excursionPrefixLength v ω (i.val+1) ≤ n
    · simp only [if_pos hc, if_neg (show ¬ (excursionPrefixLength v ω i.val < n ∧
        n < excursionPrefixLength v ω (i.val+1)) by omega), add_zero]
    · simp only [if_neg hc, if_pos (show excursionPrefixLength v ω i.val < n ∧
        n < excursionPrefixLength v ω (i.val+1) by omega), zero_add]

theorem rootedCountVariance_le_sum_sectors {m N K k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    (hN : k ≤ N) (hK : k+1 ≤ K+1) :
    rootedCountVariance P v k F ≤
      2 * ((∑ i : Fin (K+1), completeDeletionCost (N := N) P v (k+1) F i) +
        (∑ i : Fin (K+1), terminalDeletionCost (N := N) P v (k+1) F i)) := by
  have h := excursionWindow_variance_deletion (N := N) (K := K) (n := k+1) hP v F
  rw [excursionProduct_rootedVariance hP.2.2.2.1 v hK hN F] at h
  change rootedCountVariance P v k F ≤
    2 * ∑ i : Fin (K+1), productExpect (fun u : Path m N => pathWeight P (rootMass v) u)
      (fun ω => (F (excursionWindow v (k+1) ω) - F (excursionWindowDelete v (k+1) i ω))^2) at h
  simpa only [excursion_deletion_sum_sectors, Finset.sum_add_distrib] using h

def terminalCoupledEvent {m n : ℕ} (v : Fin m) (s : Fin (n+1))
    (w : Path m (n+n)) : Prop :=
  s.val < n ∧ w ⟨n, by omega⟩ = v ∧ w ⟨n+s.val, by have := s.isLt; omega⟩ = v ∧
    ∀ i : Fin (n+n+1), n+s.val < i.val → w i ≠ v

noncomputable def terminalCoupledScore {m n : ℕ} (v : Fin m) (s : Fin (n+1))
    (w : Path m (n+n)) : ℝ := by
  classical
  exact if terminalCoupledEvent v s w then 1 else 0

theorem terminalCoupledScore_nonneg {m n : ℕ} (v : Fin m) (s : Fin (n+1))
    (w : Path m (n+n)) : 0 ≤ terminalCoupledScore v s w := by
  unfold terminalCoupledScore
  split <;> norm_num

theorem terminal_event_iff_shifted_mark {m n : ℕ} (v : Fin m)
    (s j : Fin (n+1)) (h : j.val+s.val < n) (w : Path m (n+n)) :
    let p : Fin (n+1) := ⟨j.val+s.val, by omega⟩
    let z := wordSlice w (n-j.val) (n+j.val+1) (by have := j.isLt; omega)
    terminalCoupledEvent v s w ↔ terminalMark v (pathPrefix n j.val z) j p ∧
      (∀ i : Fin j.val, Fin.tail (pathSuffix n j.val z) i ≠ v) := by
  dsimp only
  have hj := j.isLt
  have hs := s.isLt
  let p : Fin (n+1) := ⟨j.val+s.val, by omega⟩
  let z := wordSlice w (n-j.val) (n+j.val+1) (by omega)
  have hprefix (i : Fin (n+1)) :
      pathPrefix n j.val z i = w ⟨n-j.val+i.val, by have := i.isLt; omega⟩ := by
    apply congrArg w
    apply Fin.ext
    change n-j.val+(0+i.val) = n-j.val+i.val
    rw [Nat.zero_add]
  have hsuffix (i : Fin j.val) :
      Fin.tail (pathSuffix n j.val z) i = w ⟨n-j.val+n+(i.val+1), by have := i.isLt; omega⟩ := by
    apply congrArg w
    apply Fin.ext
    exact (Nat.add_assoc _ _ _).symm
  change terminalCoupledEvent v s w ↔ terminalMark v (pathPrefix n j.val z) j p ∧ _
  constructor
  · rintro ⟨_, h0, hp, ha⟩
    refine ⟨⟨by change j.val ≤ j.val+s.val; omega, h, ?_, ?_, ?_⟩, ?_⟩
    · rw [hprefix]
      exact (congrArg w (Fin.ext (show n-j.val+j.val = n by omega))).trans h0
    · rw [hprefix]
      convert hp using 2
      apply Fin.ext
      change n-j.val+(j.val+s.val) = n+s.val
      omega
    · intro i hi
      rw [hprefix]
      apply ha
      have hi' : j.val+s.val < i.val := hi
      change n+s.val < n-j.val+i.val
      omega
    · intro i
      rw [hsuffix]
      apply ha
      change n+s.val < n-j.val+n+(i.val+1)
      omega
  · rintro ⟨⟨_, _, h0, hp, ha⟩, hb⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hprefix] at h0
      exact (congrArg w (Fin.ext (show n = n-j.val+j.val by omega))).trans h0
    · rw [hprefix] at hp
      convert hp using 2
      apply Fin.ext
      change n+s.val = n-j.val+(j.val+s.val)
      omega
    · intro i hi
      have hil := i.isLt
      by_cases hleft : i.val ≤ n-j.val+n
      · let u : Fin (n+1) := ⟨i.val-(n-j.val), by omega⟩
        have hn := ha u (show j.val+s.val < i.val-(n-j.val) by omega)
        rw [hprefix] at hn
        convert hn using 2
        apply Fin.ext
        change i.val = n-j.val+(i.val-(n-j.val))
        omega
      · let u : Fin j.val := ⟨i.val-(n-j.val+n)-1, by omega⟩
        have hn := hb u
        rw [hsuffix] at hn
        convert hn using 2
        apply Fin.ext
        change i.val = n-j.val+n+(i.val-(n-j.val+n)-1+1)
        omega

theorem terminal_coupled_mark_charge {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    (s j : Fin (k+1+1)) (h : j.val+s.val < k+1) :
    wordExpect P π (fun w : Path m (k+1+(k+1)) =>
      terminalCoupledScore v s w * bridgeCharge (k := k) F w (k+1-j.val)) =
      wordExpect P π (fun w : Path m (k+1+j.val) =>
        (terminalMarkScore v (pathPrefix (k+1) j.val w) j ⟨j.val+s.val, by omega⟩ *
          bridgeCharge (k := k) F (pathPrefix (k+1) j.val w) 0) *
          avoidScore v (Fin.tail (pathSuffix (k+1) j.val w))) := by
  let j' := j.val
  let n := k+1
  let p : Fin (n+1) := ⟨j'+s.val, by omega⟩
  let g (w : Path m (n+j')) := (terminalMarkScore v (pathPrefix n j' w) j p *
        bridgeCharge (k := k) F (pathPrefix n j' w) 0) *
      avoidScore v (Fin.tail (pathSuffix n j' w))
  have hj : j' ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [← wordExpect_slice hP g (t := n-j') (N := n+n) (by omega)]
  apply congrArg (wordExpect P π)
  funext w
  have he := terminal_event_iff_shifted_mark v s j h w
  let z := wordSlice w (n-j') (n+j'+1) (by omega)
  change terminalCoupledEvent v s w ↔ terminalMark v (pathPrefix n j' z) j p ∧
    (∀ i : Fin j', Fin.tail (pathSuffix n j' z) i ≠ v) at he
  change terminalCoupledScore v s w * bridgeCharge (k := k) F w (n-j') = g z
  have hg : bridgeCharge (k := k) F w (n-j') =
      bridgeCharge (k := k) F (pathPrefix n j' z) 0 := by
    rw [bridgeCharge_slice F w (n-j') (by omega)]
    congr 1
    simp only [z, pathPrefix, wordSlice_slice, Nat.add_zero, n]
  rw [hg]
  dsimp only [g]
  unfold terminalCoupledScore terminalMarkScore avoidScore
  classical
  rw [if_congr he rfl rfl]
  split_ifs <;> simp_all

theorem terminal_adapted_displacement_le (a : ℕ → ℝ) {n : ℕ} (s : Fin (n+1)) (hs : s.val < n) :
    (a n - a (s.val+1))^2 ≤ (n : ℝ) * ∑ j : Fin (n+1),
      if 0 < j.val ∧ j.val+s.val < n then (a (n-j.val+1) - a (n-j.val))^2 else 0 := by
  let d := n-(s.val+1)
  let b (t : ℕ) := a (n-t)
  let e : Fin d ↪ Fin (n+1) :=
    ⟨fun i => ⟨i.val+1, by have := i.isLt; dsimp only [d] at this; omega⟩,
      fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun i : Fin (n+1) => i.val) h))⟩
  let g (j : Fin (n+1)) :=
    if 0 < j.val ∧ j.val+s.val < n then (a (n-j.val+1) - a (n-j.val))^2 else 0
  have hg (j : Fin (n+1)) : 0 ≤ g j := by dsimp only [g]; split <;> positivity
  have hd : d ≤ n := Nat.sub_le _ _
  have hdis : (a n - a (s.val+1))^2 = (b d - b 0)^2 := by
    dsimp only [b, d]
    rw [Nat.sub_zero, Nat.sub_sub_self (by omega : s.val+1 ≤ n)]
    ring
  rw [hdis]
  calc
    _ ≤ (d : ℝ) * ∑ i ∈ Finset.range d, (b (i+1) - b i)^2 := squared_displacement_le d
    _ = (d : ℝ) * ∑ j ∈ Finset.univ.map e, g j := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_map]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      have hval : (e i).val = i.val+1 := rfl
      dsimp only [g]
      rw [hval, if_pos (by dsimp only [d] at hi; omega)]
      dsimp only [b]
      rw [show n-(i.val+1)+1 = n-i.val by omega]
      ring
    _ ≤ (n : ℝ) * ∑ j : Fin (n+1), g j :=
      mul_le_mul (by exact_mod_cast hd) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hg i)) (Finset.sum_nonneg fun i _ => hg i) (Nat.cast_nonneg _)

noncomputable def terminalCoupledCost {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (v : Fin m) (F : Counts m → ℝ) : ℝ :=
  ∑ s : Fin (k+1+1), wordExpect P π (fun w : Path m (k+1+(k+1)) =>
    terminalCoupledScore v s w *
      (bridgeWindow (k := k) F w (k+1) - bridgeWindow (k := k) F w (s.val+1))^2)

noncomputable def terminalMarkedCost {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (v : Fin m) (F : Counts m → ℝ) (j p : Fin (k+1+1)) : ℝ :=
  wordExpect P π (fun w : Path m (k+1+j.val) =>
    (terminalMarkScore v (pathPrefix (k+1) j.val w) j p *
      bridgeCharge (k := k) F (pathPrefix (k+1) j.val w) 0) *
      avoidScore v (Fin.tail (pathSuffix (k+1) j.val w)))

theorem terminalMarkedCost_nonneg {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) (j p : Fin (k+1+1)) :
    0 ≤ terminalMarkedCost P π v F j p := by
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (pathWeight_nonneg hP.2.2.1 (fun i => (hP.1 i).le) w)
      (mul_nonneg (mul_nonneg (terminalMarkScore_nonneg _ _ _ _) (sq_nonneg _)) (avoidScore_nonneg _ _))

theorem terminalCoupledCost_le_marked {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    terminalCoupledCost (k := k) P π v F ≤ (k+1 : ℕ) * ∑ j : Fin (k+1+1), ∑ p : Fin (k+1+1),
      terminalMarkedCost P π v F j p := by
  let n := k+1
  let Q (s j : Fin (n+1)) := wordExpect P π (fun w : Path m (n+n) =>
    terminalCoupledScore v s w * bridgeCharge (k := k) F w (n-j.val))
  let f (s j : Fin (n+1)) := if 0 < j.val ∧ j.val+s.val < n then Q s j else 0
  have hdisp (s : Fin (n+1)) (w : Path m (n+n)) :
      terminalCoupledScore v s w *
        (bridgeWindow (k := k) F w n - bridgeWindow (k := k) F w (s.val+1))^2 ≤
        (n : ℝ) * ∑ j : Fin (n+1), if 0 < j.val ∧ j.val+s.val < n then
          terminalCoupledScore v s w * bridgeCharge (k := k) F w (n-j.val) else 0 := by
    by_cases hs : terminalCoupledEvent v s w
    · have h := terminal_adapted_displacement_le (bridgeWindow (k := k) F w) s hs.1
      simpa only [terminalCoupledScore, if_pos hs, one_mul, bridgeCharge] using h
    · simp only [terminalCoupledScore, if_neg hs, zero_mul, ite_self, Finset.sum_const_zero, mul_zero, le_refl]
  have hchange (s : Fin (n+1)) :
      wordExpect P π (fun w : Path m (n+n) =>
        (n : ℝ) * ∑ j : Fin (n+1), if 0 < j.val ∧ j.val+s.val < n then
          terminalCoupledScore v s w * bridgeCharge (k := k) F w (n-j.val) else 0) =
        (n : ℝ) * ∑ j : Fin (n+1), f s j := by
    rw [wordExpect_const_mul, wordExpect_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f, Q]
    split_ifs
    · rfl
    · simp only [wordExpect, mul_zero, Finset.sum_const_zero]
  calc
    _ ≤ (n : ℝ) * ∑ s : Fin (n+1), ∑ j : Fin (n+1), f s j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [← hchange s]
      exact wordExpect_mono hP.2.2.1 (fun i => (hP.1 i).le) (hdisp s)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      let S := (Finset.univ : Finset (Fin (n+1))).filter (fun s => 0 < j.val ∧ j.val+s.val < n)
      let e (s : Fin (n+1)) : Fin (n+1) :=
        if h : j.val+s.val < n then ⟨j.val+s.val, by omega⟩ else 0
      rw [show (∑ s : Fin (n+1), f s j) = ∑ s ∈ S, Q s j from (Finset.sum_filter _ _).symm]
      have hi : Set.InjOn e ↑S := by
        intro s hs u hu he
        have hs' := (Finset.mem_filter.mp (show s ∈ S from hs)).2.2
        have hu' := (Finset.mem_filter.mp (show u ∈ S from hu)).2.2
        dsimp only [e] at he
        rw [dif_pos hs', dif_pos hu'] at he
        apply Fin.ext
        have he' := congrArg (fun i : Fin (n+1) => i.val) he
        simpa only [Fin.val_mk, Nat.add_left_cancel_iff] using he'
      calc
        _ = ∑ s ∈ S, terminalMarkedCost (k := k) P π v F j (e s) := by
          apply Finset.sum_congr rfl
          intro s hs
          have hs' := (Finset.mem_filter.mp hs).2.2
          dsimp only [e]
          rw [dif_pos hs']
          exact terminal_coupled_mark_charge (k := k) hP v F s j hs'
        _ = ∑ p ∈ S.image e, terminalMarkedCost (k := k) P π v F j p :=
          (Finset.sum_image hi).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => terminalMarkedCost_nonneg hP v F j p)

def terminalRootedEvent {m n : ℕ} (v : Fin m) (s : Fin (n+1)) (w : Path m n) : Prop :=
  s.val < n ∧ w s = v ∧ ∀ i : Fin (n+1), s < i → w i ≠ v

theorem terminal_coupled_event_suffix {m n : ℕ} (v : Fin m) (s : Fin (n+1))
    (w : Path m (n+n)) :
    terminalCoupledEvent v s w ↔ pathSuffix n n w 0 = v ∧
      terminalRootedEvent v s (pathSuffix n n w) := by
  constructor
  · rintro ⟨hs, hv, hm, ha⟩
    refine ⟨hv, hs, hm, ?_⟩
    intro i hi
    exact ha ⟨n+i.val, by have := i.isLt; omega⟩ (by change n+s.val < n+i.val; exact Nat.add_lt_add_left hi n)
  · rintro ⟨hv, hs, hm, ha⟩
    refine ⟨hs, hv, hm, ?_⟩
    intro i hi
    let j : Fin (n+1) := ⟨i.val-n, by have := i.isLt; omega⟩
    have he : pathSuffix n n w j = w i := by
      apply congrArg w
      apply Fin.ext
      change n+(i.val-n) = i.val
      omega
    exact he ▸ ha j (by change s.val < i.val-n; omega)

theorem listOccupation_take_tail_eq {m : ℕ} (l : List (Fin m)) (s : ℕ)
    (hs : s < l.length) (hv : l[s] = l[0]'(by omega)) :
    listOccupation (l.tail.take s) = listOccupation (l.take s) := by
  cases l with
  | nil => simp at hs
  | cons x xs =>
    have hsplit : (x :: xs).take (s+1) = (x :: xs).take s ++ [x] := by
      rw [← List.take_append_getElem hs, hv]
      rfl
    have hcounts := congrArg listOccupation hsplit
    rw [List.take_succ_cons] at hcounts
    change listOccupation ([x] ++ xs.take s) = _ at hcounts
    rw [listOccupation_append, listOccupation_append, add_comm (listOccupation [x])] at hcounts
    exact add_right_cancel hcounts

theorem listOccupation_reverse {m : ℕ} (l : List (Fin m)) :
    listOccupation l.reverse = listOccupation l := by
  funext v
  simp [listOccupation]

theorem reversedExcursionValue_terminal {m n : ℕ} (F : Counts m → ℝ)
    (u w : Path m n) (s : Fin (n+1)) (hs : s.val < n) (hv : w s = w 0) :
    reversedExcursionValue F n (n-(s.val+1)) u w =
      F (listOccupation ((List.ofFn w).take s.val ++ (List.ofFn u).take (n-s.val))) := by
  let t := n-(s.val+1)
  have htn : t ≤ n := Nat.sub_le _ _
  have htn' : t+1 ≤ n := by dsimp only [t]; omega
  have hts : t+1 = n-s.val := by dsimp only [t]; omega
  have hu : List.ofFn (returnPrefixObservation t u) = (List.ofFn u).take (t+1) := by
    unfold returnPrefixObservation
    rw [list_ofFn_wordSlice, List.drop_zero, min_eq_left htn]
  have hlu : ((List.ofFn u).take (t+1)).reverse.length = t+1 := by
    rw [List.length_reverse, List.length_take, List.length_ofFn, min_eq_left (by omega)]
  change F (listOccupation (((List.ofFn (returnPrefixObservation t u)).reverse ++
    (List.ofFn w).drop 1).take n)) = _
  rw [hu, List.take_append, hlu, List.take_of_length_le (hlu.trans_le htn'),
    listOccupation_append, listOccupation_reverse, show n-(t+1) = s.val by omega,
    List.drop_one, listOccupation_take_tail_eq (List.ofFn w) s.val (by simpa only [List.length_ofFn] using s.isLt) (by rw [List.getElem_ofFn, List.getElem_ofFn]; convert hv using 2; exact Fin.ext rfl),
    listOccupation_append, hts, add_comm]

noncomputable def terminalRootedCost {m n : ℕ} (P : StateKernel m) (v : Fin m)
    (F : Counts m → ℝ) : ℝ := by
  classical
  exact ∑ s : Fin (n+1), wordExpect P (rootMass v) (fun u : Path m n =>
    wordExpect P (rootMass v) (fun w : Path m n =>
      if terminalRootedEvent v s w then
        (F (listOccupation ((List.ofFn w).take n)) -
          F (listOccupation ((List.ofFn w).take s.val ++ (List.ofFn u).take (n-s.val))))^2
      else 0))

theorem terminalCoupledCost_eq_rooted {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ) :
    terminalCoupledCost (k := k) P π v F = π v * terminalRootedCost (n := k+1) P v F := by
  classical
  let n := k+1
  unfold terminalCoupledCost terminalRootedCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let f (u w : Path m n) := if terminalRootedEvent v s w then
    (reversedExcursionValue F n 0 u w - reversedExcursionValue F n (n-(s.val+1)) u w)^2 else 0
  calc
    _ = wordExpect P π (fun w : Path m (n+n) => if pathSuffix n n w 0 = v then
        f (revWord (pathPrefix n n w)) (pathSuffix n n w) else 0) := by
      apply congrArg (wordExpect P π)
      funext w
      have he : terminalCoupledEvent v s w ↔
          pathSuffix n n w 0 = v ∧ terminalRootedEvent v s (pathSuffix n n w) :=
        terminal_coupled_event_suffix v s w
      unfold terminalCoupledScore f
      rw [if_congr he rfl rfl, reversedExcursionValue_stationary F w (Nat.zero_le n),
        reversedExcursionValue_stationary F w (Nat.sub_le _ _)]
      by_cases hroot : pathSuffix n n w 0 = v
      · by_cases hs : terminalRootedEvent v s (pathSuffix n n w)
        · have hs' := hs.1
          rw [if_pos hroot, if_pos hs, if_pos ⟨hroot, hs⟩, one_mul, Nat.sub_zero,
            Nat.sub_sub_self (by omega : s.val+1 ≤ n)]
        · rw [if_pos hroot, if_neg hs,
            if_neg (fun h : pathSuffix n n w 0 = v ∧ _ => hs h.2), zero_mul]
      · rw [if_neg hroot, if_neg (fun h : pathSuffix n n w 0 = v ∧ _ => hroot h.1), zero_mul]
    _ = π v * wordExpect P (rootMass v) (fun u => wordExpect P (rootMass v) (f u)) :=
      wordExpect_reverse_at_center hP v f
    _ = _ := by
      apply congrArg (π v * ·)
      apply wordExpect_root_ignore_nonroot P v
      intro u hu
      apply wordExpect_root_ignore_nonroot P v
      intro w hw
      unfold f
      split_ifs with hs
      · rw [reversedExcursionValue_zero_rooted F u w (hu.trans hw.symm),
          reversedExcursionValue_terminal F u w s hs.1 (hs.2.1.trans hw.symm)]
      · rfl

def terminalListEvent {m : ℕ} (v : Fin m) (n s : ℕ) (l : List (Fin m)) : Prop :=
  s < n ∧ l[s]? = some v ∧ ∀ i, s < i → i ≤ n → l[i]? ≠ some v

theorem terminalListEvent_take {m : ℕ} (v : Fin m) (n s : ℕ) (l : List (Fin m)) :
    terminalListEvent v n s (l.take (n+1)) ↔ terminalListEvent v n s l := by
  unfold terminalListEvent
  constructor <;> rintro ⟨hs, hv, ha⟩ <;> refine ⟨hs, ?_, ?_⟩
  · simpa only [List.getElem?_take, if_pos (Nat.lt_succ_of_lt hs)] using hv
  · intro i hi hin
    simpa only [List.getElem?_take, if_pos (Nat.lt_succ_of_le hin)] using ha i hi hin
  · simpa only [List.getElem?_take, if_pos (Nat.lt_succ_of_lt hs)] using hv
  · intro i hi hin
    simpa only [List.getElem?_take, if_pos (Nat.lt_succ_of_le hin)] using ha i hi hin

theorem terminalListEvent_ofFn {m n : ℕ} (v : Fin m) (w : Path m n) (s : Fin (n+1)) :
    terminalListEvent v n s.val (List.ofFn w) ↔ terminalRootedEvent v s w := by
  have hs : s.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using s.isLt
  constructor
  · rintro ⟨h, hv, ha⟩
    refine ⟨h, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hs, List.getElem_ofFn, Option.some_inj] at hv
      exact hv
    · intro i hi
      have hil : i.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using i.isLt
      have hh := ha i.val hi (Nat.lt_succ_iff.mp i.isLt)
      rw [List.getElem?_eq_getElem hil, List.getElem_ofFn, ne_eq, Option.some_inj] at hh
      exact hh
  · rintro ⟨h, hv, ha⟩
    refine ⟨h, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hs, List.getElem_ofFn, Option.some_inj]
      exact hv
    · intro i hi hin
      have hil : i < (List.ofFn w).length := by rw [List.length_ofFn]; omega
      rw [List.getElem?_eq_getElem hil, List.getElem_ofFn, ne_eq, Option.some_inj]
      exact ha ⟨i, Nat.lt_succ_of_le hin⟩ hi

theorem clippedReturnBlock_at_zero {m N : ℕ} (v : Fin m) (w : Path m N) :
    (clippedReturnBlock v w)[0]? = some (w 0) := by
  rw [clippedReturnBlock_cons]
  rfl

theorem clippedReturnBlock_at_positive_ne {m N : ℕ} (v : Fin m) (w : Path m N) (j : ℕ)
    (hj : 0 < j) (hl : j < clippedReturnLength v w) :
    (clippedReturnBlock v w)[j]? ≠ some v := by
  let l := List.ofFn (Fin.tail w)
  have hfind : j-1 < l.findIdx (· == v) := by
    change j < l.findIdx (· == v)+1 at hl
    omega
  have hlen : j-1 < l.length := hfind.trans_le List.findIdx_le_length
  have hne : l[j-1] ≠ v := beq_eq_false_iff_ne.mp (List.not_of_lt_findIdx hfind)
  rw [clippedReturnBlock_cons, show j = j-1+1 by omega, List.getElem?_cons_succ,
    List.getElem?_take, if_pos hfind, List.getElem?_eq_getElem hlen]
  exact fun h => hne (Option.some_inj.mp h)

theorem excursionConcatenation_split_at {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (i : Fin (K+1)) :
    excursionConcatenation v ω = ((List.ofFn ω).take i.val).flatMap (clippedReturnBlock v) ++
      clippedReturnBlock v (ω i) ++ ((List.ofFn ω).drop (i.val+1)).flatMap (clippedReturnBlock v) := by
  have hi : i.val < (List.ofFn ω).length := by simpa only [List.length_ofFn] using i.isLt
  nth_rewrite 1 [excursionConcatenation,
    ← List.take_append_drop (i.val+1) (List.ofFn ω),
    ← List.take_append_getElem hi, List.getElem_ofFn]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem excursionConcatenation_index_eq {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (i : Fin (K+1)) {j : ℕ} (hj₁ : excursionPrefixLength v ω i.val ≤ j)
    (hj₂ : j < excursionPrefixLength v ω (i.val+1)) :
    (excursionConcatenation v ω)[j]? =
      (clippedReturnBlock v (ω i))[j-excursionPrefixLength v ω i.val]? := by
  let pre := ((List.ofFn ω).take i.val).flatMap (clippedReturnBlock v)
  rw [excursionConcatenation_split_at, List.append_assoc]
  change (pre ++ _)[j]? = _
  have hp : pre.length ≤ j := hj₁
  rw [List.getElem?_append_right hp, List.getElem?_append_left (by
    rw [clippedReturnBlock_length]
    have hstep := excursionPrefixLength_step v ω i
    change _ = pre.length + clippedReturnLength v (ω i) at hstep
    omega)]
  rfl

theorem excursionConcatenation_anchor_at_start {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (i : Fin (K+1)) (hw : ω i 0 = v) :
    (excursionConcatenation v ω)[excursionPrefixLength v ω i.val]? = some v := by
  rw [excursionConcatenation_index_eq v ω i le_rfl
    (by rw [excursionPrefixLength_step]; exact Nat.lt_add_of_pos_right (clippedReturnLength_pos v (ω i))),
    Nat.sub_self, clippedReturnBlock_at_zero, hw]

theorem excursionConcatenation_no_anchor_inside {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (i : Fin (K+1)) {j : ℕ} (hj₁ : excursionPrefixLength v ω i.val < j)
    (hj₂ : j < excursionPrefixLength v ω (i.val+1)) :
    (excursionConcatenation v ω)[j]? ≠ some v := by
  rw [excursionConcatenation_index_eq v ω i hj₁.le hj₂]
  apply clippedReturnBlock_at_positive_ne v (ω i) _
  · omega
  · rw [excursionPrefixLength_step] at hj₂
    omega

theorem excursionBlock_containing {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (n : ℕ) (hn : n < K+1) :
    ∃ i : Fin (K+1), excursionPrefixLength v ω i.val ≤ n ∧
      n < excursionPrefixLength v ω (i.val+1) := by
  have hk : n < excursionPrefixLength v ω (K+1) := by
    rw [excursionPrefixLength_self]
    exact hn.trans_le (excursionConcatenation_length v ω)
  have hx : ∃ i : ℕ, n < excursionPrefixLength v ω (i+1) := ⟨K, hk⟩
  let i := Nat.find hx
  have hi : i ≤ K := Nat.find_min' hx hk
  have hend : n < excursionPrefixLength v ω (i+1) := Nat.find_spec hx
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_, hend⟩
  change excursionPrefixLength v ω i ≤ n
  cases h : i with
  | zero => simp only [excursionPrefixLength_zero, Nat.zero_le]
  | succ r =>
    apply le_of_not_gt
    intro hlt
    have : r < Nat.find hx := by change r < i; omega
    exact Nat.find_min hx this hlt

theorem excursionTerminal_list_event {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (i : Fin (K+1)) (hw : ω i 0 = v) (n : ℕ)
    (hi₁ : excursionPrefixLength v ω i.val < n) (hi₂ : n < excursionPrefixLength v ω (i.val+1)) :
    terminalListEvent v n (excursionPrefixLength v ω i.val) (excursionConcatenation v ω) :=
  ⟨hi₁, excursionConcatenation_anchor_at_start v ω i hw,
    fun _ hj₁ hj₂ => excursionConcatenation_no_anchor_inside v ω i hj₁ (hj₂.trans_lt hi₂)⟩

theorem terminalListEvent_excursion_index {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (hω : ∀ i, ω i 0 = v) (n s : ℕ) (hn : n < K+1)
    (h : terminalListEvent v n s (excursionConcatenation v ω)) :
    ∃ i : Fin (K+1), s = excursionPrefixLength v ω i.val ∧
      excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1) := by
  obtain ⟨i, hi₁, hi₂⟩ := excursionBlock_containing v ω n hn
  obtain ⟨hs, hv, ha⟩ := h
  have he : s = excursionPrefixLength v ω i.val := by
    by_contra hne
    obtain hl | hr := lt_or_gt_of_ne hne
    · exact ha _ hl hi₁ (excursionConcatenation_anchor_at_start v ω i (hω i))
    · exact excursionConcatenation_no_anchor_inside v ω i hr (hs.trans hi₂) hv
  exact ⟨i, he, he ▸ hs, hi₂⟩

theorem productExpect_append {β : Type*} [Fintype β] (p : β → ℝ) {a b : ℕ}
    (g : (Fin (a+b) → β) → ℝ) :
    productExpect p g = productExpect p (fun x : Fin a → β =>
      productExpect p (fun y : Fin b → β => g (Fin.append x y))) := by
  let e : ((Fin a → β) × (Fin b → β)) ≃ (Fin (a+b) → β) :=
    { toFun := fun x => Fin.append x.1 x.2
      invFun := fun w => (fun i => w (Fin.castAdd b i), fun i => w (Fin.natAdd a i))
      left_inv := fun x => Prod.ext (funext fun i => Fin.append_left _ _ i)
        (funext fun i => Fin.append_right _ _ i)
      right_inv := fun w => funext (Fin.addCases (fun i => Fin.append_left _ _ i)
        (fun i => Fin.append_right _ _ i)) }
  unfold productExpect
  rw [← e.sum_comp (fun w => (∏ i, p (w i)) * g w), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.mul_sum, mul_assoc]

theorem list_ofFn_finAppend {β : Type*} {a b : ℕ} (x : Fin a → β) (y : Fin b → β) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add (n := a) (m := b)]
  have hleft (i : Fin a) : Fin.append x y (Fin.castLE (Nat.le_add_right a b) i) = x i := by
    exact Fin.append_left x y i
  simp only [hleft, Fin.append_right]

theorem terminal_split_append {m N a b : ℕ} (v : Fin m)
    (x : Fin a → Path m N) (u : Path m N) (y : Fin b → Path m N) :
    let ω := Fin.append x (Fin.cons u y)
    let i : Fin (a+b+1) := ⟨a, by omega⟩
    (excursionPrefixLength v ω i.val = (excursionConcatenation v x).length) ∧
    (excursionPrefixLength v ω (i.val+1) =
      (excursionConcatenation v x).length + clippedReturnLength v u) ∧
    (excursionConcatenation v ω = excursionConcatenation v x ++
      clippedReturnBlock v u ++ excursionConcatenation v y) ∧
    (excursionConcatenation v (fun j => ω (i.succAbove j)) =
      excursionConcatenation v x ++ excursionConcatenation v y) := by
  let ω := Fin.append x (Fin.cons u y)
  let i : Fin (a+b+1) := ⟨a, by omega⟩
  have hω : List.ofFn ω = List.ofFn x ++ u :: List.ofFn y := by
    change List.ofFn (Fin.append x (Fin.cons u y)) = _
    rw [list_ofFn_finAppend, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hpre : (List.ofFn ω).take i.val = List.ofFn x := by
    rw [hω]
    change (List.ofFn x ++ u :: List.ofFn y).take a = List.ofFn x
    simpa only [List.length_ofFn] using (List.take_append_length (l₁ := List.ofFn x) (l₂ := u :: List.ofFn y))
  have hiu : ω i = u := by
    have hi : i = Fin.natAdd a (0 : Fin (b+1)) := Fin.ext (Nat.add_zero a).symm
    rw [hi]
    exact (Fin.append_right x (Fin.cons u y) 0).trans (Fin.cons_zero _ _)
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨congrArg (fun l => (l.flatMap (clippedReturnBlock v)).length) hpre, ?_, ?_, ?_⟩
  · rw [excursionPrefixLength_step v ω i, hiu, excursionPrefixLength, hpre]
    rfl
  · change (List.ofFn ω).flatMap (clippedReturnBlock v) = _
    rw [hω, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  · unfold excursionConcatenation
    rw [list_ofFn_deleteCoord, hω,
      show i.val = (List.ofFn x).length by simp only [i, List.length_ofFn], List.eraseIdx_eq_take_drop_succ,
      List.take_append_length, List.drop_append, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero,
      List.drop_of_length_le (Nat.le_succ _), List.nil_append, List.flatMap_append]

noncomputable def terminalSampleCost {m N K : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (i : Fin (K+1)) (ω : Fin (K+1) → Path m N) (fresh : Path m N) : ℝ :=
  let s := excursionPrefixLength v ω i.val
  if s < n ∧ n < excursionPrefixLength v ω (i.val+1) then
    (F (excursionWindow v n ω) -
      F (listOccupation ((excursionConcatenation v ω).take s ++ (List.ofFn fresh).take (n-s))))^2
  else 0

theorem terminalDeletionCost_eq_sample_at_split {m N a b : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (hK : n ≤ a+b) (hN : n ≤ N+1) :
    let i : Fin (a+b+1) := ⟨a, by omega⟩
    terminalDeletionCost (N := N) P v n F i =
      productExpect (fun w : Path m N => pathWeight P (rootMass v) w) (fun ω =>
        wordExpect P (rootMass v) (terminalSampleCost v n F i ω)) := by
  let p (w : Path m N) := pathWeight P (rootMass v) w
  let i : Fin (a+b+1) := ⟨a, by omega⟩
  let E (ω : Fin (a+b+1) → Path m N) :=
    if excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1) then
      (F (excursionWindow v n ω) - F (excursionWindowDelete v n i ω))^2 else 0
  let A (ω : Fin (a+b+1) → Path m N) := wordExpect P (rootMass v) (terminalSampleCost v n F i ω)
  have hp : (∑ w, p w) = 1 := by
    simpa only [p, wordExpect, mul_one] using wordExpect_root_one (n := N) hP.2.2.2.1 v
  change productExpect p E = productExpect p A
  rw [productExpect_append (a := a) (b := b+1) p E, productExpect_append (a := a) (b := b+1) p A]
  apply congrArg (productExpect p)
  funext x
  rw [productExpect_succ, productExpect_succ]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (p u * ·)
  let l := excursionConcatenation v x
  let d := clippedReturnLength v u
  have hx : a ≤ l.length := excursionConcatenation_length v x
  let w (y : Fin b → Path m N) := Fin.append x (Fin.cons u y)
  have hs (y : Fin b → Path m N) := terminal_split_append v x u y
  change productExpect p (fun y => E (w y)) = productExpect p (fun y => A (w y))
  by_cases h : l.length < n ∧ n < l.length + d
  · let c := F (listOccupation ((l ++ clippedReturnBlock v u).take n))
    let g (z : List (Fin m)) := (c - F (listOccupation (l ++ z)))^2
    have hlen : n ≤ (l ++ clippedReturnBlock v u).length := by
      rw [List.length_append, clippedReturnBlock_length]
      exact h.2.le
    have hpre (y : Fin b → Path m N) : (excursionConcatenation v (w y)).take l.length = l := by
      rw [(hs y).2.2.1, List.append_assoc, List.take_append_length]
    have hval (y : Fin b → Path m N) : F (excursionWindow v n (w y)) = c := by
      rw [excursionWindow, (hs y).2.2.1, List.take_append_of_le_length hlen]
    have hdel (y : Fin b → Path m N) : excursionWindowDelete v n i (w y) =
        listOccupation (l ++ (excursionConcatenation v y).take (n-l.length)) := by
      unfold excursionWindowDelete excursionWindow
      rw [(hs y).2.2.2, List.take_append, List.take_of_length_le h.1.le]
    have hE (y : Fin b → Path m N) : E (w y) =
        g ((excursionConcatenation v y).take (n-l.length)) := by
      unfold E
      rw [(hs y).1, (hs y).2.1, if_pos h, hval y, hdel y]
    have hA (y : Fin b → Path m N) : A (w y) =
        wordExpect P (rootMass v) (fun z : Path m N => g ((List.ofFn z).take (n-l.length))) := by
      unfold A
      apply congrArg (wordExpect P (rootMass v))
      funext z
      unfold terminalSampleCost
      dsimp only
      rw [(hs y).1, (hs y).2.1, if_pos h, hval y, hpre y]
    simp only [hE, hA, productExpect_const p hp]
    exact excursionProduct_prefix_law hP.2.2.2.1 v _ (by omega) (by omega) g
  · have hE (y : Fin b → Path m N) : E (w y) = 0 := by
      unfold E
      rw [(hs y).1, (hs y).2.1, if_neg h]
    have hA (y : Fin b → Path m N) : A (w y) = 0 := by
      unfold A
      have hz (z : Path m N) : terminalSampleCost v n F i (w y) z = 0 := by
        unfold terminalSampleCost
        dsimp only
        rw [(hs y).1, (hs y).2.1, if_neg h]
      simp only [hz, wordExpect, mul_zero, Finset.sum_const_zero]
    simp only [hE, hA]

theorem terminalDeletionCost_eq_sample {m N K : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (hK : n ≤ K) (hN : n ≤ N+1) (i : Fin (K+1)) :
    terminalDeletionCost (N := N) P v n F i =
      productExpect (fun w : Path m N => pathWeight P (rootMass v) w) (fun ω =>
        wordExpect P (rootMass v) (terminalSampleCost v n F i ω)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hi)
  exact terminalDeletionCost_eq_sample_at_split (a := i) (b := b) hP v n F hK hN

theorem excursionPrefixLength_mono {m N K : ℕ} (v : Fin m) (ω : Fin K → Path m N) :
    Monotone (excursionPrefixLength v ω) := by
  intro a b hab
  let l := (List.ofFn ω).take b
  have htake : l.take a = (List.ofFn ω).take a := by
    dsimp only [l]
    rw [List.take_take, min_eq_left hab]
  unfold excursionPrefixLength
  change _ ≤ (l.flatMap (clippedReturnBlock v)).length
  rw [← htake]
  conv_rhs => rw [← List.take_append_drop a l, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

theorem terminal_sector_unique {m N K : ℕ} (v : Fin m) (ω : Fin (K+1) → Path m N)
    (n : ℕ) {i j : Fin (K+1)}
    (hi : excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1))
    (hj : excursionPrefixLength v ω j.val < n ∧ n < excursionPrefixLength v ω (j.val+1)) :
    i = j := by
  apply Fin.ext
  by_contra hne
  obtain h | h := lt_or_gt_of_ne hne
  · exact (not_le_of_gt (hi.2)) ((excursionPrefixLength_mono v ω (Nat.succ_le_of_lt h)).trans hj.1.le)
  · exact (not_le_of_gt (hj.2)) ((excursionPrefixLength_mono v ω (Nat.succ_le_of_lt h)).trans hi.1.le)

theorem terminalListEvent_unique {m : ℕ} (v : Fin m) (n : ℕ) (l : List (Fin m))
    {s t : ℕ} (hs : terminalListEvent v n s l) (ht : terminalListEvent v n t l) : s = t := by
  by_contra hne
  obtain h | h := lt_or_gt_of_ne hne
  · exact hs.2.2 t h ht.1.le ht.2.1
  · exact ht.2.2 s h hs.1.le hs.2.1

noncomputable def terminalListPayoff {m : ℕ} (F : Counts m → ℝ) (n s : ℕ)
    (l fresh : List (Fin m)) : ℝ :=
  (F (listOccupation (l.take n)) -
    F (listOccupation (l.take s ++ fresh.take (n-s))))^2

noncomputable def terminalListSum {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (l fresh : List (Fin m)) : ℝ := by
  classical
  exact ∑ s : Fin (n+1), if terminalListEvent v n s.val l then terminalListPayoff F n s.val l fresh else 0

theorem terminalSampleCost_sum_eq_list {m N K : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (ω : Fin (K+1) → Path m N) (hω : ∀ i, ω i 0 = v) (hn : n < K+1) (u : Path m N) :
    (∑ i : Fin (K+1), terminalSampleCost v n F i ω u) =
      terminalListSum v n F (excursionConcatenation v ω) (List.ofFn u) := by
  classical
  let Q (i : Fin (K+1)) := excursionPrefixLength v ω i.val < n ∧ n < excursionPrefixLength v ω (i.val+1)
  let l := excursionConcatenation v ω
  by_cases he : ∃ i, Q i
  · obtain ⟨i, hi⟩ := he
    let s : Fin (n+1) := ⟨excursionPrefixLength v ω i.val, Nat.lt_succ_of_lt hi.1⟩
    have hs : terminalListEvent v n s.val (excursionConcatenation v ω) := excursionTerminal_list_event v ω i (hω i) n hi.1 hi.2
    rw [Finset.sum_eq_single i]
    · unfold terminalListSum
      rw [Finset.sum_eq_single s]
      · simp only [if_pos hs, terminalSampleCost]
        rw [if_pos hi]
        rfl
      · intro t _ ht
        exact if_neg fun h => ht (Fin.ext (terminalListEvent_unique v n l h hs))
      · simp
    · intro j _ hj
      have hq : ¬ Q j := fun hj' => hj (terminal_sector_unique v ω n hj' hi)
      exact if_neg hq
    · simp
  · have hz (i : Fin (K+1)) : terminalSampleCost v n F i ω u = 0 := if_neg fun h => he ⟨i, h⟩
    have hs (s : Fin (n+1)) : ¬ terminalListEvent v n s.val (excursionConcatenation v ω) := by
      intro h
      obtain ⟨i, _, hi₁, hi₂⟩ := terminalListEvent_excursion_index v ω hω n s.val hn h
      exact he ⟨i, hi₁, hi₂⟩
    simp only [hz, Finset.sum_const_zero, terminalListSum, if_neg (hs _)]

theorem terminalListSum_take {m : ℕ} (v : Fin m) (n : ℕ) (F : Counts m → ℝ)
    (l fresh : List (Fin m)) :
    terminalListSum v n F (l.take (n+1)) (fresh.take (n+1)) =
      terminalListSum v n F l fresh := by
  classical
  unfold terminalListSum
  apply Finset.sum_congr rfl
  intro s _
  rw [if_congr (terminalListEvent_take v n s.val l) rfl rfl]
  split_ifs with hs
  · unfold terminalListPayoff
    have hlt := s.isLt
    rw [List.take_take, List.take_take, List.take_take, min_eq_left (Nat.le_succ _),
      min_eq_left (show s.val ≤ n+1 by omega), min_eq_left (show n-s.val ≤ n+1 by omega)]
  · rfl

theorem productExpect_wordExpect_comm {β : Type*} [Fintype β] {m N K : ℕ}
    (p : β → ℝ) (P : StateKernel m) (ρ : Fin m → ℝ)
    (g : (Fin K → β) → Path m N → ℝ) :
    productExpect p (fun ω => wordExpect P ρ (g ω)) =
      wordExpect P ρ (fun w => productExpect p (fun ω => g ω w)) := by
  unfold productExpect wordExpect
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ω _ => by ring

theorem terminalDeletionCost_sum_eq_rooted {m N K n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : Counts m → ℝ)
    (hK : n ≤ K) (hN : n ≤ N) :
    (∑ i : Fin (K+1), terminalDeletionCost (N := N) P v n F i) =
      terminalRootedCost (n := n) P v F := by
  classical
  let p (w : Path m N) := pathWeight P (rootMass v) w
  let G := terminalListSum v n F
  have hrow := hP.2.2.2.1
  simp_rw [terminalDeletionCost_eq_sample hP v n F hK (hN.trans (Nat.le_succ _))]
  rw [← productExpect_sum]
  calc
    _ = productExpect p (fun ω : Fin (K+1) → Path m N =>
        wordExpect P (rootMass v) (fun u : Path m N => G (excursionConcatenation v ω) (List.ofFn u))) := by
      apply productExpect_root_ignore_nonroot P v
      intro ω hω
      rw [← wordExpect_sum]
      apply congrArg (wordExpect P (rootMass v))
      funext u
      exact terminalSampleCost_sum_eq_list v n F ω hω (Nat.lt_succ_of_le hK) u
    _ = wordExpect P (rootMass v) (fun u : Path m N =>
        wordExpect P (rootMass v) (fun w : Path m N => G ((List.ofFn w).take (n+1)) ((List.ofFn u).take (n+1)))) := by
      rw [productExpect_wordExpect_comm]
      apply congrArg (wordExpect P (rootMass v))
      funext u
      rw [show (fun ω : Fin (K+1) → Path m N => G (excursionConcatenation v ω) (List.ofFn u)) =
          (fun ω : Fin (K+1) → Path m N =>
            G ((excursionConcatenation v ω).take (n+1)) ((List.ofFn u).take (n+1))) by
        funext ω
        exact (terminalListSum_take v n F _ _).symm]
      exact excursionProduct_prefix_law hrow v (n+1) (Nat.succ_le_succ hK) (Nat.succ_le_succ hN)
        (fun l => G l ((List.ofFn u).take (n+1)))
    _ = wordExpect P (rootMass v) (fun u : Path m n =>
        wordExpect P (rootMass v) (fun w : Path m n => G (List.ofFn w) (List.ofFn u))) := by
      have hi (l : List (Fin m)) := wordExpect_take_list_prefix hrow (rootMass v)
        (fun w => G w l) (n+1) hN le_rfl
      simp only [hi]
      rw [wordExpect_take_list_prefix hrow (rootMass v)
        (fun l => wordExpect P (rootMass v) (fun w : Path m n => G ((List.ofFn w).take (n+1)) l)) (n+1) hN le_rfl]
      have hall (w : Path m n) : (List.ofFn w).take (n+1) = List.ofFn w :=
        List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
      simp only [hall]
    _ = _ := by
      simp only [G, terminalListSum, terminalListPayoff, terminalListEvent_ofFn, wordExpect_sum,
        terminalRootedCost]

theorem avg_terminalDeletionCost_le {m k N K : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) (F : Counts m → ℝ)
    (hK : k+1 ≤ K) (hN : k+1 ≤ N)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H) :
    (∑ v ∈ heavyAnchors π, anchorMass π v *
      ∑ i : Fin (K+1), terminalDeletionCost (N := N) P v (k+1) F i) ≤
      (16 * (k+1 : ℕ) * H + 8 * (k+1 : ℕ)) * shiftEnergy k 1 P π F := by
  let T (v : Fin m) := ∑ i : Fin (K+1), terminalDeletionCost (N := N) P v (k+1) F i
  let g (w : Path m (k+1)) := bridgeCharge (k := k) F w 0
  have hT (v : Fin m) :
      π v * T v ≤ (k+1 : ℕ) * ∑ j : Fin (k+1+1), ∑ p : Fin (k+1+1),
        terminalMarkedCost P π v F j p := by
    unfold T
    rw [terminalDeletionCost_sum_eq_rooted hP v F hK hN, ← terminalCoupledCost_eq_rooted hP v F]
    exact terminalCoupledCost_le_marked hP v F
  have h := average_terminal_of_marked_charges hm hP hH₁ hH (g := g) (fun _ => sq_nonneg _) T
    (fun v _ => hT v)
  have he : wordExpect P π g = 2 * shiftEnergy k 1 P π F := wordExpect_bridgeCharge P π F
  rw [he] at h
  exact h.trans_eq (by ring)

theorem average_endpoint_excursions {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hm : 2 ≤ m) (hP : ReversibleKernel P π) (F : Counts m → ℝ)
    {H : ℝ} (hH₁ : 1 ≤ H) (hH : ∀ v ∈ heavyAnchors π, ∀ x, hitMean P v x ≤ H) :
    (∑ v ∈ heavyAnchors π, anchorMass π v * rootedCountVariance P v k F) ≤
      (64 * (k+1 : ℕ) * H + 48 * (k+1 : ℕ)) * shiftEnergy k 1 P π F := by
  let K := (2*k+1)+1
  let N := 2*(k+1)
  let C (v : Fin m) := ∑ i : Fin (K+1), completeDeletionCost (N := N) P v (k+1) F i
  let T (v : Fin m) := ∑ i : Fin (K+1), terminalDeletionCost (N := N) P v (k+1) F i
  apply average_endpoint_of_deletion_bounds hm hP F H C T
  · intro v _
    exact rootedCountVariance_le_sum_sectors (N := N) (K := K) hP v F (by omega) (by omega)
  · exact avg_completeDeletionCost_le (K := 2*k+1) (N := N) (k := k) hm hP F
      (by omega) (by omega) (zero_le_one.trans hH₁) hH
  · exact avg_terminalDeletionCost_le (K := K) (N := N) (k := k) hm hP F (by omega) (by omega) hH₁ hH

theorem heavy_hitMean_le_baseGap {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {v : Fin m} (hv : v ∈ heavyAnchors π) (x : Fin m) :
    hitMean P v x ≤ 3 * (m : ℝ) / baseGap P π :=
  (hitMean_le_max P v x).trans (heavy_hitMean_bound hP hv (baseGap_pos hm hP)
    (killedGreen_trace_bound hm hP v))

theorem one_le_uniformHitBound {m : ℕ} (hm : 2 ≤ m) {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) : 1 ≤ 3 * (m : ℝ) / baseGap P π := by
  apply (le_div_iff₀ (baseGap_pos hm hP)).2
  rw [one_mul]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [baseGap_le_two hm hP, hm']

theorem shiftEnergy_two_block {m k : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) (F : Counts m → ℝ) :
    min 1 (((k+1 : ℕ) : ℝ) * baseGap P π) / 4 * windowVariance (k+1) P π F ≤
      shiftEnergy k (k+1) P π F := by
  let G (w : Path m k) := centeredBlock P π F w
  let h (x : Fin m) := wordExpect P (rootMass x) G
  have hμ (w : Path m k) : 0 ≤ pathWeight P π w :=
    pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w
  have hblock := TB.two_block_energy hm hP (fun w : Path m k => pathWeight P π w)
    hμ G (fun w => w 0) (fun w => w (Fin.last k)) k h
    (centeredBlock_mean_zero hP F) (wordExpect_start_mul P π G)
    (fun u => wordExpect_end_mul hP G u (centeredBlock_reverse P π F))
    (wordExpect_endpoint_pair P π)
  change min 1 (((k : ℝ) + 1) * baseGap P π) / 4 *
      wordExpect P π (fun w : Path m k => centeredBlock P π F w ^ 2) ≤
    wordExpect P π (fun w : Path m k => centeredBlock P π F w ^ 2) -
      ∑ x, π x * (h x * ∑ y, P x y * h y) at hblock
  rw [← windowVariance_eq_centeredBlock hP F] at hblock
  rw [adjacentBlock_energy_covariance hP F]
  simpa only [Nat.cast_succ] using hblock

theorem shortWindow_comparison {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (hshort : (n : ℝ) * baseGap P π ≤ (m : ℝ)) (F : Counts m → ℝ) :
    baseGap P π * windowVariance n P π F ≤ 4 * (m : ℝ) * (n : ℝ) * windowEnergy n P π F := by
  cases n with
  | zero => omega
  | succ k =>
    have hv : 0 ≤ windowVariance (k+1) P π F :=
      TB.variance_nonneg' (fun w => pathWeight_nonneg hP.2.2.1 (fun x => (hP.1 x).le) w) _
    rw [windowEnergy_eq_shiftEnergy]
    exact TB.short_window_scalar (by omega) (by omega) (baseGap_pos hm hP) hshort hv
      ((shiftEnergy_two_block hm hP F).trans (shiftEnergy_le_square hP F))

theorem normalizedRatios_lower_of_excursions
    (hAffine : ∀ {m k : ℕ}, 2 ≤ m → 2 ≤ k+1 → ∀ {P : StateKernel m} {π : Fin m → ℝ},
      ReversibleKernel P π → (m : ℝ) < (k+1 : ℕ) * baseGap P π →
      ∀ (F : Counts m → ℝ) (v : Fin m), v ∈ heavyAnchors π → ∀ c : ℝ,
        let H := 3 * (m : ℝ) / baseGap P π
        wordExpect P π (fun u : Path m k => avoidScore v u * (F (occupation u) - c)^2) ≤
          60 * H^2 * shiftEnergy k 1 P π F + 2 * H * exitMoment P π v k F c)
    (hEndpoint : ∀ {m k : ℕ}, 2 ≤ m → 2 ≤ k+1 → ∀ {P : StateKernel m} {π : Fin m → ℝ},
      ReversibleKernel P π → (m : ℝ) < (k+1 : ℕ) * baseGap P π →
      ∀ F : Counts m → ℝ,
        (∑ v ∈ heavyAnchors π, anchorMass π v * rootedCountVariance P v k F) ≤
          (64 * (k+1 : ℕ) * (3 * (m : ℝ) / baseGap P π) + 48 * (k+1 : ℕ)) * shiftEnergy k 1 P π F) :
    ∀ m : ℕ, 2 ≤ m → ∀ a ∈ normalizedRatios m, 1 / (1080 * (m : ℝ)) ≤ a := by
  have hγ : ∀ {m : ℕ}, 2 ≤ m → ∀ {P : StateKernel m} {π : Fin m → ℝ},
      ReversibleKernel P π → 0 < baseGap P π ∧ baseGap P π ≤ 2 := by
    intro m hm P π hP
    exact ⟨baseGap_pos hm hP, baseGap_le_two hm hP⟩
  apply normalizedRatios_lower_of_window_comparison hγ
  intro m n hm hn P π hP F
  have hD := windowEnergy_nonneg (n := n) hP F
  by_cases hs : (n : ℝ) * baseGap P π ≤ (m : ℝ)
  · exact (shortWindow_comparison hm hn hP hs F).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 1080) (Nat.cast_nonneg m))
        (Nat.cast_nonneg n)) hD)
  · cases n with
    | zero => omega
    | succ k =>
      have hl := lt_of_not_ge hs
      have hh := one_le_uniformHitBound hm hP
      have hsE := windowEnergy_eq_shiftEnergy (k := k) P π F
      have hcenter (c : ℝ) : windowVariance (k + 1) P π F ≤
          wordExpect P π (fun w : Path m k => (F (occupation w) - c)^2) := by
        rw [windowVariance_eq_centeredBlock hP F]
        change variance (fun w : Path m k => pathWeight P π w) (fun w => F (occupation w)) ≤ _
        exact TB.variance_le_sum_sq_sub
          (by simpa only [wordExpect, mul_one] using wordExpect_stationary_one (n := k) hP)
          (fun w => F (occupation w)) c
      have hwindow := variance_of_affine_endpoint_estimates hm hP F hh
        (fun _ hv x => heavy_hitMean_le_baseGap hm hP hv x) hcenter
        (hAffine hm hn hP hl F) (hEndpoint hm hn hP hl F)
      rw [← hsE] at hwindow
      exact long_comparison hm (baseGap_pos hm hP) (baseGap_le_two hm hP) hl.le hD hwindow

theorem normalizedRatios_lower :
    ∀ m : ℕ, 2 ≤ m → ∀ a ∈ normalizedRatios m, 1 / (1080 * (m : ℝ)) ≤ a := by
  apply normalizedRatios_lower_of_excursions
  · intro m k hm _ P π hP _ F v hv c
    exact noAnchor_affine_estimate hP v F c (one_le_uniformHitBound hm hP)
      (heavy_hitMean_le_baseGap hm hP hv)
  · intro m k hm _ P π hP _ F
    exact average_endpoint_excursions hm hP F (one_le_uniformHitBound hm hP)
      (fun _ hv => heavy_hitMean_le_baseGap hm hP hv)

end OMA.S_arxiv_2609_27836.UniformLower

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1.H1 :=
  OMA.S_arxiv_2609_27836.UniformLower.normalizedRatios_lower
