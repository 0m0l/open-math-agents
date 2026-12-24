import OMAStatements.S_mo_242645
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242645

def rotF {n : ℕ} (i : Fin n) : Fin n :=
  if h : (i : ℕ) + 1 < n then ⟨i + 1, h⟩ else ⟨0, by have := i.2; omega⟩

def dF {K : Type} [Field K] (ϖ : K) {n : ℕ} (i : Fin n) : K :=
  if (i : ℕ) + 1 < n then 1 else ϖ

def PM {K : Type} [Field K] (ϖ : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i l => if l = rotF i then dF ϖ i else 0

def QM {K : Type} [Field K] (ϖ : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun l j => if l = rotF j then (dF ϖ j)⁻¹ else 0

theorem rotF_val {n : ℕ} (i : Fin n) :
    ((rotF i : Fin n) : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0 := by
  unfold rotF; split <;> rfl

theorem rotF_inj {n : ℕ} (i j : Fin n) (h : rotF i = rotF j) : i = j := by
  have h1 := congrArg Fin.val h
  rw [rotF_val, rotF_val] at h1
  have := i.2; have := j.2
  ext
  split_ifs at h1 <;> omega

theorem PM_mul {K : Type} [Field K] (ϖ : K) (n : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : (PM ϖ n * M) i j = dF ϖ i * M (rotF i) j := by
  simp [Matrix.mul_apply, PM, ite_mul, Finset.sum_ite_eq']

theorem mul_QM {K : Type} [Field K] (ϖ : K) (n : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : (M * QM ϖ n) i j = M i (rotF j) * (dF ϖ j)⁻¹ := by
  simp [Matrix.mul_apply, QM, mul_ite, Finset.sum_ite_eq']

theorem dF_ne {K : Type} [Field K] (ϖ : K) (hϖ : ϖ ≠ 0) {n : ℕ} (i : Fin n) : dF ϖ i ≠ 0 := by
  unfold dF; split <;> simp [hϖ]

theorem PQ {K : Type} [Field K] (ϖ : K) (hϖ : ϖ ≠ 0) (n : ℕ) : PM ϖ n * QM ϖ n = 1 := by
  ext i j
  rw [PM_mul, Matrix.one_apply]
  simp only [QM]
  by_cases h : i = j
  · subst h; simp [dF_ne ϖ hϖ]
  · have : rotF i ≠ rotF j := fun e => h (rotF_inj i j e)
    simp [h, this]

theorem pow_formula {K : Type} [Field K] (ϖ : K) (n : ℕ) (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    (PM ϖ n ^ k) i j = if (j : ℕ) = i + k then 1 else if (j : ℕ) + n = i + k then ϖ else 0 := by
  induction k generalizing i j with
  | zero =>
    have := i.2
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : (j : ℕ) ≠ i := fun e => h (Fin.ext e.symm)
      simp [h, h']
      omega
  | succ k ih =>
    rw [pow_succ', PM_mul, ih (by omega)]
    have := i.2; have := j.2
    rw [rotF_val]
    unfold dF
    by_cases h : (i : ℕ) + 1 < n
    · simp only [h, if_true, one_mul]
      split_ifs <;> first | rfl | omega
    · simp only [h, if_false]
      split_ifs <;> first | omega | simp

theorem conj_apply {K : Type} [Field K] (ϖ : K) (n : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    (PM ϖ n * M * QM ϖ n) i j = dF ϖ i * M (rotF i) (rotF j) * (dF ϖ j)⁻¹ := by
  rw [mul_QM, PM_mul]

theorem conj_iw {K : Type} [Field K] (O : Subring K) (ϖ : K) (hϖO : ϖ ∈ O) (hϖ : ϖ ≠ 0)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hO : ∀ i j : Fin n, M i j ∈ O) (hL : ∀ i j : Fin n, j < i → ∃ r ∈ O, M i j = ϖ * r) :
    (∀ i j : Fin n, (PM ϖ n * M * QM ϖ n) i j ∈ O) ∧
    (∀ i j : Fin n, j < i → ∃ r ∈ O, (PM ϖ n * M * QM ϖ n) i j = ϖ * r) := by
  have hi : ∀ i : Fin n, (i : ℕ) + 1 < n → dF ϖ i = 1 := fun i h => by simp [dF, h]
  have hl : ∀ i : Fin n, ¬ (i : ℕ) + 1 < n → dF ϖ i = ϖ := fun i h => by simp [dF, h]
  have key : ∀ i j : Fin n,
      (((i : ℕ) + 1 < n ∧ (j : ℕ) + 1 < n) ∧
        (PM ϖ n * M * QM ϖ n) i j = M (rotF i) (rotF j)) ∨
      ((¬ (i : ℕ) + 1 < n ∧ (j : ℕ) + 1 < n) ∧
        (PM ϖ n * M * QM ϖ n) i j = ϖ * M (rotF i) (rotF j)) ∨
      (((i : ℕ) + 1 < n ∧ ¬ (j : ℕ) + 1 < n) ∧
        (PM ϖ n * M * QM ϖ n) i j = M (rotF i) (rotF j) * ϖ⁻¹) ∨
      ((¬ (i : ℕ) + 1 < n ∧ ¬ (j : ℕ) + 1 < n) ∧
        (PM ϖ n * M * QM ϖ n) i j = M (rotF i) (rotF j)) := by
    intro i j
    rw [conj_apply]
    by_cases h1 : (i : ℕ) + 1 < n <;> by_cases h2 : (j : ℕ) + 1 < n
    · left; refine ⟨⟨h1, h2⟩, ?_⟩; rw [hi i h1, hi j h2]; simp
    · right; right; left; refine ⟨⟨h1, h2⟩, ?_⟩; rw [hi i h1, hl j h2]; simp
    · right; left; refine ⟨⟨h1, h2⟩, ?_⟩; rw [hl i h1, hi j h2]; simp
    · right; right; right; refine ⟨⟨h1, h2⟩, ?_⟩; rw [hl i h1, hl j h2]; field_simp
  constructor
  · intro i j
    rcases key i j with ⟨_, e⟩ | ⟨_, e⟩ | ⟨⟨h1, h2⟩, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hO _ _
    · exact O.mul_mem hϖO (hO _ _)
    · have hlt : rotF j < rotF i := by
        rw [Fin.lt_def, rotF_val, rotF_val]; simp [h1, h2]
      obtain ⟨r, hr, hr'⟩ := hL _ _ hlt
      rw [hr']; field_simp; exact hr
    · exact hO _ _
  · intro i j hji
    have hji' : (j : ℕ) < i := hji
    have := i.2
    rcases key i j with ⟨⟨h1, h2⟩, e⟩ | ⟨_, e⟩ | ⟨⟨h1, h2⟩, e⟩ | ⟨⟨h1, h2⟩, e⟩ <;> rw [e]
    · have hlt : rotF j < rotF i := by
        rw [Fin.lt_def, rotF_val, rotF_val]; simp [h1, h2]; exact hji'
      exact hL _ _ hlt
    · exact ⟨_, hO _ _, rfl⟩
    · omega
    · omega

end OMA.X242645

open OMA.X242645 in
theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O ϖ hϖO hϖ hinv n hn
  intro isIwahori Iwahori
  let Pi : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨PM ϖ n, QM ϖ n, PQ ϖ hϖ n, mul_eq_one_comm.mp (PQ ϖ hϖ n)⟩
  have hPv : Pi.1 = PM ϖ n := rfl
  have hQv : (Pi⁻¹).1 = QM ϖ n := rfl
  refine ⟨Pi, ?_, ?_, ?_⟩
  · ext i j
    rw [hPv, pow_formula ϖ n n le_rfl]
    have := i.2; have := j.2
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; rw [if_neg (by omega), if_pos (by omega)]; simp
    · have h' : (j : ℕ) ≠ i := fun e => h (Fin.ext e.symm)
      simp only [h, if_false, mul_zero]
      split_ifs <;> first | omega | rfl
  · intro A hA
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hA
    have e1 : (Pi * A * Pi⁻¹).1 = PM ϖ n * A.1 * QM ϖ n := by
      simp only [Units.val_mul, hPv, hQv]
    have e2 : (Pi * A * Pi⁻¹)⁻¹.1 = PM ϖ n * (A⁻¹).1 * QM ϖ n := by
      have : (Pi * A * Pi⁻¹)⁻¹ = Pi * A⁻¹ * Pi⁻¹ := by group
      rw [this]
      simp only [Units.val_mul, hPv, hQv]
    refine ⟨?_, ?_⟩
    · show isIwahori (Pi * A * Pi⁻¹).1
      rw [e1]
      exact conj_iw O ϖ hϖO hϖ n A.1 h1 h2
    · show isIwahori (Pi * A * Pi⁻¹)⁻¹.1
      rw [e2]
      exact conj_iw O ϖ hϖO hϖ n (A⁻¹).1 h3 h4
  · intro c A hA heq
    obtain ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ := hA
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hr0 : rotF i0 = i1 := by
      ext; rw [rotF_val]; simp [i0, i1]; omega
    have hrl : rotF il = i0 := by
      ext; rw [rotF_val]; simp [il, i0]; omega
    have hd0 : dF ϖ i0 = 1 := by simp [dF, i0]; omega
    have hdl : dF ϖ il = ϖ := by simp [dF, il]; omega
    have hc : c ∈ O := by
      have := h1 i0 i1
      rw [← heq, hPv] at this
      simpa [PM, hr0, hd0] using this
    have hm : A.1 * (A⁻¹).1 = 1 := by simp
    have hm2 := congrFun (congrFun hm il) il
    rw [← heq, hPv, smul_mul_assoc, Matrix.smul_apply, PM_mul, hrl, hdl] at hm2
    rw [Matrix.one_apply, if_pos rfl, smul_eq_mul] at hm2
    have hinv' : ϖ⁻¹ = c * (A⁻¹).1 i0 il := by
      rw [eq_comm]
      apply eq_inv_of_mul_eq_one_left
      rw [← hm2]; ring
    exact hinv (hinv' ▸ O.mul_mem hc (h3 i0 il))
